import Mathlib.LinearAlgebra.Matrix.Rank

/-! Exact support-rank certificate for cut compatibility matrices. -/
namespace DisjointRank

/-- In each cardinality block a matrix supported on subset inclusion is diagonal. -/
theorem inclusion_det_ne_zero {α K : Type*} [Fintype α] [DecidableEq α] [Field K]
    (M : Matrix (Finset α) (Finset α) K)
    (inc : ∀ S T, M S T ≠ 0 → S ⊆ T)
    (diag : ∀ S, M S S ≠ 0) : M.det ≠ 0 := by
  classical
  have triangular : M.BlockTriangular Finset.card := by
    intro S T lt
    by_contra h
    exact (Nat.not_le_of_lt lt) (Finset.card_le_card (inc _ _ h))
  rw [triangular.det]
  apply Finset.prod_ne_zero_iff.mpr
  intro n _
  have block : M.toSquareBlock Finset.card n =
      Matrix.diagonal (fun x : {S : Finset α // S.card = n} => M x.val x.val) := by
    ext i j
    by_cases eq : i = j
    · subst j; simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp]
    · rw [Matrix.diagonal_apply_ne _ eq]
      change M i.val j.val = 0
      by_contra h
      exact eq (Subtype.ext (Finset.eq_of_subset_of_card_le (inc _ _ h) (by rw [i.property,j.property])))
  rw [block,Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => diag i.val)

/-- The inputs may be encoded non-injectively a priori. Merely reproducing
the disjointness zero pattern is sufficient, over every field. -/
theorem rank_lower {α I J K : Type*} [Fintype α] [Fintype J] [Field K]
    (M : Matrix I J K) (row : Finset α → I) (col : Finset α → J)
    (support : ∀ S T, M (row S) (col T) ≠ 0 ↔ Disjoint S T) :
    2^(Fintype.card α) ≤ M.rank := by
  classical
  let W := M.submatrix row (fun T => col Tᶜ)
  have good : ∀ S T, W S T ≠ 0 ↔ S ⊆ T := by
    intro S T
    exact (support S Tᶜ).trans disjoint_compl_right_iff
  have hd := inclusion_det_ne_zero W (fun S T => (good S T).mp)
    (fun S => (good S S).mpr (Finset.Subset.rfl))
  have rankW := Matrix.rank_mul_eq_right_of_det_ne_zero W (1 : Matrix (Finset α) (Finset α) K) hd
  have h : W.rank = 2^(Fintype.card α) := by simpa using rankW
  exact h ▸ M.rank_submatrix_le row (fun T => col Tᶜ)

/-- A two-stage linear calculation must use at least one intermediate scalar
for each subset of the index alphabet. -/
theorem factor_width {α I J H K : Type*} [Fintype α] [Fintype J] [Fintype H] [Field K]
    (U : Matrix I H K) (V : Matrix H J K) (row : Finset α → I) (col : Finset α → J)
    (support : ∀ S T, (U*V) (row S) (col T) ≠ 0 ↔ Disjoint S T) :
    2^(Fintype.card α) ≤ Fintype.card H :=
  (rank_lower (U*V) row col support).trans ((Matrix.rank_mul_le_left U V).trans U.rank_le_card_width)

/-- Even allowing overlapping rectangles, the support requires at least
one rectangle per subset. This counting proof also applies to Boolean OR–AND
decompositions, where ordinary field rank is inapplicable. -/
theorem rectangle_width {α H : Type*} [Fintype α] [Fintype H]
    (left right : H → Finset α → Prop)
    (pattern : ∀ S T, (∃ h, left h S ∧ right h T) ↔ Disjoint S T) :
    2^(Fintype.card α) ≤ Fintype.card H := by
  classical
  have cover (S : Finset α) : ∃ h, left h S ∧ right h Sᶜ :=
    (pattern S Sᶜ).mpr disjoint_compl_right
  let witness (S : Finset α) := (cover S).choose
  have spec (S : Finset α) := (cover S).choose_spec
  have inj : Function.Injective witness := by
    intro S T eq
    change (cover S).choose = (cover T).choose at eq
    have cross₁ := (pattern S Tᶜ).mp ⟨_,(spec S).1,eq.symm ▸ (spec T).2⟩
    have cross₂ := (pattern T Sᶜ).mp ⟨_,(spec T).1,eq ▸ (spec S).2⟩
    exact Finset.Subset.antisymm (disjoint_compl_right_iff.mp cross₁)
      (disjoint_compl_right_iff.mp cross₂)
  simpa using Fintype.card_le_of_injective witness inj

/-- Weighted subset-zeta matrix, with small subsets indexing the rows. -/
def zeta {α K : Type*} [DecidableEq α] [Zero K] (w : Finset α → K) :
    Matrix (Finset α) (Finset α) K := Matrix.of fun S T => if S ⊆ T then w S else 0

theorem zeta_det_ne {α K : Type*} [Fintype α] [DecidableEq α] [Field K]
    (w : Finset α → K) (nw : ∀ S, w S ≠ 0) : (zeta w).det ≠ 0 := by
  apply inclusion_det_ne_zero
  · intro S T ne
    by_contra ns
    exact ne (if_neg ns)
  · intro S
    simpa [zeta] using nw S

/-- Table of weighted partition sums for allowed left and right sites.
Each entry sums over all compatible pairs of subconfigurations. -/
noncomputable def partitionTable {α β K : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Field K]
    (u : Finset α → K) (v : Finset β → K) (C : Matrix (Finset α) (Finset β) K) :=
  (zeta u).transpose * C * zeta v

theorem partitionTable_apply {α β K : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Field K]
    (u : Finset α → K) (v : Finset β → K) (C : Matrix (Finset α) (Finset β) K)
    (P : Finset α) (Q : Finset β) :
    partitionTable u v C P Q =
      ∑ T : Finset β, (∑ S : Finset α, (if S ⊆ P then u S else 0) * C S T) *
        (if T ⊆ Q then v T else 0) := by
  simp only [partitionTable, Matrix.mul_apply, Matrix.transpose_apply, zeta, Matrix.of_apply]

/-- A table of partition sums taken over arbitrary allowed subsets has
exactly the same field rank as the original compatibility matrix, provided
every weight is nonzero. Applies in particular to every positive fugacity. -/
theorem partitionTable_rank {α β K : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Field K]
    (u : Finset α → K) (v : Finset β → K) (C : Matrix (Finset α) (Finset β) K)
    (hu : ∀ S, u S ≠ 0) (hv : ∀ T, v T ≠ 0) :
    (partitionTable u v C).rank = C.rank := by
  unfold partitionTable
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ (zeta_det_ne v hv)]
  apply Matrix.rank_mul_eq_right_of_det_ne_zero
  rw [Matrix.det_transpose]
  exact zeta_det_ne u hu

end DisjointRank
