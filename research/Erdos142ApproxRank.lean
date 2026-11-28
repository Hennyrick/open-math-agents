import Erdos142DisjointRank
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace ApproxRank
open Matrix LinearMap Submodule Module Set
open scoped Matrix symmDiff

/-- Symmetric projection onto the columns of a real square matrix. -/
private theorem exists_projector {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    ∃ P : Matrix ι ι ℝ, P.transpose = P ∧ P*P=P ∧ P*A=A ∧ P.trace=A.rank := by
  classical
  obtain ⟨κ, a, hinj, hspan, hli⟩ := exists_linearIndependent' ℝ A.col
  let : Finite κ := Finite.of_injective a hinj
  let := Fintype.ofFinite κ
  let B : Matrix ι κ ℝ := A.submatrix _root_.id a
  let G := B.transpose * B
  have hdim : Fintype.card κ = A.rank := by
    rw [A.rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  have linj : Function.Injective B.mulVecLin := Matrix.mulVec_injective_iff.mpr hli
  have grinj : Function.Injective G.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    exact (Matrix.ker_mulVecLin_transpose_mul_self B).trans (LinearMap.ker_eq_bot.mpr linj)
  have unit : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp grinj)
  let P := B * G⁻¹ * B.transpose
  have sym : P.transpose=P := by
    have hG : G.transpose=G := by simp [G]
    simp [P,Matrix.transpose_mul,Matrix.transpose_nonsing_inv,hG,Matrix.mul_assoc]
  have hPB : P*B=B := by
    calc
      P*B = B * (G⁻¹ * G) := by simp [P,G,Matrix.mul_assoc]
      _ = B := by rw [Matrix.nonsing_inv_mul _ unit,Matrix.mul_one]
  have idem : P*P=P := by
    change P*(B*G⁻¹*B.transpose)=_
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hPB]
  have fix : P*A=A := by
    ext i j
    have mem : A.col j ∈ LinearMap.range B.mulVecLin := by
      rw [Matrix.range_mulVecLin]
      change A.col j ∈ Submodule.span ℝ (Set.range (A.col ∘ a))
      rw [hspan]
      exact Submodule.subset_span ⟨_,rfl⟩
    obtain ⟨v,hv⟩ := mem
    change B *ᵥ v = A.col j at hv
    change (P *ᵥ A.col j) i = (A.col j) i
    rw [← hv,Matrix.mulVec_mulVec,hPB]
  refine ⟨P,sym,idem,fix,?_⟩
  change (B * G⁻¹ * B.transpose).trace = _
  rw [Matrix.trace_mul_cycle,show B.transpose*B=G from rfl,Matrix.mul_nonsing_inv _ unit]
  simp [hdim]

theorem trace_rank_frobenius {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    A.trace^2 ≤ A.rank * ∑ i, ∑ j, (A i j)^2 := by
  classical
  obtain ⟨P,hs,hi,hA,ht⟩ := exists_projector A
  have hp (i j) : P i j = P j i := by
    exact congrArg (fun M : Matrix ι ι ℝ => M j i) hs
  have pmass : (∑ i, ∑ j, (P i j)^2) = A.rank := by
    calc
      _ = (P*P).trace := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simp only [sq,hp j i]
      _ = _ := by rw [hi,ht]
  have atr : A.trace = ∑ i, ∑ j, P i j * A j i := by
    conv_lhs => rw [←hA]
    rfl
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun z => P z.1 z.2) (fun z => A z.2 z.1)
  simp only [Fintype.sum_prod_type] at cs
  rw [atr,pmass] at *
  simpa only [Finset.sum_comm (f:=fun i j => (A j i)^2)] using cs

private theorem hamming_sum {α : Type*} [Fintype α] [DecidableEq α]
    (b : ℝ) (S : Finset α) :
    ∑ T : Finset α, b^(S ∆ T).card = (1+b)^(Fintype.card α) := by
  let e : Finset α ≃ Finset α := (symmDiff_right_involutive S).toPerm _
  calc
    _ = ∑ T : Finset α, (fun U : Finset α => b^U.card) (e T) := rfl
    _ = ∑ T : Finset α, b^T.card := e.sum_comp (fun U : Finset α => b^U.card)
    _ = _ := by
      simpa [add_comm] using (Finset.prod_add (fun _ : α => b) (fun _ => (1:ℝ)) Finset.univ).symm

/-- Robust rank lower bound on Hamming-distance kernels. A uniform relative
error eps for b^distance supplies the diagonal lower and entrywise upper
hypotheses. The conclusion is cross-multiplied to avoid denominator conventions. -/
theorem hamming_approx_rank {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix (Finset α) (Finset α) ℝ) (b eps : ℝ) (he : eps≤1)
    (dia : ∀ S, 1-eps ≤ A S S)
    (entry : ∀ S T, |A S T| ≤ (1+eps) * b^(S ∆ T).card) :
    ((2:ℝ)^(Fintype.card α)*(1-eps))^2 ≤
      A.rank * ((1+eps)^2 * (2:ℝ)^(Fintype.card α) * (1+b^2)^(Fintype.card α)) := by
  classical
  have tl : (2:ℝ)^(Fintype.card α)*(1-eps) ≤ A.trace := by
    simpa [Matrix.trace,Matrix.diag,mul_sub] using Finset.sum_le_sum
      (s:=Finset.univ) (fun S _ => dia S)
  have sqe (S T : Finset α) : (A S T)^2 ≤ (1+eps)^2 * (b^2)^(S ∆ T).card := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) (entry S T) 2
    simpa only [sq_abs,mul_pow,←pow_mul, Nat.mul_comm (S ∆ T).card 2] using hs
  have sm (S : Finset α) : (∑ T, (A S T)^2) ≤ (1+eps)^2*(1+b^2)^(Fintype.card α) := by
    have aux := Finset.sum_le_sum (s:=Finset.univ) (fun T _ => sqe S T)
    simpa only [←Finset.mul_sum, hamming_sum] using aux
  have fg : (∑ S, ∑ T, (A S T)^2) ≤ (1+eps)^2 * (2:ℝ)^(Fintype.card α) *
      (1+b^2)^(Fintype.card α) := by
    calc
      _ ≤ ∑ _ : Finset α, (1+eps)^2*(1+b^2)^(Fintype.card α) :=
        Finset.sum_le_sum (fun S _ => sm S)
      _ = _ := by simp; ring
  exact (pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) tl 2).trans
    ((trace_rank_frobenius A).trans (mul_le_mul_of_nonneg_left fg (by positivity)))

/-- Complementing the column index turns the intersection kernel into a
symmetric-difference kernel after positive diagonal row and column scaling. -/
theorem rescale_identity {α : Type*} [Fintype α] [DecidableEq α]
    (b : ℝ) (hb : 0<b) (S T : Finset α) :
    (b^S.card)⁻¹ * (b^2)^(S ∩ Tᶜ).card * b^T.card = b^(S ∆ T).card := by
  have hcard : 2*(S ∩ Tᶜ).card + T.card = S.card + (S ∆ T).card := by
    rw [← Finset.sdiff_eq_inter_compl,symmDiff_def]
    change 2*(S \ T).card + T.card = S.card + ((S \ T) ∪ (T \ S)).card
    rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.sdiff_disjoint)]
    have h₁ := Finset.card_sdiff_add_card_inter S T
    have h₂ := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm T S] at h₂
    omega
  rw [mul_assoc,←pow_mul,←pow_add,hcard,pow_add,inv_mul_cancel_left₀ (by positivity)]

/-- The same robust lower bound directly for the intersection-size kernel,
the only interaction term in the disjoint-block restricted partition table. -/
theorem intersection_approx_rank {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix (Finset α) (Finset α) ℝ) (b eps : ℝ) (hb : 0<b)
    (he : eps≤1) (eps0 : 0≤eps)
    (lo : ∀ S T, (1-eps)*(b^2)^(S ∩ T).card ≤ A S T)
    (hi : ∀ S T, A S T ≤ (1+eps)*(b^2)^(S ∩ T).card) :
    ((2:ℝ)^(Fintype.card α)*(1-eps))^2 ≤
      A.rank * ((1+eps)^2 * (2:ℝ)^(Fintype.card α) * (1+b^2)^(Fintype.card α)) := by
  classical
  let B := A.submatrix _root_.id (fun T => Tᶜ)
  let D : Matrix (Finset α) (Finset α) ℝ := Matrix.diagonal (fun S => (b^S.card)⁻¹)
  let E : Matrix (Finset α) (Finset α) ℝ := Matrix.diagonal (fun S => b^S.card)
  let C := D*B*E
  have rc : C.rank ≤ A.rank :=
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right D B).trans (A.rank_submatrix_le _ _))
  have Cval (S T) : C S T = (b^S.card)⁻¹ * A S Tᶜ * b^T.card := by
    simp [C,D,E,B,Matrix.mul_diagonal,Matrix.diagonal_mul]
  have sandwich (S T : Finset α) :
      (1-eps)*b^(S ∆ T).card ≤ C S T ∧ C S T ≤ (1+eps)*b^(S ∆ T).card := by
    rw [Cval,←rescale_identity b hb]
    constructor
    · calc
        _ = (b^S.card)⁻¹ * ((1-eps)*(b^2)^(S ∩ Tᶜ).card) * b^T.card := by ring
        _ ≤ _ := by gcongr; exact lo S Tᶜ
    · calc
        _ ≤ (b^S.card)⁻¹ * ((1+eps)*(b^2)^(S ∩ Tᶜ).card) * b^T.card := by
          gcongr; exact hi S Tᶜ
        _ = _ := by ring
  have d (S) : 1-eps ≤ C S S := by simpa using (sandwich S S).1
  have e (S T) : |C S T| ≤ (1+eps)*b^(S ∆ T).card := by
    have hh := sandwich S T
    have hp : 0 ≤ (1-eps)*b^(S ∆ T).card := mul_nonneg (by linarith) (by positivity)
    simpa [abs_of_nonneg (hp.trans hh.1)] using hh.2
  exact (hamming_approx_rank C b eps he d e).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr rc) (by positivity))

end ApproxRank
