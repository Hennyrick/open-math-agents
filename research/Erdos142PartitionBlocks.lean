import Erdos142Temperature

/-! Unrestricted interval subadditivity and the consecutive-step upper bound
paired with Erdos142Temperature.arbitrary_gaps_pinned. -/
namespace Erdos142PartitionBlocks
open Finset
noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

/-- All progressions of length k with positive step at most t are forbidden. -/
def NoShort (k t : ℕ) (A : ℕ → Prop) : Prop :=
  ∀ x d : ℕ, 0<d → d≤t → (∀ i : ℕ, i<k → A (x+i*d)) → False

private noncomputable def offsets (A : ℕ → Prop) (a L : ℕ) : Finset ℕ :=
  @Finset.filter _ (fun i => A (a+i)) (Classical.decPred _) (range L)

private theorem offset_mem {A : ℕ → Prop} {a L x : ℕ} :
    x∈offsets A a L ↔ x<L ∧ A (a+x) := by
  classical
  simp [offsets]

private theorem offsets_bound {k L a : ℕ} (hk : 2≤k) {A : ℕ → Prop}
    (hA : NoShort k L A) : (offsets A a L).card ≤ r k L := by
  classical
  let S := offsets A a L
  have bound := DigitProof.pinned_extremalBound hk S.toList S.nodup_toList
    (fun x hx => (offset_mem.mp (mem_toList.mp hx)).1)
  rw [length_toList] at bound
  apply bound
  intro b d hd hall
  have all (i : ℕ) (hi : i<k) := offset_mem.mp (mem_toList.mp (hall i hi))
  have hh := (all 1 (by omega)).1
  simp only [one_mul] at hh
  apply hA (a+b) d hd (by omega)
  intro i hi
  simpa [Nat.add_assoc] using (all i hi).2

private noncomputable def frame (A : ℕ → Prop) (a L : ℕ) : Finset ℕ :=
  (offsets A a L).image (fun u => a+u)

private theorem frame_bound {k L a : ℕ} (hk : 2≤k) {A : ℕ → Prop}
    (hA : NoShort k L A) : (frame A a L).card ≤ r k L :=
  card_image_le.trans (offsets_bound hk hA)

private theorem in_frame {A : ℕ → Prop} {a L x : ℕ}
    (h0 : a≤x) (h1 : x<a+L) (hx : A x) : x∈frame A a L := by
  refine mem_image.mpr ⟨x-a,offset_mem.mpr ⟨by omega,?_⟩,by omega⟩
  simpa [Nat.add_sub_of_le h0] using hx

/-- Exact subadditivity for the pinned function on arbitrary interval
lengths, including when one length is zero. -/
theorem subadditive {k : ℕ} (hk : 2≤k) (m n : ℕ) :
    r k (m+n) ≤ r k m + r k n := by
  classical
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨S,hS,hf,rfl⟩
  have full := DigitProof.apFree_of_pinned hk hf
  have hshort (L : ℕ) : NoShort k L (fun x => x∈S) := fun x d hd _ hh => full x d hd hh
  have sub : S ⊆ frame (fun x => x∈S) 1 m ∪ frame (fun x => x∈S) (1+m) n := by
    intro x hx
    have loc := mem_Icc.mp (hS hx)
    by_cases h : x≤m
    · exact mem_union_left _ (in_frame (by omega) (by omega) hx)
    · exact mem_union_right _ (in_frame (by omega) (by omega) hx)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (frame_bound hk (hshort m)) (frame_bound hk (hshort n))))

/-- Using just the t differences 1,...,t bounds the size of every admissible
set on [0,N) by ceil(N/t) times the unrestricted r_k(t). -/
theorem consecutive_gaps {k N t q : ℕ} (hk : 2≤k) (ht : 0<t) (cover : N≤q*t)
    (S : Finset ℕ) (inside : ∀ x∈S, x<N) (free : NoShort k t (fun x => x∈S)) :
    S.card ≤ q*r k t := by
  classical
  let part (j : ℕ) := frame (fun x => x∈S) (j*t) t
  have sub : S ⊆ (range q).biUnion part := by
    intro x hx
    have loc := inside x hx
    have jlt : x/t<q := (Nat.div_lt_iff_lt_mul ht).mpr (by omega)
    apply mem_biUnion.mpr
    refine ⟨x/t,mem_range.mpr jlt,?_⟩
    have eq := Nat.mod_add_div x t
    have rem := Nat.mod_lt x ht
    rw [Nat.mul_comm t (x/t)] at eq
    exact in_frame (by omega) (by omega) hx
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _j∈range q, r k t := sum_le_sum (fun _ _ => frame_bound hk free)
    _ = _ := by simp


/-- Counts every subset of the interval, applying just the tests with
differences 1,...,t. Taking t=N counts unrestricted AP-free sets. -/
noncomputable def family (k N t : ℕ) : Finset (Finset ℕ) :=
  @Finset.filter _ (fun S : Finset ℕ => NoShort k t (fun x => x∈S))
    (Classical.decPred _) (range N).powerset

private theorem family_mem {k N t : ℕ} {S : Finset ℕ} :
    S∈family k N t ↔ (∀ x∈S, x<N) ∧ NoShort k t (fun x => x∈S) := by
  simp only [family,Finset.mem_filter,Finset.mem_powerset]
  constructor
  · rintro ⟨sub,h⟩; exact ⟨fun x hx => mem_range.mp (sub hx),h⟩
  · rintro ⟨inside,h⟩; exact ⟨fun _ hx => mem_range.mpr (inside _ hx),h⟩

/-- Exact partition-function bound at fugacity one: encode each admissible
subset by its independently AP-free length-t blocks (pad the last block).
This bound uses no container theorem. -/
theorem consecutive_count {k N t q : ℕ} (ht : 0<t) (cover : N≤q*t) :
    (family k N t).card ≤ (family k t t).card^q := by
  classical
  let part (S : family k N t) (j : Fin q) := offsets (fun x => x∈S.val) (j.val*t) t
  have valid (S : family k N t) (j : Fin q) : part S j ∈ family k t t := by
    apply family_mem.mpr
    refine ⟨fun x hx => (offset_mem.mp hx).1,?_⟩
    intro x d hd hdt hall
    apply (family_mem.mp S.property).2 (j.val*t+x) d hd hdt
    intro i hi
    simpa [Nat.add_assoc] using (offset_mem.mp (hall i hi)).2
  let encode (S : family k N t) (j : Fin q) : family k t t := ⟨_,valid S j⟩
  have inj : Function.Injective encode := by
    intro S T eq
    apply Subtype.ext
    ext x
    by_cases hx : x<N
    · let j : Fin q := ⟨x/t,(Nat.div_lt_iff_lt_mul ht).mpr (by omega)⟩
      have h := congrArg Subtype.val (congrFun eq j)
      change part S j = part T j at h
      have isPart (C : family k N t) : x%t ∈ part C j ↔ x ∈ C.val := by
        have sum : j.val*t+x%t=x := by
          simpa [j,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div x t
        simp only [part,offset_mem,sum, Nat.mod_lt _ ht,true_and]
      rw [← isPart S,← isPart T,h]
    · have hs := (family_mem.mp S.property).1 x
      have ht' := (family_mem.mp T.property).1 x
      exact iff_of_false (fun a => hx (hs a)) (fun a => hx (ht' a))
  simpa using Fintype.card_le_of_injective encode inj


/-- The independence-polynomial value at one for any finite difference list. -/
noncomputable def selectedFamily (k N : ℕ) (D : Finset ℕ) : Finset (Finset (Fin N)) :=
  @Finset.filter _ (fun A : Finset (Fin N) =>
    ∀ x d : ℕ, d∈D → ¬∀ i : ℕ, i<k → ∃ v∈A, v.val=x+i*d)
    (Classical.decPred _) (univ : Finset (Fin N)).powerset

/-- Lower bound on the truncated partition function, without logarithms or
rounding: exponentiation by 8|D| absorbs the denominator. -/
theorem arbitrary_count {k N : ℕ} (hk : 2≤k) (D : Finset ℕ)
    (ht : 0<D.card) (pos : ∀ d∈D, 0<d) :
    2^(N*r k D.card) ≤ (selectedFamily k N D).card^(8*D.card) := by
  classical
  obtain ⟨A,size,free⟩ := Erdos142Temperature.arbitrary_gaps_pinned k N hk D ht pos
  have sub : A.powerset ⊆ selectedFamily k N D := by
    intro B hB
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (subset_univ _),?_⟩
    intro x d hd prog
    apply free x d hd
    intro i hi
    obtain ⟨v,hv,eq⟩ := prog i hi
    exact ⟨v,mem_powerset.mp hB hv,eq⟩
  have n := card_le_card sub
  rw [card_powerset] at n
  calc
    2^(N*r k D.card) ≤ 2^(8*D.card*A.card) := Nat.pow_le_pow_right (by decide) size
    _ = (2^A.card)^(8*D.card) := by rw [← pow_mul,Nat.mul_comm (8*D.card)]
    _ ≤ _ := Nat.pow_le_pow_left n _

end Erdos142PartitionBlocks
