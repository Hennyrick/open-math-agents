import Erdos142TransferCut
import Mathlib.Data.Real.Basic

namespace PartitionGlue
open TransferCut

/-- A block may carry its own low-digit alphabet. -/
def glued (t : ℤ) (H : ℤ → Prop) (B : ℤ → ℤ → Prop) (x : ℤ) : Prop :=
  ∃ j u : ℤ, H j ∧ B j u ∧ x=(2*t)*j+u

/-- All high digits and all low digits of a progression are separately
in arithmetic progression when low digits lie in [0,t) in radix 2t. -/
theorem split_progression {k : ℕ} (hk : 2≤k) {t a d : ℤ} (ht : 0<t)
    (j u : ℕ → ℤ) (ub : ∀ i<k, 0≤u i ∧ u i<t)
    (enc : ∀ i<k, a+i*d=(2*t)*j i+u i) :
    ∀ i<k, j i=j 0+i*(j 1-j 0) ∧ u i=u 0+i*(u 1-u 0) := by
  have step (i : ℕ) (hi : i+1<k) :
      j (i+1)-j i=j 1-j 0 ∧ u (i+1)-u i=u 1-u 0 := by
    let c := j (i+1)-j i-(j 1-j 0)
    let r := (u 1-u 0)-(u (i+1)-u i)
    have e₀ := enc 0 (by omega)
    have e₁ := enc 1 (by omega)
    have eᵢ := enc i (by omega)
    have eₙ := enc (i+1) hi
    simp only [Nat.cast_zero,zero_mul,add_zero] at e₀
    simp only [Nat.cast_one,one_mul] at e₁
    push_cast at eₙ
    have eqn : (2*t)*c=r := by dsimp [c,r]; nlinarith only [e₀,e₁,eᵢ,eₙ]
    have h₀ := ub 0 (by omega)
    have h₁ := ub 1 (by omega)
    have hᵢ := ub i (by omega)
    have hₙ := ub (i+1) hi
    have small : -(2*t)<r ∧ r<2*t := by dsimp [r]; omega
    have z : c=0 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with neg|pos
      · nlinarith [mul_nonneg ht.le (show 0 ≤ -1-c by omega)]
      · nlinarith [mul_nonneg ht.le (show 0 ≤ c-1 by omega)]
    rw [z,mul_zero] at eqn
    dsimp [c] at z; dsimp [r] at eqn
    omega
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨p,q⟩ := ih (by omega)
    obtain ⟨v,w⟩ := step i hi
    push_cast; constructor <;> nlinarith

/-- If occupied block indices and each individual low-digit set are
k-AP-free, their union in radix 2t is k-AP-free. No common low-digit set
and no agreement between different occupied blocks are required. -/
theorem glued_free {k : ℕ} (hk : 2≤k) {t : ℤ} (ht : 0<t)
    (H : ℤ → Prop) (B : ℤ → ℤ → Prop)
    (highFree : Free k H) (lowFree : ∀ j, H j → Free k (B j))
    (lowBound : ∀ j u, H j → B j u → 0≤u ∧ u<t) :
    Free k (glued t H B) := by
  intro a d hap
  classical
  have ex (i : ℕ) : ∃ j u : ℤ, i<k → H j ∧ B j u ∧ a+i*d=(2*t)*j+u := by
    by_cases hi : i<k
    · obtain ⟨j,u,h⟩ := hap i hi
      exact ⟨j,u,fun _ => h⟩
    · exact ⟨0,0,fun z => (hi z).elim⟩
  choose j u spec using ex
  have split := split_progression hk ht j u
    (fun i hi => lowBound _ _ (spec i hi).1 (spec i hi).2.1)
    (fun i hi => (spec i hi).2.2)
  have js := highFree (j 0) (j 1-j 0)
    (fun i hi => (split i hi).1 ▸ (spec i hi).1)
  have fixed (i : ℕ) (hi : i<k) : j i=j 0 := by
    rw [(split i hi).1,js,mul_zero,add_zero]
  have us := lowFree (j 0) (spec 0 (by omega)).1 (u 0) (u 1-u 0)
    (fun i hi => (split i hi).2 ▸ (fixed i hi ▸ (spec i hi).2.1))
  have z := (spec 0 (by omega)).2.2
  have o := (spec 1 (by omega)).2.2
  simp only [Nat.cast_zero,zero_mul,add_zero] at z
  simp only [Nat.cast_one,one_mul] at o
  rw [fixed 1 (by omega), show u 1=u 0 by omega] at o
  omega

/-- The high and low digit are uniquely recoverable by integer division
and remainder. This makes the independent block choices distinguishable. -/
theorem decode (t j u : ℤ) (ht : 0<t) (hu : 0≤u ∧ u<t) :
    ((2*t*j+u)/(2*t),(2*t*j+u)%(2*t))=(j,u) := by
  have pos : 0<2*t := by omega
  have lo : u<2*t := by omega
  apply Prod.ext
  · change (2*t*j+u)/(2*t)=j
    rw [add_comm,Int.add_mul_ediv_left _ _ (by omega : 2*t≠0),Int.ediv_eq_zero_of_lt hu.1 lo,zero_add]
  · change (2*t*j+u)%(2*t)=u
    rw [add_comm,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hu.1 lo]

/-- Pointwise decoding of arbitrary block configurations. -/
theorem glued_at {t j u : ℤ} (ht : 0<t) (hu : 0≤u ∧ u<t) (H : ℤ → Prop)
    (B : ℤ → ℤ → Prop) (bound : ∀ j u, H j → B j u → 0≤u ∧ u<t) :
    glued t H B (2*t*j+u) ↔ H j ∧ B j u := by
  constructor
  · rintro ⟨l,v,hl,hv,eq⟩
    have orig := decode t j u ht hu
    rw [eq, decode t l v ht (bound _ _ hl hv)] at orig
    rcases Prod.mk.inj orig with ⟨rfl,rfl⟩
    exact ⟨hl,hv⟩
  · rintro ⟨hj,bu⟩
    exact ⟨j,u,hj,bu,rfl⟩

/-- Equality of glued outputs recovers both the occupied high sites and every
selected low configuration on these sites, provided those fibres are nonempty. -/
theorem recover {t : ℤ} (ht : 0<t) (H H' : ℤ → Prop) (B B' : ℤ → ℤ → Prop)
    (bound : ∀ j u, H j → B j u → 0≤u ∧ u<t)
    (bound' : ∀ j u, H' j → B' j u → 0≤u ∧ u<t)
    (live : ∀ j, H j → ∃ u, B j u) (live' : ∀ j, H' j → ∃ u, B' j u)
    (eq : glued t H B=glued t H' B') : H=H' ∧ ∀ j, H j → B j=B' j := by
  have terms (j u : ℤ) : H j ∧ B j u ↔ H' j ∧ B' j u := by
    by_cases hu : 0≤u ∧ u<t
    · rw [←glued_at ht hu H B bound,eq,glued_at ht hu H' B' bound']
    · exact ⟨fun h => (hu (bound _ _ h.1 h.2)).elim,fun h => (hu (bound' _ _ h.1 h.2)).elim⟩
  have hh (j) : H j ↔ H' j := by
    constructor
    · intro h; obtain ⟨u,hu⟩ := live j h
      exact ((terms j u).mp ⟨h,hu⟩).1
    · intro h; obtain ⟨u,hu⟩ := live' j h
      exact ((terms j u).mpr ⟨h,hu⟩).1
  refine ⟨funext (fun j => propext (hh j)),?_⟩
  intro j hj
  funext u
  exact propext ⟨fun h => ((terms j u).mp ⟨hj,h⟩).2,
    fun h => ((terms j u).mpr ⟨(hh j).mp hj,h⟩).2⟩

/-- Fixed support mass. The low-alphabet type L ranges over allowed
nonempty low configurations, and each high site chooses its own member. -/
theorem fibre_mass {J L : Type*} [Fintype J] [DecidableEq J] [Fintype L] (q : ℝ)
    (size : L → ℕ) :
    (∑ f : J → L, q^(∑ j, size (f j))) =
      (∑ y : L, q^size y)^Fintype.card J := by
  classical
  have hp := Fintype.prod_sum (κ := fun _ : J => L) (fun _ y => q^size y)
  simpa only [Finset.prod_const,Finset.card_univ,Finset.prod_pow_eq_pow_sum] using hp.symm

end PartitionGlue
