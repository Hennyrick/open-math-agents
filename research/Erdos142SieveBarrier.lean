import Erdos142ParityMass
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Sum

noncomputable section

namespace SieveBarrier
open Finset

/-- Contribution of one configuration with e occupied edges to the
inclusion-exclusion formula truncated after edge order j. -/
def truncWeight (e j : ℕ) : ℤ := ∑ i ∈ range (j+1), (-1:ℤ)^i * e.choose i

theorem configuration_identity (e j : ℕ) :
    truncWeight e j = (if e=0 then 1 else 0) + (-1:ℤ)^j *
      (if e=0 then 0 else (e-1).choose j) := by
  cases e with
  | zero => simp [truncWeight, Finset.sum_range_succ', Nat.choose_zero_succ]
  | succ e => simpa [truncWeight] using
      (Int.alternating_sum_range_choose_eq_choose (n:=e) (m:=j))

/-- X can be the power set of [N]; size counts vertices and edges counts
the forbidden progressions contained in a configuration. -/
def sieve {α : Type*} (X : Finset α) (size edges : α → ℕ) (q : ℝ) (j : ℕ) : ℝ :=
  ∑ s ∈ X, q^(size s) * (truncWeight (edges s) j : ℝ)

def hard {α : Type*} (X : Finset α) (size edges : α → ℕ) (q : ℝ) : ℝ :=
  ∑ s ∈ X, q^(size s) * (if edges s=0 then 1 else 0)

def excess {α : Type*} (X : Finset α) (size edges : α → ℕ) (q : ℝ) (j : ℕ) : ℝ :=
  ∑ s ∈ X, q^(size s) * (if edges s=0 then 0 else ((edges s-1).choose j : ℝ))

theorem sieve_identity {α : Type*} (X : Finset α) (size edges : α → ℕ) (q : ℝ) (j : ℕ) :
    sieve X size edges q j = hard X size edges q + (-1:ℝ)^j * excess X size edges q j := by
  unfold sieve hard excess
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [configuration_identity]
  split <;> simp [*] <;> ring

theorem excess_ge {α : Type*} (X : Finset α) (size edges : α → ℕ)
    {q : ℝ} (hq : 0≤q) {j : ℕ} {top : α} (mem : top∈X) (proper : j<edges top) :
    q^(size top) ≤ excess X size edges q j := by
  let f (s : α) := q^(size s) *
    (if edges s=0 then 0 else ((edges s-1).choose j : ℝ))
  have one : (1:ℝ) ≤ ((edges top-1).choose j : ℕ) := by
    exact_mod_cast (Nat.choose_pos (show j≤edges top-1 by omega))
  calc
    _ ≤ f top := by
      dsimp [f]
      rw [if_neg (show edges top≠0 by omega)]
      nlinarith [mul_le_mul_of_nonneg_left one (pow_nonneg hq (size top))]
    _ ≤ _ := by
      apply Finset.single_le_sum (f := f) _ mem
      intro s _
      dsimp [f]
      split <;> positivity

theorem proper_even_bound {α : Type*} (X : Finset α) (size edges : α → ℕ)
    {q : ℝ} (hq : 0≤q) (j : ℕ) {top : α} (mem : top∈X) (proper : 2*j<edges top) :
    hard X size edges q + q^(size top) ≤ sieve X size edges q (2*j) := by
  rw [sieve_identity, pow_mul]
  simpa using excess_ge X size edges hq mem proper

theorem proper_odd_bound {α : Type*} (X : Finset α) (size edges : α → ℕ)
    {q : ℝ} (hq : 0≤q) (j : ℕ) {top : α} (mem : top∈X) (proper : 2*j+1<edges top) :
    sieve X size edges q (2*j+1) ≤ hard X size edges q - q^(size top) := by
  rw [sieve_identity, pow_succ, pow_mul]
  simp only [neg_one_sq, one_pow, one_mul, neg_one_mul]
  linarith [excess_ge X size edges hq mem proper]

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev slice {n : ℕ} (W : Cube (n+1) → ℝ) (b : Bool) (u : Cube n) := W (Fin.cons b u)
def origin (n : ℕ) : Cube n := fun _ => false

private theorem cons_origin (n : ℕ) : Fin.cons false (origin n) = origin (n+1) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- Boolean multilinear degree, specified by the coefficient recursion
W(x,u) = W(1,u) + (1-x)(W(0,u)-W(1,u)). -/
def HasDegree : (n d : ℕ) → (Cube n → ℝ) → Prop
  | 0, _, _ => True
  | n+1, 0, W => slice W false = slice W true ∧ HasDegree n 0 (slice W true)
  | n+1, d+1, W => HasDegree n (d+1) (slice W true) ∧
      HasDegree n d (fun u => slice W false u - slice W true u)

/-- Sum of |W(S)| q^|S|, enumerated by omitting or including the first bit. -/
def mass (q : ℝ) : (n : ℕ) → (Cube n → ℝ) → ℝ
  | 0, W => |W (origin 0)|
  | n+1, W => mass q n (slice W false) + q * mass q n (slice W true)

private theorem mass_nonneg (q : ℝ) (hq : 0≤q) (n : ℕ) (W : Cube n → ℝ) :
    0≤mass q n W := by
  induction n with
  | zero => exact abs_nonneg _
  | succ n ih => exact add_nonneg (ih _) (mul_nonneg hq (ih _))

private theorem mass_sub (q : ℝ) (hq : 0≤q) (n : ℕ) (V W : Cube n → ℝ) :
    mass q n (fun u => V u-W u) ≤ mass q n V + mass q n W := by
  induction n with
  | zero => exact abs_sub _ _
  | succ n ih =>
    simp only [mass]
    have a := ih (slice V false) (slice W false)
    have b := mul_le_mul_of_nonneg_left (ih (slice V true) (slice W true)) hq
    dsimp only [slice] at *
    linarith

/-- A nonnegative filter of small Boolean multilinear degree cannot suppress
the partition function at large fugacity. Valid for arbitrary real filters
if the partition function uses absolute values. Take W(empty)=1, q=r+1. -/
theorem low_degree_barrier (r : ℝ) (hr : 1≤r) (n d : ℕ) (W : Cube n → ℝ)
    (hp : HasDegree n d W) :
    r^n * |W (origin n)| ≤ r^d * mass (r+1) n W := by
  have h0 : 0≤r := by linarith
  have hq : 0≤r+1 := by linarith
  induction n generalizing d with
  | zero =>
    simpa only [pow_zero,one_mul,mass] using
      (le_mul_of_one_le_left (abs_nonneg (W (origin 0))) (one_le_pow₀ hr))
  | succ n ih =>
    let V := slice W false
    let T := slice W true
    have empty : V (origin n)=W (origin (n+1)) := by
      dsimp only [V,slice]
      rw [cons_origin]
    change r^(n+1)*|W (origin (n+1))| ≤ r^d*(mass (r+1) n V+(r+1)*mass (r+1) n T)
    rw [← empty]
    cases d with
    | zero =>
      obtain ⟨ht,hd⟩ := hp
      change V=T at ht
      rw [ht,pow_zero,pow_succ]
      have a := mul_le_mul_of_nonneg_left (ih 0 T hd) h0
      have b := mass_nonneg (r+1) hq n T
      simp only [pow_zero,one_mul] at *
      linarith
    | succ d =>
      obtain ⟨ht,hd⟩ := hp
      let R := fun u => V u - T u
      have a := ih (d+1) T ht
      have b := ih d R hd
      have c : |V (origin n)| ≤ |T (origin n)| + |R (origin n)| := by
        simpa only [R,add_sub_cancel] using abs_add_le (T (origin n)) (V (origin n)-T (origin n))
      have e := mass_sub (r+1) hq n V T
      change mass (r+1) n R ≤ _ at e
      calc
        _ ≤ r * (r^n*|T (origin n)| + r^n*|R (origin n)|) := by
          rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_left c (mul_nonneg (pow_nonneg h0 n) h0)]
        _ ≤ r * (r^(d+1)*mass (r+1) n T + r^d*mass (r+1) n R) := by gcongr
        _ ≤ r * (r^(d+1)*mass (r+1) n T + r^d*(mass (r+1) n V+mass (r+1) n T)) := by gcongr
        _ = _ := by ring

end SieveBarrier
