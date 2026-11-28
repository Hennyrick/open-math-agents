import Erdos142DigitBounds
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace RegularScales
open Finset
/-- A finite sliding-window estimate. On J consecutive indices the sum
of all h-step increases is at most h times the total available increase. -/
theorem window_budget (b : ℕ → ℝ) (h J s : ℕ) (hb : Monotone b)
    (nonneg : ∀ i, 0≤b i) :
    ∑ i ∈ range J, (b (s+i+h)-b (s+i)) ≤ h*b (s+J+h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have telescope : ∀ n : ℕ,
        ∑ i ∈ range n, (b (s+i+h+1)-b (s+i+h)) = b (s+n+h)-b (s+h) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih' =>
        rw [sum_range_succ,ih',show s+(n+1)+h=s+n+h+1 by omega]
        ring
    have split (i : ℕ) : b (s+i+(h+1))-b (s+i) =
        (b (s+i+h)-b (s+i))+(b (s+i+h+1)-b (s+i+h)) := by
      rw [show s+i+(h+1)=s+i+h+1 by omega]; ring
    simp only [split,sum_add_distrib,telescope,Nat.cast_succ]
    have grow := hb (show s+J+h ≤ s+J+(h+1) by omega)
    have hp : (0:ℝ)≤h := by positivity
    have prod := mul_le_mul_of_nonneg_left grow hp
    linarith [nonneg (s+h)]

/-- Finite count of exceptional window starts for any positive threshold. -/
theorem bad_windows (b : ℕ → ℝ) (h J s : ℕ) (hb : Monotone b)
    (nonneg : ∀ i, 0≤b i) (eta : ℝ) :
    let bad := (range J).filter fun i => eta ≤ b (s+i+h)-b (s+i)
    (bad.card : ℝ)*eta ≤ h*b (s+J+h) := by
  classical
  intro bad
  calc
    (bad.card : ℝ)*eta = ∑ _i ∈ bad, eta := by simp
    _ ≤ ∑ i ∈ bad, (b (s+i+h)-b (s+i)) := by
      apply sum_le_sum
      exact fun i hi => (mem_filter.mp hi).2
    _ ≤ ∑ i ∈ range J, (b (s+i+h)-b (s+i)) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro i _ _; exact sub_nonneg.mpr (hb (by omega))
    _ ≤ _ := window_budget b h J s hb nonneg

/-- An unbounded normalised loss has record positions beyond every cutoff.
The same position controls all smaller scales simultaneously. -/
theorem record_positions (f : ℕ → ℝ) (unbounded : ∀ M : ℝ, ∃ i, M<f i) (L : ℕ) :
    ∃ n, L<n ∧ ∀ i≤n, f i≤f n := by
  obtain ⟨a,_,ha⟩ := (range (L+1)).exists_max_image f ⟨0,by simp⟩
  obtain ⟨i,hi⟩ := unbounded (f a)
  obtain ⟨n,hn,hmax⟩ := (range (i+1)).exists_max_image f ⟨0,by simp⟩
  have ge := hmax i (by simp)
  have nle : n ≤ i := by simpa using hn
  refine ⟨n,?_,fun j hj => hmax j (mem_range.mpr (by omega))⟩
  by_contra! bad
  have hna := ha n (mem_range.mpr (by omega))
  linarith

/-- Loss at a smaller scale when the ratio b/w has attained a running
maximum. Positivity of w allows direct evaluation at arbitrary scales. -/
theorem record_drop {b w : ℕ → ℝ} (positive : ∀ i, 0<w i)
    {i n : ℕ} (record : b i/w i ≤ b n/w n) :
    b n*(1-w i/w n) ≤ b n-b i := by
  have cross := (div_le_div_iff₀ (positive i) (positive n)).mp record
  have hbi : b i ≤ b n*(w i/w n) := by
    rw [← mul_div_assoc,le_div_iff₀ (positive n)]
    exact cross
  linarith

/-- Transfer a good upper-endpoint estimate to every length in its octave.
u is the smaller-scale density; v is the additive block rounding cost. -/
theorem inside_octave {R : ℕ → ℝ} {n M : ℕ} (hn : n≤M) {delta u v : ℝ}
    (edge : ((M:ℝ)-delta*M)*u ≤ R M)
    (subadd : R M ≤ R n + R (M-n))
    (remainder : R (M-n) ≤ ((M-n:ℕ):ℝ)*u+v)
    (upper : R n≤(n:ℝ)*u+v) :
    ((n:ℝ)-delta*M)*u-v ≤ R n ∧ R n≤(n:ℝ)*u+v := by
  rw [Nat.cast_sub hn] at remainder
  exact ⟨by nlinarith only [edge,subadd,remainder],upper⟩

end RegularScales
