import Erdos142SieveBarrier

noncomputable section
namespace SieveBarrier

private theorem zero_deg (n d : ℕ) : HasDegree n d (fun _ => 0) := by
  induction n generalizing d with
  | zero => trivial
  | succ n ih =>
    cases d with
    | zero => exact ⟨rfl,ih 0⟩
    | succ d => exact ⟨ih _,by simpa [slice] using ih d⟩

private theorem weaken {n d : ℕ} {W : Cube n → ℝ} (h : HasDegree n d W) :
    HasDegree n (d+1) W := by
  induction n generalizing d with
  | zero => trivial
  | succ n ih =>
    cases d with
    | zero =>
      obtain ⟨e,t⟩ := h
      refine ⟨ih t,?_⟩
      rw [e]
      simpa using zero_deg n 0
    | succ d => exact ⟨ih h.1,ih h.2⟩

private theorem lin_deg {n d : ℕ} (a b : ℝ) {F G : Cube n → ℝ}
    (hf : HasDegree n d F) (hg : HasDegree n d G) :
    HasDegree n d (fun u => a*F u+b*G u) := by
  induction n generalizing d with
  | zero => trivial
  | succ n ih =>
    cases d with
    | zero =>
      obtain ⟨ef,ff⟩ := hf
      obtain ⟨eg,gg⟩ := hg
      refine ⟨?_,ih ff gg⟩
      funext u
      change a * slice F false u + b * slice G false u = a * slice F true u + b * slice G true u
      rw [ef,eg]
    | succ d =>
      refine ⟨ih hf.1 hg.1,?_⟩
      convert ih hf.2 hg.2 using 2
      dsimp only [slice]
      ring

private theorem lin_mass {q a b : ℝ} (hq : 0≤q) (ha : 0≤a) (hb : 0≤b)
    (n : ℕ) (F G : Cube n → ℝ) :
    mass q n (fun u => a*F u+b*G u) ≤ a*mass q n F + b*mass q n G := by
  induction n with
  | zero =>
    simpa [mass,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using
      abs_add_le (a*F (origin 0)) (b*G (origin 0))
  | succ n ih =>
    simp only [mass]
    have h := ih (slice F false) (slice G false)
    have j := mul_le_mul_of_nonneg_left (ih (slice F true) (slice G true)) hq
    dsimp only [slice] at *
    linarith

/-- Sum of the first d+1 binomial weights choose(n,j) q^j. -/
def budget (q : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, 0 => 1
  | n+1, d+1 => budget q n (d+1) + q*budget q n d

private theorem budget_nn (q : ℝ) (hq : 0≤q) (n d : ℕ) : 0≤budget q n d := by
  induction n generalizing d with
  | zero => exact zero_le_one
  | succ n ih =>
    cases d with
    | zero => exact zero_le_one
    | succ d => exact add_nonneg (ih _) (mul_nonneg hq (ih _))

private theorem cost_nn (q : ℝ) (hq : 0≤q) (n : ℕ) (W : Cube n → ℝ) : 0≤mass q n W := by
  induction n with
  | zero => exact abs_nonneg _
  | succ n ih => exact add_nonneg (ih _) (mul_nonneg hq (ih _))

private theorem diff_cost (q : ℝ) (hq : 0≤q) (n : ℕ) (F G : Cube n → ℝ) :
    mass q n (fun u => F u-G u) ≤ mass q n F + mass q n G := by
  induction n with
  | zero => exact abs_sub _ _
  | succ n ih =>
    simp only [mass]
    have h := ih (slice F false) (slice G false)
    have j := mul_le_mul_of_nonneg_left (ih (slice F true) (slice G true)) hq
    dsimp only [slice] at *
    linarith

/-- Valid at all fugacities q≥1. At q=1 and W(empty)=1 the right side is
the unweighted mass multiplied by the number of subsets of size at most d. -/
theorem biased_degree_barrier (q : ℝ) (hq : 1≤q) (n d : ℕ) (W : Cube n → ℝ)
    (hw : HasDegree n d W) :
    (1+q)^n * |W (origin n)| ≤ budget q n d * mass q n W := by
  have hq0 : 0≤q := by linarith
  induction n generalizing d with
  | zero => simp [mass,budget]
  | succ n ih =>
    let V := slice W false
    let T := slice W true
    have e0 : V (origin n) = W (origin (n+1)) := by
      have : Fin.cons false (origin n) = origin (n+1) := by
        funext i; exact Fin.cases rfl (fun _ => rfl) i
      dsimp only [V,slice]; rw [this]
    rw [← e0]
    change _ ≤ budget q (n+1) d * (mass q n V + q*mass q n T)
    cases d with
    | zero =>
      obtain ⟨eq,t⟩ := hw
      change V=T at eq
      rw [eq]
      have hi := ih 0 T t
      have bud : budget q n 0=1 := by cases n <;> rfl
      rw [bud,one_mul] at hi
      simp only [budget,one_mul,pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left hi hq0]
    | succ d =>
      obtain ⟨ht,hd⟩ := hw
      let L := fun u => V u + q*T u
      let R := fun u => V u - T u
      have hL : HasDegree n (d+1) L := by
        convert lin_deg (1+q) 1 ht (weaken hd) using 2
        dsimp only [L,V,T]; ring
      have a := ih _ L hL
      have b := ih d R hd
      have e : mass q n L ≤ mass q n V + q*mass q n T := by
        simpa only [one_mul,L] using lin_mass hq0 zero_le_one hq0 n V T
      have f : mass q n R ≤ mass q n V + q*mass q n T := by
        have h := diff_cost q hq0 n V T
        have := mul_le_mul_of_nonneg_right hq (cost_nn q hq0 n T)
        change mass q n R ≤ _ at h
        linarith
      have g : (1+q)*|V (origin n)| ≤ |L (origin n)| + q*|R (origin n)| := by
        rw [← abs_of_nonneg (a := 1+q) (by linarith),←abs_mul]
        have eq : (1+q)*V (origin n)=L (origin n)+q*R (origin n) := by dsimp [L,R]; ring
        rw [eq]
        simpa [abs_mul,abs_of_nonneg hq0] using abs_add_le (L (origin n)) (q*R (origin n))
      have bn := budget_nn q hq0 n (d+1)
      have bo := budget_nn q hq0 n d
      calc
        _ ≤ (1+q)^n*|L (origin n)| + q*((1+q)^n*|R (origin n)|) := by
          rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_left g (show 0≤(1+q)^n by positivity)]
        _ ≤ budget q n (d+1)*mass q n L + q*(budget q n d*mass q n R) := by gcongr
        _ ≤ budget q n (d+1)*(mass q n V+q*mass q n T) +
            q*(budget q n d*(mass q n V+q*mass q n T)) := by gcongr
        _ = _ := by rw [budget]; ring

theorem budget_formula (q : ℝ) (n d : ℕ) :
    budget q n d = ∑ i ∈ Finset.range (d+1), (n.choose i : ℝ)*q^i := by
  induction n generalizing d with
  | zero => simp [budget,Finset.sum_range_succ',Nat.choose_zero_succ]
  | succ n ih =>
    cases d with
    | zero => simp [budget]
    | succ d =>
      rw [budget,ih,ih,Finset.mul_sum]
      rw [Finset.sum_range_succ' (fun i => (n.choose i : ℝ)*q^i) (d+1),
        Finset.sum_range_succ' (fun i => ((n+1).choose i : ℝ)*q^i) (d+1)]
      simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one,Nat.choose_succ_succ,
        Nat.cast_add]
      rw [add_right_comm, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring

end SieveBarrier
