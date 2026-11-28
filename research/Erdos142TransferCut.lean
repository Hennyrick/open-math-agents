import Erdos142DigitBounds

namespace TransferCut

/-- k-term progressions in a digit alphabet have zero difference, allowing
both orientations on the integer line. -/
def Free (k : ℕ) (X : ℤ → Prop) :=
  ∀ a d : ℤ, (∀ i : ℕ, i<k → X (a+i*d)) → d=0

/-- k parallel copies of X, with filters S,T on the first and last layers. -/
def stack (k : ℕ) (m : ℤ) (X S T : ℤ → Prop) (z : ℤ) :=
  ∃ j u : ℤ, 0≤j ∧ j<(k:ℤ) ∧ X u ∧ (j=0 → S u) ∧
    (j+1=k → T u) ∧ z=2*m*j+u

private theorem no_carry {m c t : ℤ} (hm : 0<m) (hl : -(2*m)<t) (hr : t<2*m)
    (he : 2*m*c=t) : c=0 := by
  by_contra h
  rcases lt_or_gt_of_ne h with hneg|hpos
  · nlinarith [mul_nonneg (le_of_lt hm) (show 0 ≤ -1-c by omega)]
  · nlinarith [mul_nonneg (le_of_lt hm) (show 0 ≤ c-1 by omega)]

theorem stack_iff (k : ℕ) (hk : 2≤k) (m : ℤ) (hm : 0<m)
    (X S T : ℤ → Prop) (bound : ∀ x, X x → 0≤x ∧ x<m) (free : Free k X) :
    Free k (stack k m X S T) ↔ ¬∃ x, X x ∧ S x ∧ T x := by
  constructor
  · intro hf ⟨x,hx,hs,ht⟩
    have zero := hf x (2*m) (fun i hi => ⟨i,x,by positivity, by exact_mod_cast hi,hx,
      fun _ => hs,fun _ => ht,by ring⟩)
    omega
  · intro disj a d hap
    by_contra nonzero
    classical
    have ex (i : ℕ) : ∃ j u : ℤ, i<k →
        0≤j ∧ j<(k:ℤ) ∧ X u ∧ (j=0 → S u) ∧ (j+1=k → T u) ∧ a+i*d=2*m*j+u := by
      by_cases hi : i<k
      · obtain ⟨j,u,h⟩ := hap i hi
        exact ⟨j,u,fun _ => h⟩
      · exact ⟨0,0,fun h => (hi h).elim⟩
    choose j u h using ex
    let s := j 1-j 0
    let e := u 1-u 0
    have step (i : ℕ) (hi : i+1<k) :
        j (i+1)-j i=s ∧ u (i+1)-u i=e := by
      have h0 := h 0 (by omega)
      have h1 := h 1 (by omega)
      have ha := h i (by omega)
      have hb := h (i+1) hi
      have b0 := bound _ h0.2.2.1
      have b1 := bound _ h1.2.2.1
      have ba := bound _ ha.2.2.1
      have bb := bound _ hb.2.2.1
      have e0 := h0.2.2.2.2.2
      have e1 := h1.2.2.2.2.2
      have ea := ha.2.2.2.2.2
      have eb := hb.2.2.2.2.2
      simp only [Nat.cast_zero,zero_mul,add_zero] at e0
      simp only [Nat.cast_one,one_mul] at e1
      push_cast at eb
      have eqn : 2*m*(j (i+1)-j i-s)=e-(u (i+1)-u i) := by
        dsimp [s,e]; nlinarith only [e0,e1,ea,eb]
      have zero := no_carry hm (by dsimp [e];omega) (by dsimp [e];omega) eqn
      rw [zero,mul_zero] at eqn
      omega
    have formula (i : ℕ) (hi : i<k) : j i=j 0+i*s ∧ u i=u 0+i*e := by
      induction i with
      | zero => simp
      | succ i ih =>
        obtain ⟨p,q⟩ := ih (by omega)
        obtain ⟨v,w⟩ := step i hi
        push_cast; constructor <;> nlinarith
    have ez : e=0 := free (u 0) e (fun i hi => (formula i hi).2 ▸ (h i hi).2.2.1)
    have sz : s≠0 := by
      intro hz
      have a0 := (h 0 (by omega)).2.2.2.2.2
      have a1 := (h 1 (by omega)).2.2.2.2.2
      dsimp [s] at hz; dsimp [e] at ez
      rw [show j 1=j 0 by omega, show u 1=u 0 by omega] at a1
      simp at a0 a1; omega
    let n := k-1
    have hn : n<k := by dsimp [n];omega
    have hn' : (n:ℤ)+1=k := by dsimp [n];omega
    have h0 := h 0 (by omega)
    have hnH := h n hn
    have fj := (formula n hn).1
    have fu : u n=u 0 := by rw [(formula n hn).2,ez,mul_zero,add_zero]
    have npos : 1≤(n:ℤ) := by omega
    apply disj
    refine ⟨u 0,h0.2.2.1,?_⟩
    rcases lt_or_gt_of_ne sz with hs|hs
    · have p := mul_le_mul_of_nonneg_left (show s≤ -1 by omega) (show 0≤(n:ℤ) by omega)
      exact ⟨fu ▸ hnH.2.2.2.1 (by nlinarith [hnH.1,h0.2.1]),h0.2.2.2.2.1 (by nlinarith [hnH.1,h0.2.1])⟩
    · have p := mul_le_mul_of_nonneg_left (show 1≤s by omega) (show 0≤(n:ℤ) by omega)
      exact ⟨h0.2.2.2.1 (by nlinarith [h0.1,hnH.2.1]),fu ▸ hnH.2.2.2.2.1 (by nlinarith [h0.1,hnH.2.1])⟩

end TransferCut
