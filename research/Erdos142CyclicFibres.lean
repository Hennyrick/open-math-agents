import Erdos142ParityMass
import Mathlib.Data.ZMod.Basic

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

namespace CyclicFibres

/-- All solutions use the orientation x+z=2y. -/
def Free {n : ℕ} (A : Finset (ZMod n)) := ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
  x+z=2*y → x=y

/-- The two sets of shifts obtainable from any two pairs of distinct lift
digits meet every carry, whichever projected site is prescribed. -/
theorem fill_carry : ∀ a b c d : ZMod 3, a≠b → c≠d →
    ∀ u v : ZMod 3, u≠0 → v≠0 → ∀ k : ZMod 3,
      ∃ i ∈ [a,b], ∃ j ∈ [c,d], u*i+v*j=k := by decide

/-- Translate a doubled residue class in Z/9 so that its two points are
0 and 3. No choice of representatives in both other classes is possible. -/
theorem nine_obstruction : ∀ i j : Fin 3,
    ¬ Free ({0, 3, 1+3*(i.val : ZMod 9), 2+3*(j.val : ZMod 9)} : Finset _) := by
  unfold Free
  decide

/-- The high digits are Theobald's 106-point set of span 795, translated
by -1. The low digits form a cyclic progression-free set modulo 37. -/
def high : List ℕ := [0,1,7,8,11,12,18,20,26,27,30,31,37,58,64,65,68,69,75,77,83,84,87,88,95,114,152,171,185,187,188,192,193,195,204,206,207,211,212,214,242,244,245,249,250,252,261,263,264,268,269,271,456,475,513,532,533,539,540,543,544,550,552,558,559,562,563,588,590,596,597,600,601,607,609,615,616,619,627,646,684,703,707,709,712,713,716,718,726,728,731,732,735,737,764,766,769,770,773,775,783,785,788,789,792,794]
def low : List ℕ := [0,2,7,8,10,15,19,21,24,25]
def witness : List ℕ := high.flatMap (fun a => low.map (fun d => 37*a+d))

theorem witness_size : witness.length=1060 := by decide
theorem low_lt {d : ℕ} (h : d∈low) : d<37 := of_decide_eq_true
  (List.all_eq_true.mp (show low.all (fun d => decide (d<37))=true by decide) _ h)
theorem high_lt {a : ℕ} (h : a∈high) : a<795 := of_decide_eq_true
  (List.all_eq_true.mp (show high.all (fun a => decide (a<795))=true by decide) _ h)

theorem witness_nodup : witness.Nodup := by
  have l : low.Nodup := by decide
  have h : high.Nodup := by decide
  apply List.nodup_flatMap.mpr
  refine ⟨fun a _ => l.map (fun _ _ eq => by omega),h.imp ?_⟩
  intro a b ne z hz hz'
  rcases List.mem_map.mp hz with ⟨d,hd,rfl⟩
  rcases List.mem_map.mp hz' with ⟨e,he,eq⟩
  have := low_lt hd
  have := low_lt he
  exact ne (by omega)

theorem witness_bound {x : ℕ} (hx : x∈witness) : x<59049 := by
  simp only [witness,List.mem_flatMap,List.mem_map] at hx
  obtain ⟨a,ha,d,hd,rfl⟩ := hx
  have := high_lt ha
  have := low_lt hd
  omega

private theorem low_free {d e f : ℕ} (h : d∈low) (i : e∈low) (j : f∈low)
    (cong : (d+f)%37=(2*e)%37) : d=e := by
  have cert : low.all (fun x => low.all (fun y => low.all (fun z =>
    decide ((x+z)%37=(2*y)%37 → x=y))))=true := by decide
  exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp cert _ h) _ i) _ j)) cong

private def mask : ℕ := 135373079293049353160699454701618775914028237022704710499505985712084501255197762338693098876704942818904172457986090836981282547408227039983401615312975320410133650050238763241350091425855939109180092926404881648249431713196284294726949251

private theorem marked {x : ℕ} (h : x∈high) : mask.testBit x = true :=
  List.all_eq_true.mp (show high.all mask.testBit=true by decide) _ h

private theorem high_free {a b c : ℕ} (h : a∈high) (i : b∈high) (j : c∈high)
    (eqn : a+c=2*b) : a=b := by
  have clear : (List.range 795).all (fun d => decide (d=0 ∨
    mask &&& (mask >>> d) &&& (mask >>> (2*d)) = 0)) = true := by decide
  have ordered (x y z : ℕ) (hx : x∈high) (hy : y∈high) (hz : z∈high)
      (lt : x<y) (he : x+z=2*y) : False := by
    let d := y-x
    have yd : d+x=y := by dsimp [d]; omega
    have zd : 2*d+x=z := by omega
    have nz : d≠0 := by dsimp [d]; omega
    have small : d<795 := by have := high_lt hy; dsimp [d]; omega
    have zero := (of_decide_eq_true (List.all_eq_true.mp clear d
      (List.mem_range.mpr small))).resolve_left nz
    have bits := congrArg (fun k : ℕ => k.testBit x) zero
    simp [Nat.testBit_shiftRight,yd,zd,marked hx,marked hy,marked hz] at bits
  by_contra ne
  rcases lt_or_gt_of_ne ne with hlt|hlt
  · exact ordered _ _ _ h i j hlt eqn
  · exact ordered _ _ _ j i h (by omega) (by omega)

theorem cyclic_witness {x y z : ℕ} (hx : x∈witness) (hy : y∈witness) (hz : z∈witness)
    (cong : (x+z)%59049=(2*y)%59049) : x=y := by
  simp only [witness,List.mem_flatMap,List.mem_map] at hx hy hz
  obtain ⟨a,ha,d,hd,rfl⟩ := hx
  obtain ⟨b,hb,e,he,rfl⟩ := hy
  obtain ⟨c,hc,f,hf,rfl⟩ := hz
  have := high_lt ha; have := high_lt hb; have := high_lt hc
  have := low_lt hd; have := low_lt he; have := low_lt hf
  have eqn : 37*a+d+(37*c+f)=2*(37*b+e) := by
    rwa [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at cong
  obtain rfl := low_free hd he hf (by omega)
  have hfe : f=d := by omega
  have hab := high_free ha hb hc (by omega)
  omega

/-- A progression in a positional product first gives one among the
low digits. Once those agree, cancellation gives one among the high digits. -/
theorem product_free {p q : ℕ} (hp : p≠0) {L H : ℕ → Prop}
    (lowFree : ∀ x y z, L x → L y → L z → Nat.ModEq p (x+z) (2*y) → x=y)
    (highFree : ∀ a b c, H a → H b → H c → Nat.ModEq q (a+c) (2*b) → a=b)
    {x y z a b c : ℕ} (hx : L x) (hy : L y) (hz : L z) (ha : H a) (hb : H b) (hc : H c)
    (h : Nat.ModEq (p*q) ((p*a+x)+(p*c+z)) (2*(p*b+y))) : p*a+x=p*b+y := by
  have reduced := h.of_dvd (dvd_mul_right p q)
  have loweq : Nat.ModEq p (x+z) (2*y) := by
    have l : (p*a+x)+(p*c+z)=p*(a+c)+(x+z) := by ring
    have r : 2*(p*b+y)=p*(2*b)+(2*y) := by ring
    simpa [Nat.ModEq,l,r,Nat.add_mod] using reduced
  have hxy := lowFree _ _ _ hx hy hz loweq
  have hzy := lowFree _ _ _ hz hy hx (by simpa [Nat.add_comm] using loweq)
  subst x
  subst z
  have l : (p*a+y)+(p*c+y)=2*y+p*(a+c) := by ring
  have r : 2*(p*b+y)=2*y+p*(2*b) := by ring
  rw [l,r] at h
  have highEq := Nat.ModEq.mul_left_cancel' hp (Nat.ModEq.add_left_cancel' (2*y) h)
  rw [highFree _ _ _ ha hb hc highEq]

end CyclicFibres
