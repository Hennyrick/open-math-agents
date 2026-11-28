import Erdos142DigitBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Logic.Equiv.Fin.Basic

namespace Erdos142Temperature

private theorem small_multiple {c u e : ℤ} (hc : 0<c)
    (lo : -c<e) (hi : e<c) (h : c*u=e) : u=0 := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with hn|hp
  · have h' := mul_le_mul_of_nonneg_left (show u≤-1 by omega) (show 0≤c by omega)
    simp at h'
    omega
  · have h' := mul_le_mul_of_nonneg_left (show 1≤u by omega) (show 0≤c by omega)
    simp at h'
    omega

private theorem same_increment {t w a b e f n m : ℤ} (ht : 0<t) (hw : 0<w)
    (ha : -t<a ∧ a<t) (hb : -t<b ∧ b<t)
    (he : -w<e ∧ e<w) (hf : -w<f ∧ f<w)
    (eq : 4*w*a+e+8*t*w*n=4*w*b+f+8*t*w*m) : a=b := by
  have prod : (4*w)*(a-b+2*t*(n-m))=f-e := by linear_combination eq
  have z := small_multiple (by omega : 0<4*w) (by omega : -(4*w)<f-e)
    (by omega : f-e<4*w) prod
  have u := small_multiple (by omega : 0<2*t) (by omega : -(2*t)<b-a)
    (by omega : b-a<2*t) (show (2*t)*(n-m)=b-a by omega)
  rw [u,mul_zero] at z
  omega

/-- The modular strip pullback for arbitrary forbidden differences.
Here s is slope times the tested difference, u is the translated start,
8*t*w is the modulus, b is the digit, e the within-bin offset, and z the
number of complete turns. An AP lying in the pullback would force either
a signed AP in the alphabet or a forbidden small residue of the step. -/
theorem strip_obstruction {k : ℕ} (hk : 2≤k) {t w s u : ℤ} (ht : 0<t) (hw : 0<w)
    (B : ℤ → Prop) (free : ∀ a h : ℤ, (∀ i : ℕ, i<k → B (a+i*h)) → h=0)
    (far : ∀ n : ℤ, ¬(-w<s-8*t*w*n ∧ s-8*t*w*n<w))
    (b e z : ℕ → ℤ) (alphabet : ∀ i, i<k → B (b i))
    (labels : ∀ i, i<k → 0≤b i ∧ b i<t)
    (errors : ∀ i, i<k → 0≤e i ∧ e i<w)
    (rep : ∀ i : ℕ, i<k → u+i*s=4*w*b i+e i+8*t*w*z i) : False := by
  have inc (i : ℕ) (hi : i+1<k) :
      s=4*w*(b (i+1)-b i)+(e (i+1)-e i)+8*t*w*(z (i+1)-z i) := by
    have h := rep (i+1) hi
    push_cast at h
    linear_combination h - rep i (by omega)
  have one : 1<k := by omega
  have zero : 0<k := by omega
  have hbase := inc 0 one
  change s=4*w*(b 1-b 0)+(e 1-e 0)+8*t*w*(z 1-z 0) at hbase
  have steps (i : ℕ) (h : i+1<k) : b (i+1)-b i=b 1-b 0 := by
    have hL := labels (i+1) h; have hR := labels i (by omega)
    have hL' := labels 1 one; have hR' := labels 0 zero
    have eL := errors (i+1) h; have eR := errors i (by omega)
    have eL' := errors 1 one; have eR' := errors 0 zero
    exact same_increment ht hw (by omega) (by omega) (by omega) (by omega)
      ((inc i h).symm.trans hbase)
  have walk (i : ℕ) (h : i<k) : b i=b 0+(i:ℤ)*(b 1-b 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have d := steps i h
      have prior := ih (by omega)
      push_cast
      linear_combination d + prior
  have same := free (b 0) (b 1-b 0) (fun i hi => (walk i hi) ▸ alphabet i hi)
  change s=4*w*(b 1-b 0)+(e 1-e 0)+8*t*w*(z 1-z 0) at hbase
  rw [same,mul_zero,zero_add] at hbase
  have := errors 1 one
  have := errors 0 zero
  exact far (z 1-z 0) (by omega)


open Finset in
private def bad (d j h : ℕ) : Finset ℕ :=
  let ix := (range d) ×ˢ (range j)
  ix.image (fun p => h*p.1 + p.2) ∪ ix.image (fun p => h*p.1 + (h-1-p.2))

private theorem bad_card (d j h : ℕ) : (bad d j h).card ≤ 2*(d*j) := by
  unfold bad
  calc
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := by simp [two_mul]

/-- Outside the two discarded ends of each residue period, every integer
multiple of that period is at distance at least j. -/
private theorem far_period {a d j h : ℕ} (hh : 0<h) (ha : a<d*h)
    (outside : a ∉ bad d j h) :
    ∀ m : ℤ, ¬(-(j:ℤ)<(a:ℤ)-h*m ∧ (a:ℤ)-h*m<j) := by
  let n := a/h
  let r := a%h
  have eq : r+h*n=a := Nat.mod_add_div a h
  have hr : r<h := Nat.mod_lt _ hh
  have hn : n<d := (Nat.div_lt_iff_lt_mul hh).mpr ha
  have lower : j≤r := by
    by_contra! small
    apply outside
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨(n,r),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hn,Finset.mem_range.mpr small⟩, by dsimp; omega⟩
  have upper : r+j≤h := by
    by_contra! large
    apply outside
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(n,h-1-r),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hn,Finset.mem_range.mpr (by omega)⟩, by dsimp; omega⟩
  have eqz : (r:ℤ)+(h:ℤ)*n=a := by exact_mod_cast eq
  have zl : (j:ℤ)≤r := by exact_mod_cast lower
  have zu : (r:ℤ)+j≤h := by exact_mod_cast upper
  intro m small
  by_cases hm : m≤n
  · have := mul_le_mul_of_nonneg_left hm (Int.natCast_nonneg h)
    omega
  · have := mul_le_mul_of_nonneg_left (show (n:ℤ)+1≤m by omega) (Int.natCast_nonneg h)
    rw [mul_add,mul_one] at this
    omega

/-- There is one slope simultaneously separating all selected differences.
Any positive common multiple W of D may be used. -/
theorem exists_separating_slope (D : Finset ℕ) (W : ℕ) (hW : 0<W)
    (ht : 0<D.card) (pos : ∀ d∈D, 0<d) (common : ∀ d∈D, d ∣ W) :
    ∃ a : ℕ, a<8*D.card*W ∧ ∀ d∈D, ∀ m : ℤ,
      ¬(-(W:ℤ)<(d:ℤ)*a-(8*D.card*W:ℕ)*m ∧ (d:ℤ)*a-(8*D.card*W:ℕ)*m<W) := by
  let discard (d : ℕ) := bad d (W/d) (8*D.card*(W/d))
  have card : (D.biUnion discard).card ≤ D.card * (2*W) := by
    calc
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ ∑ _d∈D, 2*W := Finset.sum_le_sum (by
        intro d hd
        exact (bad_card _ _ _).trans_eq (by rw [Nat.mul_div_cancel' (common d hd)]))
      _ = _ := by simp
  have strict : (D.biUnion discard).card < (Finset.range (8*D.card*W)).card := by
    rw [Finset.card_range]
    have hprod := Nat.mul_pos ht hW
    nlinarith
  obtain ⟨a,ha,good⟩ := Finset.exists_mem_notMem_of_card_lt_card strict
  have hap := Finset.mem_range.mp ha
  refine ⟨a,hap,?_⟩
  intro d hd m small
  have hdpos := pos d hd
  have hdiv : d*(W/d)=W := Nat.mul_div_cancel' (common d hd)
  have posJ : 0<W/d := Nat.div_pos (Nat.le_of_dvd hW (common d hd)) hdpos
  let h := 8*D.card*(W/d)
  have eqH : d*h=8*D.card*W := by
    calc
      _ = 8*D.card*(d*(W/d)) := by dsimp [h]; ring
      _ = _ := by rw [hdiv]
  have hout : a ∉ bad d (W/d) h := fun v => good (Finset.mem_biUnion.mpr ⟨d,hd,v⟩)
  have f := far_period (show 0<h by dsimp [h]; positivity) (show a<d*h by omega) hout m
  have divz : (d:ℤ)*(W/d:ℕ)=W := by exact_mod_cast hdiv
  have per : (d:ℤ)*(h:ℤ)=(8*D.card*W:ℕ) := by exact_mod_cast eqH
  have dpos : (0:ℤ)<d := by exact_mod_cast hdpos
  apply f
  constructor
  · apply (mul_lt_mul_iff_right₀ dpos).mp
    rw [mul_neg,mul_sub,divz,←mul_assoc,per]; exact small.1
  · apply (mul_lt_mul_iff_right₀ dpos).mp
    rw [mul_sub,divz,←mul_assoc,per]; exact small.2


open Finset in
/-- A translate of any set of bins covers at least the mean number of
samples. No distinctness of the sample residues is required. -/
theorem exists_shift {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} (sample : Fin N → G) (S : Finset G) :
    ∃ t : G, N*S.card ≤ Fintype.card G *
      (univ.filter (fun i : Fin N => sample i+t∈S)).card := by
  classical
  let n (t : G) := (univ.filter (fun i : Fin N => sample i+t∈S)).card
  have cols (i : Fin N) : (univ.filter (fun t : G => sample i+t∈S)).card=S.card := by
    have eq : univ.filter (fun t : G => sample i+t∈S) =
        S.map (Equiv.addLeft (sample i)).symm.toEmbedding := by ext t; simp
    rw [eq,card_map]
  have total : ∑ t, n t=N*S.card := by
    have expand (t : G) : n t = ∑ i : Fin N, if sample i+t∈S then 1 else 0 := by
      exact (Finset.sum_boole (R := ℕ) _ _).symm
    rw [Finset.sum_congr rfl (fun t _ => expand t),Finset.sum_comm]
    simp [cols]
  by_contra! h
  have strict := Finset.sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset G).Nonempty) (fun i _ => h i)
  simp only [sum_const,nsmul_eq_mul,card_univ] at strict
  have lhs : ∑ t : G, Fintype.card G*n t = Fintype.card G*(N*S.card) := by
    rw [← Finset.mul_sum,total]
  change (∑ t : G, Fintype.card G*n t) < _ at strict
  rw [lhs] at strict
  exact (lt_irrefl _ strict)


/-- A signed progression in an alphabet of natural-number digits is constant.
Allowing signed steps makes the definition invariant under reversal. -/
def SignedFree (k : ℕ) (B : Finset ℕ) : Prop :=
  ∀ x h : ℤ, (∀ i : ℕ, i<k → ∃ b∈B, x+i*h=(b:ℤ)) → h=0

/-- Quantitative simultaneous avoidance: arbitrarily far apart prescribed
differences behave, up to a fixed factor, like an alphabet of size |D|.
The common multiple W cancels out of the cardinality bound. -/
theorem arbitrary_gaps (k N : ℕ) (hk : 2≤k) (D B : Finset ℕ)
    (ht : 0<D.card) (pos : ∀ d∈D, 0<d) (small : ∀ b∈B, b<D.card)
    (free : SignedFree k B) :
    ∃ A : Finset (Fin N), N*B.card ≤ 8*D.card*A.card ∧
      ∀ x d : ℕ, d∈D → ¬∀ i : ℕ, i<k → ∃ v∈A, v.val=x+i*d := by
  classical
  let W := ∏ d∈D, d
  have hW : 0<W := Finset.prod_pos pos
  let p := 8*D.card*W
  have hp : 0<p := by dsimp [p]; positivity
  let _ : NeZero p := ⟨hp.ne'⟩
  obtain ⟨a,_,far⟩ := exists_separating_slope D W hW ht pos
    (fun d hd => Finset.dvd_prod_of_mem id hd)
  let encode (v : ℕ × ℕ) := 4*W*v.1+v.2
  let dom := B ×ˢ Finset.range W
  have dom_bound {v : ℕ × ℕ} (h : v∈dom) : encode v<p := by
    obtain ⟨hb,he⟩ := Finset.mem_product.mp h
    have lt := small _ hb; have ev := Finset.mem_range.mp he
    dsimp [encode,p]
    nlinarith [Nat.mul_le_mul_left W (show v.1+1≤D.card by omega)]
  let castFn (v : ℕ × ℕ) : Fin p := ⟨encode v % p, Nat.mod_lt _ hp⟩
  have eval {v : ℕ × ℕ} (h : v∈dom) : (castFn v).val=encode v :=
    Nat.mod_eq_of_lt (dom_bound h)
  let bins := dom.image castFn
  have hbins : bins.card=B.card*W := by
    rw [show bins=dom.image castFn by rfl,Finset.card_image_of_injOn]
    · simp [dom]
    · intro v hv v' hv' eq
      have num : encode v=encode v' := (eval hv).symm.trans ((congrArg Fin.val eq).trans (eval hv'))
      have he := Finset.mem_range.mp (Finset.mem_product.mp hv).2
      have he' := Finset.mem_range.mp (Finset.mem_product.mp hv').2
      dsimp [encode] at num
      have first : v.1=v'.1 := by
        by_contra ne
        rcases lt_or_gt_of_ne ne with lt | gt
        · nlinarith [Nat.mul_le_mul_left W (show v.1+1≤v'.1 by omega)]
        · nlinarith [Nat.mul_le_mul_left W (show v'.1+1≤v.1 by omega)]
      exact Prod.ext first (by rw [first] at num; omega)
  let sample (i : Fin N) : Fin p := ⟨(a*i.val)%p, Nat.mod_lt _ hp⟩
  obtain ⟨t,ht'⟩ := exists_shift sample bins
  let A := Finset.univ.filter (fun i : Fin N => sample i+t∈bins)
  change N*bins.card≤Fintype.card (Fin p)*A.card at ht'
  rw [hbins,Fintype.card_fin] at ht'
  refine ⟨A,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hW
    calc
      N*B.card*W = N*(B.card*W) := by ring
      _ ≤ p*A.card := ht'
      _ = 8*D.card*A.card*W := by dsimp [p]; ring
  · intro x d hd prog
    have reps (i : ℕ) (hi : i<k) :
        ∃ b e z : ℤ, (∃ n∈B, b=(n:ℤ)) ∧ 0≤b ∧ b<D.card ∧
        0≤e ∧ e<W ∧ (a:ℤ)*x+t.val+i*((d:ℤ)*a)=4*(W:ℤ)*b+e+(p:ℤ)*z := by
      obtain ⟨v,hv,eq⟩ := prog i hi
      obtain ⟨j,hj,hbin⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).2
      have num := (eval hj).symm.trans (congrArg Fin.val hbin)
      change encode j=((a*v.val)%p+t.val)%p at num
      rw [Nat.mod_add_mod,eq] at num
      have decomposition := Nat.mod_add_div (a*(x+i*d)+t.val) p
      rw [← num] at decomposition
      have hb := (Finset.mem_product.mp hj).1
      have he := Finset.mem_range.mp (Finset.mem_product.mp hj).2
      refine ⟨j.1,j.2,(((a*(x+i*d)+t.val)/p : ℕ) : ℤ),⟨j.1,hb,rfl⟩,by positivity,?_,by positivity,?_,?_⟩
      · exact_mod_cast small _ hb
      · exact_mod_cast he
      · dsimp [encode] at decomposition
        have zz : (4*(W:ℤ)*j.1+j.2)+(p:ℤ)*((a*(x+i*d)+t.val)/p:ℕ)=a*((x:ℤ)+i*d)+t.val := by
          exact_mod_cast decomposition
        linear_combination -zz
    choose b e z spec using reps
    let ext (f : (i : ℕ) → i<k → ℤ) (i : ℕ) := if h : i<k then f i h else 0
    apply strip_obstruction (t := (D.card:ℤ)) (w := (W:ℤ))
      (u := (a:ℤ)*x+t.val) (s := (d:ℤ)*a) hk (by exact_mod_cast ht) (by exact_mod_cast hW)
      (fun v => ∃ n∈B, v=(n:ℤ)) free (by simpa using far d hd) (ext b) (ext e) (ext z)
    · intro i hi; simpa [ext,hi] using (spec i hi).1
    · intro i hi; simpa [ext,hi] using And.intro (spec i hi).2.1 (spec i hi).2.2.1
    · intro i hi; simpa [ext,hi] using And.intro (spec i hi).2.2.2.1 (spec i hi).2.2.2.2.1
    · intro i hi; simpa [ext,hi,p] using (spec i hi).2.2.2.2.2


private theorem signed_of_forward {B : Finset ℕ} {k : ℕ} (hk : 2≤k)
    (hf : DigitProof.APFree k (fun x => x∈B)) : SignedFree k B := by
  intro x h rep
  by_contra ne
  have terms0 (i : ℕ) (hi : i<k) := rep i hi
  rcases lt_or_gt_of_ne ne with neg | pos
  · obtain ⟨base,hbase,start⟩ := rep (k-1) (by omega)
    apply hf base (-h).toNat (by omega)
    intro i hi
    obtain ⟨n,hn,eq⟩ := rep (k-1-i) (by omega)
    have castSub : ((k-1-i:ℕ):ℤ)=((k-1:ℕ):ℤ)-i := by omega
    rw [castSub] at eq
    have endz : (base:ℤ)+i*(-h)=n := by linear_combination eq - start
    have hsign := Int.toNat_of_nonneg (show 0≤-h by omega)
    rw [← hsign] at endz
    have en : base+i*(-h).toNat=n := by exact_mod_cast endz
    rwa [en]
  · obtain ⟨base,hbase,start⟩ := terms0 0 (by omega)
    simp only [Nat.cast_zero,zero_mul,add_zero] at start
    apply hf base h.toNat (by omega)
    intro i hi
    obtain ⟨n,hn,eq⟩ := terms0 i hi
    rw [start,←Int.toNat_of_nonneg pos.le] at eq
    have en : base+i*h.toNat=n := by exact_mod_cast eq
    rwa [en]

/-- The lower bound expressed in the pinned extremal function of Erdős #142,
without any free alphabet or auxiliary common multiple in the statement. -/
theorem arbitrary_gaps_pinned (k N : ℕ) (hk : 2≤k) (D : Finset ℕ)
    (ht : 0<D.card) (pos : ∀ d∈D, 0<d) :
    ∃ A : Finset (Fin N), N*Set.IsAPOfLengthFree.maxCard k D.card ≤ 8*D.card*A.card ∧
      ∀ x d : ℕ, d∈D → ¬∀ i : ℕ, i<k → ∃ v∈A, v.val=x+i*d := by
  classical
  let C : Set ℕ := {x | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 D.card)
                        (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card=x}
  change ∃ A : Finset (Fin N), N*sSup C ≤ _ ∧ _
  by_cases h : C.Nonempty
  · have cap : BddAbove C := by
      refine ⟨(Finset.Icc 1 D.card).card,?_⟩
      rintro n ⟨S,hs,_,rfl⟩
      exact Finset.card_le_card hs
    obtain ⟨S,hs,good,sz⟩ := Nat.sSup_mem h cap
    let B := S.image (fun x => x-1)
    have hS (n : ℕ) (hn : n∈S) := Finset.mem_Icc.mp (hs hn)
    have hB : B.card=S.card := Finset.card_image_of_injOn (by
      intro x hx y hy eq
      have := hS x hx; have := hS y hy
      change x-1=y-1 at eq
      omega)
    have bound (b : ℕ) (hb : b∈B) : b<D.card := by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
      have := hS x hx
      omega
    have ap := DigitProof.apFree_of_pinned hk good
    have f : DigitProof.APFree k (fun x => x∈B) := by
      intro a d hd hall
      apply ap (a+1) d hd
      intro i hi
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp (hall i hi)
      have := hS v hv
      exact (show a+1+i*d=v by omega) ▸ hv
    obtain ⟨A,card,gaps⟩ := arbitrary_gaps k N hk D B ht pos bound (signed_of_forward hk f)
    exact ⟨A,by rwa [hB,sz] at card,gaps⟩
  · have eq := Set.not_nonempty_iff_eq_empty.mp h
    refine ⟨∅,by simp [eq],?_⟩
    intro x d hd hyp
    simpa using hyp 0 (by omega)

end Erdos142Temperature
