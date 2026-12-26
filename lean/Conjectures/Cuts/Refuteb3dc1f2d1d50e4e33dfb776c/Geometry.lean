import Conjectures.Cuts.Refuteb3dc1f2d1d50e4e33dfb776c.Frame
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset

/- Encode both signs of a row. Two rows cross if each of their four sign pairs occurs. -/
def otSide (a : ℕ) (s : Bool) : ℕ :=
  (if s then a else a ^^^ otU) &&& otU

def otBoth (a b : ℕ) : Bool :=
  ((otSide a true &&& otSide b true) != 0) &&
  ((otSide a true &&& otSide b false) != 0) &&
  ((otSide a false &&& otSide b true) != 0) &&
  ((otSide a false &&& otSide b false) != 0)

def otSolid (d x : ℕ) : Bool := (d &&& x == x) || (d &&& x == 0)

def otMaj (x y z : ℕ) : ℕ := (x &&& y) ||| (x &&& z) ||| (y &&& z)

def otChoice (a b c : ℕ) (f : ℕ → Bool) : Bool :=
  [true,false].all fun i =>
    [true,false].all fun j =>
      [true,false].all fun k =>
        let x := otSide a i
        let y := otSide b j
        let z := otSide c k
        ((x &&& y &&& z) != 0) || f (otMaj x y z)

def otBlock (a b c d : ℕ) : Bool :=
  otBoth a b && otBoth a c && otBoth b c &&
  otBoth a d && otBoth b d && otBoth c d &&
  otChoice a b c (fun r => !otSolid d r)

/- Separate the open cone of positive masses from the common kernel of four rows.
The separating form vanishes on this kernel and is a combination of the four rows. -/
private def otForm (a : ℕ) : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun := otLin (otRow a)
  map_add' x y := by
    simp only [otLin,ouLin,Pi.add_apply,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp [add_comm]
  map_smul' t x := by
    simp only [otLin,ouLin,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp

def otSepWeight (a : ℕ) (t : ℝ) (i : ℕ) : ℝ := if a.testBit i then -t else t

private theorem otForm_single (a : ℕ) (t : ℝ) (i : ℕ) (hi : i < 171) :
    t * otForm a (Pi.single i 1) = otSepWeight a t i := by
  change t * ouLin (otRow a) (Pi.single i 1) = _
  unfold ouLin
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp only [otSepWeight,otMem,hi,true_and,Pi.single_eq_same]
    split <;> simp
  · intro j _ hji
    simp [hji]

private theorem otOpenPos :
    IsOpen {v : ℕ → ℝ | ∀ i ∈ otD, 0 < v i} := by
  have h : {v : ℕ → ℝ | ∀ i ∈ otD, 0 < v i} =
      ⋂ i ∈ otD, {v : ℕ → ℝ | 0 < v i} := by
    ext x; simp
  rw [h]
  exact isOpen_biInter_finset (fun i _ => isOpen_lt continuous_const (continuous_apply i))

private theorem otConvexPos :
    Convex ℝ {v : ℕ → ℝ | ∀ i ∈ otD, 0 < v i} := by
  intro v hv w hw a b ha hb hab i hi
  change 0 < a * v i + b * w i
  rcases lt_or_eq_of_le ha with h|h
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hv i hi))
      (mul_nonneg hb (hw i hi).le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hv i hi).le)
      (mul_pos (by linarith) (hw i hi))

set_option maxHeartbeats 1800000 in
theorem otSeparate (a b c d : ℕ)
    (h : ∀ v : ℕ → ℝ, (∀ i ∈ otD, 0 < v i) →
      otLin (otRow a) v = 0 → otLin (otRow b) v = 0 →
      otLin (otRow c) v = 0 → otLin (otRow d) v = 0 → False) :
    ∃ w x y z : ℝ, (w ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      ∀ i < 171, otSepWeight a w i + otSepWeight b x i +
        otSepWeight c y i + otSepWeight d z i ≤ 0 := by
  let L : Fin 4 → (ℕ → ℝ) →ₗ[ℝ] ℝ := fun i =>
    if i = 0 then otForm a else if i = 1 then otForm b
    else if i = 2 then otForm c else otForm d
  let K := ⨅ i, LinearMap.ker (L i)
  have hdisj : Disjoint {v : ℕ → ℝ | ∀ i ∈ otD, 0 < v i} (K : Set (ℕ → ℝ)) := by
    refine Set.disjoint_left.mpr fun v hv hk => ?_
    have hh := (Submodule.mem_iInf (fun i => LinearMap.ker (L i))).mp hk
    exact h v hv (hh 0) (hh 1) (hh 2) (hh 3)
  obtain ⟨f,u,hp,hk⟩ := geometric_hahn_banach_open otConvexPos otOpenPos K.convex hdisj
  have hu : u ≤ 0 := by simpa only [map_zero] using hk 0 K.zero_mem
  have hn : f (fun _ => 1) < 0 :=
    lt_of_lt_of_le (hp _ (fun _ _ => zero_lt_one)) hu
  have hker : K ≤ LinearMap.ker f.toLinearMap := by
    intro v hv
    change f v = 0
    by_contra hv0
    have h' := hk _ (K.smul_mem ((u-1) / f v) hv)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv0] at h'
    linarith
  obtain ⟨r,hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (mem_span_of_iInf_ker_le_ker (L := L) hker)
  rw [Fin.sum_univ_four] at hr
  have hfr (v : ℕ → ℝ) : f v = r 0 * otForm a v + r 1 * otForm b v +
      r 2 * otForm c v + r 3 * otForm d v := by
    have he := congrArg (fun F : (ℕ → ℝ) →ₗ[ℝ] ℝ => F v) hr.symm
    exact he
  refine ⟨r 0, r 1, r 2, r 3, ?_, ?_⟩
  · by_contra hzero
    simp only [not_or,not_not] at hzero
    obtain ⟨h₀,h₁,h₂,h₃⟩ := hzero
    rw [hfr,h₀,h₁,h₂,h₃] at hn
    simp at hn
  · intro i hi
    rw [← otForm_single a _ _ hi, ← otForm_single b _ _ hi, ← otForm_single c _ _ hi,
      ← otForm_single d _ _ hi, ← hfr]
    by_contra! hpos
    let v : ℕ → ℝ := Pi.single i 1
    let one : ℕ → ℝ := fun _ => 1
    have h' : f (f v • one + (-f one) • v) < 0 := by
      apply lt_of_lt_of_le (hp _ _) hu
      intro j _
      change 0 < f v * 1 + (-f one) * v j
      have : 0 ≤ v j := by simp [v,Pi.single_apply]; split <;> norm_num
      exact add_pos_of_pos_of_nonneg (mul_pos hpos zero_lt_one)
        (mul_nonneg (neg_nonneg.mpr hn.le) this)
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h'
    linarith

theorem otUTest (i : ℕ) : otU.testBit i = decide (i < 171) :=
  Nat.testBit_two_pow_sub_one 171 i

theorem otSide_test (a : ℕ) (s : Bool) (i : ℕ) :
    (otSide a s).testBit i = true ↔ i < 171 ∧ a.testBit i = s := by
  by_cases hi : i < 171 <;> cases s <;>
    simp [otSide,Nat.testBit_and,Nat.testBit_xor,otUTest,hi]

theorem otBoth_pick {a b : ℕ} (h : otBoth a b = true) (s t : Bool) :
    ∃ i < 171, a.testBit i = s ∧ b.testBit i = t := by
  simp only [otBoth,Bool.and_eq_true,bne_iff_ne] at h
  have hst : otSide a s &&& otSide b t ≠ 0 := by
    cases s <;> cases t
    · exact h.2
    · exact h.1.2
    · exact h.1.1.2
    · exact h.1.1.1
  obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero hst
  simp only [Nat.testBit_and,Bool.and_eq_true,otSide_test] at hi
  exact ⟨i,hi.1.1,hi.1.2,hi.2.2⟩

theorem otBoth_ne {a b : ℕ} (h : otBoth a b = true) : otRow a ≠ otRow b := by
  obtain ⟨i,hi,h1,h2⟩ := otBoth_pick h true false
  intro he
  have hx : i ∈ otRow a := otMem.mpr ⟨hi,h1⟩
  rw [he] at hx
  exact Bool.false_ne_true (h2.symm.trans (otMem.mp hx).2)

theorem otChoice_get {a b c : ℕ} {f : ℕ → Bool}
    (h : otChoice a b c f = true) (s t u : Bool)
    (hz : otSide a s &&& otSide b t &&& otSide c u = 0) :
    f (otMaj (otSide a s) (otSide b t) (otSide c u)) = true := by
  simp only [otChoice,List.all_eq_true] at h
  have hi (v : Bool) : v ∈ [true,false] := by cases v <;> simp
  simpa only [hz, bne_self_eq_false, Bool.false_or] using h s (hi _) t (hi _) u (hi _)

theorem otNotSolid_pick {d r : ℕ} (h : (!otSolid d r) = true) (s : Bool) :
    ∃ i : ℕ, r.testBit i = true ∧ d.testBit i = s := by
  simp only [otSolid,Bool.not_eq_true',Bool.or_eq_false_iff,beq_eq_false_iff_ne] at h
  cases s with
  | true =>
    obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero h.2
    simp only [Nat.testBit_and,Bool.and_eq_true] at hi
    exact ⟨i,hi.2,hi.1⟩
  | false =>
    by_contra hn
    apply h.1
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases h1 : r.testBit i <;> cases h2 : d.testBit i <;> try rfl
    exact False.elim (hn ⟨i,h1,h2⟩)

theorem otMaj_pick {a b c i : ℕ} (h : (otMaj a b c).testBit i = true) :
    (a.testBit i = true ∧ b.testBit i = true) ∨
    (a.testBit i = true ∧ c.testBit i = true) ∨
    (b.testBit i = true ∧ c.testBit i = true) := by
  simpa only [otMaj,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true,
    or_assoc] using h

/- For crossing rows each pair of terms can attain its upper bounds simultaneously.
Each pair of magnitudes sums to at most the complementary sum, so all four are equal.
At most two terms can be positive at any point. The fourth row is therefore constant
on the majority of the first three oriented sides. -/
private noncomputable def otPol (x : ℝ) : Bool := decide (x ≤ 0)

private theorem otWLow (a : ℕ) (x : ℝ) (i : ℕ) :
    -|x| ≤ otSepWeight a x i := by
  unfold otSepWeight
  split
  · exact neg_le_neg (le_abs_self _)
  · exact neg_abs_le _

private theorem otWHigh {a i : ℕ} {x : ℝ} (h : a.testBit i = otPol x) :
    otSepWeight a x i = |x| := by
  by_cases hx : x ≤ 0
  · simp [otSepWeight,h,otPol,hx,abs_of_nonpos hx]
  · simp [otSepWeight,h,otPol,hx,abs_of_nonneg (le_of_not_ge hx)]

set_option maxHeartbeats 1000000 in
private theorem otGeomAbs {a b c d : ℕ} (w x y z : ℝ)
    (hab : otBoth a b = true) (hac : otBoth a c = true) (hbc : otBoth b c = true)
    (had : otBoth a d = true) (hbd : otBoth b d = true) (hcd : otBoth c d = true)
    (hl : ∀ i < 171, otSepWeight a w i + otSepWeight b x i +
        otSepWeight c y i + otSepWeight d z i ≤ 0) :
    |w| = |x| ∧ |w| = |y| ∧ |w| = |z| := by
  have e1 : |w| + |x| ≤ |y| + |z| := by
    obtain ⟨i,hi,h1,h2⟩ := otBoth_pick hab (otPol w) (otPol x)
    linarith only [hl i hi,otWHigh h1,otWHigh h2,otWLow c y i,otWLow d z i]
  have e2 : |w| + |y| ≤ |x| + |z| := by
    obtain ⟨i,hi,h1,h2⟩ := otBoth_pick hac (otPol w) (otPol y)
    linarith only [hl i hi,otWHigh h1,otWHigh h2,otWLow b x i,otWLow d z i]
  have e3 : |x| + |y| ≤ |w| + |z| := by
    obtain ⟨i,hi,h1,h2⟩ := otBoth_pick hbc (otPol x) (otPol y)
    linarith only [hl i hi,otWHigh h1,otWHigh h2,otWLow a w i,otWLow d z i]
  have e4 : |w| + |z| ≤ |x| + |y| := by
    obtain ⟨i,hi,h1,h2⟩ := otBoth_pick had (otPol w) (otPol z)
    linarith only [hl i hi,otWHigh h1,otWHigh h2,otWLow b x i,otWLow c y i]
  have e5 : |x| + |z| ≤ |w| + |y| := by
    obtain ⟨i,hi,h1,h2⟩ := otBoth_pick hbd (otPol x) (otPol z)
    linarith only [hl i hi,otWHigh h1,otWHigh h2,otWLow a w i,otWLow c y i]
  have e6 : |y| + |z| ≤ |w| + |x| := by
    obtain ⟨i,hi,h1,h2⟩ := otBoth_pick hcd (otPol y) (otPol z)
    linarith only [hl i hi,otWHigh h1,otWHigh h2,otWLow a w i,otWLow b x i]
  exact ⟨by linarith only [e1,e2,e3,e4,e5,e6],
    by linarith only [e1,e2,e3,e4,e5,e6],by linarith only [e1,e2,e3,e4,e5,e6]⟩

set_option maxHeartbeats 2000000 in
theorem otFour (a b c d : ℕ) {M : Finset (Finset ℕ)} (hf : otFree M)
    (ha : otRow a ∈ M) (hb : otRow b ∈ M) (hc : otRow c ∈ M) (hd : otRow d ∈ M) :
    otBlock a b c d = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [otBlock,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hab,hac⟩,hbc⟩,had⟩,hbd⟩,hcd⟩,hcheck⟩ := h
  have hF : ({otRow a, otRow b, otRow c, otRow d} : Finset (Finset ℕ)) ∈ M.powersetCard 4 := by
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · simp only [insert_subset_iff,singleton_subset_iff,ha,hb,hc,hd,and_self]
    · rw [card_insert_of_notMem (by simp [otBoth_ne hab,otBoth_ne hac,otBoth_ne had]),
        card_insert_of_notMem (by simp [otBoth_ne hbc,otBoth_ne hbd]),
        card_insert_of_notMem (by simp [otBoth_ne hcd]),card_singleton]
  have hsep : ∀ v : ℕ → ℝ, (∀ i ∈ otD, 0 < v i) →
      otLin (otRow a) v = 0 → otLin (otRow b) v = 0 →
      otLin (otRow c) v = 0 → otLin (otRow d) v = 0 → False := by
    intro v hv h1 h2 h3 h4
    apply hf _ hF v hv
    intro W hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  obtain ⟨w,x,y,z,hn,hl⟩ := otSeparate a b c d hsep
  obtain ⟨hx,hy,hz⟩ := otGeomAbs w x y z hab hac hbc had hbd hcd hl
  have hp : 0 < |w| := by
    rcases hn with h|h|h|h
    · exact abs_pos.mpr h
    · rw [hx]; exact abs_pos.mpr h
    · rw [hy]; exact abs_pos.mpr h
    · rw [hz]; exact abs_pos.mpr h
  have hempty : otSide a (otPol w) &&& otSide b (otPol x) &&& otSide c (otPol y) = 0 := by
    by_contra hne
    obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero hne
    simp only [Nat.testBit_and,Bool.and_eq_true,otSide_test] at hi
    linarith only [hp,hx,hy,hz,hl i hi.2.1,otWHigh hi.1.1.2,otWHigh hi.1.2.2,
      otWHigh hi.2.2,otWLow d z i]
  obtain ⟨i,hi,hh⟩ := otNotSolid_pick (otChoice_get hcheck _ _ _ hempty) (otPol z)
  have h3 := otMaj_pick hi
  simp only [otSide_test] at h3
  rcases h3 with h3|h3|h3
  · linarith only [hp,hx,hy,hz,hl i h3.1.1,otWHigh h3.1.2,
      otWHigh h3.2.2,otWHigh hh,otWLow c y i]
  · linarith only [hp,hx,hy,hz,hl i h3.1.1,otWHigh h3.1.2,
      otWHigh h3.2.2,otWHigh hh,otWLow b x i]
  · linarith only [hp,hx,hy,hz,hl i h3.1.1,otWHigh h3.1.2,
      otWHigh h3.2.2,otWHigh hh,otWLow a w i]

/- A clause gives three old rows and one more mask. At least one mask must be
monochromatic. The three row indices use five bits each. The last mask uses 171 bits.
Each search instruction has 21 bits. Its low nine bits specify a clause to propagate,
a leaf at 255, or a bit to split at 256 plus its index. A split visits the next
instruction and the address in the high bits. The checker bounds every path by fuel. -/
private def otClauseSlots : ℕ := 0x17691cd3e5c4bc4b76a2ef358a4c3c9871af03e605cbcee68a4526207cc0d42926d35a27c2cb98a2cf45a26c4519806d0461e3a391951f0a36587b443381f301d9a0abcd74870f051e6bac737870934e28bb05581e4f0d988b44565a251455249bc5359aca1e182930d35064b3c96693c5858aaa45148b281648e4a0e5209a8748029104d219b074606ab0d161aa5144a26a15920ab0735026c1514392c7348e890cd60928557068a14940aac5548eac04962a3012686a914920aa413616ae1d544934786066925585a44795832915167ac41249e5005202

private def otClauseTail : ℕ := 0x20e0400010402020800000000000000000000000000040a04c10c00000432210000040000000000000000083810000410080820000000000000000000000000048202001080000400002002000000000000200000004012280440058c404001600040400000000000000020a112820011020100500000a000000000000000000083810000410080820000000000000000000000000010702000082010104000000000000000000000000010508941000881008028000050000000000000000000040a04c10c00000432210000040000000000000000241010008400002000010010000000000001000000001028130430000010c884000010000000000000000000000001002202010048012a04085413b040080482841c080002080404100000000000000000000000000008140982180000086442000008000000000000000082844a080044080401400002800000000000000000020e04000104020208000000000000000000000000020a112820011020100500000a000000000000000000008140982180000086442000008000000000000000048202001080000400002002000000000000200000004012280440058c4040016000404000000000000000080245008800b18808002c000808000000000000000414225040022040200a000014000000000000000000200914022002c6202000b000202000000000000000000000008281000102020008080200100021000d254480245008800b18808002c0008080000000000000000000006000001000000086000424c020100ad5c00a4200914022002c6202000b000202000000000000000002050260860000021910800002000000000000000020a112820011020100500000a000000000000000000008140982180000086442000008000000000000000000000004140800081010004040100080010800692a20205026086000002191080000200000000000000000000003000000800000043000212601008056ae00520200000000400041010001840a412a9b0360280a40082844a080044080401400002800000000000000000000000008281000102020008080200100021000d2544100000000200020808000c20520954d81b01405200414225040022040200a000014000000000000000000000000c00000200000010c00084980402015ab8014800000008281000102020008080200100021000d25460a112820011020100500000a00000000000000000010048a011001631010005800101000000000000000000000000801101008024009502042a09d8200402414020502608600000219108000020000000000000000000000010502000204040010100400200042001a4a890048a011001631010005800101000000000000000000000000801101008024009502042a09d82004024144012280440058c4040016000404000000000000000080245008800b18808002c000808000000000000000083810000410080820000000000000000000000000000000000801101008024009502042a09d82004024150508941000881008028000050000000000000000000000003000000800000043000212601008056ae005200000000400880804012004a81021504ec10020120a82844a080044080401400002800000000000000000000000008281000102020008080200100021000d2544040a04c10c00000432210000040000000000000000414225040022040200a00001400000000000000000000000000801101008024009502042a09d820040241400000001002202010048012a04085413b040080482880245008800b18808002c00080800000000000000010048a01100163101000580010100000000000000000400000000800082020003081482553606c0501480000000180000040000002180010930080402b570029000000010502000204040010100400200042001a4a88200000000400041010001840a412a9b0360280a400000000c00000200000010c00084980402015ab801480800000001000104040006102904aa6c0d80a029000100000000200020808000c20520954d81b01405200000000020a040004080800202008004000840034951000000c00000200000010c00084980402015ab8014800000008281000102020008080200100021000d254400000010502000204040010100400200042001a4a8800000020a040004080800202008004000840034951200914022002c6202000b00020200000000000000004012280440058c404001600040400000000000000000000000200440402009002540810a82760801009050200000000400041010001840a412a9b0360280a400000000c00000200000010c00084980402015ab801480800000001000104040006102904aa6c0d80a0290000000000200440402009002540810a82760801009050000006000001000000086000424c020100ad5c00a4000000c00000200000010c00084980402015ab8014800000180000040000002180010930080402b570029000000010502000204040010100400200042001a4a88200000000400041010001840a412a9b0360280a40000000000801101008024009502042a09d820040241542200009280000102020008080200100021000d25000000000200440402009002540810a82760801009050200000000400041010001840a412a9b0360280a40000000000801101008024009502042a09d820040241400000180000040000002180010930080402b5700290100000000200020808000c20520954d81b0140520000000000400880804012004a81021504ec10020120a0400000000800082020003081482553606c050148002e002009281000102020008080000100001000d25440000000200440402009002540810a82760801009050200000000400041010001840a412a9b0360280a4000400000000800082020003081482553606c05014800944040021200908080200021000180048014213208a8440030200008000000430002126010080522e00120878100804100008200000000610030110c2204480e170010c08000200000010c00084980402015a28014981840108299100102060018080200100021000d244449c0800024812141004000420001002d00084a64012410100485140b48100145902800000040080001291000982c11010e00000010f00104980402011ab80148902282a8801c1002114001090208438810001a048442045055300440402009002540810ac3560801009051081549821800091c746b8001554010802024010040000982091238d61020038b20500800008011a0025220205026086802542b910e008408f60411010004028020a911901c1484321531102c0c4000000d0034000404012232418880804012004e81021404ed30020120a

private def otOuterTape : ℕ := 0x3fc000e400070000360001ac000ca0006200020000030001fe000098cab48001c4000dc000660003080014000016000120007f8001c00006e00002000328000340001718155000368001a8000c60005c0002a80013c00098000490001f0000e000076000ff0001300000800002000000000500001c00012000080001f456d28000d20006700032000180000ac000540002900011800008000020007f8000e0001fe00038896a500009800002000000000500001c00012000080001cc4c50c000bc0005d0002d800164000ae000480002200010800082000270001a800098001fe000380007f8000e21f294000020007f8000e0001fe00038876a500000a1e28600001000000000280000e00009000040000d21fa8000058000268001280008a0003f0001b8003fc000c40000b000068000280000600000000060000100000a0003f863948001a0000b400051000180000180000a000ff0003300011c000480000a0000480000c000000000100002c28c980005c00001000000003fc0001a0000b0001b80018800010000030000c0000100001e00001843908001bc0009c0004b0007f800014000cc000320000400000000004000470001e0000860d2400001a000068003fc000c2000500003700002c001fe0000b822aa800130001fe0000b0001fc0f4a400000000620000500001c00018000040000680005a09e3e0005f00007000020001fe00072000380001ac000120000c0007f800026022d2000380007f800024000710094a000020003fc00070000ff0001c3fed2800012000047ffa1800104001fe000380007f8000e1fd294000020007f8000e0001fe000387eea5000009fc286000090001a3fb5000001400007000008000380004301d1c0002980010c0005a00007000018003fc00000000ff000003ecc840001a0000b0001b80018800030000080000200003c0000efb71a000110000600002a0000f0001200004c000660001c0007f8000e0001fe000387c2a5000008001fe000380007f8000e1ef294000027bea1800098001fe000380007f8000e1ed294000020007f8000e0001fe000387aea5000009ec286000267b6a000002400010000ff0001c0003fc00070f474a000010003fc00070000ff0001c3ced2800004f3f43000130003fc00070000ff0001c3cad2800004000ff0001c0003fc00070f1f4a000013c8d0c0004cf2f4000004800021e96380000a0000380004400020f890a0001e0000d800014000ff000028003fc0000aef72600023800198000480000900001800004000140002a77d840000ac000500001d0000c80008c00042000200007f800014001fe000057669300011c000cc000240000480000c0001400002000098003fc0000a000ff00002bacc980008e000660001200002800012000030000100004c001fe000000007f800001d3242000030007f800000001fe000007469080000dd22340000d000058000dc000c400018000020000080002ae9d0d000053adc2000084000390001c00008800048000350001980003c000200001c00018800030000580002a768830000b00003c00016000088000c8001fe000370007f8000ddc82520000b000068003fc0006e000ff0001bb8cca4000160000d71b8f80000c000000000a00031000060000280001e722828000c4000280001f0007f80011c001fe00047706900000280000a000000003300009000012000170000db8440c0007a0002f0007f80011c001fe000476f6900000280000a0000000033000004000640001e0000b0003fc00070000ff0001c374d2800004000ff0001c0003fc00070dc74a00001372d0c0004c000ff0001c0003fc00070db74a000010003fc00070000ff0001c36ad2800004daf430001336ed0000012000080007f8000e0001fe000386caa5000008001fe000380007f8000e1b1294000026c6a1800098001fe000380007f8000e1af294000020007f8000e0001fe000386b6a5000009ae286000266bea000002400010d991c000008003fc00070000ff0001c354d2800004000ff0001c0003fc00070d474a00001352d0c0004c000ff0001c0003fc00070d374a000010003fc00070000ff0001c34ad2800004d2f430001334ed0000012000080007f8000e0001fe0003868aa5000008001fe000380007f8000e1a129400002686a1800098001fe000380007f8000e19f294000020007f8000e0001fe00038676a50000099e2860002667ea000002400010d191c00000b55c2800014000110000f375c1400036000310007f80011c001fe00047662900000280000a000000003300009000012000110000db3240c000220003a0001e800095be2040003a0000b8003fc0008e000ff00023b26c8000014000050000000019800048000030001080006c001fe000380007f8000e190294000020007f8000e0001fe0003863aa50000098f286000260007f8000e0001fe00038632a5000008001fe000380007f8000e18b2940000262ea18000998d28000009000040003fc00070000ff0001c310d2800004000ff0001c0003fc00070c374a0000130ed0c0004c000ff0001c0003fc00070c274a000010003fc00070000ff0001c306d2800004c1f430001330ad0000012000086238e000004001fe000380007f8000e180294000020007f8000e0001fe000385faa50000097f286000260007f8000e0001fe000385f2a5000008001fe000380007f8000e17b294000025eea18000997d28000009000040003fc00070000ff0001c2f0d2800004000ff0001c0003fc00070bb74a000012eed0c0004c000ff0001c0003fc00070ba74a000010003fc00070000ff0001c2e6d2800004b9f43000132ead0000012000085e38e00000580a140000a00006800094001fe000470007f80011d6f2400000a00002800000000cc00024000048000580003eb7d05000068000a400036c85030000b0000f40004a000ff000238003fc0008eb4f200000500001400000000660001200000c0004a0001b0007f8000dc001fe0003759a9480002c0001a000ff0001b8003fc0006eb2729000058000356563e0000300000000028000c40001b0000a000078001fe000050003300011c001fe000660007f80019960314000050007f8001980000aaf92600023ac148000014000ff000028003fc0000aae7260002380019800014aeb080001200002400036000190000b0003fc0006e000ff0001bab2ca4000000006200005800034001fe000620001b8003fc000c4000ff000312ace180006eab729000000003fc0006e00062000002a9c84000160000d55e8f80000c001fe000000007f800001522420000d000058000dc000c40000354a8d0000600000a000210000b8003fc00070000ff0001c29cd2800004000ff0001c0003fc00070a674a0000129ad0c0004c000ff0001c0003fc00070a574a000010003fc00070000ff0001c292d2800004a4f4300013296d0000012000080007f8000e0001fe0003851aa5000008001fe000380007f8000e14529400002516a1800098001fe000380007f8000e143294000020007f8000e0001fe00038506a5000009422860002650ea000002400010a391c000008003fc00070000ff0001c27cd2800004000ff0001c0003fc000709e74a0000127ad0c0004c000ff0001c0003fc000709d74a000010003fc00070000ff0001c272d28000049cf4300013276d0000012000080007f8000e0001fe000384daa5000008001fe000380007f8000e135294000024d6a1800098001fe000380007f8000e133294000020007f8000e0001fe000384c6a500000932286000264cea0000024000109b91c00000a7dc2800014000230000ba9dc2400014000110001525ac2000022acf07000140003fc0000a000ff00002a56c9800014000ff000028003fc0000a94f2600005254c200008e00066000120000240000000010000088003fc00000000ff0000024cc8400006000ff000000003fc000009272100001a4ac680001a0000b0001b80018800030000020000400005d26e0e0006c0003280018800088000100001600006c0003200021000148000900004200020000098000cc000740001d4af8300007800064b0d0559c818000f40005eb530264f808000a4001fe000000007f8000011a242000030007f800000001fe000004629080000d192340000d000058000dc000c400018000010000200002e000ff000028003fc0000a8a726000050003fc0000a000ff00002a26c980001489f0800023800198000480000900000000040000228ab0700036000194000c400044000080000b00003600019000108000a400048000210001000004c000660003a0000e80004400054000ff0001c0003fc000708574a000010003fc00070000ff0001c212d280000484f43000130003fc00070000ff0001c20ed2800004000ff0001c0003fc0007082f4a0000120cd0c0004c83f4000004800020001fe000380007f8000e103294000020007f8000e0001fe00038406a500000902286000260007f8000e0001fe000383fea5000008001fe000380007f8000e0fe294000023faa180009900280000090000420747000002000ff0001c0003fc000707d74a000010003fc00070000ff0001c1f2d28000047cf43000130003fc00070000ff0001c1eed2800004000ff0001c0003fc000707af4a000011ecd0c0004c7bf4000004800020001fe000380007f8000e0f3294000020007f8000e0001fe000383c6a5000008f2286000260007f8000e0001fe000383bea5000008001fe000380007f8000e0ee294000023baa1800098f028000009000041e7470000027db0a0000500008c0002e000ff000000003fc0000074f210000680002c0006e00062000018003fc0006e00062000000003fc000c4000ff000311cce180006e000ff000310000dce56520000039b9080002c0001a000ff0001b8003fc0006e7172900000000188000160000d38d8f80000ce7e3400018000028000840002e7530900005216c2000022000ff000028003fc0000a6ef260002380019800014000ff00033000014001fe000660007f800198db3140000536e9300011c001fe000050003300011cd9a400000a37184000090000120001b0000c800058de60e0002842f8300007800064000ff0001b8003fc0006e6a72900005800034001fe000370007f8000dcd32520000b000069a747c00006000000000500018800036000140000f1aac14001fe000470007f80011ccf2400000a00002800000000cc00024000018000940003667d030001e8000bc001fe000470007f80011ccb2400000a00002800000000cc00024000048000580003e000ff0001c0003fc0007063f4a000010003fc00070000ff0001c18cd280000463743000130003fc00070000ff0001c188d2800004000ff0001c0003fc000706174a00001186d0c0004c6274000004800020001fe000380007f8000e0c0294000020007f8000e0001fe000382faa5000008bf286000260007f8000e0001fe000382f2a5000008001fe000380007f8000e0bb294000022eea1800098bd280000090000418147000002000ff0001c0003fc000705bf4a000010003fc00070000ff0001c16cd28000045b743000130003fc00070000ff0001c168d2800004000ff0001c0003fc000705974a00001166d0c0004c5a74000004800020001fe000380007f8000e0b0294000020007f8000e0001fe000382baa5000008af286000260007f8000e0001fe000382b2a5000008001fe000380007f8000e0ab294000022aea1800098ad2800000900004161470000025c30a000050000340004a64305000068000a400036000ff000238003fc0008e52f200000500001400000000660001200000c000420001b299818000580007a0002532e810003fc0008e000ff00023942c8000014000050000000019800048000090000880006c001fe000380007f8000e09e294000020007f8000e0001fe00038272a50000089d286000260007f8000e0001fe0003826aa5000008001fe000380007f8000e09929400002266a18000989b28000009000040003fc00070000ff0001c12cd2800004000ff0001c0003fc000704a74a0000112ad0c0004c000ff0001c0003fc000704974a000010003fc00070000ff0001c122d280000448f4300013126d00000120000825b8e000004001fe000380007f8000e08e294000020007f8000e0001fe00038232a50000088d286000260007f8000e0001fe0003822aa5000008001fe000380007f8000e08929400002226a18000988b28000009000040003fc00070000ff0001c10cd2800004000ff0001c0003fc000704274a0000110ad0c0004c000ff0001c0003fc000704174a000010003fc00070000ff0001c102d280000440f4300013106d00000120000821b8e0000048ea140000a00008800078001fe000470007f80011c7d2400000a00002800000000cc00001000190000780002c3ed050000d8000c49ea06000110001d0000f40004a000ff000238003fc0008e3bf20000050000140000000066000120000240002e0001b0007f8000dc001fe000371d29480002c0001a000ff0001b8003fc0006e39729000058000347363e0000300000000028000c4000180000a000078001fe000000007f8000006f242000030007f800000001fe000001b69080000c6e2340000d000058000dc000c400018000020000080002a000ff000028003fc0000a34f2600023800198000480000a0000480000c00004000131a986800028001fe000050007f8000146624c00047000330000900001200003000050000080002633508000210000e40007000022000120000d4000660000f00008000070000620000c000160000a8001fe000050007f8000145f24c000470003300009000012000030000080002800054000ff0001c0003fc000702df4a000010003fc00070000ff0001c0b4d28000042d743000130003fc00070000ff0001c0b0d2800004000ff0001c0003fc000702b74a000010aed0c0004c2c74000004800020001fe000380007f8000e054294000020007f8000e0001fe0003814aa500000853286000260007f8000e0001fe00038142a5000008001fe000380007f8000e04f2940000213ea18000985128000009000040a9470000140000700008800040001fe000000007f8000004b2420000d000058000dc000c400018000040000100001e000070007f8000e0001fe0003811ea5000008001fe000380007f8000e0462940000211aa180002400068000ff0001c0003fc0007021f4a00004800010001fe000090001c0003fc00012000ff000390001c0000d60000900006082da40007020f4a0000208550c00082223400000500001c000020000e000108003fc000160003f0007f80002c001fe00061000280001b8000161dd55000260784a400000000620000500001c000180000400006800058001fe00005000330000c800010000000000100011c00078000210007f80003400016000370003100002000006000180000200003c00002000ff0003300011c000480000a0000480000c0000000001000028003fc000c40000b000068000280000600000000060000100000a0003f0007f8000e0001fe000380b2a5000008001fe000380007f8000e02b294000020aea1800004000000000a0000380002400010000340007f8000e0001fe0003809ea500009800002000000000500001c00012000080001c8003fc0004c00002000008000000001400007000048000200007c000ff000380000dc00004000650000680002c001fe000090007f8001c8000e00006c00035800194000c400040000060405a4000e20006e00033000184000a00000b00009041554000da0006a00031800170000aa0004f000260001240007c000380001d844d28000d20006700032000180000ac00054000290001180000800002093a1800178000ba0005b0002c80015c0009000044000210001040004e0003500013050500000b00004d000250001140007e000370b4948001a0000b400051000180000180000a17f2600017000004000001932100037800138000961a9200000d00003437a3e0005f000070000203ce3800053000218000b40000e000031208d00008800030000150000780009000026000330000e0974280007800036000050b8c2000056000280000e8000640004600021000100bf418000580001e0000b0000440006437d05000188000500003e3a9030001e8000bc786040003a0000b943c04000528d500

def otOArg (j i : ℕ) : ℕ := (otClauseSlots >>> (5*(3*j+i))) % 32

def otOList (j : ℕ) : List ℕ :=
  [otOld (otOArg j 0),otOld (otOArg j 1),otOld (otOArg j 2),
    (otClauseTail >>> (171*j)) % 2^171]

def otOValid (j : ℕ) : Bool :=
  let a := otOld (otOArg j 0)
  let b := otOld (otOArg j 1)
  let c := otOld (otOArg j 2)
  decide (otOArg j 0 < 26) && decide (otOArg j 1 < 26) && decide (otOArg j 2 < 26) &&
  otBoth a b && otBoth a c && otBoth b c &&
  otChoice a b c (fun r => (otOList j).any fun q => q &&& r == q)

def otOBits (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => otOBits a n + if a.testBit n then 1 else 0

def otOMeet (qs : List ℕ) : ℕ :=
  qs.foldr (fun x m => x &&& m) otU

def otOLeft (j b : ℕ) : List ℕ := (otOList j).filter fun q => b &&& q == 0

def otStep (i : ℕ) : ℕ := (otOuterTape >>> (21*i)) % 2^21

def otOTree (P : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | n+1, i, a, b =>
    let op := otStep i % 512
    if op = 255 then (a ||| b == otU) && (decide (85 < otOBits a 171) || P a)
    else if op < 115 then
      let L := otOLeft op b
      let R := otOLeft op a
      if L.isEmpty then R.isEmpty || otOTree P n (i+1) a (b ||| otOMeet R)
      else R.isEmpty && otOTree P n (i+1) (a ||| otOMeet L) b
    else
      let t := 2^(op-256)
      otOTree P n (i+1) (a ||| t) b && otOTree P n (otStep i / 512) a (b ||| t)

def otOuterCheck (P : ℕ → Bool) : Bool := otOTree P 130 0 0 0

/- Check the geometric and size conditions on the chosen old rows. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem otOValid_all : (List.range 115).all otOValid = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem otOMinor : (List.range 26).all (fun i =>
    decide (otOld i ≤ otU) && decide (otOBits (otOld i) 171 ≤ 85)) = true := by
  decide +kernel

def otSame (d q : ℕ) (s : Bool) : Prop :=
  ∀ i : ℕ, q.testBit i = true → d.testBit i = s

theorem otInclEq {d q : ℕ} : d &&& q = q ↔ otSame d q true := by
  constructor
  · intro h i hi
    have e := congrArg (fun z : ℕ => z.testBit i) h
    simpa only [Nat.testBit_and,hi,Bool.and_true] using e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hi : q.testBit i
    · simp
    · simp [h i hi]

theorem otNoBit {d q : ℕ} : d &&& q = 0 ↔ otSame d q false := by
  constructor
  · intro h i hi
    have e := congrArg (fun z : ℕ => z.testBit i) h
    simpa [Nat.testBit_and,hi] using e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hi : q.testBit i
    · simp
    · simp [h i hi]

theorem otSameSolid {d q : ℕ} :
    otSolid d q = true ↔ otSame d q true ∨ otSame d q false := by
  simp only [otSolid,Bool.or_eq_true,beq_iff_eq,otInclEq,otNoBit]

theorem otSame_or {d a b : ℕ} {s : Bool} (ha : otSame d a s) (hb : otSame d b s) :
    otSame d (a ||| b) s := by
  intro i hi
  rw [Nat.testBit_or,Bool.or_eq_true] at hi
  exact hi.elim (ha i) (hb i)

theorem otSame_one {d i : ℕ} {s : Bool} (he : d.testBit i = s) : otSame d (2^i) s := by
  intro j hj
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at hj
  exact hj ▸ he

theorem otSame_against {d a q : ℕ} {s : Bool} (ha : otSame d a (!s)) (hq : otSame d q s) :
    a &&& q = 0 := by
  apply otNoBit.mpr
  intro i hi
  apply Bool.eq_false_iff.mpr
  intro h1
  have e := (ha i h1).symm.trans (hq i hi)
  cases s <;> contradiction

theorem otSame_meet {d x : ℕ} {s : Bool} {L : List ℕ} (hx : x ∈ L) (hs : otSame d x s) :
    otSame d (otOMeet L) s := by
  induction L with
  | nil => contradiction
  | cons a as ih =>
    intro i hi
    change (a &&& otOMeet as).testBit i = true at hi
    rw [Nat.testBit_and,Bool.and_eq_true] at hi
    rcases List.mem_cons.mp hx with rfl|h
    · exact hs i hi.1
    · exact ih h i hi.2

theorem otInRange {a i : ℕ} (ha : a ≤ otU) (h : a.testBit i = true) : i < 171 := by
  by_contra hi
  have hq : a < 2^171 := lt_of_le_of_lt ha (by decide +kernel)
  have he : a < 2^i := hq.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow he).symm.trans h)

theorem otSame_eq {a b d : ℕ} (ha : otSame d a true) (hb : otSame d b false)
    (hd : d ≤ otU) (he : a ||| b = otU) : d = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases hi : a.testBit i
  · apply Bool.eq_false_iff.mpr
    intro hj
    have hl := otInRange hd hj
    have ht : (a ||| b).testBit i = true := by rw [he,otUTest,decide_eq_true hl]
    rw [Nat.testBit_or, hi,Bool.false_or] at ht
    exact Bool.false_ne_true ((hb i ht).symm.trans hj)
  · exact ha i hi

theorem otOSmallCount (a n : ℕ) :
    otOBits a n = ((range n).filter fun i => a.testBit i).card := by
  induction n with
  | zero => simp [otOBits]
  | succ n ih =>
    rw [otOBits,ih,range_add_one,filter_insert]
    split
    · rw [card_insert_of_notMem (by simp)]
    · rfl

/- The two masks a and b record points already fixed to opposite colors.
If only one color remains feasible in a clause, all points common to its surviving
masks take that color. The induction keeps every compatible assignment on a branch. -/
def otOAllowed (d : ℕ) : Prop := ∀ j < 115, ∃ q ∈ otOList j, otSolid d q = true

private theorem otOShrink {d j a : ℕ} {s : Bool}
    (ha : otSame d a (!s)) (hq : ∃ q ∈ otOList j, otSame d q s) :
    (otOLeft j a).isEmpty = false ∧ otSame d (otOMeet (otOLeft j a)) s := by
  obtain ⟨q,hq,hc⟩ := hq
  have h : q ∈ otOLeft j a := List.mem_filter.mpr
    ⟨hq,beq_iff_eq.mpr (otSame_against ha hc)⟩
  refine ⟨?_,otSame_meet h hc⟩
  cases hl : otOLeft j a with
  | nil => rw [hl] at h; contradiction
  | cons => rfl

private theorem otOProgress {d a b j : ℕ}
    (ha : otSame d a true) (hb : otSame d b false)
    (ht : otOAllowed d) (hj : j < 115) :
    ((otOLeft j b).isEmpty = false ∧ otSame d (otOMeet (otOLeft j b)) true) ∨
    ((otOLeft j a).isEmpty = false ∧ otSame d (otOMeet (otOLeft j a)) false) := by
  obtain ⟨q,hq,h⟩ := ht j hj
  rcases otSameSolid.mp h with hl|hr
  · exact Or.inl (otOShrink hb ⟨q,hq,hl⟩)
  · exact Or.inr (otOShrink ha ⟨q,hq,hr⟩)

set_option maxHeartbeats 1200000 in
theorem otOTree_sound {P : ℕ → Bool} {d : ℕ}
    (hd : d ≤ otU) (hc : (otRow d).card ≤ 85) (ht : otOAllowed d)
    (n i a b : ℕ) (ha : otSame d a true) (hb : otSame d b false)
    (h : otOTree P n i a b = true) : P d = true := by
  induction n generalizing i a b with
  | zero => rw [otOTree] at h; contradiction
  | succ n ih =>
    rw [otOTree] at h
    dsimp only at h
    generalize hop : otStep i % 512 = op at h
    split at h
    · obtain ⟨he,hleft⟩ := (Bool.and_eq_true _ _).mp h
      have heq := otSame_eq ha hb hd (beq_iff_eq.mp he)
      subst a
      have hbound : otOBits d 171 ≤ 85 := by rw [otOSmallCount]; exact hc
      exact (Bool.or_eq_true _ _ |>.mp hleft).resolve_left fun h' =>
        Nat.not_lt.mpr hbound (of_decide_eq_true h')
    · split at h
      · rename_i hj
        have he := otOProgress ha hb ht hj
        split at h
        · rename_i hl
          have hr := he.resolve_left fun e => Bool.false_ne_true (e.1.symm.trans hl)
          exact ih _ _ _ ha (otSame_or hb hr.2) ((Bool.or_eq_true _ _ |>.mp h).resolve_left
            (fun e => Bool.false_ne_true (hr.1.symm.trans e)))
        · obtain ⟨hr,hnext⟩ := (Bool.and_eq_true _ _).mp h
          have hl := he.resolve_right fun e => Bool.false_ne_true (e.1.symm.trans hr)
          exact ih _ _ _ (otSame_or ha hl.2) hb hnext
      · obtain ⟨hl,hr⟩ := (Bool.and_eq_true _ _).mp h
        cases hv : d.testBit (op-256) with
        | false => exact ih _ _ _ ha (otSame_or hb (otSame_one hv)) hr
        | true => exact ih _ _ _ (otSame_or ha (otSame_one hv)) hb hl

/- If an outside row fails to cross an old row, that old row is monochromatic.
Otherwise the four-row bound gives a monochromatic superset of a mask in the clause. -/
private theorem otOverlap {a b : ℕ} {s t : Bool} (i : ℕ)
    (hi : i < 171) (ha : a.testBit i = s) (hb : b.testBit i = t) :
    otSide a s &&& otSide b t ≠ 0 := by
  intro h
  have hz := (otNoBit.mp h i ((otSide_test b t i).mpr ⟨hi,hb⟩))
  exact Bool.false_ne_true (hz.symm.trans ((otSide_test a s i).mpr ⟨hi,ha⟩))

theorem otBothSmall {a d : ℕ} (ha : a ≤ otU) (hd : d ≤ otU)
    (hca : (otRow a).card ≤ 85) (hcd : (otRow d).card ≤ 85)
    (hout : d &&& a ≠ d) (hs : otSolid d a ≠ true) :
    otBoth a d = true := by
  have hn : (!otSolid d a) = true := by simp [Bool.eq_false_iff.mpr hs]
  obtain ⟨i,hi,hid⟩ := otNotSolid_pick hn true
  obtain ⟨j,hj,hjd⟩ := otNotSolid_pick hn false
  have hrev : (!otSolid a d) = true := by
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    intro e
    rcases otSameSolid.mp e with h|h
    · exact hout ((Nat.and_comm d a).trans (otInclEq.mpr h))
    · exact Bool.false_ne_true ((h i hid).symm.trans hi)
  obtain ⟨k,hk,hka⟩ := otNotSolid_pick hrev false
  simp only [otBoth,Bool.and_eq_true,bne_iff_ne]
  refine ⟨⟨⟨otOverlap i (otInRange ha hi) hi hid,
    otOverlap j (otInRange ha hj) hj hjd⟩,otOverlap k (otInRange hd hk) hka hk⟩,?_⟩
  intro he
  have hcover : range 171 ⊆ otRow a ∪ otRow d := by
    intro x hx
    have hx' := mem_range.mp hx
    cases h1 : a.testBit x with
    | true => exact mem_union_left _ (otMem.mpr ⟨hx',h1⟩)
    | false =>
      cases h2 : d.testBit x with
      | true => exact mem_union_right _ (otMem.mpr ⟨hx',h2⟩)
      | false => exact False.elim (otOverlap x hx' h1 h2 he)
  have hle := (card_le_card hcover).trans (card_union_le _ _)
  rw [card_range] at hle
  omega

private theorem otOImp {a b c d : ℕ} {Q : List ℕ}
    (hg : otChoice a b c (fun r => Q.any fun q => q &&& r == q) = true)
    (hn : ¬ ∃ q ∈ Q, otSolid d q = true) :
    otChoice a b c (fun r => !otSolid d r) = true := by
  simp only [otChoice,List.all_eq_true,Bool.or_eq_true] at hg ⊢
  intro i hi j hj k hk
  rcases hg i hi j hj k hk with h|h
  · exact Or.inl h
  right
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
  have hle := otInclEq.mp ((Nat.and_comm _ q).trans (beq_iff_eq.mp he))
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  intro hs
  apply hn
  refine ⟨q,hq,otSameSolid.mpr ?_⟩
  rcases otSameSolid.mp hs with h1|h1
  · exact Or.inl (fun l hl => h1 l (hle l hl))
  · exact Or.inr (fun l hl => h1 l (hle l hl))

theorem otOuterClause {d : ℕ} (hd : d ≤ otU)
    (hout : ∀ i < 26, d &&& otOld i ≠ d) (hcard : (otRow d).card ≤ 85)
    (hf : otFree (insert (otRow d) otB))
    (j : ℕ) (hj : j < 115) : ∃ q ∈ otOList j, otSolid d q = true := by
  have ht := List.all_eq_true.mp otOValid_all j (List.mem_range.mpr hj)
  simp only [otOValid,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨hi,hk⟩,hl⟩,hab⟩,hac⟩,hbc⟩,hc⟩ := ht
  by_contra hn
  have he (n : ℕ) (h : n < 26) (hx : otOld n ∈ otOList j) : otBoth (otOld n) d = true := by
    have hs := List.all_eq_true.mp otOMinor n (List.mem_range.mpr h)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hs
    refine otBothSmall hs.1 hd ?_ hcard (hout n h) (fun he => hn ⟨_,hx,he⟩)
    rw [otOSmallCount] at hs
    exact hs.2
  have hmem (n : ℕ) (h : n < 26) : otRow (otOld n) ∈ insert (otRow d) otB :=
    mem_insert_of_mem (otOldMem n (by omega))
  have h0 := otFour _ _ _ _ hf (hmem _ hi) (hmem _ hk) (hmem _ hl) (mem_insert_self _ _)
  apply Bool.false_ne_true
  refine h0.symm.trans ?_
  simp only [otBlock,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨hab,hac⟩,hbc⟩,he _ hi (by simp [otOList])⟩,
    he _ hk (by simp [otOList])⟩,he _ hl (by simp [otOList])⟩,otOImp hc hn⟩

theorem otOuter {P : ℕ → Bool} (hcheck : otOuterCheck P = true)
    (a : ℕ) (ha : a ≤ otU) (hout : ∀ i < 26, a &&& otOld i ≠ a)
    (hcard : (otRow a).card ≤ 85) (hf : otFree (insert (otRow a) otB)) :
    P a = true := by
  exact otOTree_sound ha hcard (otOuterClause ha hout hcard hf)
    130 0 0 0 (by simp [otSame]) (by simp [otSame]) hcheck

def otIncl (a b : ℕ) : Prop := a &&& b = a

theorem otIncl_iff {a b : ℕ} :
    otIncl a b ↔ ∀ i, a.testBit i = true → b.testBit i = true := by
  constructor
  · intro h i hi
    have hx := congrArg (fun t => Nat.testBit t i) h
    simp [Nat.testBit_and,hi] at hx
    exact hx
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hi : a.testBit i
    · rfl
    · exact h i hi

theorem otMiss {a b : ℕ} (h : ¬otIncl a b) :
    ∃ i, a.testBit i = true ∧ b.testBit i = false := by
  by_contra hn
  refine h (otIncl_iff.mpr fun i hi => ?_)
  cases hb : b.testBit i with
  | false => exact False.elim (hn ⟨i,hi,hb⟩)
  | true => rfl

private theorem otBoundBit {a i : ℕ} (ha : a ≤ otU) (hi : a.testBit i = true) : i < 171 := by
  by_contra hn
  have h : a < 2^i := lt_of_lt_of_le (lt_of_le_of_lt ha (show otU < 2^171 by decide))
    (Nat.pow_le_pow_right (by decide) (le_of_not_gt hn))
  simp [Nat.testBit_lt_two_pow h] at hi

private theorem otNone {b a i : ℕ} {s t : Bool}
    (hi : i < 171) (hb : b.testBit i = s) (ha : a.testBit i = t) :
    otSide b s &&& otSide a t ≠ 0 := by
  intro e
  have hu : (otSide b s &&& otSide a t).testBit i = true := by
    simp only [Nat.testBit_and,Bool.and_eq_true,otSide_test]
    exact ⟨⟨hi,hb⟩,hi,ha⟩
  simp [e] at hu

private theorem otCrossPart {A b a x : ℕ} (ha : a ≤ otU) (hb : b ≤ otU)
    (haA : otIncl a A) (hx : a.testBit x = true) (hbx : b.testBit x = true)
    (hab : ¬otIncl a b) (hba : ¬otIncl b a)
    (he : otSide b false &&& otSide A false ≠ 0) : otBoth b a = true := by
  obtain ⟨y,hay,hby⟩ := otMiss hab
  obtain ⟨z,hbz,haz⟩ := otMiss hba
  obtain ⟨w,hw⟩ := Nat.exists_testBit_of_ne_zero he
  simp only [Nat.testBit_and,Bool.and_eq_true,otSide_test] at hw
  have haw : a.testBit w = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact Bool.false_ne_true (hw.2.2.symm.trans (otIncl_iff.mp haA w h))
  simp only [otBoth,Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨⟨otNone (otBoundBit ha hx) hbx hx,otNone (otBoundBit hb hbz) hbz haz⟩,
    otNone (otBoundBit ha hay) hby hay⟩,otNone hw.1.1 hw.1.2 haw⟩

private theorem otChoicePart {A b y z a x : ℕ}
    (haA : otIncl a A) (hx : a.testBit x = true)
    (h : otChoice b y z (fun u => u.testBit x && ((A &&& u) != u)) = true) :
    otChoice b y z (fun u => !otSolid a u) = true := by
  simp only [otChoice,List.all_eq_true,Bool.or_eq_true] at h ⊢
  intro s hs t ht v hv
  rcases h s hs t ht v hv with h|h
  · exact Or.inl h
  right
  generalize otMaj _ _ _ = u at h ⊢
  simp only [Bool.and_eq_true,bne_iff_ne] at h
  simp only [otSolid,Bool.not_eq_true',Bool.or_eq_false_iff,beq_eq_false_iff_ne]
  constructor
  · intro hsub
    apply h.2
    rw [Nat.and_comm]
    apply otIncl_iff.mpr
    intro i hi
    rw [Nat.and_comm] at hsub
    exact otIncl_iff.mp haA i (otIncl_iff.mp hsub i hi)
  · intro heq
    have h1 : (a &&& u).testBit x = true := by simp [Nat.testBit_and,hx,h.1]
    simp [heq] at h1

abbrev otRay := ℕ × ℕ × ℕ
abbrev otCell := ℕ × List otRay

def otRayOK (A b : ℕ) (r : otRay) : Bool :=
  let x := r.1
  let y := otOld r.2.1
  let z := otOld r.2.2
  decide (r.2.1 < 26) && decide (r.2.2 < 26) &&
  y.testBit x && z.testBit x &&
  ((y &&& A) != y) && ((z &&& A) != z) &&
  ((otSide y false &&& otSide A false) != 0) &&
  ((otSide z false &&& otSide A false) != 0) &&
  otBoth b y && otBoth b z && otBoth y z &&
  otChoice b y z (fun u => u.testBit x && ((A &&& u) != u))

theorem otOldBound (i : ℕ) : otOld i ≤ otU :=
  Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 171))

private theorem otOutOf {A a b : ℕ} (ha : otIncl a A) (hb : ¬otIncl b A) :
    ¬otIncl b a := fun h => hb (otIncl_iff.mpr fun i hi =>
      otIncl_iff.mp ha i (otIncl_iff.mp h i hi))

def otPermitted (a : ℕ) : Prop :=
  ∀ i < 169, ∀ j < 169, ∀ k < 169, otBlock (otOld i) (otOld j) (otOld k) a = false

set_option maxHeartbeats 800000 in
private theorem otRayElim (A a j : ℕ) (r : otRay)
    (ha : a ≤ otU) (hj : j < 169) (hok : otPermitted a)
    (haA : otIncl a A) (hn : ∀ i < 26, ¬otIncl (otOld i) A → ¬otIncl a (otOld i))
    (hb : ¬otIncl a (otOld j)) (hb' : ¬otIncl (otOld j) a)
    (he : otSide (otOld j) false &&& otSide A false ≠ 0)
    (hr : otRayOK A (otOld j) r = true)
    (hx : a.testBit r.1 = true) (hbj : (otOld j).testBit r.1 = true) : False := by
  simp only [otRayOK,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hy,hz⟩,hyx⟩,hzx⟩,hya⟩,hza⟩,hyc⟩,hzc⟩,hby⟩,hbz⟩,hyz⟩,hp⟩ := hr
  have h0 := hok j hj r.2.1 (by omega) r.2.2 (by omega)
  apply (show true ≠ false by decide)
  refine Eq.trans ?_ h0
  symm
  simp only [otBlock,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨hby,hbz⟩,hyz⟩,otCrossPart ha (otOldBound _) haA hx hbj hb hb' he⟩,
    otCrossPart ha (otOldBound _) haA hx hyx (hn _ hy hya) (otOutOf haA hya) hyc⟩,
    otCrossPart ha (otOldBound _) haA hx hzx (hn _ hz hza) (otOutOf haA hza) hzc⟩,
    otChoicePart haA hx hp⟩

def otJoin : List ℕ → ℕ
  | [] => 0
  | x::l => x ||| otJoin l

theorem otJoin_bits (l : List ℕ) (i : ℕ) :
    (otJoin l).testBit i = true ↔ ∃ b ∈ l, Nat.testBit b i = true := by
  induction l with
  | nil => simp [otJoin]
  | cons b l ih =>
    simp only [otJoin,Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons]
    constructor
    · rintro (h|⟨x,hx,h⟩)
      · exact ⟨b,Or.inl rfl,h⟩
      · exact ⟨x,Or.inr hx,h⟩
    · rintro ⟨x,rfl|hx,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨x,hx,h⟩

def otCellMask (t : otCell) : ℕ :=
  if t.2.isEmpty then 2^t.1 else otOld t.1

def otCellOK (A : ℕ) (t : otCell) : Bool :=
  t.2.isEmpty ||
  (decide (26 ≤ t.1) && decide (t.1 < 169) &&
   ((otSide (otOld t.1) false &&& otSide A false) != 0) &&
   (otJoin (t.2.map (fun r => 2^r.1)) == otOld t.1) &&
   t.2.all (otRayOK A (otOld t.1)))

private theorem otUnitSolid (a i : ℕ) : otSolid a (2^i) = true := by
  simp only [otSolid,Bool.or_eq_true,beq_iff_eq]
  cases hi : a.testBit i
  · right
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hij : i = j
    · subst j
      simp [Nat.testBit_and,Nat.testBit_two_pow,hi]
    · simp [Nat.testBit_and,Nat.testBit_two_pow,hij]
  · left
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hij : i = j
    · subst j
      simp [Nat.testBit_and,Nat.testBit_two_pow,hi]
    · simp [Nat.testBit_and,Nat.testBit_two_pow,hij]

private theorem otCell_sound {a A : ℕ} (t : otCell) (h : otCellOK A t = true)
    (ha : a ≤ otU) (hok : otPermitted a) (haA : otIncl a A)
    (hn : ∀ i < 26, ¬otIncl (otOld i) A → ¬otIncl a (otOld i))
    (hs : ∀ i < 169, 26 ≤ i → ¬otIncl a (otOld i)) :
    otSolid a (otCellMask t) = true := by
  by_cases he : t.2.isEmpty = true
  · simpa only [otCellMask,he,ite_true] using otUnitSolid a t.1
  simp only [otCellOK,he,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,
    beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hj,hj'⟩,hof⟩,hjoin⟩,hr⟩ := h
  rw [otCellMask,if_neg he]
  simp only [otSolid,Bool.or_eq_true,beq_iff_eq]
  by_cases hb : otIncl (otOld t.1) a
  · exact Or.inl ((Nat.and_comm _ _).trans hb)
  right
  by_contra hne
  obtain ⟨x,hx⟩ := Nat.exists_testBit_of_ne_zero hne
  rw [Nat.testBit_and,Bool.and_eq_true] at hx
  have hix := hx.2
  rw [← hjoin,otJoin_bits] at hix
  obtain ⟨_,hw,hxw⟩ := hix
  obtain ⟨r,hrm,rfl⟩ := List.mem_map.mp hw
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at hxw
  subst x
  exact otRayElim A a t.1 r ha hj' hok haA hn (hs _ hj' hj) hb hof (hr r hrm) hx.1 hx.2

def otComb (P : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], b => P b
  | u::l, b => otComb P l b && otComb P l (b ||| u)

private theorem otComb_gen {P : ℕ → Bool} {a : ℕ} (l : List ℕ) (b : ℕ)
    (h : otComb P l b = true) (hm : ∀ x ∈ l, otSolid a x = true) :
    P (b ||| (a &&& otJoin l)) = true := by
  induction l generalizing b with
  | nil => simpa [otJoin,otComb] using h
  | cons x l ih =>
    rw [otComb,Bool.and_eq_true] at h
    rw [otJoin,Nat.and_or_distrib_left,← Nat.or_assoc]
    have hx := hm x (List.mem_cons_self ..)
    have ht : ∀ y ∈ l, otSolid a y = true := fun y hy => hm y (List.mem_cons_of_mem _ hy)
    simp only [otSolid,Bool.or_eq_true,beq_iff_eq] at hx
    rcases hx with h1|h1
    · rw [h1]
      exact ih _ h.2 ht
    · rw [h1,Nat.or_zero]
      exact ih _ h.1 ht

theorem otComb_ok {P : ℕ → Bool} {a : ℕ} (l : List ℕ) (h : otComb P l 0 = true)
    (hc : otIncl a (otJoin l)) (hm : ∀ x ∈ l, otSolid a x = true) : P a = true := by
  have ht := otComb_gen l 0 h hm
  unfold otIncl at hc
  rwa [hc,Nat.zero_or] at ht

def otPieces : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, b => if b = 0 then [] else (2^b.log2) :: otPieces n (b - 2^b.log2)

def otTiny (P : ℕ → Bool) (b : ℕ) : Bool :=
  let l := otPieces 8 b
  (otJoin l == b) && otComb P l 0

private theorem otTiny_ok {P : ℕ → Bool} {a b : ℕ}
    (h : otTiny P b = true) (ha : otIncl a b) : P a = true := by
  simp only [otTiny,Bool.and_eq_true,beq_iff_eq] at h
  refine otComb_ok (otPieces 8 b) h.2 (h.1.symm ▸ ha : otIncl a (otJoin (otPieces 8 b))) ?_
  suffices ∀ n c u, u ∈ otPieces n c → otSolid a u = true from this _ _
  intro n c u hu
  induction n generalizing c with
  | zero => simp [otPieces] at hu
  | succ n ih =>
    rw [otPieces] at hu
    split at hu
    · simp at hu
    · rcases List.mem_cons.mp hu with rfl|hu
      · exact otUnitSolid _ _
      · exact ih _ hu

def otPairCheck (P : ℕ → Bool) (i j : ℕ) : Bool :=
  (j == i) || otTiny P (otOld i &&& otOld j)

def otInsideCheck (P : ℕ → Bool) (i : ℕ) (cells : List otCell) : Bool :=
  let A := otOld i
  (otJoin (cells.map otCellMask) == A) &&
  cells.all (otCellOK A) &&
  (List.range 26).all (otPairCheck P i) &&
  otComb P (cells.map otCellMask) 0

def otLittleCheck (P : ℕ → Bool) : Bool :=
  (List.range 143).all fun j => otTiny P (otOld (j+26))

set_option maxHeartbeats 700000 in
theorem otInside_ok {P : ℕ → Bool} (i : ℕ) (cells : List otCell)
    (h : otInsideCheck P i cells = true) (hg : otLittleCheck P = true)
    (a : ℕ) (ha : a ≤ otU) (hok : otPermitted a) (haA : otIncl a (otOld i)) :
    P a = true := by
  simp only [otInsideCheck,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at h
  by_contra hP
  have hs (j : ℕ) (hj : j < 169) (hj' : 26 ≤ j) (hsu : otIncl a (otOld j)) : False := by
    have ht := List.all_eq_true.mp hg (j-26) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel hj'] at ht
    exact hP (otTiny_ok ht hsu)
  have hn (j : ℕ) (hj : j < 26) (hje : ¬otIncl (otOld j) (otOld i))
      (hsu : otIncl a (otOld j)) : False := by
    have hne : j ≠ i := by
      rintro rfl
      exact hje (otIncl_iff.mpr fun _ hi => hi)
    have ht := h.1.2 j hj
    simp only [otPairCheck,beq_eq_false_iff_ne.mpr hne,Bool.false_or] at ht
    refine hP (otTiny_ok ht (otIncl_iff.mpr fun x hx => ?_))
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨otIncl_iff.mp haA _ hx,otIncl_iff.mp hsu _ hx⟩
  apply hP
  refine otComb_ok _ h.2 ?_ ?_
  · rwa [h.1.1.1]
  · intro b hb
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hb
    exact otCell_sound t (h.1.1.2 t ht) ha hok haA hn hs

def otCells0 : List otCell :=
  [(42,[(114, 9, 21),(165, 13, 22)]),
   (112,[(23, 11, 19),(34, 10, 18),(47, 12, 20),(48, 9, 22),(71, 17, 21)]),
   (113,[(36, 16, 18),(37, 12, 20),(45, 11, 25),(53, 10, 22),(84, 17, 21)]),
   (114,[(15, 11, 19),(33, 16, 18),(60, 9, 25),(69, 10, 22),(100, 17, 20)]),
   (115,[(13, 12, 21),(44, 10, 19),(51, 11, 25),(55, 9, 22),(78, 16, 18),(108, 17, 20)]),
   (116,[(10, 9, 18),(25, 10, 22),(57, 11, 19),(66, 16, 20),(83, 17, 21)]),
   (130,[])]

def otCells1 : List otCell :=
  [(117,[(8, 12, 24),(11, 10, 19),(50, 11, 20),(73, 14, 21),(133, 13, 18)]),
   (118,[(4, 11, 21),(16, 9, 20),(35, 10, 18),(81, 12, 24),(95, 15, 19)]),
   (119,[(6, 12, 20),(14, 10, 19),(103, 9, 23),(110, 13, 18),(126, 11, 21)]),
   (0,[]),
   (17,[]),
   (30,[]),
   (63,[]),
   (135,[]),
   (141,[])]

def otCells2 : List otCell :=
  [(120,[(9, 11, 21),(39, 12, 24),(56, 9, 25),(79, 15, 19),(106, 16, 20)]),
   (121,[(21, 11, 18),(38, 9, 25),(41, 15, 19),(54, 12, 24),(68, 16, 20)]),
   (122,[(12, 11, 21),(46, 12, 19),(52, 10, 20),(75, 15, 18),(77, 9, 25)]),
   (123,[(1, 10, 19),(32, 12, 23),(42, 9, 21),(82, 11, 24),(93, 16, 20),(123, 15, 18)]),
   (124,[(3, 10, 18),(43, 12, 19),(61, 9, 25),(96, 11, 24),(115, 16, 20)]),
   (127,[]),
   (138,[])]

def otCells3 : List otCell :=
  [(125,[(27, 12, 21),(49, 11, 23),(58, 9, 19),(70, 10, 20),(85, 13, 18)]),
   (126,[(2, 10, 22),(5, 9, 19),(24, 12, 21),(91, 17, 20)]),
   (127,[(18, 10, 19),(59, 9, 22),(62, 17, 20),(86, 14, 21),(120, 13, 18)]),
   (128,[(19, 11, 18),(20, 12, 19),(29, 10, 20),(31, 14, 21),(65, 9, 22)]),
   (129,[(7, 9, 21),(22, 11, 18),(26, 17, 20),(40, 10, 22)]),
   (145,[]),
   (146,[])]

def otCells4 : List otCell :=
  [(57,[(105, 9, 19),(134, 5, 22)]),
   (67,[(128, 10, 21),(159, 14, 25)]),
   (97,[(119, 9, 21),(160, 5, 18)]),
   (104,[(111, 10, 21),(152, 5, 20)]),
   (161,[]),
   (167,[])]

def otCells5 : List otCell :=
  [(55,[(113, 12, 19),(139, 17, 23)]),
   (58,[(28, 12, 19),(134, 4, 22)]),
   (98,[(92, 12, 21),(160, 4, 18)]),
   (105,[(80, 12, 21),(152, 4, 20)]),
   (166,[]),
   (169,[])]

def otCells6 : List otCell :=
  [(44,[(99, 12, 18),(164, 13, 19)]),
   (45,[(118, 11, 19),(170, 14, 24)]),
   (59,[(125, 11, 18),(157, 15, 23)]),
   (85,[(76, 12, 18),(129, 9, 24)]),
   (87,[(97, 12, 18),(162, 10, 24)]),
   (106,[(109, 12, 18),(150, 15, 20)]),
   (108,[(74, 11, 19),(142, 15, 21)]),
   (148,[]),
   (153,[])]

def otCells7 : List otCell :=
  [(49,[(98, 11, 20),(147, 15, 25)]),
   (61,[(102, 11, 20),(144, 16, 23)]),
   (63,[(107, 11, 20),(156, 16, 24)]),
   (89,[(94, 9, 18),(143, 10, 25)]),
   (93,[(101, 9, 18),(137, 12, 25)]),
   (100,[(89, 9, 18),(131, 16, 19)]),
   (110,[(67, 11, 18),(132, 16, 21)]),
   (154,[]),
   (163,[])]

def otCells8 : List otCell :=
  [(47,[(117, 10, 21),(168, 14, 20)]),
   (51,[(90, 10, 21),(140, 15, 22)]),
   (53,[(116, 9, 21),(149, 16, 22)]),
   (65,[(87, 9, 20),(122, 17, 24)]),
   (69,[(104, 10, 21),(155, 17, 25)]),
   (91,[(64, 10, 20),(124, 11, 22)]),
   (95,[(88, 9, 20),(136, 12, 22)]),
   (99,[(112, 9, 20),(158, 17, 18)]),
   (102,[(72, 9, 20),(121, 17, 19)]),
   (151,[])]

def otCells9 : List otCell :=
  [(130,[(7, 3, 21),(10, 0, 18),(56, 2, 25),(87, 8, 20),(105, 4, 19)]),
   (131,[(5, 3, 19),(38, 2, 25),(48, 0, 22),(112, 8, 20),(119, 4, 21)]),
   (132,[(59, 3, 22),(61, 2, 25),(72, 8, 20),(89, 7, 18),(103, 1, 23),(114, 0, 21)]),
   (133,[(16, 1, 20),(55, 0, 22),(58, 3, 19),(77, 2, 25),(101, 7, 18),(116, 8, 21)]),
   (134,[(30, 1, 19),(42, 2, 21),(60, 0, 25),(65, 3, 22),(88, 8, 20),(94, 7, 18)]),
   (129,[])]

def otCells10 : List otCell :=
  [(135,[(1, 2, 19),(29, 3, 20),(53, 0, 22),(90, 8, 21)]),
   (136,[(14, 1, 19),(25, 0, 22),(70, 3, 20),(104, 8, 21)]),
   (137,[(3, 2, 18),(40, 3, 22),(44, 0, 19),(64, 8, 20),(128, 4, 21)]),
   (138,[(2, 3, 22),(11, 1, 19),(34, 0, 18),(111, 4, 21)]),
   (139,[(18, 3, 19),(35, 1, 18),(52, 2, 20),(69, 0, 22),(117, 8, 21)]),
   (143,[]),
   (162,[])]

def otCells11 : List otCell :=
  [(140,[(45, 0, 25),(50, 1, 20),(67, 7, 18),(74, 6, 19),(96, 2, 24)]),
   (141,[(12, 2, 21),(19, 3, 18),(51, 0, 25),(107, 7, 20),(118, 6, 19)]),
   (142,[(0, 1, 21),(15, 0, 19),(21, 2, 18),(49, 3, 23),(98, 7, 20)]),
   (143,[(9, 2, 21),(22, 3, 18),(23, 0, 19),(102, 7, 20)]),
   (144,[(4, 1, 21),(57, 0, 19),(82, 2, 24),(125, 6, 18)]),
   (124,[]),
   (126,[]),
   (169,[])]

def otCells12 : List otCell :=
  [(145,[(8, 1, 24),(46, 2, 19),(47, 0, 20),(92, 5, 21)]),
   (146,[(6, 1, 20),(13, 0, 21),(28, 5, 19),(54, 2, 24),(76, 6, 18)]),
   (147,[(17, 1, 24),(20, 3, 19),(32, 2, 23),(80, 5, 21),(99, 6, 18)]),
   (148,[(27, 3, 21),(37, 0, 20),(43, 2, 19),(81, 1, 24),(97, 6, 18)]),
   (149,[(24, 3, 21),(39, 2, 24),(109, 6, 18),(113, 5, 19)]),
   (136,[]),
   (137,[])]

def otCells13 : List otCell :=
  [(26,[(133, 1, 18),(167, 4, 23)]),
   (36,[(110, 1, 18),(163, 7, 14)]),
   (40,[(120, 3, 18),(151, 8, 23)]),
   (77,[(85, 3, 18),(138, 2, 14)]),
   (164,[]),
   (165,[])]

def otCells14 : List otCell :=
  [(37,[(73, 1, 21),(163, 7, 13)]),
   (68,[(86, 3, 21),(159, 4, 25)]),
   (78,[(31, 3, 21),(138, 2, 13)]),
   (168,[]),
   (170,[])]

def otCells15 : List otCell :=
  [(28,[(123, 2, 18),(161, 4, 24)]),
   (60,[(75, 2, 18),(157, 6, 23)]),
   (71,[(95, 1, 19),(130, 0, 24)]),
   (81,[(79, 2, 19),(146, 3, 24)]),
   (107,[(63, 1, 18),(150, 6, 20)]),
   (109,[(41, 2, 19),(142, 6, 21)]),
   (140,[]),
   (147,[])]

def otCells16 : List otCell :=
  [(31,[(115, 2, 20),(166, 5, 25)]),
   (33,[(106, 2, 20),(153, 6, 25)]),
   (62,[(68, 2, 20),(144, 7, 23)]),
   (64,[(66, 0, 20),(156, 7, 24)]),
   (73,[(93, 2, 20),(141, 1, 25)]),
   (83,[(78, 0, 18),(145, 3, 25)]),
   (101,[(36, 0, 18),(131, 7, 19)]),
   (111,[(33, 0, 18),(132, 7, 21)]),
   (149,[])]

def otCells17 : List otCell :=
  [(35,[(100, 0, 20),(148, 6, 22)]),
   (38,[(108, 0, 20),(154, 7, 22)]),
   (66,[(62, 3, 20),(122, 8, 24)]),
   (70,[(71, 0, 21),(155, 8, 25)]),
   (75,[(83, 0, 21),(135, 1, 22)]),
   (79,[(84, 0, 21),(127, 2, 22)]),
   (103,[(26, 3, 20),(121, 8, 19)]),
   (91,[]),
   (139,[]),
   (158,[])]

def otCells18 : List otCell :=
  [(150,[(34, 0, 10),(63, 1, 15),(67, 7, 11),(76, 6, 12),(85, 3, 13)]),
   (151,[(10, 0, 9),(19, 3, 11),(97, 6, 12),(110, 1, 13),(123, 2, 15)]),
   (152,[(21, 2, 11),(35, 1, 10),(78, 0, 16),(89, 7, 9),(99, 6, 12)]),
   (153,[(3, 2, 10),(33, 0, 16),(101, 7, 9),(120, 3, 13),(125, 6, 11)]),
   (154,[(22, 3, 11),(36, 0, 16),(75, 2, 15),(94, 7, 9),(109, 6, 12),(133, 1, 13)]),
   (158,[]),
   (160,[])]

def otCells19 : List otCell :=
  [(155,[(1, 2, 10),(5, 3, 9),(28, 5, 12),(74, 6, 11),(95, 1, 15)]),
   (156,[(44, 0, 10),(79, 2, 15),(118, 6, 11)]),
   (157,[(18, 3, 10),(23, 0, 11),(30, 1, 9),(43, 2, 12)]),
   (158,[(14, 1, 10),(15, 0, 11),(20, 3, 12),(105, 4, 9)]),
   (159,[(11, 1, 10),(41, 2, 15),(57, 0, 11),(58, 3, 9),(113, 5, 12)]),
   (46,[]),
   (121,[]),
   (131,[]),
   (164,[])]

def otCells20 : List otCell :=
  [(48,[(70, 3, 10),(168, 8, 14)]),
   (160,[(29, 3, 10),(50, 1, 11),(68, 2, 16),(87, 8, 9),(108, 0, 17)]),
   (161,[(16, 1, 9),(47, 0, 12),(62, 3, 17),(64, 8, 10),(106, 2, 16)]),
   (162,[(6, 1, 12),(26, 3, 17),(52, 2, 10),(66, 0, 16),(98, 7, 11),(112, 8, 9)]),
   (163,[(37, 0, 12),(72, 8, 9),(91, 3, 17),(93, 2, 16),(107, 7, 11)]),
   (164,[(88, 8, 9),(100, 0, 17),(102, 7, 11),(115, 2, 16)]),
   (150,[]),
   (152,[])]

def otCells21 : List otCell :=
  [(165,[(0, 1, 11),(31, 3, 14),(84, 0, 17),(92, 5, 12),(111, 4, 10),(116, 8, 9)]),
   (166,[(24, 3, 12),(42, 2, 9),(71, 0, 17),(117, 8, 10),(126, 1, 11)]),
   (167,[(9, 2, 11),(27, 3, 12),(73, 1, 14),(114, 0, 9),(128, 4, 10)]),
   (168,[(4, 1, 11),(7, 3, 9),(13, 0, 12),(104, 8, 10)]),
   (12,[]),
   (80,[]),
   (83,[]),
   (86,[]),
   (90,[]),
   (119,[]),
   (132,[]),
   (142,[])]

def otCells22 : List otCell :=
  [(39,[(69, 0, 10),(154, 7, 17)]),
   (43,[(65, 3, 9),(165, 0, 13)]),
   (52,[(40, 3, 10),(140, 8, 15)]),
   (54,[(48, 0, 9),(149, 8, 16)]),
   (76,[(53, 0, 10),(135, 1, 17)]),
   (80,[(25, 0, 10),(127, 2, 17)]),
   (92,[(2, 3, 10),(124, 8, 11)]),
   (96,[(59, 3, 9),(136, 8, 12)]),
   (55,[]),
   (134,[]),
   (148,[])]

def otCells23 : List otCell :=
  [(27,[(103, 1, 9),(167, 4, 13)]),
   (41,[(49, 3, 11),(151, 8, 13)]),
   (56,[(32, 2, 12),(139, 5, 17)]),
   (144,[]),
   (157,[])]

def otCells24 : List otCell :=
  [(29,[(96, 2, 11),(161, 4, 15)]),
   (30,[(81, 1, 12),(169, 5, 11)]),
   (46,[(82, 2, 11),(170, 6, 14)]),
   (72,[(17, 1, 12),(130, 0, 15)]),
   (82,[(54, 2, 12),(146, 3, 15)]),
   (86,[(8, 1, 12),(129, 6, 9)]),
   (88,[(39, 2, 12),(162, 6, 10)]),
   (122,[]),
   (156,[])]

def otCells25 : List otCell :=
  [(32,[(77, 2, 9),(166, 5, 16)]),
   (34,[(61, 2, 9),(153, 6, 16)]),
   (50,[(51, 0, 11),(147, 7, 15)]),
   (74,[(56, 2, 9),(141, 1, 16)]),
   (84,[(45, 0, 11),(145, 3, 16)]),
   (90,[(38, 2, 9),(143, 7, 10)]),
   (94,[(60, 0, 9),(137, 7, 12)]),
   (155,[]),
   (159,[])]

def otCells : ℕ → List otCell
  | 0 => otCells0
  | 1 => otCells1
  | 2 => otCells2
  | 3 => otCells3
  | 4 => otCells4
  | 5 => otCells5
  | 6 => otCells6
  | 7 => otCells7
  | 8 => otCells8
  | 9 => otCells9
  | 10 => otCells10
  | 11 => otCells11
  | 12 => otCells12
  | 13 => otCells13
  | 14 => otCells14
  | 15 => otCells15
  | 16 => otCells16
  | 17 => otCells17
  | 18 => otCells18
  | 19 => otCells19
  | 20 => otCells20
  | 21 => otCells21
  | 22 => otCells22
  | 23 => otCells23
  | 24 => otCells24
  | 25 => otCells25
  | _ => []

def osJudge (a : ℕ) : Bool :=
  !otLegalFast a || osRule a || otBlock (otOld 19) (otOld 102) (otOld 103) a

theorem osJudge_ok (a : ℕ) (ha : otValid (otRow a)) (hok : otPermitted a)
    (h : osJudge a = true) : osRule a = true := by
  simpa only [osJudge,otLegalFast_of_valid a ha,Bool.not_true,Bool.false_or,
    hok 19 (by decide) 102 (by decide) 103 (by decide),Bool.or_false] using h
