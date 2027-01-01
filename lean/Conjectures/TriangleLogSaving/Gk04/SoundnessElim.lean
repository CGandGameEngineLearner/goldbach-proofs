import Mathlib
import Conjectures.TriangleLogSaving.Gk04.Checker
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.BitmaskLemmas
import Conjectures.TriangleLogSaving.Gk04.Algebra
import Conjectures.TriangleLogSaving.Gk04.SoundnessCore
import Conjectures.TriangleLogSaving.Gk04.SoundnessBox

/-!
# Leaf & Forward Certificate Soundness for GK04 (`N = 1024`)

Proves soundness of:
- `ExactP`, `finsetOfMask`, `checkInT`, `eMask`
- `evalDual`, `evalDualClass`, `allActiveClasses`, `filterDepClasses`
- `checkElimSteps` (unified over `S = ⊥` for `recoverGK` and `S = zSubgroup` for `saturateGK`)
- `checkVecKer` (`modP = 0` and `modP ∈ {2, 3, 5}`)
- `checkLinIndep` (`ZMod p` pigeonhole for `¬ saturateGK`, `ℝ` `finrank` for `k ≤ F.card`)
- `checkBinaryKer` & `checkLpDual` (`¬ isLossGK`)
- `checkExtraCert`, `checkLossCert`, and `checkLeafCert`
-/

namespace Gk04

open Classical

noncomputable section

/-! ## Section 1: Exact Mask Correspondence (`ExactP`, `checkInT`, `eMask`) -/

/-- Exact correspondence between a set `P` and its 121-bit half-coordinate mask `pMask`. -/
structure ExactP (P : Finset ℕ) (pMask : Nat) : Prop where
  le_all : pMask ≤ maskAll
  sub_U : P ⊆ UGK
  bit_iff : ∀ x ≤ 120, testBit pMask x = true ↔ x ∈ halfSet P

def finsetOfMask (m : Nat) : Finset ℕ :=
  (bitsOfFast m).toFinset.image fromHalf

lemma mem_finsetOfMask_iff {m : Nat} (hm : m ≤ maskAll) {y : ℕ} :
    y ∈ finsetOfMask m ↔ ∃ x ≤ 120, testBit m x = true ∧ fromHalf x = y := by
  unfold finsetOfMask
  simp only [Finset.mem_image, List.mem_toFinset, mem_bitsOfFast_iff hm]
  constructor
  · rintro ⟨x, ⟨hx, ht⟩, rfl⟩; exact ⟨x, hx, ht, rfl⟩
  · rintro ⟨x, hx, ht, rfl⟩; exact ⟨x, ⟨hx, ht⟩, rfl⟩

lemma finsetOfMask_subset_UGK {m : Nat} (hm : m ≤ maskAll)
    (hU : ∀ x ≤ 120, testBit m x = true → testBit maskU x = true) :
    finsetOfMask m ⊆ UGK := by
  intro y hy
  obtain ⟨x, hx, ht, rfl⟩ := (mem_finsetOfMask_iff hm).mp hy
  exact mem_UGK_iff.mpr ⟨x, hx, rfl, hU x hx ht⟩

lemma exactP_finsetOfMask {m : Nat} (hm : m ≤ maskAll)
    (hU : ∀ x ≤ 120, testBit m x = true → testBit maskU x = true) :
    ExactP (finsetOfMask m) m := by
  have hsub := finsetOfMask_subset_UGK hm hU
  refine ⟨hm, hsub, fun x hx => ?_⟩
  rw [mem_halfSet_iff hsub, mem_finsetOfMask_iff hm]
  constructor
  · intro ht; exact ⟨x, hx, ht, rfl⟩
  · rintro ⟨x', _, ht', heq⟩; rw [fromHalf_injective heq] at ht'; exact ht'

lemma exactP_eq_finsetOfMask {P : Finset ℕ} {pMask : Nat} (hPU : P ⊆ UGK)
    (hE : ExactP P pMask) : P = finsetOfMask pMask := by
  ext y
  rw [mem_finsetOfMask_iff hE.le_all]
  constructor
  · intro hy
    obtain ⟨x, hx, rfl, _⟩ := mem_UGK_iff.mp (hPU hy)
    exact ⟨x, hx, (hE.bit_iff x hx).mpr ((mem_halfSet_iff hPU).mpr hy), rfl⟩
  · rintro ⟨x, hx, ht, rfl⟩
    exact (mem_halfSet_iff hPU).mp ((hE.bit_iff x hx).mp ht)

lemma testBit_eMask_iff {P : Finset ℕ} {s hs : ℤ} {pMask : Nat}
    (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs) (hEP : ExactP P pMask)
    {x : Nat} (hx : x ≤ 120) :
    testBit (maskSub maskUA (Nat.lor pMask (shiftMask pMask hs))) x = true ↔
      fromHalf x ∈ EGK P s := by
  have hPU : P ⊆ UGK := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have hsI : s ∈ Finset.Icc (-255 : ℤ) 255 := (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2
  rw [testBit_maskSub hx, Bool.and_eq_true, Bool.not_eq_true', testBit_lor, Bool.or_eq_false_iff]
  unfold EGK
  rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union]
  push Not
  have hUA : testBit maskUA x = true ↔ fromHalf x ∈ UGK ∧ fromHalf x ∉ AGK := by
    constructor
    · intro h
      have := mem_UGK_sdiff_AGK_iff.mpr ⟨x, hx, rfl, h⟩
      exact this
    · intro h
      obtain ⟨x', _, hx', hbit⟩ := mem_UGK_sdiff_AGK_iff.mp h
      rwa [fromHalf_injective hx']
  have hP : testBit pMask x = false ↔ fromHalf x ∉ P := by
    rw [Bool.eq_false_iff, not_iff_not, hEP.bit_iff x hx, mem_halfSet_iff hPU]
  have hQ : testBit (shiftMask pMask hs) x = false ↔ fromHalf x ∉ QGK P s := by
    rw [Bool.eq_false_iff, not_iff_not, testBit_shiftMask_iff hEP.le_all hx]
    constructor
    · rintro ⟨j, hj, hxj, htj⟩
      have hpP : fromHalf j ∈ P := (mem_halfSet_iff hPU).mp ((hEP.bit_iff j hj).mp htj)
      have hcast := toNat_add_s_eq (hPU hpP) hsI
      have hqEq : ((fromHalf j : ℤ) + s).toNat = fromHalf x := by unfold fromHalf at hcast ⊢; omega
      rw [QGK_eq_image, ← hqEq]
      exact Finset.mem_image_of_mem _ hpP
    · intro hq
      rw [QGK_eq_image] at hq
      obtain ⟨p, hpP, hpEq⟩ := Finset.mem_image.mp hq
      obtain ⟨j, hj, rfl, _⟩ := mem_UGK_iff.mp (hPU hpP)
      have hcast := toNat_add_s_eq (hPU hpP) hsI
      have hxj : (x : ℤ) = (j : ℤ) + hs := by unfold fromHalf at hpEq hcast; omega
      exact ⟨j, hj, hxj, (hEP.bit_iff j hj).mpr ((mem_halfSet_iff hPU).mpr hpP)⟩
  rw [hUA, hP, hQ]
  exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, ⟨⟨h2, h3⟩, h4⟩⟩, fun ⟨h1, ⟨⟨h2, h3⟩, h4⟩⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩

lemma checkInT_sound {hs : Int} {pMask : Nat}
    (h : checkInT hs pMask = true) :
    let P := finsetOfMask pMask
    let s : ℤ := 2 * hs
    pMask ≤ maskAll ∧ (P, s) ∈ TGK ∧ ExactP P pMask := by
  unfold checkInT at h
  dsimp only at h
  set gxMask := Nat.land maskU (shiftMask maskUA (-hs))
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hne, hge⟩, hle⟩, hp_le⟩, ⟨hsubGx, hA⟩, hdisj⟩ := h
  have hsub := (maskSub_eq_zero_iff hp_le).mp (beq_iff_eq.mpr hsubGx)
  have hU : ∀ x ≤ 120, testBit pMask x = true → testBit maskU x = true := fun x hx ht => by
    have := hsub x hx ht
    rw [testBit_land, Bool.and_eq_true] at this
    exact this.1
  have hQbit : ∀ x ≤ 120, testBit pMask x = true →
      ∃ j : ℕ, j ≤ 120 ∧ (j : ℤ) = (x : ℤ) + hs ∧ testBit maskUA j = true := fun x hx ht => by
    have := hsub x hx ht
    rw [testBit_land, Bool.and_eq_true, testBit_shiftMask_iff maskUA_le hx] at this
    obtain ⟨j, hj, hxj, htj⟩ := this.2
    exact ⟨j, hj, by omega, htj⟩
  set P := finsetOfMask pMask
  set s : ℤ := 2 * hs
  have hPU : P ⊆ UGK := finsetOfMask_subset_UGK hp_le hU
  have hEP : ExactP P pMask := exactP_finsetOfMask hp_le hU
  have hsI : s ∈ Finset.Icc (-255 : ℤ) 255 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hPA : (P ∩ AGK).Nonempty := by
    have hne0 : (Nat.land pMask maskA == 0) = false := beq_false_of_ne hA
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hz : (Nat.land pMask maskA == 0) = true :=
      (land_eq_zero_iff hp_le maskA_le).mpr fun x hx ⟨htp, hta⟩ => by
        have hxP : fromHalf x ∈ P := (mem_finsetOfMask_iff hp_le).mpr ⟨x, hx, htp, rfl⟩
        have hxA : fromHalf x ∈ AGK := (mem_AGK_inter_UGK_iff.mpr ⟨x, hx, rfl, hta⟩).1
        have : fromHalf x ∈ (∅ : Finset ℕ) := hemp ▸ Finset.mem_inter.mpr ⟨hxP, hxA⟩
        exact Finset.notMem_empty _ this
    rw [hz] at hne0; cases hne0
  have hQU_A : ∀ q ∈ QGK P s, q ∈ UGK ∧ q ∉ AGK := fun q hq => by
    rw [QGK_eq_image] at hq
    obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨x, hx, htp, rfl⟩ := (mem_finsetOfMask_iff hp_le).mp hpP
    obtain ⟨j, hj, hj_eq, htj⟩ := hQbit x hx htp
    have hcast := toNat_add_s_eq (hPU hpP) hsI
    have heq : ((fromHalf x : ℤ) + s).toNat = fromHalf j := by unfold fromHalf at hcast ⊢; omega
    rw [heq]
    exact mem_UGK_sdiff_AGK_iff.mpr ⟨j, hj, rfl, htj⟩
  have hDisjPQ : Disjoint P (QGK P s) := by
    rw [Finset.disjoint_left]
    intro p hpP hpQ
    obtain ⟨x, hx, htp, rfl⟩ := (mem_finsetOfMask_iff hp_le).mp hpP
    rw [QGK_eq_image] at hpQ
    obtain ⟨p', hp'P, hp'Eq⟩ := Finset.mem_image.mp hpQ
    obtain ⟨j, hj, htj, rfl⟩ := (mem_finsetOfMask_iff hp_le).mp hp'P
    have hcast := toNat_add_s_eq (hPU hp'P) hsI
    have hxj : (x : ℤ) = (j : ℤ) + hs := by unfold fromHalf at hp'Eq hcast; omega
    have hsh : testBit (shiftMask pMask hs) x = true :=
      (testBit_shiftMask_iff hp_le hx).mpr ⟨j, hj, hxj, htj⟩
    exact (land_eq_zero_iff hp_le (shiftMask_le_maskAll hp_le hs)).mp (beq_iff_eq.mpr hdisj) x hx ⟨htp, hsh⟩
  refine ⟨hp_le, ?_, hEP⟩
  unfold TGK
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
  exact ⟨⟨hPU, hsI⟩, by omega, hPA, (fun q hq => (hQU_A q hq).1), hDisjPQ,
    Finset.disjoint_left.mpr fun q hq => (hQU_A q hq).2⟩

/-! ## Section 2: `evalDual`, `evalDualClass`, `allActiveClasses`, and `checkElimSteps` -/

private lemma evalDualAux_add (hs : Int) (pMask hx : Nat) (cs : List (Int × Int)) (a b : Int) :
    evalDualAux hs pMask hx cs (a + b) = a + evalDualAux hs pMask hx cs b := by
  induction cs generalizing b with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨hr, c⟩
    unfold evalDualAux
    dsimp only
    rw [add_assoc, ih]

private lemma evalDual_cons (hs : Int) (pMask hx : Nat) (hr c : Int) (rest : List (Int × Int)) :
    evalDual hs pMask ((hr, c) :: rest) hx =
      c * ((if (hx : Int) - hr ≥ 0 && (hx : Int) - hr ≤ 120 && testBit pMask ((hx : Int) - hr).toNat then 1 else 0) -
           (if hr + (hx : Int) - hs ≥ 0 && hr + (hx : Int) - hs ≤ 120 && testBit pMask (hr + (hx : Int) - hs).toNat then 1 else 0)) +
      evalDual hs pMask rest hx := by
  unfold evalDual
  rw [evalDualAux]
  rw [zero_add, ← add_zero (c * _), evalDualAux_add, add_zero]

lemma evalDual_sum_eq {P : Finset ℕ} {s hs : ℤ} {pMask : Nat}
    (hEP : ExactP P pMask) (w : ℕ → ℝ) (cs : List (Int × Int)) :
    ∑ x ∈ Finset.range 121, (evalDual hs pMask cs x : ℝ) * hwFn P s w (x : ℤ) =
      (cs.map fun p => (p.2 : ℝ) * halfH P s hs w p.1).sum := by
  have hsingle : ∀ hr : ℤ,
      ∑ x ∈ Finset.range 121,
        (((if (x : Int) - hr ≥ 0 && (x : Int) - hr ≤ 120 && testBit pMask ((x : Int) - hr).toNat then (1 : Int) else 0) -
          (if hr + (x : Int) - hs ≥ 0 && hr + (x : Int) - hs ≤ 120 && testBit pMask (hr + (x : Int) - hs).toNat then (1 : Int) else 0) : Int) : ℝ) *
        hwFn P s w (x : ℤ) = halfH P s hs w hr := by
    intro hr
    have hshiftSum : ∀ sh : ℤ,
        ∑ x ∈ Finset.range 121,
          (if (x : Int) - sh ≥ 0 && (x : Int) - sh ≤ 120 && testBit pMask ((x : Int) - sh).toNat then hwFn P s w (x : ℤ) else 0) =
          ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + sh) := by
      intro sh
      rw [← Finset.sum_filter]
      have hsplit : ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + sh) =
          ∑ hp ∈ (halfSet P).filter (fun hp : ℕ => 0 ≤ (hp : ℤ) + sh ∧ (hp : ℤ) + sh ≤ 120),
            hwFn P s w ((hp : ℤ) + sh) := by
        rw [← Finset.sum_filter_add_sum_filter_not (halfSet P) (fun hp : ℕ => 0 ≤ (hp : ℤ) + sh ∧ (hp : ℤ) + sh ≤ 120)]
        have h0 : ∑ hp ∈ (halfSet P).filter (fun hp : ℕ => ¬ (0 ≤ (hp : ℤ) + sh ∧ (hp : ℤ) + sh ≤ 120)),
            hwFn P s w ((hp : ℤ) + sh) = 0 :=
          Finset.sum_eq_zero fun hp hpm => hwFn_zero_of_outside (by have := (Finset.mem_filter.mp hpm).2; omega)
        rw [h0, add_zero]
      rw [hsplit]
      symm
      refine Finset.sum_nbij (fun hp : ℕ => ((hp : ℤ) + sh).toNat) ?_ ?_ ?_ ?_
      · intro hp hpm
        simp only [Finset.mem_filter] at hpm ⊢
        obtain ⟨hpP, hlo, hhi⟩ := hpm
        have hp120 : hp ≤ 120 := halfSet_le_120 hEP.sub_U hpP
        have hsub_eq : (((hp : ℤ) + sh).toNat : ℤ) - sh = (hp : ℤ) := by omega
        refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
        rw [hsub_eq, Int.toNat_natCast]
        exact ⟨⟨by omega, by omega⟩, (hEP.bit_iff hp hp120).mpr hpP⟩
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
        dsimp only at hab; omega
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at hx
        obtain ⟨hxR, ⟨hlo, hhi⟩, htb⟩ := hx
        refine ⟨((x : ℤ) - sh).toNat, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_filter]
        exact ⟨(hEP.bit_iff _ (by omega)).mp htb, by omega, by omega⟩
      · intro hp hpm
        have h := (Finset.mem_filter.mp hpm).2
        congr 1; omega
    have hL := hshiftSum hr
    have hR := hshiftSum (hs - hr)
    have hR' : ∑ x ∈ Finset.range 121,
        (if hr + (x : Int) - hs ≥ 0 && hr + (x : Int) - hs ≤ 120 && testBit pMask (hr + (x : Int) - hs).toNat
          then hwFn P s w (x : ℤ) else 0) =
        ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + hs - hr) := by
      have hR_eq : ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + (hs - hr)) =
          ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + hs - hr) :=
        Finset.sum_congr rfl fun hp _ => congrArg (hwFn P s w) (by ring)
      rw [← hR_eq, ← hR]
      refine Finset.sum_congr rfl fun x _ => ?_
      have heq : (x : Int) - (hs - hr) = hr + (x : Int) - hs := by ring
      rw [heq]
    unfold halfH
    rw [← hL, ← hR', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hbc : ∀ (b1 b2 : Bool) (r : ℝ),
        (((if b1 = true then (1 : Int) else 0) - (if b2 = true then (1 : Int) else 0) : Int) : ℝ) * r =
        (if b1 = true then r else 0) - (if b2 = true then r else 0) := by
      intro b1 b2 r; cases b1 <;> cases b2 <;> simp
    exact hbc _ _ _
  induction cs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    refine Finset.sum_eq_zero fun x _ => by simp [evalDual, evalDualAux]
  | cons p rest ih =>
    rcases p with ⟨hr, c⟩
    simp only [List.map_cons, List.sum_cons, ← ih, ← hsingle hr]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [evalDual_cons]
    push_cast; ring

lemma evalDual_sum_mem {P : Finset ℕ} {s hs : ℤ} {pMask : Nat} {S : AddSubgroup ℝ}
    (hEP : ExactP P pMask) {w : ℕ → ℝ} (hH : ∀ hr : ℤ, halfH P s hs w hr ∈ S) (cs : List (Int × Int)) :
    ∑ x ∈ Finset.range 121, (evalDual hs pMask cs x : ℝ) * hwFn P s w (x : ℤ) ∈ S := by
  rw [evalDual_sum_eq hEP w cs]
  have hlist : ∀ l : List (Int × Int), (l.map fun p => (p.2 : ℝ) * halfH P s hs w p.1).sum ∈ S := by
    intro l; induction l with
    | nil => exact S.zero_mem
    | cons p rs ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 : (p.2 : ℝ) * halfH P s hs w p.1 ∈ S := by
        simpa [zsmul_eq_mul] using S.zsmul_mem (hH p.1) p.2
      exact S.add_mem h1 ih
  exact hlist cs

private lemma foldl_add_init_int (f : Nat → Int) (l : List Nat) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a rs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

lemma foldl_bitsOfFast_eq_sum (f : Nat → Int) {m : Nat} (hm : m ≤ maskAll) :
    (((bitsOfFast m).foldl (fun acc x => acc + f x) (0 : Int) : Int) : ℝ) =
      ∑ x ∈ Finset.range 121, if testBit m x = true then (f x : ℝ) else 0 := by
  rw [foldl_add_init_int, zero_add]
  have hnd := nodup_bitsOfFast hm
  have hcast : (((bitsOfFast m).map f).sum : ℝ) = ((bitsOfFast m).map (fun x => (f x : ℝ))).sum := by
    induction bitsOfFast m with
    | nil => simp
    | cons a rs ih => simp [ih]
  rw [hcast, ← List.sum_toFinset _ hnd]
  have hset : (bitsOfFast m).toFinset = (Finset.range 121).filter (fun x => testBit m x = true) := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range, mem_bitsOfFast_iff hm]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
  rw [hset, Finset.sum_filter]

lemma evalDualClass_eq_sum (hs : Int) (pMask : Nat) (cs : List (Int × Int))
    {pC nC : Nat} (hpC : pC ≤ maskAll) (hnC : nC ≤ maskAll) :
    (evalDualClass hs pMask cs pC nC : ℝ) =
      (∑ x ∈ Finset.range 121, if testBit pC x = true then (evalDual hs pMask cs x : ℝ) else 0) -
      (∑ x ∈ Finset.range 121, if testBit nC x = true then (evalDual hs pMask cs x : ℝ) else 0) := by
  unfold evalDualClass
  push_cast
  rw [foldl_bitsOfFast_eq_sum _ hpC, foldl_bitsOfFast_eq_sum _ hnC]

lemma evalDualClass_witness_mem {P : Finset ℕ} {s hs : ℤ} {pMask : Nat} {S : AddSubgroup ℝ}
    {w : ℕ → ℝ} (cs : List (Int × Int)) {pC nC : Nat}
    (hpC : pC ≤ maskAll) (hnC : nC ≤ maskAll) (hdisj : Nat.land pC nC = 0)
    {t : ℝ}
    (hp_mem : ∀ x ≤ 120, testBit pC x = true → hwFn P s w (x : ℤ) - t ∈ S)
    (hn_mem : ∀ x ≤ 120, testBit nC x = true → hwFn P s w (x : ℤ) + t ∈ S) :
    (∑ x ∈ Finset.range 121,
      if testBit (Nat.lor pC nC) x = true then (evalDual hs pMask cs x : ℝ) * hwFn P s w (x : ℤ) else 0) -
    (evalDualClass hs pMask cs pC nC : ℝ) * t ∈ S := by
  rw [evalDualClass_eq_sum hs pMask cs hpC hnC, sub_mul, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine S.sum_mem fun x hx => ?_
  have hx' : x ≤ 120 := by have := Finset.mem_range.mp hx; omega
  have hno := (land_eq_zero_iff hpC hnC).mp (beq_iff_eq.mpr hdisj) x hx'
  rw [testBit_lor]
  cases hp : testBit pC x <;> cases hn : testBit nC x
  · simp [S.zero_mem]
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    have h1 := S.zsmul_mem (hn_mem x hx' hn) (evalDual hs pMask cs x)
    rw [zsmul_eq_mul] at h1
    convert h1 using 1; ring
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false]
    have h1 := S.zsmul_mem (hp_mem x hx' hp) (evalDual hs pMask cs x)
    rw [zsmul_eq_mul] at h1
    convert h1 using 1; ring
  · exfalso; exact hno ⟨hp, hn⟩

/-- Complete active-class partition invariant for `allActiveClasses rem mergedM classes`. -/
structure ActiveClsInv (P : Finset ℕ) (s : ℤ) (S : AddSubgroup ℝ) (w : ℕ → ℝ)
    (rem : Nat) (cls : List (Nat × Nat)) : Prop where
  rem_le : rem ≤ maskAll
  outside_mem : ∀ x ≤ 120, testBit rem x = false → hwFn P s w (x : ℤ) ∈ S
  cls_valid : ∀ c ∈ cls,
    c.1 ≤ maskAll ∧ c.2 ≤ maskAll ∧
    Nat.land c.1 c.2 = 0 ∧
    (∀ x ≤ 120, testBit (Nat.lor c.1 c.2) x = true → testBit rem x = true) ∧
    (∃ t : ℝ,
      (∀ x ≤ 120, testBit c.1 x = true → hwFn P s w (x : ℤ) - t ∈ S) ∧
      (∀ x ≤ 120, testBit c.2 x = true → hwFn P s w (x : ℤ) + t ∈ S))
  cls_disj : cls.Pairwise fun c1 c2 =>
    Nat.land (Nat.lor c1.1 c1.2) (Nat.lor c2.1 c2.2) = 0
  cls_cover : ∀ x ≤ 120, testBit rem x = true →
    ∃ c ∈ cls, testBit (Nat.lor c.1 c.2) x = true

lemma allActiveClasses_inv {P : Finset ℕ} {s : ℤ} {S : AddSubgroup ℝ} {w : ℕ → ℝ}
    {rem mergedM : Nat} {classes : List (Nat × Nat)}
    (hinv : ClassInv P s S w rem mergedM classes) :
    ActiveClsInv P s S w rem (allActiveClasses rem mergedM classes) := by
  set unm := maskSub rem mergedM
  have hunm_le : unm ≤ maskAll := maskSub_le_maskAll hinv.rem_le
  refine ⟨hinv.rem_le, hinv.outside_mem, ?_, ?_, ?_⟩
  · intro c hc
    unfold allActiveClasses at hc
    rw [List.mem_append] at hc
    rcases hc with h1 | h2
    · obtain ⟨hp, hn, hd, hsub, hwit⟩ := hinv.cls_valid c h1
      exact ⟨hp, hn, hd, (fun x hx ht => hinv.merged_sub x hx (hsub x hx ht)), hwit⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
      obtain ⟨hq120, hqbit⟩ := (mem_bitsOfFast_iff hunm_le).mp hq
      have hqrem : testBit rem q = true := ((Bool.and_eq_true _ _).mp (by rwa [← testBit_maskSub hq120])).1
      refine ⟨shiftLeft_one_le_maskAll hq120, Nat.zero_le _, by simp, ?_,
        ⟨hwFn P s w (q : ℤ), ?_, fun _ _ h => by simp [testBit_eq_nat] at h⟩⟩
      · intro x hx ht
        rw [testBit_lor, show testBit 0 x = false from by simp [testBit_eq_nat], Bool.or_false,
            testBit_shiftLeft_one_true] at ht
        subst ht; exact hqrem
      · intro x _ ht
        rw [testBit_shiftLeft_one_true] at ht
        subst ht; rw [sub_self]; exact S.zero_mem
  · unfold allActiveClasses
    rw [List.pairwise_append]
    refine ⟨hinv.cls_disj, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (nodup_bitsOfFast hunm_le).imp_of_mem fun {a} {b} ha hb hne => by
        obtain ⟨ha120, _⟩ := (mem_bitsOfFast_iff hunm_le).mp ha
        obtain ⟨hb120, _⟩ := (mem_bitsOfFast_iff hunm_le).mp hb
        exact beq_iff_eq.mp ((land_eq_zero_iff (lor_le_maskAll (shiftLeft_one_le_maskAll ha120) (Nat.zero_le _))
          (lor_le_maskAll (shiftLeft_one_le_maskAll hb120) (Nat.zero_le _))).mpr fun x _ ⟨h1, h2⟩ => by
            rw [testBit_lor, show testBit 0 x = false from by simp [testBit_eq_nat], Bool.or_false,
                testBit_shiftLeft_one_true] at h1 h2
            omega)
    · intro c1 hc1 c2 hc2
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc2
      obtain ⟨hq120, hqbit⟩ := (mem_bitsOfFast_iff hunm_le).mp hq
      have hqm : testBit mergedM q = false := by
        rw [testBit_maskSub hq120, Bool.and_eq_true, Bool.not_eq_true'] at hqbit; exact hqbit.2
      obtain ⟨hp1, hn1, _, hsub1, _⟩ := hinv.cls_valid c1 hc1
      exact beq_iff_eq.mp ((land_eq_zero_iff (lor_le_maskAll hp1 hn1)
        (lor_le_maskAll (shiftLeft_one_le_maskAll hq120) (Nat.zero_le _))).mpr fun x hx ⟨h1, h2⟩ => by
          rw [testBit_lor, show testBit 0 x = false from by simp [testBit_eq_nat], Bool.or_false,
              testBit_shiftLeft_one_true] at h2
          subst h2
          rw [hsub1 q hx h1] at hqm; cases hqm)
  · intro x hx htr
    cases hm : testBit mergedM x
    · refine ⟨(Nat.shiftLeft 1 x, 0), ?_, ?_⟩
      · unfold allActiveClasses; rw [List.mem_append]; right
        refine List.mem_map.mpr ⟨x, (mem_bitsOfFast_iff hunm_le).mpr ⟨hx, ?_⟩, rfl⟩
        rw [testBit_maskSub hx, htr, hm]; rfl
      · rw [testBit_lor, testBit_shiftLeft_one_true.mpr rfl]; rfl
    · obtain ⟨c, hc, htc⟩ := hinv.cls_cover x hx hm
      exact ⟨c, List.mem_append_left _ hc, htc⟩

lemma activeCls_partition_sum {P : Finset ℕ} {s : ℤ} {S : AddSubgroup ℝ} {w : ℕ → ℝ}
    {rem : Nat} {cls : List (Nat × Nat)} (hact : ActiveClsInv P s S w rem cls) (f : ℕ → ℝ) :
    ∑ x ∈ Finset.range 121, (if testBit rem x = true then f x else 0) =
      (cls.map fun c =>
        ∑ x ∈ Finset.range 121, if testBit (Nat.lor c.1 c.2) x = true then f x else 0).sum := by
  have hpoint : ∀ x ≤ 120,
      (if testBit rem x = true then f x else 0) =
        (cls.map fun c => if testBit (Nat.lor c.1 c.2) x = true then f x else 0).sum := by
    intro x hx
    have haux : ∀ l : List (Nat × Nat),
        (∀ c ∈ l, c.1 ≤ maskAll ∧ c.2 ≤ maskAll) →
        l.Pairwise (fun c1 c2 => Nat.land (Nat.lor c1.1 c1.2) (Nat.lor c2.1 c2.2) = 0) →
        (l.map fun c => if testBit (Nat.lor c.1 c.2) x = true then f x else 0).sum =
          if ∃ c ∈ l, testBit (Nat.lor c.1 c.2) x = true then f x else 0 := by
      intro l; induction l with
      | nil => intro _ _; simp
      | cons c rs ih =>
        intro hle hpw
        rw [List.pairwise_cons] at hpw
        simp only [List.map_cons, List.sum_cons, ih (fun c' hc' => hle c' (List.mem_cons_of_mem _ hc')) hpw.2]
        by_cases hc : testBit (Nat.lor c.1 c.2) x = true
        · have hno : ¬ ∃ c' ∈ rs, testBit (Nat.lor c'.1 c'.2) x = true := by
            rintro ⟨c', hc', ht'⟩
            have h1 := hle c List.mem_cons_self
            have h2 := hle c' (List.mem_cons_of_mem _ hc')
            exact (land_eq_zero_iff (lor_le_maskAll h1.1 h1.2) (lor_le_maskAll h2.1 h2.2)).mp
              (beq_iff_eq.mpr (hpw.1 c' hc')) x hx ⟨hc, ht'⟩
          have hex : ∃ c' ∈ c :: rs, testBit (Nat.lor c'.1 c'.2) x = true := ⟨c, List.mem_cons_self, hc⟩
          simp only [hc, hno, hex, ↓reduceIte, add_zero]
        · have hiff : (∃ c' ∈ c :: rs, testBit (Nat.lor c'.1 c'.2) x = true) ↔
              (∃ c' ∈ rs, testBit (Nat.lor c'.1 c'.2) x = true) := by
            constructor
            · rintro ⟨c', hc', ht'⟩
              rcases List.mem_cons.mp hc' with rfl | hmem
              · exact absurd ht' hc
              · exact ⟨c', hmem, ht'⟩
            · rintro ⟨c', hc', ht'⟩; exact ⟨c', List.mem_cons_of_mem _ hc', ht'⟩
          simp only [hc, hiff, Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [haux cls (fun c hc => let v := hact.cls_valid c hc; ⟨v.1, v.2.1⟩) hact.cls_disj]
    have hiff : testBit rem x = true ↔ ∃ c ∈ cls, testBit (Nat.lor c.1 c.2) x = true := by
      constructor
      · exact hact.cls_cover x hx
      · rintro ⟨c, hc, ht⟩; exact (hact.cls_valid c hc).2.2.2.1 x hx ht
    simp [hiff]
  have hswap : ∀ l : List (Nat × Nat),
      (l.map fun c => ∑ x ∈ Finset.range 121, if testBit (Nat.lor c.1 c.2) x = true then f x else 0).sum =
      ∑ x ∈ Finset.range 121, (l.map fun c => if testBit (Nat.lor c.1 c.2) x = true then f x else 0).sum := by
    intro l; induction l with
    | nil => simp
    | cons c rs ih =>
      simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
  rw [hswap]
  refine Finset.sum_congr rfl fun x hx => hpoint x (by have := Finset.mem_range.mp hx; omega)

lemma activeCls_evalDual_mem {P : Finset ℕ} {s hs : ℤ} {pMask : Nat} {S : AddSubgroup ℝ}
    {w : ℕ → ℝ} {rem : Nat} {cls : List (Nat × Nat)}
    (hEP : ExactP P pMask) (hH : ∀ hr : ℤ, halfH P s hs w hr ∈ S)
    (hact : ActiveClsInv P s S w rem cls) (tOf : (Nat × Nat) → ℝ)
    (htOf : ∀ c ∈ cls,
      (∀ x ≤ 120, testBit c.1 x = true → hwFn P s w (x : ℤ) - tOf c ∈ S) ∧
      (∀ x ≤ 120, testBit c.2 x = true → hwFn P s w (x : ℤ) + tOf c ∈ S))
    (cs : List (Int × Int)) :
    (cls.map fun c => (evalDualClass hs pMask cs c.1 c.2 : ℝ) * tOf c).sum ∈ S := by
  have hall := evalDual_sum_mem hEP hH cs
  have hout : ∑ x ∈ Finset.range 121,
      (if testBit rem x = false then (evalDual hs pMask cs x : ℝ) * hwFn P s w (x : ℤ) else 0) ∈ S :=
    S.sum_mem fun x hx => by
      split_ifs with hf
      · simpa [zsmul_eq_mul] using S.zsmul_mem (hact.outside_mem x (by have := Finset.mem_range.mp hx; omega) hf)
          (evalDual hs pMask cs x)
      · exact S.zero_mem
  have hrem_mem : ∑ x ∈ Finset.range 121,
      (if testBit rem x = true then (evalDual hs pMask cs x : ℝ) * hwFn P s w (x : ℤ) else 0) ∈ S := by
    have hsplit : ∑ x ∈ Finset.range 121, (evalDual hs pMask cs x : ℝ) * hwFn P s w (x : ℤ) =
        (∑ x ∈ Finset.range 121,
          if testBit rem x = true then (evalDual hs pMask cs x : ℝ) * hwFn P s w (x : ℤ) else 0) +
        (∑ x ∈ Finset.range 121,
          if testBit rem x = false then (evalDual hs pMask cs x : ℝ) * hwFn P s w (x : ℤ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by cases testBit rem x <;> simp
    have hsub := S.sub_mem hall hout
    rw [hsplit, add_sub_cancel_right] at hsub
    exact hsub
  rw [activeCls_partition_sum hact] at hrem_mem
  have hdiff : ∀ l : List (Nat × Nat), (∀ c ∈ l, c ∈ cls) →
      (l.map fun c => ∑ x ∈ Finset.range 121,
        if testBit (Nat.lor c.1 c.2) x = true then (evalDual hs pMask cs x : ℝ) * hwFn P s w (x : ℤ) else 0).sum -
      (l.map fun c => (evalDualClass hs pMask cs c.1 c.2 : ℝ) * tOf c).sum ∈ S := by
    intro l; induction l with
    | nil => intro _; simp [S.zero_mem]
    | cons c rs ih =>
      intro hl
      have hc := hl c List.mem_cons_self
      obtain ⟨hpC, hnC, hdisj, _, _⟩ := hact.cls_valid c hc
      obtain ⟨hpm, hnm⟩ := htOf c hc
      have hhead := evalDualClass_witness_mem (P := P) (s := s) (hs := hs) (pMask := pMask)
        cs hpC hnC hdisj hpm hnm
      have htail := ih fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')
      simp only [List.map_cons, List.sum_cons]
      have hcomb := S.add_mem hhead htail
      convert hcomb using 1; ring
  have hd := hdiff cls (fun _ h => h)
  have hfin := S.sub_mem hrem_mem hd
  simpa only [sub_sub_cancel] using hfin

lemma checkElimSteps_sound {P : Finset ℕ} {s hs : ℤ} {pMask : Nat} {S : AddSubgroup ℝ}
    {w : ℕ → ℝ} {rem : Nat} {cls : List (Nat × Nat)}
    (hEP : ExactP P pMask) (hH : ∀ hr : ℤ, halfH P s hs w hr ∈ S)
    (hact : ActiveClsInv P s S w rem cls) (tOf : (Nat × Nat) → ℝ)
    (htOf : ∀ c ∈ cls,
      (∀ x ≤ 120, testBit c.1 x = true → hwFn P s w (x : ℤ) - tOf c ∈ S) ∧
      (∀ x ≤ 120, testBit c.2 x = true → hwFn P s w (x : ℤ) + tOf c ∈ S))
    {unitOnly : Bool} (hMode : (unitOnly = false ∧ S = ⊥) ∨ (unitOnly = true ∧ S = zSubgroup))
    {depCls : List (Nat × Nat)} {elim : List (Nat × List (Int × Int))}
    (hdep_sub : ∀ c ∈ depCls, c ∈ cls)
    (hdep_pw : depCls.Pairwise fun c1 c2 => Nat.land (Nat.lor c1.1 c1.2) (Nat.lor c2.1 c2.2) = 0)
    (hout_S : ∀ c ∈ cls, c ∉ depCls → tOf c ∈ S)
    (helim : checkElimSteps hs pMask unitOnly depCls elim = true) :
    ∀ c ∈ cls, tOf c ∈ S := by
  induction elim generalizing depCls with
  | nil =>
    cases depCls with
    | nil => intro c hc; exact hout_S c hc (by simp)
    | cons _ _ => simp [checkElimSteps] at helim
  | cons step rest ih =>
    rcases step with ⟨pivBit, cs⟩
    rw [checkElimSteps] at helim
    dsimp only at helim
    set hasBit : Nat × Nat → Bool := fun p => testBit (Nat.lor p.1 p.2) pivBit
    cases hfind : depCls.find? hasBit with
    | none => rw [hfind] at helim; cases helim
    | some piv =>
      rcases piv with ⟨pPiv, nPiv⟩
      rw [hfind] at helim; dsimp only at helim
      set cPiv := evalDualClass hs pMask cs pPiv nPiv
      set pivOk := if unitOnly then (cPiv == 1 || cPiv == -1) else (cPiv != 0)
      cases hok : pivOk
      · simp only [hok, Bool.not_false, ↓reduceIte] at helim; cases helim
      · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at helim
        obtain ⟨hothers0, hrest⟩ := helim
        have hpiv_mem_dep : (pPiv, nPiv) ∈ depCls := List.mem_of_find?_eq_some hfind
        have hpiv_bit : testBit (Nat.lor pPiv nPiv) pivBit = true := by
          simpa [hasBit] using List.find?_some hfind
        have hpiv_mem_cls : (pPiv, nPiv) ∈ cls := hdep_sub _ hpiv_mem_dep
        have hpiv_le : Nat.lor pPiv nPiv ≤ maskAll :=
          lor_le_maskAll (hact.cls_valid _ hpiv_mem_cls).1 (hact.cls_valid _ hpiv_mem_cls).2.1
        have hpivBit_le : pivBit ≤ 120 := by
          have h1 : 2 ^ pivBit ≤ Nat.lor pPiv nPiv := Nat.ge_two_pow_of_testBit (by rwa [← testBit_eq_nat])
          have h2 : 2 ^ pivBit < 2 ^ 121 := lt_of_le_of_lt (le_trans h1 hpiv_le) (by unfold maskAll; norm_num)
          have h3 : pivBit < 121 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
          omega
        -- Every OTHER element `c ∈ cls` with `hasBit c = true` must be `(pPiv, nPiv)` (by `cls_disj`!)
        have hsum_mem := activeCls_evalDual_mem hEP hH hact tOf htOf cs
        -- Split `cls` into the single term `(pPiv, nPiv)` + all remaining terms (all ∈ `S`)!
        have hother_term_S : ∀ c ∈ cls, c ≠ (pPiv, nPiv) →
            (evalDualClass hs pMask cs c.1 c.2 : ℝ) * tOf c ∈ S := by
          intro c hc hne
          by_cases hcd : c ∈ depCls
          · have hdisj_c : Nat.land (Nat.lor c.1 c.2) (Nat.lor pPiv nPiv) = 0 := by
              have hpw := List.pairwise_iff_getElem.mp hact.cls_disj
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
              obtain ⟨j, hj, hpiv_eq⟩ := List.getElem_of_mem hpiv_mem_cls
              have hij : i ≠ j := fun h => hne (by subst h; exact hpiv_eq)
              rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
              · have h1 := hpw i j hi hj hlt; rw [hpiv_eq] at h1; exact h1
              · have hji := hpw j i hj hi hgt
                rw [hpiv_eq] at hji
                exact Nat.eq_of_testBit_eq fun k => by
                  rw [← testBit_eq_nat, ← testBit_eq_nat, testBit_land, Bool.and_comm, ← testBit_land, hji]
            have hnb : hasBit c = false := by
              cases hb : hasBit c
              · rfl
              · exfalso
                have hc_le := lor_le_maskAll (hact.cls_valid c hc).1 (hact.cls_valid c hc).2.1
                exact (land_eq_zero_iff hc_le hpiv_le).mp (beq_iff_eq.mpr hdisj_c) pivBit hpivBit_le ⟨hb, hpiv_bit⟩
            have hc_oth : c ∈ depCls.filter (fun p => !hasBit p) :=
              List.mem_filter.mpr ⟨hcd, by simp [hnb]⟩
            have h0 := beq_iff_eq.mp (List.all_eq_true.mp hothers0 c hc_oth)
            simp [h0, S.zero_mem]
          · simpa [zsmul_eq_mul] using S.zsmul_mem (hout_S c hc hcd) (evalDualClass hs pMask cs c.1 c.2)
        -- Extract `(cPiv : ℝ) * tOf (pPiv, nPiv) ∈ S` from `hsum_mem` (note `(pPiv, nPiv)` appears ONCE in `cls`!)
        have hpiv_unique_sum : ∀ l : List (Nat × Nat),
            (∀ c ∈ l, c.1 ≤ maskAll ∧ c.2 ≤ maskAll) →
            l.Pairwise (fun c1 c2 => Nat.land (Nat.lor c1.1 c1.2) (Nat.lor c2.1 c2.2) = 0) →
            (∀ c ∈ l, c ≠ (pPiv, nPiv) → (evalDualClass hs pMask cs c.1 c.2 : ℝ) * tOf c ∈ S) →
            ((pPiv, nPiv) ∈ l → (l.map fun c => (evalDualClass hs pMask cs c.1 c.2 : ℝ) * tOf c).sum -
              (cPiv : ℝ) * tOf (pPiv, nPiv) ∈ S) ∧
            ((pPiv, nPiv) ∉ l → (l.map fun c => (evalDualClass hs pMask cs c.1 c.2 : ℝ) * tOf c).sum ∈ S) := by
          intro l; induction l with
          | nil => intro _ _ _; exact ⟨(fun h => by cases h), (fun _ => S.zero_mem)⟩
          | cons a rs ih =>
            intro hle hpw hoth
            rw [List.pairwise_cons] at hpw
            obtain ⟨ihIn, ihOut⟩ := ih (fun c hc => hle c (List.mem_cons_of_mem _ hc)) hpw.2
              (fun c hc hne => hoth c (List.mem_cons_of_mem _ hc) hne)
            constructor
            · intro hmem
              by_cases ha : a = (pPiv, nPiv)
              · subst ha
                have hnot : (pPiv, nPiv) ∉ rs := fun hmr => by
                  have h0 := hpw.1 _ hmr
                  exact (land_eq_zero_iff hpiv_le hpiv_le).mp (beq_iff_eq.mpr h0) pivBit hpivBit_le ⟨hpiv_bit, hpiv_bit⟩
                dsimp only [cPiv]
                simp only [List.map_cons, List.sum_cons, add_sub_cancel_left]
                exact ihOut hnot
              · have hmr : (pPiv, nPiv) ∈ rs := (List.mem_cons.mp hmem).resolve_left (Ne.symm ha)
                simp only [List.map_cons, List.sum_cons, add_sub_assoc]
                exact S.add_mem (hoth a List.mem_cons_self ha) (ihIn hmr)
            · intro hnot
              have ha : a ≠ (pPiv, nPiv) := fun h => hnot (h ▸ List.mem_cons_self)
              have hnr : (pPiv, nPiv) ∉ rs := fun h => hnot (List.mem_cons_of_mem _ h)
              simp only [List.map_cons, List.sum_cons]
              exact S.add_mem (hoth a List.mem_cons_self ha) (ihOut hnr)
        have hremS := (hpiv_unique_sum cls (fun c hc => let v := hact.cls_valid c hc; ⟨v.1, v.2.1⟩)
          hact.cls_disj hother_term_S).1 hpiv_mem_cls
        have hcpiv_t_S : (cPiv : ℝ) * tOf (pPiv, nPiv) ∈ S := by
          have := S.sub_mem hsum_mem hremS
          simpa only [sub_sub_cancel] using this
        have hpiv_t_S : tOf (pPiv, nPiv) ∈ S := by
          rcases hMode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · dsimp only [pivOk] at hok
            simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hok
            rw [mem_bot_iff] at hcpiv_t_S ⊢
            have hcne : (cPiv : ℝ) ≠ 0 := by exact_mod_cast hok
            exact (mul_eq_zero.mp hcpiv_t_S).resolve_left hcne
          · dsimp only [pivOk] at hok
            simp only [↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hok
            rcases hok with h1 | hm1
            · rw [h1] at hcpiv_t_S; simpa using hcpiv_t_S
            · rw [hm1] at hcpiv_t_S
              have := zSubgroup.neg_mem hcpiv_t_S
              simpa using this
        refine ih (fun c hc => hdep_sub c (List.mem_filter.mp hc).1) (hdep_pw.filter _) ?_ hrest
        intro c hc hnot_filt
        by_cases hcd : c ∈ depCls
        · have hhb : hasBit c = true := by
            cases hb : hasBit c
            · exfalso; dsimp only [hasBit] at hb; exact hnot_filt (List.mem_filter.mpr ⟨hcd, by rw [hb]; rfl⟩)
            · rfl
          have heq : c = (pPiv, nPiv) := by
            by_contra hne
            have hpw := List.pairwise_iff_getElem.mp hact.cls_disj
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
            obtain ⟨j, hj, hpiv_eq⟩ := List.getElem_of_mem hpiv_mem_cls
            have hij : i ≠ j := fun h => hne (by subst h; exact hpiv_eq)
            have hdisj_c : Nat.land (Nat.lor cls[i].1 cls[i].2) (Nat.lor pPiv nPiv) = 0 := by
              rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
              · have h1 := hpw i j hi hj hlt; rw [hpiv_eq] at h1; exact h1
              · have hji := hpw j i hj hi hgt
                rw [hpiv_eq] at hji
                exact Nat.eq_of_testBit_eq fun k => by
                  rw [← testBit_eq_nat, ← testBit_eq_nat, testBit_land, Bool.and_comm, ← testBit_land, hji]
            have hc_le := lor_le_maskAll (hact.cls_valid _ hc).1 (hact.cls_valid _ hc).2.1
            exact (land_eq_zero_iff hc_le hpiv_le).mp (beq_iff_eq.mpr hdisj_c) pivBit hpivBit_le ⟨hhb, hpiv_bit⟩
          rw [heq]; exact hpiv_t_S
        · exact hout_S c hc hcd

lemma activeCls_all_in_S_of_elim {P : Finset ℕ} {s hs : ℤ} {pMask : Nat} {S : AddSubgroup ℝ}
    {w : ℕ → ℝ} {rem : Nat} {cls : List (Nat × Nat)}
    (_ht : (P, s) ∈ TGK) (hEP : ExactP P pMask) (hH : ∀ hr : ℤ, halfH P s hs w hr ∈ S)
    (hact : ActiveClsInv P s S w rem cls)
    {unitOnly : Bool} (hMode : (unitOnly = false ∧ S = ⊥) ∨ (unitOnly = true ∧ S = zSubgroup))
    {freeBits : List Nat} (hfree_le : ∀ f ∈ freeBits, f ≤ 120)
    (hfree_S : ∀ f ∈ freeBits, hwFn P s w (f : ℤ) ∈ S)
    {elim : List (Nat × List (Int × Int))}
    (helim : checkElimSteps hs pMask unitOnly (filterDepClasses cls freeBits) elim = true) :
    ∀ x ∈ EGK P s, w x ∈ S := by
  have hEU : EGK P s ⊆ UGK := Finset.sdiff_subset
  let tOf : (Nat × Nat) → ℝ := fun c =>
    if hc : c ∈ cls then (hact.cls_valid c hc).2.2.2.2.choose else 0
  have htOf : ∀ c ∈ cls,
      (∀ x ≤ 120, testBit c.1 x = true → hwFn P s w (x : ℤ) - tOf c ∈ S) ∧
      (∀ x ≤ 120, testBit c.2 x = true → hwFn P s w (x : ℤ) + tOf c ∈ S) := fun c hc => by
    dsimp only [tOf]; simp only [hc, ↓reduceDIte]; exact (hact.cls_valid c hc).2.2.2.2.choose_spec
  have hfree_cls : ∀ c ∈ cls, c ∉ filterDepClasses cls freeBits → tOf c ∈ S := by
    intro c hc hnot
    unfold filterDepClasses at hnot
    rw [List.mem_filter] at hnot
    push Not at hnot
    have hne0 : (Nat.land (Nat.lor c.1 c.2) (listToMask freeBits) == 0) = false :=
      Bool.eq_false_iff.mpr (hnot hc)
    have hfm_le : listToMask freeBits ≤ maskAll := listToMask_le_maskAll hfree_le
    have hc_le := lor_le_maskAll (hact.cls_valid c hc).1 (hact.cls_valid c hc).2.1
    have hex : ∃ x ≤ 120, testBit (Nat.lor c.1 c.2) x = true ∧ testBit (listToMask freeBits) x = true := by
      by_contra hno; push Not at hno
      have hz := (land_eq_zero_iff hc_le hfm_le).mpr fun x hx ⟨h1, h2⟩ => hno x hx h1 h2
      rw [hz] at hne0; cases hne0
    obtain ⟨f, hf120, hfc, hfm⟩ := hex
    have hf_mem : f ∈ freeBits := (testBit_listToMask_iff f).mp hfm
    have hfS := hfree_S f hf_mem
    rw [testBit_lor, Bool.or_eq_true] at hfc
    rcases hfc with hp | hn
    · have := S.sub_mem hfS ((htOf c hc).1 f hf120 hp)
      simpa only [sub_sub_cancel] using this
    · have := S.sub_mem ((htOf c hc).2 f hf120 hn) hfS
      simpa only [add_sub_cancel_left] using this
  have hall_t := checkElimSteps_sound hEP hH hact tOf htOf hMode
    (fun c hc => (List.mem_filter.mp hc).1) (hact.cls_disj.filter _) hfree_cls helim
  intro y hyE
  obtain ⟨x, hx120, rfl, _⟩ := mem_UGK_iff.mp (hEU hyE)
  have hwx : w (fromHalf x) = hwFn P s w (x : ℤ) := by rw [hwFn_eq_wExt]; simp [hyE]
  rw [hwx]
  cases htr : testBit rem x
  · exact hact.outside_mem x hx120 htr
  · obtain ⟨c, hc, htc⟩ := hact.cls_cover x hx120 htr
    rw [testBit_lor, Bool.or_eq_true] at htc
    rcases htc with hp | hn
    · have := S.add_mem ((htOf c hc).1 x hx120 hp) (hall_t c hc)
      simpa only [sub_add_cancel] using this
    · have := S.sub_mem ((htOf c hc).2 x hx120 hn) (hall_t c hc)
      simpa only [add_sub_cancel_right] using this

/-! ## Section 3: `checkVecKer` & `checkLinIndep` (`ℝ` and `ZMod p`) -/

def vecFn (P : Finset ℕ) (s : ℤ) (v : List (Nat × Int)) : ℕ → ℝ :=
  fun y => if y ∈ EGK P s then (evalVec v (((y - 263) / 2 : ℕ) : Int) : ℝ) else 0

lemma hwFn_vecFn {P : Finset ℕ} {s hs : ℤ} {pMask : Nat}
    (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs) (hEP : ExactP P pMask)
    {v : List (Nat × Int)}
    (hsupp : v.all (fun p => p.1 ≤ 120 && testBit (maskSub maskUA (Nat.lor pMask (shiftMask pMask hs))) p.1) = true)
    (z : ℤ) :
    hwFn P s (vecFn P s v) z = (evalVec v z : ℝ) := by
  by_cases hb : 0 ≤ z ∧ z ≤ 120
  · have hzeq : z = (z.toNat : ℤ) := by omega
    rw [hzeq, hwFn_eq_wExt]
    unfold vecFn evalVec
    have hcond : ((z.toNat : ℤ) < 0 || (z.toNat : ℤ) > 120) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast]
    have hdiv : (fromHalf z.toNat - 263) / 2 = z.toNat := by unfold fromHalf; omega
    cases hf : v.find? (fun p => p.1 == z.toNat) with
    | none => simp only [hdiv, hcond, Bool.false_eq_true, ↓reduceIte, hf, Int.cast_zero, ite_self]
    | some p =>
      rcases p with ⟨x, val⟩
      have hmem := List.mem_of_find?_eq_some hf
      have heqx : x = z.toNat := beq_iff_eq.mp (by simpa using List.find?_some hf)
      have hall := List.all_eq_true.mp hsupp (x, val) hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
      have hzE : fromHalf z.toNat ∈ EGK P s :=
        (testBit_eMask_iff ht hs_eq hEP (by omega)).mp (heqx ▸ hall.2)
      simp only [hzE, ↓reduceIte, hdiv, hcond, Bool.false_eq_true, hf]
  · rw [hwFn_zero_of_outside (by omega)]
    unfold evalVec
    have hcond : (z < 0 || z > 120) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    simp [hcond]

lemma isSortedKeys_nodup : ∀ v : List (Nat × Int),
    isSortedKeys v = true → (v.map Prod.fst).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | (a, _) :: (b, vb) :: rest, h => by
    unfold isSortedKeys at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := isSortedKeys_nodup ((b, vb) :: rest) h.2
    rw [List.map_cons, List.pairwise_cons] at ih ⊢
    refine ⟨?_, List.Pairwise.cons ih.1 ih.2⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hcr
    · exact h.1
    · exact lt_trans h.1 (ih.1 c hcr)

lemma find?_eq_some_of_sorted {v : List (Nat × Int)} (hsrt : (v.map Prod.fst).Pairwise (· < ·))
    {x : Nat} {val : Int} (hmem : (x, val) ∈ v) :
    v.find? (fun p => p.1 == x) = some (x, val) := by
  induction v with
  | nil => cases hmem
  | cons p rs ih =>
    rcases p with ⟨a, va⟩
    rw [List.map_cons, List.pairwise_cons] at hsrt
    unfold List.find?
    rcases List.mem_cons.mp hmem with h1 | h2
    · cases h1; simp
    · have hax : a < x := hsrt.1 x (List.mem_map.mpr ⟨(x, val), h2, rfl⟩)
      have hne : (a == x) = false := beq_false_of_ne (Nat.ne_of_lt hax)
      simp only [hne]
      exact ih hsrt.2 h2

lemma vecBounds_spec : ∀ (v : List (Nat × Int)) (lo0 hi0 : Nat),
    let r := v.foldl (fun (lo, hi) (x, _) => (min lo x, max hi x)) (lo0, hi0)
    r.1 ≤ lo0 ∧ hi0 ≤ r.2 ∧ ∀ p ∈ v, r.1 ≤ p.1 ∧ p.1 ≤ r.2
  | [], lo0, hi0 => ⟨le_rfl, le_rfl, fun _ h => by cases h⟩
  | (a, _) :: rs, lo0, hi0 => by
    have ih := vecBounds_spec rs (min lo0 a) (max hi0 a)
    dsimp only [List.foldl_cons] at ih ⊢
    refine ⟨le_trans ih.1 (min_le_left _ _), le_trans (le_max_left _ _) ih.2.1, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hpr
    · exact ⟨le_trans ih.1 (min_le_right _ _), le_trans (le_max_right _ _) ih.2.1⟩
    · exact ih.2.2 p hpr

private lemma checkVecRowFast_fold_eq {P : Finset ℕ} {s hs : ℤ} {pMask : Nat}
    (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs) (hEP : ExactP P pMask)
    {v : List (Nat × Int)} (hnodup : (v.map Prod.fst).Nodup)
    (hsupp : v.all (fun p => p.1 ≤ 120 && testBit (maskSub maskUA (Nat.lor pMask (shiftMask pMask hs))) p.1) = true)
    (hr : ℤ) :
    let accF : Int → Nat × Int → Int := fun acc p =>
      let p1 : Int := (p.1 : Int) - hr
      let a1 : Int := if p1 >= 0 && p1 <= 120 && testBit pMask p1.toNat then p.2 else 0
      let p2 : Int := hr + (p.1 : Int) - hs
      let a2 : Int := if p2 >= 0 && p2 <= 120 && testBit pMask p2.toNat then p.2 else 0
      acc + a1 - a2
    ((v.foldl accF 0 : Int) : ℝ) = halfH P s hs (vecFn P s v) hr := by
  intro accF
  have hfold_init : ∀ (l : List (Nat × Int)) (init : Int),
      l.foldl accF init = init + (l.map fun p => accF 0 p).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons p rs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      dsimp only [accF]; ring
  rw [hfold_init, zero_add]
  have heval := @evalDual_sum_eq P s hs pMask hEP (vecFn P s v) [(hr, 1)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, one_mul] at heval
  rw [← heval]
  have hcast : ∀ l : List (Nat × Int),
      (((l.map fun p => accF 0 p).sum : Int) : ℝ) = (l.map fun p => ((accF 0 p : Int) : ℝ)).sum := by
    intro l; induction l with
    | nil => simp
    | cons a rs ih => simp [ih]
  rw [hcast]
  set N121 : ℕ := 121
  have hkey_sum : ∀ l : List (Nat × Int), (l.map Prod.fst).Nodup →
      (∀ p ∈ l, p.1 ≤ 120) →
      (l.map fun p => ((accF 0 p : Int) : ℝ)).sum =
      ∑ x ∈ Finset.range N121,
        (evalDual hs pMask [(hr, 1)] x : ℝ) * (evalVec l (x : Int) : ℝ) := by
    intro l; induction l with
    | nil =>
      intro _ _; simp only [List.map_nil, List.sum_nil]
      symm; refine Finset.sum_eq_zero fun x _ => by simp [evalVec]
    | cons p rs ih =>
      rcases p with ⟨a, va⟩
      intro hnd hle
      rw [List.map_cons, List.nodup_cons] at hnd
      have ha120 : a ≤ 120 := hle (a, va) List.mem_cons_self
      have ha_mem : a ∈ Finset.range N121 := Finset.mem_range.mpr (by dsimp only [N121]; omega)
      rw [List.map_cons, List.sum_cons, ih hnd.2 (fun q hq => hle q (List.mem_cons_of_mem _ hq))]
      rw [← Finset.add_sum_erase _ _ ha_mem]
      have hrest : ∑ x ∈ (Finset.range N121).erase a,
          (evalDual hs pMask [(hr, 1)] x : ℝ) * (evalVec ((a, va) :: rs) (x : Int) : ℝ) =
          ∑ x ∈ (Finset.range N121).erase a,
          (evalDual hs pMask [(hr, 1)] x : ℝ) * (evalVec rs (x : Int) : ℝ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
        have hxR : x < 121 := Finset.mem_range.mp (Finset.mem_erase.mp hx).2
        have hev : evalVec ((a, va) :: rs) (x : Int) = evalVec rs (x : Int) := by
          unfold evalVec
          have hne : (a == x) = false := beq_false_of_ne (Ne.symm hxa)
          have hc : ((x : Int) < 0 || (x : Int) > 120) = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
          simp only [hc, Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast, List.find?_cons, hne]
        rw [hev]
      have ha_rs : evalVec rs (a : Int) = 0 := by
        unfold evalVec
        have hc : ((a : Int) < 0 || (a : Int) > 120) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [hc, Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast]
        cases hf : rs.find? (fun p => p.1 == a) with
        | none => rfl
        | some q =>
          exfalso; apply hnd.1
          have hq := List.mem_of_find?_eq_some hf
          have hqa : q.1 = a := beq_iff_eq.mp (by simpa using List.find?_some hf)
          exact List.mem_map.mpr ⟨q, hq, hqa⟩
      rw [← Finset.add_sum_erase _ _ ha_mem,
          ha_rs, Int.cast_zero, mul_zero, zero_add, hrest]
      refine congrArg (· + _) ?_
      have ha_head : evalVec ((a, va) :: rs) (a : Int) = va := by
        unfold evalVec
        have hc : ((a : Int) < 0 || (a : Int) > 120) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [hc, Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast, List.find?_cons, beq_self_eq_true]
      rw [ha_head, evalDual_cons]
      have h0 : evalDual hs pMask [] a = 0 := rfl
      rw [h0, add_zero]; dsimp only [accF]
      have hbc : ∀ (b1 b2 : Bool) (c : Int),
          ((0 + (if b1 = true then c else 0) - (if b2 = true then c else 0) : Int) : ℝ) =
          (((1 : Int) * ((if b1 = true then (1 : Int) else 0) - (if b2 = true then (1 : Int) else 0)) : Int) : ℝ) * (c : ℝ) := by
        intro b1 b2 c; cases b1 <;> cases b2 <;> simp
      exact hbc _ _ _
  rw [hkey_sum v hnodup (fun p hp => ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hsupp p hp)).1 |> of_decide_eq_true)]
  refine Finset.sum_congr rfl fun x _ => by rw [hwFn_vecFn ht hs_eq hEP hsupp]

/-- Soundness of `checkVecKer`: sparse key-sorted vector `v` lies in `ker(H)` (or `ker(H mod p)`). -/
lemma checkVecKer_sound {P : Finset ℕ} {s hs : ℤ} {pMask : Nat}
    (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs) (hEP : ExactP P pMask)
    {v : List (Nat × Int)} {modP : Int} (hck : checkVecKer hs pMask v modP = true) :
    (∀ x : Nat, evalVec v (x : Int) ≠ 0 → x ≤ 120 ∧ fromHalf x ∈ EGK P s) ∧
    (∀ hr : ℤ,
      (modP = 0 → halfH P s hs (vecFn P s v) hr = 0) ∧
      (modP > 0 → ∃ q : ℤ, halfH P s hs (vecFn P s v) hr = (modP : ℝ) * (q : ℝ))) := by
  unfold checkVecKer at hck
  dsimp only at hck
  rw [Bool.and_eq_true, Bool.and_eq_true] at hck
  obtain ⟨⟨hsrt, hsupp⟩, hker⟩ := hck
  have hnodup : (v.map Prod.fst).Nodup := (isSortedKeys_nodup v hsrt).imp fun h => ne_of_lt h
  have hsupp_E : ∀ x : Nat, evalVec v (x : Int) ≠ 0 → x ≤ 120 ∧ fromHalf x ∈ EGK P s := by
    intro x hne
    unfold evalVec at hne
    by_cases hx120 : x ≤ 120
    · have hc : ((x : Int) < 0 || (x : Int) > 120) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast] at hne
      cases hf : v.find? (fun p => p.1 == x) with
      | none => rw [hf] at hne; exact absurd rfl hne
      | some p =>
        have hmem := List.mem_of_find?_eq_some hf
        have hpeq : p.1 = x := beq_iff_eq.mp (by simpa using List.find?_some hf)
        have ha := List.all_eq_true.mp hsupp p hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
        exact ⟨hx120, (testBit_eMask_iff ht hs_eq hEP hx120).mp (hpeq ▸ ha.2)⟩
    · have hc : ((x : Int) < 0 || (x : Int) > 120) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      simp only [hc, ↓reduceIte] at hne
      exact absurd rfl hne
  refine ⟨hsupp_E, fun hr => ?_⟩
  have hrow_ok : ∀ hr' : ℤ, checkVecRowFast hs pMask v modP hr' = true →
      (modP = 0 → halfH P s hs (vecFn P s v) hr' = 0) ∧
      (modP > 0 → ∃ q : ℤ, halfH P s hs (vecFn P s v) hr' = (modP : ℝ) * (q : ℝ)) := by
    intro hr' hrow
    unfold checkVecRowFast at hrow
    dsimp only at hrow
    have hfold := checkVecRowFast_fold_eq ht hs_eq hEP hnodup hsupp hr'
    dsimp only at hfold
    rw [← hfold]
    constructor
    · intro hm0
      simp only [hm0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hrow
      rw [hrow, Int.cast_zero]
    · intro hmpos
      have hmne : (modP == 0) = false := beq_false_of_ne (by omega)
      simp only [hmne, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hrow
      have hdvd : modP ∣ v.foldl _ 0 := Int.dvd_of_emod_eq_zero hrow
      obtain ⟨q, hq⟩ := hdvd
      exact ⟨q, by rw [hq]; push_cast; rfl⟩
  have hzero_ok : halfH P s hs (vecFn P s v) hr = 0 →
      (modP = 0 → halfH P s hs (vecFn P s v) hr = 0) ∧
      (modP > 0 → ∃ q : ℤ, halfH P s hs (vecFn P s v) hr = (modP : ℝ) * (q : ℝ)) := fun h0 =>
    ⟨fun _ => h0, fun _ => ⟨0, by simp [h0]⟩⟩
  by_cases hemp : v.isEmpty = true ∨ pMask = 0
  · apply hzero_ok
    rcases hemp with hv0 | hp0
    · have hvnil : v = [] := List.isEmpty_iff.mp hv0
      unfold halfH
      have h0 : ∀ z : ℤ, hwFn P s (vecFn P s v) z = 0 := fun z => by
        rw [hwFn_vecFn ht hs_eq hEP hsupp, hvnil]; simp [evalVec]
      simp [h0]
    · have hP0 : halfSet P = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx
        have hx120 := halfSet_le_120 hEP.sub_U hx
        have htb := (hEP.bit_iff x hx120).mpr hx
        rw [hp0] at htb; simp [testBit_eq_nat] at htb
      simp [halfH, hP0]
  · push Not at hemp
    have hvne : v.isEmpty = false := Bool.eq_false_iff.mpr hemp.1
    have hpne : pMask ≠ 0 := hemp.2
    have hcond : (v.isEmpty || pMask == 0) = false := by
      simp [hvne, beq_false_of_ne hpne]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hker
    obtain ⟨hp0_le, hp0_bit, hp0_min⟩ := ctz121_spec hpne hEP.le_all
    obtain ⟨hp1_le, hp1_bit, hp1_max⟩ := msb121_spec hpne hEP.le_all
    set p0 := ctz121 pMask; set p1 := msb121 pMask
    have hp_bounds : ∀ hp ∈ halfSet P, p0 ≤ hp ∧ hp ≤ p1 := fun hp hpm => by
      have h120 : hp ≤ 120 := halfSet_le_120 hEP.sub_U hpm
      have htb := (hEP.bit_iff hp h120).mpr hpm
      constructor
      · by_contra hlt; push Not at hlt; rw [hp0_min hp hlt] at htb; cases htb
      · by_contra hgt; push Not at hgt; rw [hp1_max hp hgt] at htb; cases htb
    have hvb := vecBounds_spec v 120 0
    set vLo := (vecBounds v).1; set vHi := (vecBounds v).2
    have hv_out : ∀ z : ℤ, (z < (vLo : ℤ) ∨ (vHi : ℤ) < z) → hwFn P s (vecFn P s v) z = 0 := fun z hz => by
      rw [hwFn_vecFn ht hs_eq hEP hsupp]
      unfold evalVec
      split_ifs with hcond
      · rfl
      · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcond
        cases hf : v.find? (fun p => p.1 == z.toNat) with
        | none => rfl
        | some p =>
          exfalso
          have hmem := List.mem_of_find?_eq_some hf
          have hpeq : p.1 = z.toNat := beq_iff_eq.mp (by simpa using List.find?_some hf)
          have hbd : vLo ≤ p.1 ∧ p.1 ≤ vHi := hvb.2.2 p hmem
          omega
    have hv_bounds : vLo ≤ vHi ∧ vHi ≤ 120 := by
      cases hv : v with
      | nil => rw [hv] at hvne; cases hvne
      | cons q rs =>
        have hq := hvb.2.2 q (hv ▸ List.mem_cons_self)
        have hhi : ∀ l : List (Nat × Int), ∀ hi0 ≤ 120, (∀ p ∈ l, p.1 ≤ 120) →
            (l.foldl (fun (lo, hi) (x, _) => (min lo x, max hi x)) (120, hi0)).2 ≤ 120 := by
          intro l; induction l with
          | nil => intro hi0 hhi0 _; exact hhi0
          | cons a rs' ih' =>
            intro hi0 hhi0 hl
            have ha := hl a List.mem_cons_self
            have haux : ∀ (l' : List (Nat × Int)) (lo' hi' : Nat), hi' ≤ 120 → (∀ p ∈ l', p.1 ≤ 120) →
                (l'.foldl (fun (lo, hi) (x, _) => (min lo x, max hi x)) (lo', hi')).2 ≤ 120 := by
              intro l'; induction l' with
              | nil => intro _ hi' hhi' _; exact hhi'
              | cons b rs'' ih'' =>
                intro lo' hi' hhi' hl'
                exact ih'' _ _ (max_le hhi' (hl' b List.mem_cons_self)) (fun p hp => hl' p (List.mem_cons_of_mem _ hp))
            exact haux rs' _ _ (max_le hhi0 ha) (fun p hp => hl p (List.mem_cons_of_mem _ hp))
        have hvhi120 : vHi ≤ 120 := hhi v 0 (by omega) fun p hp =>
          of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hsupp p hp)).1
        exact ⟨le_trans hq.1 hq.2, hvhi120⟩
    have hcore : ∀ hr' : ℤ, (vLo : ℤ) - (p1 : ℤ) ≤ hr' → hr' ≤ (vHi : ℤ) - (p0 : ℤ) →
        checkVecRowFast hs pMask v modP hr' = true := fun hr' h1 h2 => by
      have hi_lt : (hr' - ((vLo : ℤ) - (p1 : ℤ))).toNat <
          (((vHi : ℤ) - (p0 : ℤ)) - ((vLo : ℤ) - (p1 : ℤ)) + 1).toNat := by omega
      have h256 : (hr' - ((vLo : ℤ) - (p1 : ℤ))).toNat < 2 ^ 8 := by omega
      have hres := allIntRangeTree_eq_true hker _ hi_lt h256
      have heq : ((vLo : ℤ) - (p1 : ℤ)) + ((hr' - ((vLo : ℤ) - (p1 : ℤ))).toNat : ℤ) = hr' := by omega
      rwa [heq] at hres
    by_cases h1 : (vLo : ℤ) - (p1 : ℤ) ≤ hr ∧ hr ≤ (vHi : ℤ) - (p0 : ℤ)
    · exact hrow_ok hr (hcore hr h1.1 h1.2)
    · by_cases h2 : (vLo : ℤ) - (p1 : ℤ) ≤ hs - hr ∧ hs - hr ≤ (vHi : ℤ) - (p0 : ℤ)
      · have hres := hrow_ok (hs - hr) (hcore (hs - hr) h2.1 h2.2)
        have hsym := @halfH_sym P s hs (vecFn P s v) (hs - hr)
        have hss : hs - (hs - hr) = hr := by ring
        rw [hss] at hsym
        constructor
        · intro hm0; rw [hres.1 hm0, neg_zero] at hsym; exact hsym
        · intro hmpos
          obtain ⟨q, hq⟩ := hres.2 hmpos
          rw [hq] at hsym
          exact ⟨-q, by rw [hsym]; push_cast; ring⟩
      · apply hzero_ok
        unfold halfH
        have hL0 : ∑ hp ∈ halfSet P, hwFn P s (vecFn P s v) ((hp : ℤ) + hr) = 0 :=
          Finset.sum_eq_zero fun hp hpm => hv_out _ (by have := hp_bounds hp hpm; omega)
        have hR0 : ∑ hp ∈ halfSet P, hwFn P s (vecFn P s v) ((hp : ℤ) + hs - hr) = 0 :=
          Finset.sum_eq_zero fun hp hpm => hv_out _ (by have := hp_bounds hp hpm; omega)
        rw [hL0, hR0, sub_self]

lemma checkLinIndep_spec : ∀ (modP : Int) (pivs : List Nat) (vecs : List (List (Nat × Int))),
    checkLinIndep modP pivs vecs = true →
    ∃ hlen : pivs.length = vecs.length,
    ∀ (i : Nat) (hi : i < pivs.length),
      let vi := vecs[i]'(hlen ▸ hi)
      let gi := pivs[i]
      (modP = 0 → evalVec vi (gi : Int) ≠ 0 ∧ ∀ (j : Nat) (hj : j < vecs.length), i < j → evalVec (vecs[j]) (gi : Int) = 0) ∧
      (modP ≠ 0 → evalVec vi (gi : Int) % modP ≠ 0 ∧ ∀ (j : Nat) (hj : j < vecs.length), i < j → evalVec (vecs[j]) (gi : Int) % modP = 0)
  | _, [], [], _ => ⟨rfl, fun _ hi => by cases hi⟩
  | _, [], _ :: _, h => by simp [checkLinIndep] at h
  | _, _ :: _, [], h => by simp [checkLinIndep] at h
  | modP, g :: gs, v :: vs, h => by
    unfold checkLinIndep at h
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hdiag, hbelow⟩, hrest⟩ := h
    obtain ⟨hlen, ih⟩ := checkLinIndep_spec modP gs vs hrest
    refine ⟨by simp [hlen], fun i hi => ?_⟩
    cases i with
    | zero =>
      dsimp only [List.getElem_cons_zero]
      constructor
      · intro hm0
        simp only [hm0, beq_self_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hdiag
        refine ⟨hdiag, fun j hj hlt => ?_⟩
        cases j with
        | zero => omega
        | succ j' =>
          have hmem : vs[j']'(by simp at hj; omega) ∈ vs := List.getElem_mem _
          have hall := List.all_eq_true.mp hbelow _ hmem
          simp only [hm0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hall
          exact hall
      · intro hmne
        have hmf : (modP == 0) = false := beq_false_of_ne hmne
        simp only [hmf, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hdiag
        refine ⟨hdiag, fun j hj hlt => ?_⟩
        cases j with
        | zero => omega
        | succ j' =>
          have hmem : vs[j']'(by simp at hj; omega) ∈ vs := List.getElem_mem _
          have hall := List.all_eq_true.mp hbelow _ hmem
          simp only [hmf, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hall
          exact hall
    | succ i' =>
      have hi' : i' < gs.length := by simp at hi; omega
      have hih := ih i' hi'
      dsimp only [List.getElem_cons_succ]
      refine ⟨fun hm0 => ⟨(hih.1 hm0).1, fun j hj hlt => ?_⟩,
        fun hmne => ⟨(hih.2 hmne).1, fun j hj hlt => ?_⟩⟩
      · cases j with
        | zero => omega
        | succ j' => exact (hih.1 hm0).2 j' (by simp at hj; omega) (by omega)
      · cases j with
        | zero => omega
        | succ j' => exact (hih.2 hmne).2 j' (by simp at hj; omega) (by omega)

lemma checkLinIndep_not_saturate {P : Finset ℕ} {s hs : ℤ} {pMask : Nat}
    (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs) (hEP : ExactP P pMask)
    {p : ℕ} (hp : p.Prime) {k : ℕ}
    {pivF : List Nat} {vecs : List (List (Nat × Int))}
    (hkn : pivF.length = k + 1)
    (hker : ∀ v ∈ vecs, checkVecKer hs pMask v (p : Int) = true)
    (hind : checkLinIndep (p : Int) pivF vecs = true)
    {G : Finset ℕ} (hGE : G ⊆ EGK P s) (hGcard : G.card ≤ k) :
    ¬ saturateGK P s G := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hlen, hspec⟩ := checkLinIndep_spec (p : Int) pivF vecs hind
  have hvlen : vecs.length = k + 1 := by omega
  have hEU : EGK P s ⊆ UGK := Finset.sdiff_subset
  let φ : (Fin (k + 1) → ZMod p) → (G → ZMod p) := fun a g =>
    ∑ i : Fin (k + 1), a i * ((evalVec (vecs[i.1]'(by omega)) (((g.1 - 263) / 2 : ℕ) : Int) : Int) : ZMod p)
  have hcard_lt : Fintype.card (G → ZMod p) < Fintype.card (Fin (k + 1) → ZMod p) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe, Fintype.card_fin]
    exact Nat.pow_lt_pow_right hp.one_lt (by omega)
  obtain ⟨a, b, hab, hφeq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
  let c : Fin (k + 1) → ZMod p := fun i => a i - b i
  have hc_ne : ∃ i : Fin (k + 1), c i ≠ 0 := by
    by_contra hall; push Not at hall
    apply hab; funext i; exact sub_eq_zero.mp (hall i)
  have hφc : ∀ g : G, φ c g = 0 := fun g => by
    have h1 : φ c g = φ a g - φ b g := by
      dsimp only [φ, c]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hφeq, sub_self]
  let cZ : Fin (k + 1) → ℤ := fun i => ((c i).val : ℤ)
  let w : ℕ → ℝ := fun y =>
    (∑ i : Fin (k + 1), (cZ i : ℝ) * vecFn P s (vecs[i.1]'(by omega)) y) / (p : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ne0 : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hw_G : ∀ g ∈ G, ZReal (w g) := fun g hg => by
    have hgE : g ∈ EGK P s := hGE hg
    have hdivZ : ((∑ i : Fin (k + 1), cZ i * evalVec (vecs[i.1]'(by omega)) (((g - 263) / 2 : ℕ) : Int) : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_sum]
      convert hφc ⟨g, hg⟩ using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Int.cast_mul]; dsimp only [cZ]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hdvd : (p : ℤ) ∣ ∑ i : Fin (k + 1), cZ i * evalVec (vecs[i.1]'(by omega)) (((g - 263) / 2 : ℕ) : Int) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hdivZ
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q, ?_⟩
    dsimp only [w, vecFn]
    simp only [hgE, ↓reduceIte]
    have hnum : (∑ i : Fin (k + 1), (cZ i : ℝ) * (evalVec (vecs[i.1]'(by omega)) (((g - 263) / 2 : ℕ) : Int) : ℝ)) =
        (p : ℝ) * (q : ℝ) := by
      have : ((∑ i : Fin (k + 1), cZ i * evalVec (vecs[i.1]'(by omega)) (((g - 263) / 2 : ℕ) : Int) : ℤ) : ℝ) =
          ((p : ℤ) * q : ℤ) := by exact_mod_cast hq
      push_cast at this; exact this
    rw [hnum, mul_div_cancel_left₀ _ hp_ne0]
  have hw_H : ∀ hr : ℤ, halfH P s hs w hr ∈ zSubgroup := fun hr => by
    have hlin : halfH P s hs w hr =
        ∑ i : Fin (k + 1), (cZ i : ℝ) * (halfH P s hs (vecFn P s (vecs[i.1]'(by omega))) hr / (p : ℝ)) := by
      unfold halfH
      have hhw : ∀ z : ℤ, hwFn P s w z =
          (∑ i : Fin (k + 1), (cZ i : ℝ) * hwFn P s (vecFn P s (vecs[i.1]'(by omega))) z) / (p : ℝ) := fun z => by
        unfold hwFn wExt
        split_ifs
        · rfl
        · simp [Finset.sum_const_zero]
      simp only [hhw, ← Finset.sum_div, Finset.sum_comm (s := halfSet P), ← Finset.mul_sum]
      rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hlin]
    refine zSubgroup.sum_mem fun i _ => ?_
    have hvi_mem : vecs[i.1]'(by omega) ∈ vecs := List.getElem_mem _
    obtain ⟨_, hkeri⟩ := checkVecKer_sound ht hs_eq hEP (hker _ hvi_mem)
    obtain ⟨q, hq⟩ := (hkeri hr).2 (by exact_mod_cast hp.pos)
    have hpp : ((p : ℤ) : ℝ) = (p : ℝ) := Int.cast_natCast p
    rw [hq, hpp, mul_div_cancel_left₀ _ hp_ne0]
    exact mem_zSubgroup_iff.mpr ⟨cZ i * q, by push_cast; rfl⟩
  have hw_M : ∀ d ∈ JGK, ZReal (∑ x ∈ EGK P s, MGK P s d x * w x) := fun d hd =>
    mem_zSubgroup_iff.mp ((M_mem_subgrp_iff_halfH ht hs_eq zSubgroup w).mpr hw_H d hd)
  -- Pick the smallest index `i0` with `c i0 ≠ 0`!
  let i0_nat := Nat.find (show ∃ n, ∃ hn : n < k + 1, c ⟨n, hn⟩ ≠ 0 from
    let ⟨i, hi⟩ := hc_ne; ⟨i.1, i.2, hi⟩)
  have hi0_spec := Nat.find_spec (show ∃ n, ∃ hn : n < k + 1, c ⟨n, hn⟩ ≠ 0 from
    let ⟨i, hi⟩ := hc_ne; ⟨i.1, i.2, hi⟩)
  obtain ⟨hi0_lt, hci0_ne⟩ := hi0_spec
  have hi0_min : ∀ j : Fin (k + 1), j.1 < i0_nat → c j = 0 := fun j hj => by
    by_contra hne
    exact Nat.find_min (show ∃ n, ∃ hn : n < k + 1, c ⟨n, hn⟩ ≠ 0 from
      let ⟨i, hi⟩ := hc_ne; ⟨i.1, i.2, hi⟩) hj ⟨j.2, hne⟩
  have hsp := (hspec i0_nat (by omega)).2 (by exact_mod_cast hp.ne_zero)
  set g0 := pivF[i0_nat]'(by omega)
  have hg0_diag_ne : evalVec (vecs[i0_nat]'(by omega)) (g0 : Int) % (p : Int) ≠ 0 := hsp.1
  have hg0_ne0 : evalVec (vecs[i0_nat]'(by omega)) (g0 : Int) ≠ 0 := fun h0 => by
    rw [h0] at hg0_diag_ne; simp at hg0_diag_ne
  have hg0_E : fromHalf g0 ∈ EGK P s :=
    ((checkVecKer_sound ht hs_eq hEP (hker _ (List.getElem_mem _))).1 g0 hg0_ne0).2
  intro hsat
  obtain ⟨mZ, hmZ⟩ := hsat w hw_G hw_M (fromHalf g0) hg0_E
  have hdiv : (fromHalf g0 - 263) / 2 = g0 := by unfold fromHalf; omega
  dsimp only [w, vecFn] at hmZ
  simp only [hg0_E, ↓reduceIte, hdiv] at hmZ
  have hmul : ∑ i : Fin (k + 1), (cZ i : ℝ) * (evalVec (vecs[i.1]'(by omega)) (g0 : Int) : ℝ) =
      (p : ℝ) * (mZ : ℝ) := by
    have := congrArg (fun t => t * (p : ℝ)) hmZ
    rw [div_mul_cancel₀ _ hp_ne0] at this
    linarith
  have hint : ∑ i : Fin (k + 1), cZ i * evalVec (vecs[i.1]'(by omega)) (g0 : Int) = (p : ℤ) * mZ := by
    exact_mod_cast hmul
  have hzmod : (∑ i : Fin (k + 1), c i * ((evalVec (vecs[i.1]'(by omega)) (g0 : Int) : Int) : ZMod p)) = 0 := by
    have h1 : ((∑ i : Fin (k + 1), cZ i * evalVec (vecs[i.1]'(by omega)) (g0 : Int) : ℤ) : ZMod p) = 0 := by
      rw [hint]; simp
    push_cast at h1
    convert h1 using 1
    refine Finset.sum_congr rfl fun i _ => by dsimp only [cZ]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hsum_single : (∑ i : Fin (k + 1), c i * ((evalVec (vecs[i.1]'(by omega)) (g0 : Int) : Int) : ZMod p)) =
      c ⟨i0_nat, hi0_lt⟩ * ((evalVec (vecs[i0_nat]'(by omega)) (g0 : Int) : Int) : ZMod p) := by
    refine Finset.sum_eq_single (Fin.mk i0_nat hi0_lt) ?_ (fun h => absurd (Finset.mem_univ _) h)
    intro j _ hjne
    have hj_ne_nat : j.1 ≠ i0_nat := fun h => hjne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hj_ne_nat with hlt | hgt
    · rw [hi0_min j hlt, zero_mul]
    · have hmod0 := hsp.2 j.1 (by omega) hgt
      have hdvd : (p : ℤ) ∣ evalVec (vecs[j.1]'(by omega)) (g0 : Int) := Int.dvd_of_emod_eq_zero hmod0
      rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd, mul_zero]
  rw [hsum_single] at hzmod
  rcases mul_eq_zero.mp hzmod with h1 | h2
  · exact hci0_ne h1
  · have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h2
    exact hg0_diag_ne (Int.emod_eq_zero_of_dvd hdvd)

lemma checkLinIndep_card_ge {P : Finset ℕ} {s hs : ℤ} {pMask : Nat}
    (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs) (hEP : ExactP P pMask)
    {pivG : List Nat} {vecs : List (List (Nat × Int))}
    (hker : ∀ v ∈ vecs, checkVecKer hs pMask v 0 = true)
    (hind : checkLinIndep 0 pivG vecs = true)
    {F : Finset ℕ} (hrec : recoverGK P s F) :
    pivG.length ≤ F.card := by
  obtain ⟨hlen, hspec⟩ := checkLinIndep_spec 0 pivG vecs hind
  set k := pivG.length
  let T : (Fin k → ℝ) →ₗ[ℝ] (F → ℝ) :=
    { toFun := fun a f => ∑ i : Fin k, a i * vecFn P s (vecs[i.1]'(by omega)) f.1
      map_add' := fun a b => by
        funext f; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        funext f; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    let w : ℕ → ℝ := fun y => ∑ i : Fin k, a i * vecFn P s (vecs[i.1]'(by omega)) y
    have hwF : ∀ x ∈ F, w x = 0 := fun x hx => congrFun ha ⟨x, hx⟩
    have hwH : ∀ hr : ℤ, halfH P s hs w hr = 0 := fun hr => by
      unfold halfH
      have hhw : ∀ z : ℤ, hwFn P s w z =
          ∑ i : Fin k, a i * hwFn P s (vecFn P s (vecs[i.1]'(by omega))) z := fun z => by
        unfold hwFn wExt; split_ifs
        · rfl
        · simp [Finset.sum_const_zero]
      simp only [hhw, Finset.sum_comm (s := halfSet P), ← Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hvi_mem : vecs[i.1]'(by omega) ∈ vecs := List.getElem_mem _
      have h0 := ((checkVecKer_sound ht hs_eq hEP (hker _ hvi_mem)).2 hr).1 rfl
      unfold halfH at h0
      rw [← mul_sub, h0, mul_zero]
    have hwM : ∀ d ∈ JGK, ∑ x ∈ EGK P s, MGK P s d x * w x = 0 := fun d hd =>
      mem_bot_iff.mp ((M_mem_subgrp_iff_halfH ht hs_eq ⊥ w).mpr (fun hr => mem_bot_iff.mpr (hwH hr)) d hd)
    have hwE : ∀ x ∈ EGK P s, w x = 0 := hrec w hwF hwM
    funext i
    have hstrong : ∀ n : ℕ, ∀ hn : n < k, a ⟨n, hn⟩ = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn
        have hsp := (hspec n hn).1 rfl
        set gn := pivG[n]
        have hgn_ne : evalVec (vecs[n]'(by omega)) (gn : Int) ≠ 0 := hsp.1
        have hgn_E : fromHalf gn ∈ EGK P s :=
          ((checkVecKer_sound ht hs_eq hEP (hker _ (List.getElem_mem _))).1 gn hgn_ne).2
        have hwg := hwE (fromHalf gn) hgn_E
        have hdiv : (fromHalf gn - 263) / 2 = gn := by unfold fromHalf; omega
        dsimp only [w, vecFn] at hwg
        simp only [hgn_E, ↓reduceIte, hdiv] at hwg
        have hsingle : (∑ j : Fin k, a j * (evalVec (vecs[j.1]'(by omega)) (gn : Int) : ℝ)) =
            a ⟨n, hn⟩ * (evalVec (vecs[n]'(by omega)) (gn : Int) : ℝ) := by
          refine Finset.sum_eq_single (Fin.mk n hn) ?_ (fun h => absurd (Finset.mem_univ _) h)
          intro j _ hjne
          have hjn : j.1 ≠ n := fun h => hjne (Fin.ext h)
          rcases Nat.lt_or_gt_of_ne hjn with hlt | hgt
          · rw [ih j.1 hlt j.2, zero_mul]
          · rw [hsp.2 j.1 (by omega) hgt, Int.cast_zero, mul_zero]
        rw [hsingle] at hwg
        exact (mul_eq_zero.mp hwg).resolve_right (by exact_mod_cast hgn_ne)
    exact hstrong i.1 i.2
  have hfr := LinearMap.finrank_le_finrank_of_injective hT_inj
  simp only [Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at hfr
  exact hfr

/-! ## Section 4: `checkBinaryKer` & `checkLpDual` (`¬ isLossGK`) -/

end

end Gk04
