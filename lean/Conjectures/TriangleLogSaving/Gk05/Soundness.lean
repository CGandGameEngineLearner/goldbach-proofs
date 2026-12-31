import Mathlib
import Conjectures.TriangleLogSaving.Gk05.SoundnessCore

/-!
# Soundness of the Certificate-Guided Verifier for GK05 (`N = 1024`)

Proves `soundness_checkForSCert`: if `checkForSCert hs sCerts = true` for `s = 2 * hs`,
then every minimal fractional valid vector `w` for `(P, s) ∈ TGK` satisfies `Gk05Conclusion P s w`.
-/

namespace Gk05

open Classical

noncomputable section

/-! ## Section 5: Dual Linear Combination Lemmas (`evalDual`, `dualDrop`, `leafAllEq`, `leafFrac`) -/

private lemma evalDualAux_add (hs : Int) (pMask : Nat) (hx : Nat) (cs : List (Int × Int)) (acc : Int) :
    evalDualAux hs pMask hx cs acc = acc + evalDualAux hs pMask hx cs 0 := by
  induction cs generalizing acc with
  | nil => simp [evalDualAux]
  | cons p rest ih =>
    rcases p with ⟨hr, c⟩
    unfold evalDualAux
    rw [ih, ih (0 + _)]
    ring

private lemma evalDual_cons (hs : Int) (pMask : Nat) (hr c : Int) (rest : List (Int × Int)) (hx : Nat) :
    evalDual hs pMask ((hr, c) :: rest) hx =
      c * ((if (hx : Int) - hr ≥ 0 ∧ (hx : Int) - hr ≤ 120 ∧ testBit pMask ((hx : Int) - hr).toNat = true then 1 else 0) -
           (if hr + (hx : Int) - hs ≥ 0 ∧ hr + (hx : Int) - hs ≤ 120 ∧ testBit pMask (hr + (hx : Int) - hs).toNat = true then 1 else 0)) +
      evalDual hs pMask rest hx := by
  change evalDualAux hs pMask hx ((hr, c) :: rest) 0 = _ + evalDualAux hs pMask hx rest 0
  rw [evalDualAux]
  rw [evalDualAux_add]
  have hiff1 : (((hx : Int) - hr >= 0 && (hx : Int) - hr <= 120 && testBit pMask ((hx : Int) - hr).toNat) = true) ↔
      ((hx : Int) - hr ≥ 0 ∧ (hx : Int) - hr ≤ 120 ∧ testBit pMask ((hx : Int) - hr).toNat = true) := by
    simp [Bool.and_eq_true, and_assoc]
  have hiff2 : ((hr + (hx : Int) - hs >= 0 && hr + (hx : Int) - hs <= 120 && testBit pMask (hr + (hx : Int) - hs).toNat) = true) ↔
      (hr + (hx : Int) - hs ≥ 0 ∧ hr + (hx : Int) - hs ≤ 120 ∧ testBit pMask (hr + (hx : Int) - hs).toNat = true) := by
    simp [Bool.and_eq_true, and_assoc]
  simp only [zero_add, hiff1, hiff2]

private lemma evalDual_sum_eq_zero {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    {w : ℕ → ℝ} (hval : validGK P s w)
    {pMask : Nat} (hpExact : ∀ b ≤ 120, testBit pMask b = true ↔ b ∈ halfSet P)
    (coeffs : List (Int × Int)) :
    ∑ hx ∈ halfSet (suppGK P s w), (evalDual hs pMask coeffs hx : ℝ) * hwFn P s w (hx : ℤ) = 0 := by
  have hPU : P ⊆ UGK := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have hSU : suppGK P s w ⊆ UGK := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  induction coeffs with
  | nil => simp [evalDual, evalDualAux]
  | cons p rest ih =>
    rcases p with ⟨hr, c⟩
    have hsplit : ∀ hx ∈ halfSet (suppGK P s w),
        (evalDual hs pMask ((hr, c) :: rest) hx : ℝ) * hwFn P s w (hx : ℤ) =
        (c : ℝ) * (((if (hx : Int) - hr ≥ 0 ∧ (hx : Int) - hr ≤ 120 ∧ testBit pMask ((hx : Int) - hr).toNat = true then (1 : ℝ) else 0) -
                    (if hr + (hx : Int) - hs ≥ 0 ∧ hr + (hx : Int) - hs ≤ 120 ∧ testBit pMask (hr + (hx : Int) - hs).toNat = true then (1 : ℝ) else 0)) *
                   hwFn P s w (hx : ℤ)) +
        (evalDual hs pMask rest hx : ℝ) * hwFn P s w (hx : ℤ) := fun hx _ => by
      rw [evalDual_cons]; push_cast; split_ifs <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ih, add_zero, ← Finset.mul_sum]
    have hterm_sum : ∀ (f : ℕ → ℤ) (g : ℕ → ℤ),
        (∀ hx hp : ℕ, (hp : ℤ) = f hx ↔ (hx : ℤ) = g hp) →
        ∑ hx ∈ halfSet (suppGK P s w),
          (if f hx ≥ 0 ∧ f hx ≤ 120 ∧ testBit pMask (f hx).toNat = true then (1 : ℝ) else 0) * hwFn P s w (hx : ℤ) =
        ∑ hp ∈ halfSet P, hwFn P s w (g hp) := fun f g hfg => by
      have hinner : ∀ hx ∈ halfSet (suppGK P s w),
          (if f hx ≥ 0 ∧ f hx ≤ 120 ∧ testBit pMask (f hx).toNat = true then (1 : ℝ) else 0) * hwFn P s w (hx : ℤ) =
          ∑ hp ∈ halfSet P, if (hp : ℤ) = f hx then hwFn P s w (hx : ℤ) else 0 := fun hx _ => by
        by_cases hcond : f hx ≥ 0 ∧ f hx ≤ 120 ∧ testBit pMask (f hx).toNat = true
        · simp only [hcond, and_self, ↓reduceIte, one_mul]
          have hmemP : (f hx).toNat ∈ halfSet P := (hpExact _ (by omega)).mp hcond.2.2
          rw [Finset.sum_eq_single (f hx).toNat]
          · simp [Int.toNat_of_nonneg hcond.1]
          · intro hp _ hne; simp only [ite_eq_right_iff]; intro heq; exfalso; apply hne; omega
          · intro hnot; exact absurd hmemP hnot
        · simp only [hcond, ↓reduceIte, zero_mul]
          symm; refine Finset.sum_eq_zero fun hp hpm => ?_
          simp only [ite_eq_right_iff]; intro heq
          exfalso; apply hcond
          have hple := halfSet_le_120 hPU hpm
          refine ⟨by omega, by omega, ?_⟩
          have hto : (f hx).toNat = hp := by omega
          rw [hto]; exact (hpExact hp hple).mpr hpm
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun hp _ => ?_
      have hrew : ∑ hx ∈ halfSet (suppGK P s w), (if (hp : ℤ) = f hx then hwFn P s w (hx : ℤ) else 0) =
          ∑ hx ∈ halfSet (suppGK P s w), (if (hx : ℤ) = g hp then hwFn P s w (hx : ℤ) else 0) :=
        Finset.sum_congr rfl fun hx _ => by simp only [hfg hx hp]
      rw [hrew]
      by_cases hmem : 0 ≤ g hp ∧ (g hp).toNat ∈ halfSet (suppGK P s w)
      · rw [Finset.sum_eq_single (g hp).toNat]
        · simp [Int.toNat_of_nonneg hmem.1]
        · intro hx _ hne; simp only [ite_eq_right_iff]; intro heq; exfalso; apply hne; omega
        · intro hnot; exact absurd hmem.2 hnot
      · rw [Finset.sum_eq_zero]
        · symm; unfold hwFn wExt; split_ifs with h0
          · by_contra hne0
            have hpos : 0 < w (263 + 2 * g hp).toNat :=
              lt_of_le_of_ne (hval.1 _ h0.2).1 (Ne.symm hne0)
            have hS : (263 + 2 * g hp).toNat ∈ suppGK P s w := Finset.mem_filter.mpr ⟨h0.2, hpos⟩
            obtain ⟨hx', _, hxeq, _⟩ := mem_UGK_iff.mp (hSU hS)
            have hgeq : g hp = (hx' : ℤ) := by unfold fromHalf at hxeq; omega
            apply hmem
            refine ⟨by omega, ?_⟩
            have hto : (g hp).toNat = hx' := by omega
            rw [hto]; exact (mem_halfSet_iff hSU).mpr (hxeq ▸ hS)
          · rfl
        · intro hx hxm; simp only [ite_eq_right_iff]; intro heq
          exfalso; apply hmem
          refine ⟨by omega, ?_⟩
          have hto : (g hp).toNat = hx := by omega
          rwa [hto]
    have hsub_sum : ∑ hx ∈ halfSet (suppGK P s w),
        ((if (hx : Int) - hr ≥ 0 ∧ (hx : Int) - hr ≤ 120 ∧ testBit pMask ((hx : Int) - hr).toNat = true then (1 : ℝ) else 0) -
         (if hr + (hx : Int) - hs ≥ 0 ∧ hr + (hx : Int) - hs ≤ 120 ∧ testBit pMask (hr + (hx : Int) - hs).toNat = true then (1 : ℝ) else 0)) *
        hwFn P s w (hx : ℤ) =
        (∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + hr)) -
        (∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + hs - hr)) := by
      have hrew : ∀ hx ∈ halfSet (suppGK P s w),
          ((if (hx : Int) - hr ≥ 0 ∧ (hx : Int) - hr ≤ 120 ∧ testBit pMask ((hx : Int) - hr).toNat = true then (1 : ℝ) else 0) -
           (if hr + (hx : Int) - hs ≥ 0 ∧ hr + (hx : Int) - hs ≤ 120 ∧ testBit pMask (hr + (hx : Int) - hs).toNat = true then (1 : ℝ) else 0)) *
          hwFn P s w (hx : ℤ) =
          (if (hx : Int) - hr ≥ 0 ∧ (hx : Int) - hr ≤ 120 ∧ testBit pMask ((hx : Int) - hr).toNat = true then (1 : ℝ) else 0) * hwFn P s w (hx : ℤ) -
          (if hr + (hx : Int) - hs ≥ 0 ∧ hr + (hx : Int) - hs ≤ 120 ∧ testBit pMask (hr + (hx : Int) - hs).toNat = true then (1 : ℝ) else 0) * hwFn P s w (hx : ℤ) :=
        fun _ _ => sub_mul _ _ _
      rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib]
      rw [hterm_sum (fun hx => (hx : ℤ) - hr) (fun hp => (hp : ℤ) + hr) (fun _ _ => by omega)]
      rw [hterm_sum (fun hx => hr + (hx : ℤ) - hs) (fun hp => (hp : ℤ) + hs - hr) (fun _ _ => by omega)]
    rw [hsub_sum, half_poly_eq ht hs_eq hval hr, sub_self, mul_zero]

private lemma checkDualNonneg_spec {hs : Int} {pMask : Nat} {cs : List (Int × Int)} :
    ∀ (eBits : List Nat) (acc dropM : Nat),
      acc ≤ maskAll → (∀ hx ∈ eBits, hx ≤ 120) →
      checkDualNonneg hs pMask cs eBits acc = some dropM →
      dropM ≤ maskAll ∧
      (∀ hx ∈ eBits, 0 ≤ evalDual hs pMask cs hx) ∧
      (∀ hx ≤ 120, testBit dropM hx = true ↔
        testBit acc hx = true ∨ (hx ∈ eBits ∧ 0 < evalDual hs pMask cs hx)) := by
  intro eBits
  induction eBits with
  | nil =>
    intro acc dropM hacc _ heq
    simp only [checkDualNonneg, Option.some.injEq] at heq
    subst heq
    exact ⟨hacc, (fun _ h => by cases h), fun _ _ => by simp⟩
  | cons hx rest ih =>
    intro acc dropM hacc hle heq
    unfold checkDualNonneg at heq
    dsimp only at heq
    have hx_le : hx ≤ 120 := hle hx (List.mem_cons_self ..)
    have hrest_le : ∀ y ∈ rest, y ≤ 120 := fun y hy => hle y (List.mem_cons_of_mem _ hy)
    by_cases hlt : evalDual hs pMask cs hx < 0
    · simp only [hlt, ↓reduceIte, reduceCtorEq] at heq
    · simp only [hlt, ↓reduceIte] at heq
      by_cases hgt : evalDual hs pMask cs hx > 0
      · simp only [hgt, ↓reduceIte] at heq
        have hacc1 : Nat.lor acc (Nat.shiftLeft 1 hx) ≤ maskAll :=
          lor_le_maskAll hacc (shiftLeft_one_le_maskAll hx_le)
        obtain ⟨hd_le, hnn, hbit⟩ := ih _ dropM hacc1 hrest_le heq
        refine ⟨hd_le, fun y hy => ?_, fun y hy => ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hyr
          · omega
          · exact hnn y hyr
        · rw [hbit y hy, testBit_lor, Bool.or_eq_true, testBit_shiftLeft_one_true, List.mem_cons]
          constructor
          · rintro ((ha | rfl) | ⟨hyr, hpos⟩)
            · exact Or.inl ha
            · exact Or.inr ⟨Or.inl rfl, hgt⟩
            · exact Or.inr ⟨Or.inr hyr, hpos⟩
          · rintro (ha | ⟨rfl | hyr, hpos⟩)
            · exact Or.inl (Or.inl ha)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨hyr, hpos⟩
      · simp only [hgt, ↓reduceIte] at heq
        obtain ⟨hd_le, hnn, hbit⟩ := ih acc dropM hacc hrest_le heq
        refine ⟨hd_le, fun y hy => ?_, fun y hy => ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hyr
          · omega
          · exact hnn y hyr
        · rw [hbit y hy, List.mem_cons]
          constructor
          · rintro (ha | ⟨hyr, hpos⟩)
            · exact Or.inl ha
            · exact Or.inr ⟨Or.inr hyr, hpos⟩
          · rintro (ha | ⟨rfl | hyr, hpos⟩)
            · exact Or.inl ha
            · omega
            · exact Or.inr ⟨hyr, hpos⟩

private lemma sound_dualDrop {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    {w : ℕ → ℝ} (hval : validGK P s w)
    {Pr Pc Er Ec dropM : Nat} {cs : List (Int × Int)} (hinv : StateInv P s w Pr Pc Er Ec)
    (hpExact : ∀ b ≤ 120, testBit Pr b = true ↔ b ∈ halfSet P)
    (hcheck : checkDualNonneg hs Pr cs (bitsOfFast Ec) 0 = some dropM) :
    StateInv P s w Pr Pc Er (maskSub Ec dropM) := by
  have hSU : suppGK P s w ⊆ UGK := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hle_bits : ∀ hx ∈ bitsOfFast Ec, hx ≤ 120 := fun hx h =>
    ((mem_bitsOfFast_iff hinv.Ec_le).mp h).1
  obtain ⟨hdrop_le, hnn, hdrop_bit⟩ := checkDualNonneg_spec (bitsOfFast Ec) 0 dropM (Nat.zero_le _) hle_bits hcheck
  have hsum0 := evalDual_sum_eq_zero ht hs_eq hval hpExact cs
  have hterm_nn : ∀ hx ∈ halfSet (suppGK P s w),
      0 ≤ (evalDual hs Pr cs hx : ℝ) * hwFn P s w (hx : ℤ) := fun hx hxm => by
    have hmem_bits : hx ∈ bitsOfFast Ec := (mem_bitsOfFast_iff hinv.Ec_le).mpr
      ⟨halfSet_le_120 hSU hxm, hinv.hS_sub hx hxm⟩
    have h1 : (0 : ℝ) ≤ (evalDual hs Pr cs hx : ℝ) := by exact_mod_cast (hnn hx hmem_bits)
    exact mul_nonneg h1 (hwFn_nonneg (fun x h => (hval.1 x h).1) _)
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0
  refine ⟨hinv.Pr_le, hinv.Pc_le, hinv.Er_le, maskSub_le_maskAll hinv.Ec_le,
    hinv.Pr_sub, hinv.hP_sub, hinv.Er_sub, fun hx hxm => ?_⟩
  have hxle := halfSet_le_120 hSU hxm
  rw [testBit_maskSub hdrop_le hxle, hinv.hS_sub hx hxm, Bool.true_and, Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro hbit
  rw [hdrop_bit hx hxle] at hbit
  rcases hbit with h0 | ⟨_, hpos⟩
  · rw [testBit_eq_nat, Nat.zero_testBit] at h0; exact Bool.false_ne_true h0
  · have hm0 := hall0 hx hxm
    have hwpos : 0 < hwFn P s w (hx : ℤ) := by
      have h1 := Finset.mem_filter.mp ((mem_halfSet_iff hSU).mp hxm)
      rw [hwFn_eq_wExt]; simp only [h1.1, ↓reduceIte]; exact h1.2
    have hposR : (0 : ℝ) < (evalDual hs Pr cs hx : ℝ) := Int.cast_pos.mpr hpos
    nlinarith

private lemma checkZeroOthers_spec {hs : Int} {pMask : Nat} {cs : List (Int × Int)} {hx xRef : Nat} :
    ∀ l : List Nat, checkZeroOthers hs pMask cs hx xRef l = true →
      ∀ hy ∈ l, hy ≠ hx → hy ≠ xRef → evalDual hs pMask cs hy = 0 := by
  intro l
  induction l with
  | nil => intro _ _ h; cases h
  | cons y rest ih =>
    intro h hy hmem h1 h2
    unfold checkZeroOthers at h
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with rfl | hyr
    · have hne : (hy == hx || hy == xRef) = false := by simp [h1, h2]
      have h0 := h.1
      simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h0
      exact h0
    · exact ih h.2 hy hyr h1 h2

private lemma two_term_dual_eq {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    {w : ℕ → ℝ} (hval : validGK P s w)
    {pMask Ec : Nat} (hEc_le : Ec ≤ maskAll)
    (hpExact : ∀ b ≤ 120, testBit pMask b = true ↔ b ∈ halfSet P)
    (hS_sub : ∀ b ∈ halfSet (suppGK P s w), testBit Ec b = true)
    {hx xRef : Nat} (hne : hx ≠ xRef) (cs : List (Int × Int))
    (hzeros : ∀ hy ∈ bitsOfFast Ec, hy ≠ hx → hy ≠ xRef → evalDual hs pMask cs hy = 0) :
    (evalDual hs pMask cs hx : ℝ) * hwFn P s w (hx : ℤ) +
    (evalDual hs pMask cs xRef : ℝ) * hwFn P s w (xRef : ℤ) = 0 := by
  have hSU : suppGK P s w ⊆ UGK := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hsum0 := evalDual_sum_eq_zero ht hs_eq hval hpExact cs
  have hw_zero_notS : ∀ y : Nat, y ∉ halfSet (suppGK P s w) → hwFn P s w (y : ℤ) = 0 := fun y hy => by
    rw [hwFn_eq_wExt]; split_ifs with hE
    · by_contra hne0
      have hpos : 0 < w (fromHalf y) := lt_of_le_of_ne (hval.1 _ hE).1 (Ne.symm hne0)
      exact hy ((mem_halfSet_iff hSU).mpr (Finset.mem_filter.mpr ⟨hE, hpos⟩))
    · rfl
  let S2 : Finset ℕ := halfSet (suppGK P s w) ∪ {hx, xRef}
  have hsum_S2 : ∑ hy ∈ S2, (evalDual hs pMask cs hy : ℝ) * hwFn P s w (hy : ℤ) = 0 := by
    rw [← hsum0]
    symm
    refine Finset.sum_subset Finset.subset_union_left fun hy _ hnot => ?_
    rw [hw_zero_notS hy hnot, mul_zero]
  have hsum_pair : ∑ hy ∈ S2, (evalDual hs pMask cs hy : ℝ) * hwFn P s w (hy : ℤ) =
      ∑ hy ∈ ({hx, xRef} : Finset ℕ), (evalDual hs pMask cs hy : ℝ) * hwFn P s w (hy : ℤ) := by
    symm
    refine Finset.sum_subset Finset.subset_union_right fun hy hyS2 hnot => ?_
    have hyS : hy ∈ halfSet (suppGK P s w) := (Finset.mem_union.mp hyS2).resolve_right hnot
    have hnot1 : hy ≠ hx := fun h => hnot (Finset.mem_insert.mpr (Or.inl h))
    have hnot2 : hy ≠ xRef := fun h => hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
    have hbits : hy ∈ bitsOfFast Ec := (mem_bitsOfFast_iff hEc_le).mpr ⟨halfSet_le_120 hSU hyS, hS_sub hy hyS⟩
    rw [hzeros hy hbits hnot1 hnot2]; simp
  rw [hsum_pair, Finset.sum_pair hne] at hsum_S2
  exact hsum_S2

private lemma sound_leafAllEq {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    {w : ℕ → ℝ} (hval : validGK P s w)
    (h1 : ∃ x ∈ EGK P s, w x = 1) (hfrac : ∃ x ∈ EGK P s, 0 < w x ∧ w x < 1)
    (hPne : (halfSet P).Nonempty) (hEne : (halfSet (suppGK P s w)).Nonempty)
    {Pr Pc Er Ec : Nat} (hinv : StateInv P s w Pr Pc Er Ec)
    (hpExact : ∀ b ≤ 120, testBit Pr b = true ↔ b ∈ halfSet P)
    {eqs : List (Nat × List (Int × Int))}
    (hcheck : checkAllEqLoop hs Pr ((halfSet (suppGK P s w)).min' hEne)
      ((halfSet (suppGK P s w)).max' hEne) (bitsOfFast Ec) eqs (bitsOfFast Ec) = true) :
    False := by
  set hd0 := (halfSet (suppGK P s w)).min' hEne
  set hd1 := (halfSet (suppGK P s w)).max' hEne
  have hSU : suppGK P s w ⊆ UGK := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  obtain ⟨_, hd_eq, _⟩ := half_min_max_eq ht hs_eq hval hPne hEne
  have hd_eq' : hwFn P s w (hd0 : ℤ) = hwFn P s w (hd1 : ℤ) := hd_eq
  have hall_loop : ∀ l : List Nat,
      checkAllEqLoop hs Pr hd0 hd1 (bitsOfFast Ec) eqs l = true →
      ∀ hx ∈ l, hx = hd0 ∨ hx = hd1 ∨
        ∃ cs, evalDual hs Pr cs hx > 0 ∧ evalDual hs Pr cs hd0 = -evalDual hs Pr cs hx ∧
          ∀ hy ∈ bitsOfFast Ec, hy ≠ hx → hy ≠ hd0 → evalDual hs Pr cs hy = 0 := by
    intro l
    induction l with
    | nil => intro _ _ h; cases h
    | cons x rest ih =>
      intro h hx hmem
      unfold checkAllEqLoop at h
      dsimp only at h
      simp only [Bool.and_eq_true] at h
      rcases List.mem_cons.mp hmem with rfl | hxr
      · by_cases h01 : hx = hd0 ∨ hx = hd1
        · rcases h01 with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · push Not at h01
          have hf : (hx == hd0 || hx == hd1) = false := by simp [h01.1, h01.2]
          have h1' := h.1
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at h1'
          cases hfind : eqs.find? (fun p => p.1 == hx) with
          | none => rw [hfind] at h1'; exact absurd h1' Bool.false_ne_true
          | some p =>
            rw [hfind] at h1'
            dsimp only at h1'
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1'
            exact Or.inr (Or.inr ⟨p.2, h1'.1.1, h1'.1.2, checkZeroOthers_spec _ h1'.2⟩)
      · exact ih h.2 hx hxr
  have hall := hall_loop (bitsOfFast Ec) hcheck
  have hconst : ∀ hx ∈ halfSet (suppGK P s w), hwFn P s w (hx : ℤ) = hwFn P s w (hd0 : ℤ) := by
    intro hx hxm
    have hbits : hx ∈ bitsOfFast Ec := (mem_bitsOfFast_iff hinv.Ec_le).mpr ⟨halfSet_le_120 hSU hxm, hinv.hS_sub hx hxm⟩
    rcases hall hx hbits with rfl | rfl | ⟨cs, ha, hb, hzeros⟩
    · rfl
    · exact hd_eq'.symm
    · by_cases hx0 : hx = hd0
      · rw [hx0]
      · have heq := two_term_dual_eq ht hs_eq hval hinv.Ec_le hpExact hinv.hS_sub hx0 cs hzeros
        rw [hb] at heq
        have haR : (0 : ℝ) < (evalDual hs Pr cs hx : ℝ) := Int.cast_pos.mpr ha
        push_cast at heq
        nlinarith
  obtain ⟨x1, hx1E, hx1w⟩ := h1
  obtain ⟨xf, hxfE, hxf0, hxf1⟩ := hfrac
  have hx1S : x1 ∈ suppGK P s w := Finset.mem_filter.mpr ⟨hx1E, by linarith⟩
  have hxfS : xf ∈ suppGK P s w := Finset.mem_filter.mpr ⟨hxfE, hxf0⟩
  obtain ⟨hx1, _, rfl, _⟩ := mem_UGK_iff.mp (hSU hx1S)
  obtain ⟨hxf, _, rfl, _⟩ := mem_UGK_iff.mp (hSU hxfS)
  have h1_val : hwFn P s w (hx1 : ℤ) = 1 := by rw [hwFn_eq_wExt]; simp [hx1E, hx1w]
  have hf_val : hwFn P s w (hxf : ℤ) = w (fromHalf hxf) := by rw [hwFn_eq_wExt]; simp [hxfE]
  have heq1 := hconst hx1 ((mem_halfSet_iff hSU).mpr hx1S)
  have heqf := hconst hxf ((mem_halfSet_iff hSU).mpr hxfS)
  linarith

private lemma sound_leafFrac {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    {w : ℕ → ℝ} (hval : validGK P s w)
    (h1 : ∃ x ∈ EGK P s, w x = 1)
    {Pr Pc Er Ec : Nat} (hinv : StateInv P s w Pr Pc Er Ec)
    (hpExact : ∀ b ≤ 120, testBit Pr b = true ↔ b ∈ halfSet P)
    {cBits : List Nat} {hd x1 : Nat} {hu hv : Int} {eqs : List (Nat × List (Int × Int))}
    (hgeom : checkFracGeom hs Pr Ec cBits hd hu hv x1 = true)
    (heqLoop : checkFracEqLoop hs Pr x1 (bitsOfFast Ec) eqs (bitsOfFast Ec) = true) :
    Gk05Conclusion P s w := by
  have hPU : P ⊆ UGK := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have hSU : suppGK P s w ⊆ UGK := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  unfold checkFracGeom at hgeom
  dsimp only at hgeom
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hgeom
  rcases hgeom with ⟨_hcNe, hcLe, huv_lt, huv_sum, hx1_le, hx1_Ec, hpOk, hcuOk, hcvOk,
    hoverlap, hEc_cov, hEc_UA, hEc_PQ⟩
  have hcMask_le : listToMask cBits ≤ maskAll := listToMask_le_maskAll hcLe
  have hcuMask_le : shiftMask (listToMask cBits) hu ≤ maskAll := shiftMask_le_maskAll hcMask_le hu
  have hcvMask_le : shiftMask (listToMask cBits) hv ≤ maskAll := shiftMask_le_maskAll hcMask_le hv
  have hall_loop : ∀ l : List Nat,
      checkFracEqLoop hs Pr x1 (bitsOfFast Ec) eqs l = true →
      ∀ hx ∈ l, hx = x1 ∨
        ∃ cs, evalDual hs Pr cs hx > 0 ∧ evalDual hs Pr cs hx = -2 * evalDual hs Pr cs x1 ∧
          ∀ hy ∈ bitsOfFast Ec, hy ≠ hx → hy ≠ x1 → evalDual hs Pr cs hy = 0 := by
    intro l
    induction l with
    | nil => intro _ _ h; cases h
    | cons x rest ih =>
      intro h hx hmem
      unfold checkFracEqLoop at h
      dsimp only at h
      simp only [Bool.and_eq_true] at h
      rcases List.mem_cons.mp hmem with rfl | hxr
      · by_cases hx1 : hx = x1
        · exact Or.inl hx1
        · have hf : (hx == x1) = false := by simp [hx1]
          have h1' := h.1
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at h1'
          cases hfind : eqs.find? (fun p => p.1 == hx) with
          | none => rw [hfind] at h1'; exact absurd h1' Bool.false_ne_true
          | some p =>
            rw [hfind] at h1'
            dsimp only at h1'
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1'
            exact Or.inr ⟨p.2, h1'.1.1, h1'.1.2, checkZeroOthers_spec _ h1'.2⟩
      · exact ih h.2 hx hxr
  have hall := hall_loop (bitsOfFast Ec) heqLoop
  have hratio : ∀ hx ∈ bitsOfFast Ec, hx ≠ x1 → 2 * hwFn P s w (hx : ℤ) = hwFn P s w (x1 : ℤ) := by
    intro hx hbits hne
    rcases hall hx hbits with rfl | ⟨cs, ha, hab, hzeros⟩
    · exact absurd rfl hne
    · have heq := two_term_dual_eq ht hs_eq hval hinv.Ec_le hpExact hinv.hS_sub hne cs hzeros
      have haR : (0 : ℝ) < (evalDual hs Pr cs hx : ℝ) := Int.cast_pos.mpr ha
      have habR : (evalDual hs Pr cs hx : ℝ) = -2 * (evalDual hs Pr cs x1 : ℝ) := by
        exact_mod_cast hab
      rw [habR] at heq haR
      nlinarith
  have hx1_E : fromHalf x1 ∈ EGK P s :=
    mem_EGK_of_mask ht hs_eq hinv.Pr_le hinv.Ec_le hpExact (beq_iff_eq.mpr hEc_UA) (beq_iff_eq.mpr hEc_PQ) hx1_le hx1_Ec
  have hwx1_le : hwFn P s w (x1 : ℤ) ≤ 1 := by
    rw [hwFn_eq_wExt]; simp only [hx1_E, ↓reduceIte]; exact (hval.1 _ hx1_E).2
  have hwx1_eq : hwFn P s w (x1 : ℤ) = 1 := by
    obtain ⟨y1, hy1E, hy1w⟩ := h1
    have hy1S : y1 ∈ suppGK P s w := Finset.mem_filter.mpr ⟨hy1E, by linarith⟩
    obtain ⟨hy1, hy1_le, rfl, _⟩ := mem_UGK_iff.mp (hSU hy1S)
    have hy1_bits : hy1 ∈ bitsOfFast Ec := (mem_bitsOfFast_iff hinv.Ec_le).mpr
      ⟨hy1_le, hinv.hS_sub hy1 ((mem_halfSet_iff hSU).mpr hy1S)⟩
    have hy1_hw : hwFn P s w (hy1 : ℤ) = 1 := by rw [hwFn_eq_wExt]; simp [hy1E, hy1w]
    by_cases hsame : hy1 = x1
    · rwa [← hsame]
    · have := hratio hy1 hy1_bits hsame
      linarith
  have hwx1_val : w (fromHalf x1) = 1 := by
    rw [hwFn_eq_wExt] at hwx1_eq; simp only [hx1_E, ↓reduceIte] at hwx1_eq; exact hwx1_eq
  let C : Finset ℕ := cBits.toFinset.image fromHalf
  let d : ℕ := 2 * hd
  let u : ℤ := 2 * hu
  let v : ℤ := 2 * hv
  have hC_mem : ∀ x : ℕ, x ∈ C ↔ ∃ c ∈ cBits, x = fromHalf c := fun x => by
    simp only [C, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩
  have hC_sub_P : C ⊆ P := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := (hC_mem x).mp hx
    have hcle := hcLe c hc
    have hc_bit : testBit (listToMask cBits) c = true := (testBit_listToMask_iff c).mpr hc
    have hp_bit : testBit Pr c = true := by
      by_cases hd0 : hd = 0
      · simp only [hd0, ↓reduceIte, beq_iff_eq] at hpOk
        rwa [← hpOk]
      · simp only [hd0, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
          decide_eq_true_eq, beq_iff_eq] at hpOk
        rw [← hpOk.2.2, testBit_lor, hc_bit, Bool.true_or]
    exact (mem_halfSet_iff hPU).mp ((hpExact c hcle).mp hp_bit)
  refine ⟨C, hC_sub_P, d, u, v, ?_, by omega, by omega, ?_, ?_, ?_⟩
  · by_cases hd0 : hd = 0
    · left
      simp only [hd0, ↓reduceIte, beq_iff_eq] at hpOk
      refine ⟨by dsimp only [d]; omega, Finset.Subset.antisymm hC_sub_P fun x hxP => ?_⟩
      obtain ⟨hx, hxle, rfl, _⟩ := mem_UGK_iff.mp (hPU hxP)
      have hbit : testBit (listToMask cBits) hx = true := by
        rw [hpOk]; exact (hpExact hx hxle).mpr ((mem_halfSet_iff hPU).mpr hxP)
      exact (hC_mem _).mpr ⟨hx, (testBit_listToMask_iff hx).mp hbit, rfl⟩
    · right
      simp only [hd0, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq, beq_iff_eq] at hpOk
      rcases hpOk with ⟨hcd_le, hcd_disj, hcd_un⟩
      have hcdMask_le : Nat.shiftLeft (listToMask cBits) hd ≤ maskAll := by
        apply le_maskAll_of_testBit; intro k hk
        rw [← testBit_eq_nat]
        apply Bool.eq_false_iff.mpr; intro hbit
        have hnat : (listToMask cBits <<< hd).testBit k = true := by rwa [← testBit_eq_nat]
        rw [Nat.testBit_shiftLeft] at hnat
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hnat
        have hmem : k - hd ∈ cBits := (testBit_listToMask_iff (k - hd)).mp (by rw [testBit_eq_nat]; exact hnat.2)
        have := hcd_le (k - hd) hmem; omega
      have hcd_bit : ∀ k ≤ 120, testBit (Nat.shiftLeft (listToMask cBits) hd) k = true ↔
          ∃ c ∈ cBits, k = c + hd := fun k _ => by
        rw [testBit_eq_nat]
        change (listToMask cBits <<< hd).testBit k = true ↔ _
        rw [Nat.testBit_shiftLeft]
        simp only [Bool.and_eq_true, decide_eq_true_eq, ← testBit_eq_nat, testBit_listToMask_iff]
        constructor
        · rintro ⟨hle, hmem⟩; exact ⟨k - hd, hmem, by omega⟩
        · rintro ⟨c, hc, rfl⟩; exact ⟨by omega, by simpa⟩
      refine ⟨by dsimp only [d]; omega, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro x hxC hxCd
        obtain ⟨c1, hc1, rfl⟩ := (hC_mem x).mp hxC
        obtain ⟨y, hyC, hyEq⟩ := Finset.mem_image.mp hxCd
        obtain ⟨c2, hc2, rfl⟩ := (hC_mem y).mp hyC
        have heq : c1 = c2 + hd := by unfold fromHalf at hyEq; dsimp only [d] at hyEq; omega
        have h1' : testBit (listToMask cBits) c1 = true := (testBit_listToMask_iff c1).mpr hc1
        have h2' : testBit (Nat.shiftLeft (listToMask cBits) hd) c1 = true :=
          (hcd_bit c1 (hcLe c1 hc1)).mpr ⟨c2, hc2, heq⟩
        exact (land_eq_zero_iff hcMask_le hcdMask_le).mp (beq_iff_eq.mpr hcd_disj) c1 (hcLe c1 hc1) ⟨h1', h2'⟩
      · ext x; constructor
        · intro hxP
          obtain ⟨hx, hxle, rfl, _⟩ := mem_UGK_iff.mp (hPU hxP)
          have hbit : testBit Pr hx = true := (hpExact hx hxle).mpr ((mem_halfSet_iff hPU).mpr hxP)
          rw [← hcd_un, testBit_lor, Bool.or_eq_true] at hbit
          rw [Finset.mem_union]
          rcases hbit with h1' | h2'
          · left; exact (hC_mem _).mpr ⟨hx, (testBit_listToMask_iff hx).mp h1', rfl⟩
          · right
            obtain ⟨c, hc, rfl⟩ := (hcd_bit hx hxle).mp h2'
            refine Finset.mem_image.mpr ⟨fromHalf c, (hC_mem _).mpr ⟨c, hc, rfl⟩, ?_⟩
            unfold fromHalf; dsimp only [d]; omega
        · intro hxU
          rw [Finset.mem_union] at hxU
          rcases hxU with hxC | hxCd
          · exact hC_sub_P hxC
          · obtain ⟨y, hyC, rfl⟩ := Finset.mem_image.mp hxCd
            obtain ⟨c, hc, rfl⟩ := (hC_mem y).mp hyC
            have heq : fromHalf c + d = fromHalf (c + hd) := by unfold fromHalf; dsimp only [d]; omega
            rw [heq]
            have hle := hcd_le c hc
            have hbit : testBit Pr (c + hd) = true := by
              rw [← hcd_un, testBit_lor, Bool.or_eq_true]
              right; exact (hcd_bit (c + hd) hle).mpr ⟨c, hc, rfl⟩
            exact (mem_halfSet_iff hPU).mp ((hpExact (c + hd) hle).mp hbit)
  · intro x hxC j hj
    obtain ⟨c, hc, rfl⟩ := (hC_mem x).mp hxC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · obtain ⟨ht0, ht120, htEc⟩ := hcuOk c hc
      refine ⟨fromHalf ((c : ℤ) + hu).toNat,
        mem_EGK_of_mask ht hs_eq hinv.Pr_le hinv.Ec_le hpExact (beq_iff_eq.mpr hEc_UA) (beq_iff_eq.mpr hEc_PQ) (by omega) htEc,
        ?_⟩
      unfold fromHalf; dsimp only [u]; omega
    · obtain ⟨ht0, ht120, htEc⟩ := hcvOk c hc
      refine ⟨fromHalf ((c : ℤ) + hv).toNat,
        mem_EGK_of_mask ht hs_eq hinv.Pr_le hinv.Ec_le hpExact (beq_iff_eq.mpr hEc_UA) (beq_iff_eq.mpr hEc_PQ) (by omega) htEc,
        ?_⟩
      unfold fromHalf; dsimp only [v]; omega
  · have hfilt : (EGK P s).filter (fun x => w x = 1) = {fromHalf x1} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hxE, hxw⟩
        have hxS : x ∈ suppGK P s w := Finset.mem_filter.mpr ⟨hxE, by linarith⟩
        obtain ⟨hx, hxle, rfl, _⟩ := mem_UGK_iff.mp (hSU hxS)
        have hbits : hx ∈ bitsOfFast Ec := (mem_bitsOfFast_iff hinv.Ec_le).mpr
          ⟨hxle, hinv.hS_sub hx ((mem_halfSet_iff hSU).mpr hxS)⟩
        by_contra hne
        have hx_ne : hx ≠ x1 := fun h => hne (by rw [h])
        have h2 := hratio hx hbits hx_ne
        have hhw : hwFn P s w (hx : ℤ) = 1 := by rw [hwFn_eq_wExt]; simp [hxE, hxw]
        linarith
      · rintro rfl; exact ⟨hx1_E, hwx1_val⟩
    rw [hfilt, Finset.card_singleton]
  · intro x hxE
    have hEU : EGK P s ⊆ UGK := Finset.sdiff_subset
    obtain ⟨hx, hxle, rfl, _⟩ := mem_UGK_iff.mp (hEU hxE)
    have hcu_iff : (∃ a ∈ C, (fromHalf hx : ℤ) = (a : ℤ) + u) ↔
        testBit (shiftMask (listToMask cBits) hu) hx = true := by
      rw [testBit_shiftMask_iff hcMask_le hxle]
      constructor
      · rintro ⟨a, haC, haEq⟩
        obtain ⟨c, hc, rfl⟩ := (hC_mem a).mp haC
        refine ⟨c, hcLe c hc, ?_, (testBit_listToMask_iff c).mpr hc⟩
        unfold fromHalf at haEq; dsimp only [u] at haEq; omega
      · rintro ⟨c, _, hxeq, hcbit⟩
        have hc := (testBit_listToMask_iff c).mp hcbit
        refine ⟨fromHalf c, (hC_mem _).mpr ⟨c, hc, rfl⟩, ?_⟩
        unfold fromHalf; dsimp only [u]; omega
    have hcv_iff : (∃ a ∈ C, (fromHalf hx : ℤ) = (a : ℤ) + v) ↔
        testBit (shiftMask (listToMask cBits) hv) hx = true := by
      rw [testBit_shiftMask_iff hcMask_le hxle]
      constructor
      · rintro ⟨a, haC, haEq⟩
        obtain ⟨c, hc, rfl⟩ := (hC_mem a).mp haC
        refine ⟨c, hcLe c hc, ?_, (testBit_listToMask_iff c).mpr hc⟩
        unfold fromHalf at haEq; dsimp only [v] at haEq; omega
      · rintro ⟨c, _, hxeq, hcbit⟩
        have hc := (testBit_listToMask_iff c).mp hcbit
        refine ⟨fromHalf c, (hC_mem _).mpr ⟨c, hc, rfl⟩, ?_⟩
        unfold fromHalf; dsimp only [v]; omega
    simp only [hcu_iff, hcv_iff]
    by_cases hxEc : testBit Ec hx = true
    · have hbits : hx ∈ bitsOfFast Ec := (mem_bitsOfFast_iff hinv.Ec_le).mpr ⟨hxle, hxEc⟩
      have hcov : testBit (Nat.lor (shiftMask (listToMask cBits) hu) (shiftMask (listToMask cBits) hv)) hx = true :=
        (maskSub_eq_zero_iff hinv.Ec_le (lor_le_maskAll hcuMask_le hcvMask_le)).mp (beq_iff_eq.mpr hEc_cov) hx hxle hxEc
      rw [testBit_lor, Bool.or_eq_true] at hcov
      have hov : testBit (Nat.land (shiftMask (listToMask cBits) hu) (shiftMask (listToMask cBits) hv)) hx = true ↔ hx = x1 := by
        rw [hoverlap, testBit_shiftLeft_one_true, eq_comm]
      rw [testBit_land, Bool.and_eq_true] at hov
      by_cases hx1_eq : hx = x1
      · subst hx1_eq
        obtain ⟨hcu, hcv⟩ := hov.mpr rfl
        simp only [hcu, hcv, ↓reduceIte, hwx1_val]; norm_num
      · have hnotboth : ¬ (testBit (shiftMask (listToMask cBits) hu) hx = true ∧
                           testBit (shiftMask (listToMask cBits) hv) hx = true) := fun h => hx1_eq (hov.mp h)
        have h2w : 2 * w (fromHalf hx) = 1 := by
          have := hratio hx hbits hx1_eq
          rw [hwFn_eq_wExt] at this
          simp only [hxE, ↓reduceIte, hwx1_eq] at this
          exact this
        rcases hcov with hcu | hcv
        · have hncv : ¬ testBit (shiftMask (listToMask cBits) hv) hx = true := fun h => hnotboth ⟨hcu, h⟩
          rw [ite_eq_left hcu, ite_eq_right hncv, h2w]; norm_num
        · have hncu : ¬ testBit (shiftMask (listToMask cBits) hu) hx = true := fun h => hnotboth ⟨h, hcv⟩
          rw [ite_eq_right hncu, ite_eq_left hcv, h2w]; norm_num
    · have hw0 : w (fromHalf hx) = 0 := by
        by_contra hne0
        have hpos : 0 < w (fromHalf hx) := lt_of_le_of_ne (hval.1 _ hxE).1 (Ne.symm hne0)
        have hxS : hx ∈ halfSet (suppGK P s w) := (mem_halfSet_iff hSU).mpr (Finset.mem_filter.mpr ⟨hxE, hpos⟩)
        exact hxEc (hinv.hS_sub hx hxS)
      have hncu : ¬ testBit (shiftMask (listToMask cBits) hu) hx = true := fun h => by
        rw [testBit_shiftMask_iff hcMask_le hxle] at h
        obtain ⟨c, _, hxeq, hcbit⟩ := h
        obtain ⟨ht0, ht120, htEc⟩ := hcuOk c ((testBit_listToMask_iff c).mp hcbit)
        have hto : ((c : ℤ) + hu).toNat = hx := by omega
        rw [hto] at htEc; exact hxEc htEc
      have hncv : ¬ testBit (shiftMask (listToMask cBits) hv) hx = true := fun h => by
        rw [testBit_shiftMask_iff hcMask_le hxle] at h
        obtain ⟨c, _, hxeq, hcbit⟩ := h
        obtain ⟨ht0, ht120, htEc⟩ := hcvOk c ((testBit_listToMask_iff c).mp hcbit)
        have hto : ((c : ℤ) + hv).toNat = hx := by omega
        rw [hto] at htEc; exact hxEc htEc
      rw [ite_eq_right hncu, ite_eq_right hncv, hw0]; norm_num

/-! ## Section 6: `leafSplit` (`checkSplitVec`) Soundness -/

private lemma foldl_add_eq_sum (l : List Nat) (f : Nat → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma foldl_bind_int_eq (l : List Nat) (g : ℤ → ℕ) :
    List.foldl (fun acc hp => acc + g hp) 0 (do let a ← l; pure (a : ℤ)) =
    List.foldl (fun acc (hp : ℕ) => acc + g (hp : ℤ)) 0 l := by
  have hgen : ∀ (xs : List Nat) (init : ℕ),
      List.foldl (fun acc hp => acc + g hp) init (do let a ← xs; pure (a : ℤ)) =
      List.foldl (fun acc (hp : ℕ) => acc + g (hp : ℤ)) init xs := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x rest ih => intro init; exact ih _
  exact hgen l 0

private lemma list_nodup_of_listNodup : ∀ l : List Nat, listNodup l = true → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    intro h
    unfold listNodup at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hm
    have hc : xs.contains x = true := List.contains_iff_mem.mpr hm
    rw [h.1] at hc
    exact Bool.false_ne_true hc

private lemma sound_leafSplit_exists {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    {w : ℕ → ℝ}
    (hmin : ∀ v, validGK P s v → (suppGK P s v).Nonempty →
      suppGK P s v ⊆ suppGK P s w → suppGK P s w ⊆ suppGK P s v)
    (hEne : (halfSet (suppGK P s w)).Nonempty)
    {Pr Pc Er Ec : Nat} (hinv : StateInv P s w Pr Pc Er Ec)
    (hpExact : ∀ b ≤ 120, testBit Pr b = true ↔ b ∈ halfSet P)
    {v : List (Nat × Nat)}
    (hcheck : checkSplitVec hs Pr Ec ((halfSet (suppGK P s w)).min' hEne) v = true) :
    ∃ p ∈ v, p.1 ≤ 120 ∧ p.1 ∉ halfSet (suppGK P s w) := by
  set hd0 := (halfSet (suppGK P s w)).min' hEne
  have hPU : P ⊆ UGK := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have hSU : suppGK P s w ⊆ UGK := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  unfold checkSplitVec at hcheck
  dsimp only at hcheck
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, and_assoc] at hcheck
  rcases hcheck with ⟨hvNe, hEc_UA, hEc_PQ, hvAll, _hvNodup, hvPoly⟩
  let M : ℕ := v.foldl (fun acc p => max acc p.2) 1
  have hM_ge : ∀ p ∈ v, p.2 ≤ M := by
    have hgen : ∀ (l : List (Nat × Nat)) (init : ℕ),
        init ≤ l.foldl (fun acc p => max acc p.2) init ∧
        ∀ p ∈ l, p.2 ≤ l.foldl (fun acc p => max acc p.2) init := by
      intro l
      induction l with
      | nil => intro init; exact ⟨le_rfl, fun _ h => by cases h⟩
      | cons a rest ih =>
        intro init
        simp only [List.foldl_cons]
        obtain ⟨h1, h2⟩ := ih (max init a.2)
        refine ⟨le_trans (le_max_left _ _) h1, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hpr
        · exact le_trans (le_max_right _ _) h1
        · exact h2 p hpr
    exact (hgen v 1).2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have h1 : 1 ≤ M := by
      have hgen : ∀ (l : List (Nat × Nat)) (init : ℕ), init ≤ l.foldl (fun acc p => max acc p.2) init := by
        intro l; induction l with
        | nil => intro init; exact le_rfl
        | cons a rest ih => intro init; simp only [List.foldl_cons]; exact le_trans (le_max_left _ _) (ih _)
      exact hgen v 1
    exact Nat.cast_pos.mpr (by omega)
  let vFn : ℕ → ℝ := fun x =>
    if x ∈ EGK P s then (evalSparseV v (((x - 263) / 2 : ℕ) : ℤ) : ℝ) / (M : ℝ) else 0
  have heval_pos : ∀ k : ℤ, evalSparseV v k > 0 ↔ ∃ p ∈ v, (p.1 : ℤ) = k := by
    intro k
    unfold evalSparseV
    dsimp only
    by_cases hk : k < 0
    · simp only [hk, ↓reduceIte, gt_iff_lt, lt_self_iff_false, false_iff, not_exists, not_and]
      intro p _; omega
    · simp only [hk, ↓reduceIte]
      cases hfind : v.find? (fun p => p.1 == k.toNat) with
      | none =>
        simp only [gt_iff_lt, lt_self_iff_false, false_iff, not_exists, not_and]
        intro p hp heq
        have h1 := List.find?_eq_none.mp hfind p hp
        have hto : p.1 = k.toNat := by omega
        simp [hto] at h1
      | some p =>
        have hp_mem : p ∈ v := List.mem_of_find?_eq_some hfind
        have hp_eq : p.1 = k.toNat := by simpa using List.find?_some hfind
        have hp_pos : p.2 > 0 := (hvAll p hp_mem).1
        simp only [hp_pos, true_iff]
        exact ⟨p, hp_mem, by omega⟩
  have heval_le_M : ∀ k : ℤ, evalSparseV v k ≤ M := fun k => by
    unfold evalSparseV
    dsimp only
    split_ifs
    · exact Nat.zero_le _
    · cases hfind : v.find? (fun p => p.1 == k.toNat) with
      | none => exact Nat.zero_le _
      | some p => exact hM_ge p (List.mem_of_find?_eq_some hfind)
  have hhw_vFn : ∀ k : ℤ, hwFn P s vFn k = (evalSparseV v k : ℝ) / (M : ℝ) := fun k => by
    by_cases hpos : evalSparseV v k > 0
    · obtain ⟨p, hp, rfl⟩ := (heval_pos k).mp hpos
      obtain ⟨_, hp_le, _, hp_Ec⟩ := hvAll p hp
      have hp_E : fromHalf p.1 ∈ EGK P s :=
        mem_EGK_of_mask ht hs_eq hinv.Pr_le hinv.Ec_le hpExact hEc_UA hEc_PQ hp_le hp_Ec
      rw [hwFn_eq_wExt]; simp only [hp_E, ↓reduceIte, vFn]
      have hdiv : (fromHalf p.1 - 263) / 2 = p.1 := by unfold fromHalf; omega
      rw [hdiv]
    · have hz : evalSparseV v k = 0 := by omega
      rw [hz, Nat.cast_zero, zero_div]
      unfold hwFn wExt; split_ifs with h0
      · dsimp only [vFn]; simp only [h0.2, ↓reduceIte]
        have hEU : EGK P s ⊆ UGK := Finset.sdiff_subset
        obtain ⟨hx', _, hxeq, _⟩ := mem_UGK_iff.mp (hEU h0.2)
        have h1 : (263 + 2 * k).toNat = fromHalf hx' := hxeq
        have h2 : ((fromHalf hx' - 263) / 2 : ℕ) = hx' := by unfold fromHalf; omega
        have h3 : (hx' : ℤ) = k := by unfold fromHalf at h1; omega
        rw [h1, h2, h3, hz, Nat.cast_zero, zero_div]
      · rfl
  have hv_valid : validGK P s vFn := by
    refine valid_of_half_poly_eq ht hs_eq (fun x hx => ?_) (fun hr => ?_)
    · dsimp only [vFn]; simp only [hx, ↓reduceIte]
      refine ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le, ?_⟩
      rw [div_le_one hM_pos]
      exact Nat.cast_le.mpr (heval_le_M _)
    · simp only [hhw_vFn, ← Finset.sum_div]
      congr 1
      have hp_toFinset : (bitsOfFast Pr).toFinset = halfSet P := by
        ext b; rw [List.mem_toFinset, mem_bitsOfFast_iff hinv.Pr_le]
        constructor
        · rintro ⟨hle, hbit⟩; exact (hpExact b hle).mp hbit
        · intro hb; exact ⟨halfSet_le_120 hPU hb, (hpExact b (halfSet_le_120 hPU hb)).mpr hb⟩
      have hsum_nat : ∀ f : ℕ → ℕ,
          ∑ hp ∈ halfSet P, (f hp : ℝ) = (((bitsOfFast Pr).foldl (fun acc hp => acc + f hp) 0 : ℕ) : ℝ) := fun f => by
        rw [foldl_add_eq_sum, zero_add, ← hp_toFinset, List.sum_toFinset _ (bitsOfFast_nodup hinv.Pr_le)]
        push_cast; rw [List.map_map]; rfl
      rw [hsum_nat (fun hp => evalSparseV v ((hp : ℤ) + hr)),
          hsum_nat (fun hp => evalSparseV v ((hp : ℤ) + hs - hr))]
      congr 1
      by_cases hhit : (∃ hp ∈ bitsOfFast Pr, evalSparseV v ((hp : ℤ) + hr) > 0) ∨
                      (∃ hp ∈ bitsOfFast Pr, evalSparseV v ((hp : ℤ) + hs - hr) > 0)
      · unfold checkSparsePolyV at hvPoly
        simp only [List.all_eq_true, Bool.and_eq_true] at hvPoly
        rcases hhit with ⟨hp, hpm, hpos⟩ | ⟨hp, hpm, hpos⟩
        · obtain ⟨p, hpv, hpeq⟩ := (heval_pos _).mp hpos
          have hcheck_hr := (hvPoly p hpv hp hpm).1
          unfold checkSparseHr at hcheck_hr
          dsimp only at hcheck_hr
          have hreq : (p.1 : ℤ) - (hp : ℤ) = hr := by omega
          rw [hreq, foldl_bind_int_eq (bitsOfFast Pr) (fun z => evalSparseV v (z + hr)),
              foldl_bind_int_eq (bitsOfFast Pr) (fun z => evalSparseV v (z + hs - hr))] at hcheck_hr
          exact beq_iff_eq.mp hcheck_hr
        · obtain ⟨p, hpv, hpeq⟩ := (heval_pos _).mp hpos
          have hcheck_hr := (hvPoly p hpv hp hpm).2
          unfold checkSparseHr at hcheck_hr
          dsimp only at hcheck_hr
          have hreq : (hp : ℤ) + hs - (p.1 : ℤ) = hr := by omega
          rw [hreq, foldl_bind_int_eq (bitsOfFast Pr) (fun z => evalSparseV v (z + hr)),
              foldl_bind_int_eq (bitsOfFast Pr) (fun z => evalSparseV v (z + hs - hr))] at hcheck_hr
          exact beq_iff_eq.mp hcheck_hr
      · push Not at hhit
        have hL0 : List.foldl (fun acc (hp : ℕ) => acc + evalSparseV v ((hp : ℤ) + hr)) 0 (bitsOfFast Pr) = 0 := by
          rw [foldl_add_eq_sum (bitsOfFast Pr) (fun hp => evalSparseV v ((hp : ℤ) + hr)) 0, zero_add]
          exact List.sum_eq_zero fun x hx => by
            obtain ⟨hp, hpm, rfl⟩ := List.mem_map.mp hx
            have := hhit.1 hp hpm; omega
        have hR0 : List.foldl (fun acc (hp : ℕ) => acc + evalSparseV v ((hp : ℤ) + hs - hr)) 0 (bitsOfFast Pr) = 0 := by
          rw [foldl_add_eq_sum (bitsOfFast Pr) (fun hp => evalSparseV v ((hp : ℤ) + hs - hr)) 0, zero_add]
          exact List.sum_eq_zero fun x hx => by
            obtain ⟨hp, hpm, rfl⟩ := List.mem_map.mp hx
            have := hhit.2 hp hpm; omega
        rw [hL0, hR0]
  by_contra hall
  push Not at hall
  have hv_in_S : ∀ p ∈ v, p.1 ∈ halfSet (suppGK P s w) := fun p hp =>
    hall p hp (hvAll p hp).2.1
  have hsupp_ne : (suppGK P s vFn).Nonempty := by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil v hvNe
    obtain ⟨_, hp_le, _, hp_Ec⟩ := hvAll p hp
    have hp_E : fromHalf p.1 ∈ EGK P s :=
      mem_EGK_of_mask ht hs_eq hinv.Pr_le hinv.Ec_le hpExact hEc_UA hEc_PQ hp_le hp_Ec
    refine ⟨fromHalf p.1, Finset.mem_filter.mpr ⟨hp_E, ?_⟩⟩
    have h1 := hhw_vFn (p.1 : ℤ)
    rw [hwFn_eq_wExt] at h1; simp only [hp_E, ↓reduceIte] at h1
    rw [h1]
    have hev : evalSparseV v (p.1 : ℤ) > 0 := (heval_pos _).mpr ⟨p, hp, rfl⟩
    exact div_pos (Nat.cast_pos.mpr hev) hM_pos
  have hsupp_sub : suppGK P s vFn ⊆ suppGK P s w := fun x hx => by
    obtain ⟨hxE, hxv⟩ := Finset.mem_filter.mp hx
    have hEU : EGK P s ⊆ UGK := Finset.sdiff_subset
    obtain ⟨hx', _, rfl, _⟩ := mem_UGK_iff.mp (hEU hxE)
    have h1 := hhw_vFn (hx' : ℤ)
    rw [hwFn_eq_wExt] at h1; simp only [hxE, ↓reduceIte] at h1
    rw [h1] at hxv
    have hev : evalSparseV v (hx' : ℤ) > 0 := by
      by_contra hle0; push Not at hle0
      have hz : evalSparseV v (hx' : ℤ) = 0 := by omega
      rw [hz, Nat.cast_zero, zero_div] at hxv; linarith
    obtain ⟨p, hp, hpeq⟩ := (heval_pos _).mp hev
    have hxeq : hx' = p.1 := by omega
    rw [hxeq]
    exact (mem_halfSet_iff hSU).mp (hv_in_S p hp)
  have hback := hmin vFn hv_valid hsupp_ne hsupp_sub
  have hd0_in_w : fromHalf hd0 ∈ suppGK P s w := (mem_halfSet_iff hSU).mp (Finset.min'_mem _ _)
  have hd0_in_v := hback hd0_in_w
  obtain ⟨hd0E, hd0v⟩ := Finset.mem_filter.mp hd0_in_v
  have h1 := hhw_vFn (hd0 : ℤ)
  rw [hwFn_eq_wExt] at h1; simp only [hd0E, ↓reduceIte] at h1
  rw [h1] at hd0v
  have hev : evalSparseV v (hd0 : ℤ) > 0 := by
    by_contra hle0; push Not at hle0
    have hz : evalSparseV v (hd0 : ℤ) = 0 := by omega
    rw [hz, Nat.cast_zero, zero_div] at hd0v; linarith
  obtain ⟨p, hp, hpeq⟩ := (heval_pos _).mp hev
  have hne := (hvAll p hp).2.2.1
  omega

/-! ## Section 7: `runStraight`, `runLeaf`, `verifyTree` Soundness -/

private lemma sound_runStraight {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    {w : ℕ → ℝ} (hval : validGK P s w)
    (h1 : ∃ x ∈ EGK P s, w x = 1) (hfrac : ∃ x ∈ EGK P s, 0 < w x ∧ w x < 1)
    (hmin : ∀ v, validGK P s v → (suppGK P s v).Nonempty →
      suppGK P s v ⊆ suppGK P s w → suppGK P s w ⊆ suppGK P s v)
    (hPne : (halfSet P).Nonempty) (hEne : (halfSet (suppGK P s w)).Nonempty) :
    ∀ fuel Pr Pc Er Ec st, StateInv P s w Pr Pc Er Ec →
      match runStraight hs ((halfSet P).min' hPne) ((halfSet P).max' hPne)
              ((halfSet (suppGK P s w)).min' hEne) ((halfSet (suppGK P s w)).max' hEne)
              fuel Pr Pc Er Ec st with
      | none => True
      | some none => False
      | some (some (Pr1, Pc1, Er1, Ec1)) => StateInv P s w Pr1 Pc1 Er1 Ec1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _; trivial
  | succ fuel ih =>
    intro Pr Pc Er Ec st hinv
    unfold runStraight
    dsimp only
    set p := popTok st
    by_cases h0 : (p.1 == 0) = true
    · rw [ite_eq_left h0]; exact hinv
    · rw [ite_eq_right h0]
      by_cases h2 : (p.1 == 2) = true
      · rw [ite_eq_left h2]
        have hc := sound_cleanForb ht hs_eq hinv
        cases hres : cleanForb hs Pr Pc Er Ec with
        | none => rw [hres] at hc; exact hc
        | some st' => rw [hres] at hc; exact ih st'.1 st'.2.1 st'.2.2.1 st'.2.2.2 p.2 hc
      · rw [ite_eq_right h2]
        by_cases h3 : (p.1 == 3) = true
        · rw [ite_eq_left h3]
          have ha := sound_asymScanFast ht hs_eq hval h1 hfrac hmin hPne hEne hinv
          cases hres : asymScanFast _ _ _ _ Pr Pc Er Ec with
          | none => rw [hres] at ha; exact ha
          | some st' => rw [hres] at ha; exact ih st'.1 st'.2.1 st'.2.2.1 st'.2.2.2 p.2 ha
        · rw [ite_eq_right h3]
          by_cases h4 : (p.1 == 4) = true
          · rw [ite_eq_left h4]
            set p2 := popTok p.2
            have hr := sound_runRowOps ht hs_eq hval p2.1 Pr Pc Er Ec p2.2 hinv
            cases hres : runRowOps hs p2.1 Pr Pc Er Ec p2.2 with
            | none => trivial
            | some val =>
              rw [hres] at hr
              rcases val with ⟨killed, Pr1, Pc1, Er1, Ec1, st3⟩
              cases killed
              · exact ih Pr1 Pc1 Er1 Ec1 st3 hr
              · exact hr
          · rw [ite_eq_right h4]
            by_cases h6 : (p.1 == 6) = true
            · rw [ite_eq_left h6]
              by_cases hsub : (maskSub Pc Pr != 0) = true
              · rw [ite_eq_left hsub]; trivial
              · rw [ite_eq_right hsub]
                have hpExact : ∀ b ≤ 120, testBit Pr b = true ↔ b ∈ halfSet P := fun b hb =>
                  ⟨hinv.Pr_sub b hb, fun hbm => by
                    have hsub0 : (maskSub Pc Pr == 0) = true := by
                      cases hm : (maskSub Pc Pr == 0)
                      · exfalso; apply hsub; simp [bne, hm]
                      · rfl
                    exact (maskSub_eq_zero_iff hinv.Pc_le hinv.Pr_le).mp hsub0 b hb (hinv.hP_sub b hbm)⟩
                set p2 := popTok p.2
                set p3 := readDualCoeffs p2.1 p2.2
                cases hres : checkDualNonneg hs Pr p3.1 (bitsOfFast Ec) 0 with
                | none => trivial
                | some dropM =>
                  have hinv1 := sound_dualDrop ht hs_eq hval hinv hpExact hres
                  exact ih Pr Pc Er (maskSub Ec dropM) p3.2 hinv1
            · rw [ite_eq_right h6]; trivial

private lemma sound_runLeaf {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    {w : ℕ → ℝ} (hval : validGK P s w)
    (h1 : ∃ x ∈ EGK P s, w x = 1) (hfrac : ∃ x ∈ EGK P s, 0 < w x ∧ w x < 1)
    (hmin : ∀ v, validGK P s v → (suppGK P s v).Nonempty →
      suppGK P s v ⊆ suppGK P s w → suppGK P s w ⊆ suppGK P s v)
    (hPne : (halfSet P).Nonempty) (hEne : (halfSet (suppGK P s w)).Nonempty) :
    ∀ fuel Pr Pc Er Ec st, StateInv P s w Pr Pc Er Ec →
      runLeaf hs ((halfSet P).min' hPne) ((halfSet P).max' hPne)
              ((halfSet (suppGK P s w)).min' hEne) ((halfSet (suppGK P s w)).max' hEne)
              fuel Pr Pc Er Ec st = true →
      Gk05Conclusion P s w := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; exact absurd h Bool.false_ne_true
  | succ fuel ih =>
    intro Pr Pc Er Ec st hinv hok
    unfold runLeaf at hok
    dsimp only at hok
    set p := popTok st
    have mk_hpExact : (maskSub Pc Pr != 0) = false → ∀ b ≤ 120, testBit Pr b = true ↔ b ∈ halfSet P :=
      fun hsub b hb => ⟨hinv.Pr_sub b hb, fun hbm => by
        have hsub0 : (maskSub Pc Pr == 0) = true := by
          cases hm : (maskSub Pc Pr == 0)
          · simp [bne, hm] at hsub
          · rfl
        exact (maskSub_eq_zero_iff hinv.Pc_le hinv.Pr_le).mp hsub0 b hb (hinv.hP_sub b hbm)⟩
    by_cases h0 : (p.1 == 0) = true
    · rw [ite_eq_left h0] at hok
      have hc := sound_cleanForb ht hs_eq hinv
      cases hres : cleanForb hs Pr Pc Er Ec with
      | none => rw [hres] at hc; exact hc.elim
      | some _ => rw [hres] at hok; exact absurd hok Bool.false_ne_true
    · rw [ite_eq_right h0] at hok
      by_cases h1' : (p.1 == 1) = true
      · rw [ite_eq_left h1'] at hok
        have ha := sound_asymScanFast ht hs_eq hval h1 hfrac hmin hPne hEne hinv
        cases hres : asymScanFast _ _ _ _ Pr Pc Er Ec with
        | none => rw [hres] at ha; exact ha.elim
        | some _ => rw [hres] at hok; exact absurd hok Bool.false_ne_true
      · rw [ite_eq_right h1'] at hok
        by_cases h2 : (p.1 == 2) = true
        · rw [ite_eq_left h2] at hok
          have hc := sound_cleanForb ht hs_eq hinv
          cases hres : cleanForb hs Pr Pc Er Ec with
          | none => rw [hres] at hc; exact hc.elim
          | some st' =>
            rw [hres] at hc hok
            exact ih st'.1 st'.2.1 st'.2.2.1 st'.2.2.2 p.2 hc hok
        · rw [ite_eq_right h2] at hok
          by_cases h3 : (p.1 == 3) = true
          · rw [ite_eq_left h3] at hok
            have ha := sound_asymScanFast ht hs_eq hval h1 hfrac hmin hPne hEne hinv
            cases hres : asymScanFast _ _ _ _ Pr Pc Er Ec with
            | none => rw [hres] at ha; exact ha.elim
            | some st' =>
              rw [hres] at ha hok
              exact ih st'.1 st'.2.1 st'.2.2.1 st'.2.2.2 p.2 ha hok
          · rw [ite_eq_right h3] at hok
            by_cases h4 : (p.1 == 4) = true
            · rw [ite_eq_left h4] at hok
              set p2 := popTok p.2
              have hr := sound_runRowOps ht hs_eq hval p2.1 Pr Pc Er Ec p2.2 hinv
              cases hres : runRowOps hs p2.1 Pr Pc Er Ec p2.2 with
              | none => rw [hres] at hok; exact absurd hok Bool.false_ne_true
              | some val =>
                rw [hres] at hr hok
                rcases val with ⟨killed, Pr1, Pc1, Er1, Ec1, st3⟩
                cases killed
                · exact ih Pr1 Pc1 Er1 Ec1 st3 hr hok
                · exact hr.elim
            · rw [ite_eq_right h4] at hok
              by_cases h6 : (p.1 == 6) = true
              · rw [ite_eq_left h6] at hok
                by_cases h6s : (maskSub Pc Pr != 0) = true
                · rw [ite_eq_left h6s] at hok; exact absurd hok Bool.false_ne_true
                · rw [ite_eq_right h6s] at hok
                  have hpExact := mk_hpExact (Bool.eq_false_iff.mpr h6s)
                  set p2 := popTok p.2
                  set p3 := readDualCoeffs p2.1 p2.2
                  cases hres : checkDualNonneg hs Pr p3.1 (bitsOfFast Ec) 0 with
                  | none => rw [hres] at hok; exact absurd hok Bool.false_ne_true
                  | some dropM =>
                    rw [hres] at hok
                    exact ih Pr Pc Er (maskSub Ec dropM) p3.2 (sound_dualDrop ht hs_eq hval hinv hpExact hres) hok
              · rw [ite_eq_right h6] at hok
                by_cases h7 : (p.1 == 7) = true
                · rw [ite_eq_left h7] at hok
                  by_cases h7s : (maskSub Pc Pr != 0 || !testBit Ec ((halfSet (suppGK P s w)).min' hEne)) = true
                  · rw [ite_eq_left h7s] at hok; exact absurd hok Bool.false_ne_true
                  · rw [ite_eq_right h7s] at hok
                    have hsubf : (maskSub Pc Pr != 0) = false := by
                      cases hm : (maskSub Pc Pr != 0)
                      · rfl
                      · exfalso; apply h7s; simp [hm]
                    have hpExact := mk_hpExact hsubf
                    exact (sound_leafAllEq ht hs_eq hval h1 hfrac hPne hEne hinv hpExact hok).elim
                · rw [ite_eq_right h7] at hok
                  by_cases h8 : (p.1 == 8) = true
                  · rw [ite_eq_left h8] at hok
                    by_cases h8s : (maskSub Pc Pr != 0) = true
                    · rw [ite_eq_left h8s] at hok; exact absurd hok Bool.false_ne_true
                    · rw [ite_eq_right h8s] at hok
                      simp only [Bool.and_eq_true] at hok
                      have hpExact := mk_hpExact (Bool.eq_false_iff.mpr h8s)
                      exact sound_leafFrac ht hs_eq hval h1 hinv hpExact hok.1 hok.2
                  · rw [ite_eq_right h8] at hok; exact absurd hok Bool.false_ne_true

private lemma sound_verifyTree {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    {w : ℕ → ℝ} (hval : validGK P s w)
    (h1 : ∃ x ∈ EGK P s, w x = 1) (hfrac : ∃ x ∈ EGK P s, 0 < w x ∧ w x < 1)
    (hmin : ∀ v, validGK P s v → (suppGK P s v).Nonempty →
      suppGK P s v ⊆ suppGK P s w → suppGK P s w ⊆ suppGK P s v)
    (hPne : (halfSet P).Nonempty) (hEne : (halfSet (suppGK P s w)).Nonempty) :
    ∀ fuel Pr Pc Er Ec c, StateInv P s w Pr Pc Er Ec →
      verifyTree hs ((halfSet P).min' hPne) ((halfSet P).max' hPne)
                 ((halfSet (suppGK P s w)).min' hEne) ((halfSet (suppGK P s w)).max' hEne)
                 fuel Pr Pc Er Ec c = true →
      Gk05Conclusion P s w := by
  have hPU : P ⊆ UGK := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have hSU : suppGK P s w ⊆ UGK := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; exact absurd h Bool.false_ne_true
  | succ fuel ih =>
    intro Pr Pc Er Ec c hinv hok
    cases c with
    | L wToks =>
      exact sound_runLeaf ht hs_eq hval h1 hfrac hmin hPne hEne 32 Pr Pc Er Ec (mkTokStream wToks) hinv hok
    | B wToks b l r =>
      unfold verifyTree at hok
      dsimp only at hok
      by_cases hb : b > 120
      · simp only [hb, ↓reduceIte] at hok; exact absurd hok Bool.false_ne_true
      · simp only [hb, ↓reduceIte] at hok
        have hst := sound_runStraight ht hs_eq hval h1 hfrac hmin hPne hEne 32 Pr Pc Er Ec (mkTokStream wToks) hinv
        cases hres : runStraight hs _ _ _ _ 32 Pr Pc Er Ec (mkTokStream wToks) with
        | none => rw [hres] at hok; exact absurd hok Bool.false_ne_true
        | some val =>
          rw [hres] at hst hok
          cases val with
          | none => exact hst.elim
          | some st1 =>
            rcases st1 with ⟨Pr1, Pc1, Er1, Ec1⟩
            dsimp only at hst hok
            simp only [Bool.and_eq_true] at hok
            have hble : b ≤ 120 := by omega
            by_cases hbP : b ∈ halfSet P
            · have hinvL : StateInv P s w (Nat.lor Pr1 (Nat.shiftLeft 1 b)) Pc1 Er1 Ec1 := by
                refine ⟨lor_le_maskAll hst.Pr_le (shiftLeft_one_le_maskAll hble), hst.Pc_le,
                  hst.Er_le, hst.Ec_le, fun x hx hbit => ?_, hst.hP_sub, hst.Er_sub, hst.hS_sub⟩
                rw [testBit_lor, Bool.or_eq_true, testBit_shiftLeft_one_true] at hbit
                rcases hbit with h1' | rfl
                · exact hst.Pr_sub x hx h1'
                · exact hbP
              exact ih _ _ _ _ l hinvL hok.1
            · have hinvR : StateInv P s w Pr1 (maskSub Pc1 (Nat.shiftLeft 1 b)) Er1 Ec1 := by
                refine ⟨hst.Pr_le, maskSub_le_maskAll hst.Pc_le, hst.Er_le, hst.Ec_le,
                  hst.Pr_sub, fun x hx => ?_, hst.Er_sub, hst.hS_sub⟩
                have hxle := halfSet_le_120 hPU hx
                rw [testBit_maskSub (shiftLeft_one_le_maskAll hble) hxle, hst.hP_sub x hx,
                    Bool.true_and, Bool.not_eq_true', testBit_shiftLeft_one]
                have hne : b ≠ x := fun h => hbP (h ▸ hx)
                simp [hne]
              exact ih _ _ _ _ r hinvR hok.2
    | P wToks v bs =>
      unfold verifyTree at hok
      have hst := sound_runStraight ht hs_eq hval h1 hfrac hmin hPne hEne 32 Pr Pc Er Ec (mkTokStream wToks) hinv
      cases hres : runStraight hs _ _ _ _ 32 Pr Pc Er Ec (mkTokStream wToks) with
      | none => rw [hres] at hok; exact absurd hok Bool.false_ne_true
      | some val =>
        rw [hres] at hst hok
        cases val with
        | none => exact hst.elim
        | some st1 =>
          rcases st1 with ⟨Pr1, Pc1, Er1, Ec1⟩
          dsimp only at hst hok
          by_cases hsub : (maskSub Pc1 Pr1 != 0) = true
          · rw [ite_eq_left hsub] at hok; exact absurd hok Bool.false_ne_true
          · rw [ite_eq_right hsub] at hok
            simp only [Bool.and_eq_true] at hok
            have hpExact : ∀ b ≤ 120, testBit Pr1 b = true ↔ b ∈ halfSet P := fun b hb =>
              ⟨hst.Pr_sub b hb, fun hbm => by
                have hsub0 : (maskSub Pc1 Pr1 == 0) = true := by
                  cases hm : (maskSub Pc1 Pr1 == 0)
                  · exfalso; apply hsub; simp [bne, hm]
                  · rfl
                exact (maskSub_eq_zero_iff hst.Pc_le hst.Pr_le).mp hsub0 b hb (hst.hP_sub b hbm)⟩
            obtain ⟨p, hpv, hple, hpnotS⟩ := sound_leafSplit_exists ht hs_eq hmin hEne hst hpExact hok.1
            have hrun_mem : ∀ (l1 : List (Nat × Nat)) (l2 : List CertTree),
                runSplitList (fun hx c => verifyTree hs ((halfSet P).min' hPne) ((halfSet P).max' hPne)
                  ((halfSet (suppGK P s w)).min' hEne) ((halfSet (suppGK P s w)).max' hEne)
                  fuel Pr1 Pc1 Er1 (maskSub Ec1 (Nat.shiftLeft 1 hx)) c) l1 l2 = true →
                ∀ q ∈ l1, ∃ c, verifyTree hs ((halfSet P).min' hPne) ((halfSet P).max' hPne)
                  ((halfSet (suppGK P s w)).min' hEne) ((halfSet (suppGK P s w)).max' hEne)
                  fuel Pr1 Pc1 Er1 (maskSub Ec1 (Nat.shiftLeft 1 q.1)) c = true := by
              intro l1
              induction l1 with
              | nil => intro _ _ _ h; cases h
              | cons a rest ihr =>
                intro l2 hr q hqm
                cases l2 with
                | nil => simp [runSplitList] at hr
                | cons c cs =>
                  unfold runSplitList at hr
                  simp only [Bool.and_eq_true] at hr
                  rcases List.mem_cons.mp hqm with rfl | hqr
                  · exact ⟨c, hr.1⟩
                  · exact ihr cs hr.2 q hqr
            obtain ⟨c, hc_ok⟩ := hrun_mem v bs hok.2 p hpv
            have hinv_drop : StateInv P s w Pr1 Pc1 Er1 (maskSub Ec1 (Nat.shiftLeft 1 p.1)) := by
              refine ⟨hst.Pr_le, hst.Pc_le, hst.Er_le, maskSub_le_maskAll hst.Ec_le,
                hst.Pr_sub, hst.hP_sub, hst.Er_sub, fun x hx => ?_⟩
              have hxle := halfSet_le_120 hSU hx
              rw [testBit_maskSub (shiftLeft_one_le_maskAll hple) hxle, hst.hS_sub x hx,
                  Bool.true_and, Bool.not_eq_true', testBit_shiftLeft_one]
              have hne : p.1 ≠ x := fun h => hpnotS (h ▸ hx)
              simp [hne]
            exact ih _ _ _ _ c hinv_drop hc_ok

/-! ## Section 8: Top-Level Soundness Theorem `soundness_checkForSCert` -/

theorem soundness_checkForSCert {P : Finset ℕ} {s hs : ℤ}
    (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    {w : ℕ → ℝ} (hval : validGK P s w)
    (h1 : ∃ x ∈ EGK P s, w x = 1) (hfrac : ∃ x ∈ EGK P s, 0 < w x ∧ w x < 1)
    (hmin : ∀ v, validGK P s v → (suppGK P s v).Nonempty →
      suppGK P s v ⊆ suppGK P s w → suppGK P s w ⊆ suppGK P s v)
    {sCerts : List (List (List CertTree))}
    (hcert : checkForSCert hs sCerts = true) :
    Gk05Conclusion P s w := by
  obtain ⟨hmem, hs_ne, hPA, hQU, hdisjPQ, hdisjQA⟩ := Finset.mem_filter.mp ht
  obtain ⟨hPU, hsI⟩ := Finset.mem_product.mp hmem
  have hPU' : P ⊆ UGK := Finset.mem_powerset.mp hPU
  have hSU : suppGK P s w ⊆ UGK := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPne : (halfSet P).Nonempty := by
    obtain ⟨a, ha⟩ := hPA
    exact halfSet_nonempty ⟨a, (Finset.mem_inter.mp ha).1⟩
  have hEne : (halfSet (suppGK P s w)).Nonempty := by
    obtain ⟨x, hxE, hxw⟩ := h1
    exact halfSet_nonempty ⟨x, Finset.mem_filter.mpr ⟨hxE, by linarith⟩⟩
  set hp0 := (halfSet P).min' hPne
  set hp1 := (halfSet P).max' hPne
  set hd0 := (halfSet (suppGK P s w)).min' hEne
  set hd1 := (halfSet (suppGK P s w)).max' hEne
  have hp0_mem : hp0 ∈ halfSet P := Finset.min'_mem _ _
  have hp1_mem : hp1 ∈ halfSet P := Finset.max'_mem _ _
  have hd0_mem : hd0 ∈ halfSet (suppGK P s w) := Finset.min'_mem _ _
  have hd1_mem : hd1 ∈ halfSet (suppGK P s w) := Finset.max'_mem _ _
  have hp0_le : hp0 ≤ 120 := halfSet_le_120 hPU' hp0_mem
  have hp1_le : hp1 ≤ 120 := halfSet_le_120 hPU' hp1_mem
  have hd0_le : hd0 ≤ 120 := halfSet_le_120 hSU hd0_mem
  have hd1_le : hd1 ≤ 120 := halfSet_le_120 hSU hd1_mem
  have hp_lt : hp0 < hp1 := by
    have hle : hp0 ≤ hp1 := Finset.min'_le _ _ hp1_mem
    by_contra hge
    have heq : hp0 = hp1 := by omega
    apply not_symmetric_P ht hs_eq hval h1 hfrac hmin hPne hEne
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [Finset.min'_mem, Finset.max'_mem]
  have hd_lt : hd0 < hd1 := by
    have hle : hd0 ≤ hd1 := Finset.min'_le _ _ hd1_mem
    by_contra hge
    have heq : hd0 = hd1 := by omega
    obtain ⟨x1, hx1E, hx1w⟩ := h1
    obtain ⟨xf, hxfE, hxf0, hxf1⟩ := hfrac
    have hx1S : x1 ∈ suppGK P s w := Finset.mem_filter.mpr ⟨hx1E, by linarith⟩
    have hxfS : xf ∈ suppGK P s w := Finset.mem_filter.mpr ⟨hxfE, hxf0⟩
    obtain ⟨hx1, _, rfl, _⟩ := mem_UGK_iff.mp (hSU hx1S)
    obtain ⟨hxf, _, rfl, _⟩ := mem_UGK_iff.mp (hSU hxfS)
    have h1a := Finset.min'_le _ hx1 ((mem_halfSet_iff hSU).mpr hx1S)
    have h1b := Finset.le_max' _ hx1 ((mem_halfSet_iff hSU).mpr hx1S)
    have h2a := Finset.min'_le _ hxf ((mem_halfSet_iff hSU).mpr hxfS)
    have h2b := Finset.le_max' _ hxf ((mem_halfSet_iff hSU).mpr hxfS)
    have hsame : hx1 = hxf := by omega
    rw [hsame] at hx1w; linarith
  set gxMask := Nat.land maskU (shiftMask maskUA (-hs))
  have hgx_le : gxMask ≤ maskAll := land_le_maskAll_left maskU_le
  have hP_in_gx : ∀ b ∈ halfSet P, testBit gxMask b = true := by
    intro b hb
    have hble := halfSet_le_120 hPU' hb
    have hbP : fromHalf b ∈ P := (mem_halfSet_iff hPU').mp hb
    obtain ⟨b', _, hb'eq, hbU⟩ := mem_UGK_iff.mp (hPU' hbP)
    have hbeq : b = b' := fromHalf_injective hb'eq
    subst hbeq
    have hqQ : ((fromHalf b : ℤ) + s).toNat ∈ QGK P s := by
      rw [QGK_eq_image]; exact Finset.mem_image_of_mem _ hbP
    have hqU : ((fromHalf b : ℤ) + s).toNat ∈ UGK := hQU hqQ
    have hqNA : ((fromHalf b : ℤ) + s).toNat ∉ AGK := Finset.disjoint_left.mp hdisjQA hqQ
    obtain ⟨q, hqle, hqeq, hqUA⟩ := mem_UGK_sdiff_AGK_iff.mp ⟨hqU, hqNA⟩
    have hcast := toNat_add_s_eq (hPU' hbP) hsI
    rw [hqeq] at hcast
    have hbq : (b : ℤ) = (q : ℤ) + (-hs) := by unfold fromHalf at hcast; omega
    dsimp only [gxMask]
    rw [testBit_land, Bool.and_eq_true, testBit_shiftMask_iff maskUA_le hble]
    exact ⟨hbU, q, hqle, hbq, hqUA⟩
  have hS_in_UA : ∀ b ∈ halfSet (suppGK P s w), testBit maskUA b = true := by
    intro b hb
    have hbE : fromHalf b ∈ EGK P s := (Finset.mem_filter.mp ((mem_halfSet_iff hSU).mp hb)).1
    have hbU : fromHalf b ∈ UGK := (Finset.mem_sdiff.mp hbE).1
    have hbNA : fromHalf b ∉ AGK := fun hA =>
      (Finset.mem_sdiff.mp hbE).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hA))
    obtain ⟨b', _, hb'eq, hbUA⟩ := mem_UGK_sdiff_AGK_iff.mp ⟨hbU, hbNA⟩
    rwa [fromHalf_injective hb'eq]
  have hgxA : (Nat.land gxMask maskA == 0) = false := by
    apply Bool.eq_false_iff.mpr; intro h0
    obtain ⟨a, ha⟩ := hPA
    obtain ⟨haP, haA⟩ := Finset.mem_inter.mp ha
    obtain ⟨ha', hale, rfl, hbitA⟩ := mem_AGK_inter_UGK_iff.mp ⟨haA, hPU' haP⟩
    exact (land_eq_zero_iff hgx_le maskA_le).mp h0 ha' hale ⟨hP_in_gx ha' ((mem_halfSet_iff hPU').mpr haP), hbitA⟩
  have hcert' : checkForSCertLoop hs gxMask hUAList (bitsOfFast gxMask) sCerts = true := by
    unfold checkForSCert at hcert
    dsimp only at hcert
    change (if (Nat.land gxMask maskA == 0) = true then true
      else checkForSCertLoop hs gxMask hUAList (bitsOfFast gxMask) sCerts) = true at hcert
    simp only [hgxA, Bool.false_eq_true, ↓reduceIte] at hcert
    exact hcert
  have hgx_sorted : (bitsOfFast gxMask).Pairwise (· < ·) := bitsOfFast_sorted hgx_le
  have hloop_hp0 : ∀ (l : List Nat) (sc : List (List (List CertTree))),
      l.Pairwise (· < ·) →
      checkForSCertLoop hs gxMask hUAList l sc = true →
      hp0 ∈ l → hp1 ∈ l →
      ∃ rest c0, hp1 ∈ rest ∧ checkHp0Cert hs gxMask hUAList hp0 rest c0 = true := by
    intro l
    induction l with
    | nil => intro _ _ _ h _; cases h
    | cons a rest ih =>
      intro sc hpw hok h0 h1'
      cases sc with
      | nil => simp [checkForSCertLoop] at hok
      | cons c0 cs =>
        unfold checkForSCertLoop at hok
        simp only [Bool.and_eq_true] at hok
        rcases List.pairwise_cons.mp hpw with ⟨hlt_a, hpw_r⟩
        rcases List.mem_cons.mp h0 with rfl | h0r
        · rcases List.mem_cons.mp h1' with heq | h1r
          · omega
          · exact ⟨rest, c0, h1r, hok.1⟩
        · rcases List.mem_cons.mp h1' with rfl | h1r
          · have := hlt_a hp0 h0r; omega
          · exact ih cs hpw_r hok.2 h0r h1r
  have hp0_gx : hp0 ∈ bitsOfFast gxMask := (mem_bitsOfFast_iff hgx_le).mpr ⟨hp0_le, hP_in_gx hp0 hp0_mem⟩
  have hp1_gx : hp1 ∈ bitsOfFast gxMask := (mem_bitsOfFast_iff hgx_le).mpr ⟨hp1_le, hP_in_gx hp1 hp1_mem⟩
  obtain ⟨rest, c0, hp1_rest, hhp0_ok⟩ := hloop_hp0 (bitsOfFast gxMask) sCerts hgx_sorted hcert' hp0_gx hp1_gx
  have hno_shift : ((hp0 : Int) + hs == (hp1 : Int) || (hp1 : Int) + hs == (hp0 : Int)) = false := by
    apply Bool.eq_false_iff.mpr; intro htrue
    simp only [Bool.or_eq_true, beq_iff_eq] at htrue
    have hp0P : fromHalf hp0 ∈ P := (mem_halfSet_iff hPU').mp hp0_mem
    have hp1P : fromHalf hp1 ∈ P := (mem_halfSet_iff hPU').mp hp1_mem
    rcases htrue with hEq | hEq
    · have hcast := toNat_add_s_eq (hPU' hp0P) hsI
      have hqEq : ((fromHalf hp0 : ℤ) + s).toNat = fromHalf hp1 := by unfold fromHalf at hcast ⊢; omega
      have hp1Q : fromHalf hp1 ∈ QGK P s := by rw [QGK_eq_image, ← hqEq]; exact Finset.mem_image_of_mem _ hp0P
      exact Finset.disjoint_left.mp hdisjPQ hp1P hp1Q
    · have hcast := toNat_add_s_eq (hPU' hp1P) hsI
      have hqEq : ((fromHalf hp1 : ℤ) + s).toNat = fromHalf hp0 := by unfold fromHalf at hcast ⊢; omega
      have hp0Q : fromHalf hp0 ∈ QGK P s := by rw [QGK_eq_image, ← hqEq]; exact Finset.mem_image_of_mem _ hp1P
      exact Finset.disjoint_left.mp hdisjPQ hp0P hp0Q
  set Pc0 := Nat.land gxMask (rangeMask hp0 hp1)
  have hPc0_le : Pc0 ≤ maskAll := land_le_maskAll_left hgx_le
  have hP_in_Pc0 : ∀ b ∈ halfSet P, testBit Pc0 b = true := fun b hb => by
    have hble := halfSet_le_120 hPU' hb
    dsimp only [Pc0]
    rw [testBit_land, Bool.and_eq_true, testBit_rangeMask_iff hp_lt.le hble]
    exact ⟨hP_in_gx b hb, Finset.min'_le _ b hb, Finset.le_max' _ b hb⟩
  have hPc0_A : (Nat.land Pc0 maskA == 0) = false := by
    apply Bool.eq_false_iff.mpr; intro h0
    obtain ⟨a, ha⟩ := hPA
    obtain ⟨haP, haA⟩ := Finset.mem_inter.mp ha
    obtain ⟨ha', hale, rfl, hbitA⟩ := mem_AGK_inter_UGK_iff.mp ⟨haA, hPU' haP⟩
    exact (land_eq_zero_iff hPc0_le maskA_le).mp h0 ha' hale ⟨hP_in_Pc0 ha' ((mem_halfSet_iff hPU').mpr haP), hbitA⟩
  have hloop_hp1 : ∀ (l : List Nat) (pc : List (List CertTree)),
      checkHp0Cert hs gxMask hUAList hp0 l pc = true →
      hp1 ∈ l → ∃ pairC, checkPairCert hs Pc0 hp0 hp1 hUAList pairC = true := by
    intro l
    induction l with
    | nil => intro _ _ h; cases h
    | cons a rs ih =>
      intro pc hok hmem
      unfold checkHp0Cert at hok
      dsimp only at hok
      rcases List.mem_cons.mp hmem with rfl | hmr
      · rw [hno_shift] at hok
        simp only [Bool.false_eq_true, ↓reduceIte] at hok
        have hPc0_A' : ¬ (Nat.land (Nat.land gxMask (rangeMask hp0 hp1)) maskA == 0) = true := by
          rw [show Nat.land gxMask (rangeMask hp0 hp1) = Pc0 from rfl, hPc0_A]
          exact Bool.false_ne_true
        rw [ite_eq_right hPc0_A'] at hok
        cases pc with
        | nil => exact absurd hok Bool.false_ne_true
        | cons c1 cs =>
          simp only [Bool.and_eq_true] at hok
          exact ⟨c1, hok.1⟩
      · by_cases hs1 : ((hp0 : Int) + hs == (a : Int) || (a : Int) + hs == (hp0 : Int)) = true
        · rw [ite_eq_left hs1] at hok; exact ih pc hok hmr
        · rw [ite_eq_right hs1] at hok
          by_cases hA1 : (Nat.land (Nat.land gxMask (rangeMask hp0 a)) maskA == 0) = true
          · rw [ite_eq_left hA1] at hok; exact ih pc hok hmr
          · rw [ite_eq_right hA1] at hok
            cases pc with
            | nil => exact absurd hok Bool.false_ne_true
            | cons _ cs =>
              simp only [Bool.and_eq_true] at hok
              exact ih cs hok.2 hmr
  obtain ⟨pairC, hpair_ok⟩ := hloop_hp1 rest c0 hhp0_ok hp1_rest
  obtain ⟨hsum_eq, _, _⟩ := half_min_max_eq ht hs_eq hval hPne hEne
  have hsum_eq' : (hd0 : ℤ) + (hd1 : ℤ) = (hp0 : ℤ) + (hp1 : ℤ) + hs := hsum_eq
  have hd1_int : (hp0 : ℤ) + (hp1 : ℤ) + hs - (hd0 : ℤ) = (hd1 : ℤ) := by omega
  have hd0_in_hUA : hd0 ∈ hUAList := by
    rw [hUAList_eq, mem_bitsOfFast_iff maskUA_le]; exact ⟨hd0_le, hS_in_UA hd0 hd0_mem⟩
  have hd1_UA : testBit maskUA hd1 = true := hS_in_UA hd1 hd1_mem
  have hnot_hit : ∀ d : ℕ, d ∈ halfSet (suppGK P s w) →
      (d : ℤ) ≠ (hp0 : ℤ) ∧ (d : ℤ) ≠ (hp1 : ℤ) ∧ (d : ℤ) ≠ (hp0 : ℤ) + hs ∧ (d : ℤ) ≠ (hp1 : ℤ) + hs := by
    intro d hdS
    have hdE : fromHalf d ∈ EGK P s := (Finset.mem_filter.mp ((mem_halfSet_iff hSU).mp hdS)).1
    have hp0P : fromHalf hp0 ∈ P := (mem_halfSet_iff hPU').mp hp0_mem
    have hp1P : fromHalf hp1 ∈ P := (mem_halfSet_iff hPU').mp hp1_mem
    have hdisjPE : Disjoint P (EGK P s) := Finset.disjoint_left.mpr fun x hxP hxE =>
      (Finset.mem_sdiff.mp hxE).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hxP))
    have hdisjQE : Disjoint (QGK P s) (EGK P s) := Finset.disjoint_left.mpr fun x hxQ hxE =>
      (Finset.mem_sdiff.mp hxE).2 (Finset.mem_union_right _ hxQ)
    refine ⟨fun h => Finset.disjoint_left.mp hdisjPE hp0P (by rw [← show d = hp0 by omega]; exact hdE),
            fun h => Finset.disjoint_left.mp hdisjPE hp1P (by rw [← show d = hp1 by omega]; exact hdE),
            fun h => ?_, fun h => ?_⟩
    · have hcast := toNat_add_s_eq (hPU' hp0P) hsI
      have hqEq : ((fromHalf hp0 : ℤ) + s).toNat = fromHalf d := by unfold fromHalf at hcast ⊢; omega
      have hdQ : fromHalf d ∈ QGK P s := by rw [QGK_eq_image, ← hqEq]; exact Finset.mem_image_of_mem _ hp0P
      exact Finset.disjoint_left.mp hdisjQE hdQ hdE
    · have hcast := toNat_add_s_eq (hPU' hp1P) hsI
      have hqEq : ((fromHalf hp1 : ℤ) + s).toNat = fromHalf d := by unfold fromHalf at hcast ⊢; omega
      have hdQ : fromHalf d ∈ QGK P s := by rw [QGK_eq_image, ← hqEq]; exact Finset.mem_image_of_mem _ hp1P
      exact Finset.disjoint_left.mp hdisjQE hdQ hdE
  have hnh0 := hnot_hit hd0 hd0_mem
  have hnh1 := hnot_hit hd1 hd1_mem
  set Pr0 := Nat.lor (Nat.shiftLeft 1 hp0) (Nat.shiftLeft 1 hp1)
  set Er0 := Nat.lor (Nat.shiftLeft 1 hd0) (Nat.shiftLeft 1 hd1)
  set Ec0 := Nat.land maskUA (rangeMask hd0 hd1)
  have hinv0 : StateInv P s w Pr0 Pc0 Er0 Ec0 := by
    refine ⟨lor_le_maskAll (shiftLeft_one_le_maskAll hp0_le) (shiftLeft_one_le_maskAll hp1_le),
      hPc0_le,
      lor_le_maskAll (shiftLeft_one_le_maskAll hd0_le) (shiftLeft_one_le_maskAll hd1_le),
      land_le_maskAll_left maskUA_le,
      fun b _ hbit => ?_, hP_in_Pc0, fun b _ hbit => ?_, fun b hb => ?_⟩
    · rw [testBit_lor, Bool.or_eq_true, testBit_shiftLeft_one_true, testBit_shiftLeft_one_true] at hbit
      rcases hbit with rfl | rfl <;> assumption
    · rw [testBit_lor, Bool.or_eq_true, testBit_shiftLeft_one_true, testBit_shiftLeft_one_true] at hbit
      rcases hbit with rfl | rfl <;> assumption
    · have hble := halfSet_le_120 hSU hb
      dsimp only [Ec0]
      rw [testBit_land, Bool.and_eq_true, testBit_rangeMask_iff hd_lt.le hble]
      exact ⟨hS_in_UA b hb, Finset.min'_le _ b hb, Finset.le_max' _ b hb⟩
  have hloop_hd0 : ∀ (l : List Nat) (qc : List CertTree),
      checkPairCert hs Pc0 hp0 hp1 l qc = true →
      hd0 ∈ l → Gk05Conclusion P s w := by
    intro l
    induction l with
    | nil => intro _ _ h; cases h
    | cons d rs ih =>
      intro qc hok hmem
      unfold checkPairCert at hok
      dsimp only at hok
      rcases List.mem_cons.mp hmem with rfl | hmr
      · have hcond1 : (((hp0 : ℤ) + (hp1 : ℤ) + hs - (hd0 : ℤ) ≤ (hd0 : ℤ)) ||
            ((hp0 : ℤ) + (hp1 : ℤ) + hs - (hd0 : ℤ) > 120)) = false := by
          rw [hd1_int]; simp; omega
        have hto : ((hp0 : ℤ) + (hp1 : ℤ) + hs - (hd0 : ℤ)).toNat = hd1 := by rw [hd1_int]; simp
        have hcond2 : (!testBit maskUA hd1) = false := by simp [hd1_UA]
        have hcond3 : ((hd0 : Int) == (hp0 : Int) || (hd0 : Int) == (hp1 : Int) ||
            (hd0 : Int) == (hp0 : Int) + hs || (hd0 : Int) == (hp1 : Int) + hs ||
            (hd1 : Int) == (hp0 : Int) || (hd1 : Int) == (hp1 : Int) ||
            (hd1 : Int) == (hp0 : Int) + hs || (hd1 : Int) == (hp1 : Int) + hs) = false := by
          simp [hnh0.1, hnh0.2.1, hnh0.2.2.1, hnh0.2.2.2, hnh1.1, hnh1.2.1, hnh1.2.2.1, hnh1.2.2.2]
        simp only [hcond1, Bool.false_eq_true, ↓reduceIte, hto, hcond2, hcond3] at hok
        have hc := sound_cleanForb ht hs_eq hinv0
        cases hres1 : cleanForb hs Pr0 Pc0 Er0 Ec0 with
        | none => rw [hres1] at hc; exact hc.elim
        | some st1 =>
          rw [hres1] at hc hok
          rcases st1 with ⟨Pr1, Pc1, Er1, Ec1⟩
          dsimp only at hc hok
          have ha := sound_asymScanFast ht hs_eq hval h1 hfrac hmin hPne hEne hc
          cases hres2 : asymScanFast hp0 hp1 hd0 hd1 Pr1 Pc1 Er1 Ec1 with
          | none => rw [hres2] at ha; exact ha.elim
          | some st2 =>
            rw [hres2] at ha hok
            rcases st2 with ⟨Pr2, Pc2, Er2, Ec2⟩
            dsimp only at ha hok
            cases qc with
            | nil => exact absurd hok Bool.false_ne_true
            | cons c _ =>
              simp only [Bool.and_eq_true] at hok
              exact sound_verifyTree ht hs_eq hval h1 hfrac hmin hPne hEne 24 Pr2 Pc2 Er2 Ec2 c ha hok.1
      · split_ifs at hok
        · exact ih qc hok hmr
        · exact ih qc hok hmr
        · exact ih qc hok hmr
        · cases hres1 : cleanForb hs _ Pc0 _ _ with
          | none => rw [hres1] at hok; exact ih qc hok hmr
          | some st1 =>
            rw [hres1] at hok
            rcases st1 with ⟨Pr1, Pc1, Er1, Ec1⟩
            dsimp only at hok
            cases hres2 : asymScanFast hp0 hp1 d _ Pr1 Pc1 Er1 Ec1 with
            | none => rw [hres2] at hok; exact ih qc hok hmr
            | some st2 =>
              rw [hres2] at hok
              rcases st2 with ⟨Pr2, Pc2, Er2, Ec2⟩
              dsimp only at hok
              cases qc with
              | nil => exact absurd hok Bool.false_ne_true
              | cons _ qRest =>
                simp only [Bool.and_eq_true] at hok
                exact ih qRest hok.2 hmr
  exact hloop_hd0 hUAList pairC hpair_ok hd0_in_hUA

end

end Gk05
