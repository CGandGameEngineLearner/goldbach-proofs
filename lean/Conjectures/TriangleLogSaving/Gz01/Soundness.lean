import Mathlib
import Conjectures.TriangleLogSaving.Gz01.BitLemmas
import Conjectures.TriangleLogSaving.Gz01.Algebra

namespace Gz01

def shiftZ (shNeg : Bool) (shAbs : Nat) : ℤ :=
  if shNeg then -(shAbs : ℤ) else (shAbs : ℤ)

def shiftNat (shNeg : Bool) (shAbs a : Nat) : Nat :=
  if shNeg then a - shAbs else a + shAbs

def shiftSet (A : Finset ℕ) (shNeg : Bool) (shAbs : Nat) : Finset ℕ :=
  A.image (shiftNat shNeg shAbs)

def cong128 (S T : Finset ℕ) : Prop :=
  ∃ a : ℤ, ∃ sg : ℤ, (sg = 1 ∨ sg = -1) ∧
    (∀ x : ℤ, (∃ y ∈ S, x = a + sg * (y : ℤ)) ↔ ∃ z ∈ T, x = (z : ℤ))

structure Valid128 (W A : Finset ℕ) (shNeg : Bool) (shAbs Wdom Tdom : Nat) : Prop where
  hWdom : Wdom < 2 ^ 128
  hTdom : Tdom < 2 ^ 128
  hshPos : 0 < shAbs
  hWsub : W ⊆ maskSet Wdom
  hAsub : A ⊆ maskSet Wdom
  hAsh : ∀ a ∈ A, (if shNeg then shAbs ≤ a else a + shAbs < 128) ∧
    Tdom.testBit (shiftNat shNeg shAbs a) = true
  hdisjWA : Disjoint W A
  hdisjWT : Disjoint W (shiftSet A shNeg shAbs)
  hdisjAT : Disjoint A (shiftSet A shNeg shAbs)
  hWne : W.Nonempty
  hAne : A.Nonempty
  hWcard : 3 ≤ W.card
  hAcard : 3 ≤ A.card
  hnsW : ∀ c : ℤ, ∃ w ∈ W, ∀ w' ∈ W, (w' : ℤ) ≠ c - (w : ℤ)
  hnsA : ∀ c : ℤ, ∃ a ∈ A, ∀ a' ∈ A, (a' : ℤ) ≠ c - (a : ℤ)
  hmix : ∀ d : ℤ,
    (A.filter fun (a : ℕ) => ∃ w ∈ W, (w : ℤ) - (a : ℤ) = d).card =
    (A.filter fun (a : ℕ) => ∃ w ∈ W, (w : ℤ) - (a : ℤ) = shiftZ shNeg shAbs - d).card
  hend : (W.min' hWne : ℤ) + (W.max' hWne : ℤ) =
    (A.min' hAne : ℤ) + (A.max' hAne : ℤ) + shiftZ shNeg shAbs
  hncong : ¬ cong128 (W ∪ A) (W ∪ shiftSet A shNeg shAbs)

def ModeBad (mode : Nat) (W A : Finset ℕ) (shNeg : Bool) (shAbs : Nat) : Prop :=
  let S := W ∪ A
  let T := W ∪ shiftSet A shNeg shAbs
  let Bm := maskSet B128
  if mode = 0 then 18 < S.card
  else if mode = 1 then 21 < S.card
  else
    21 < S.card ∨
    ((S \ Bm).card ≤ 2 ∧ (T \ Bm).card ≤ 2 ∧ 18 < S.card) ∨
    ((S \ Bm).card ≤ 1 ∧ (T \ Bm).card ≤ 1 ∧ 15 < S.card) ∨
    ((S \ Bm).card ≤ 0 ∧ (T \ Bm).card ≤ 0 ∧ 12 < S.card)

structure Fits (W A : Finset ℕ) (st : St) : Prop where
  hWi_lt : st.Wi < 2 ^ 128
  hWc_lt : st.Wc < 2 ^ 128
  hAi_lt : st.Ai < 2 ^ 128
  hAc_lt : st.Ac < 2 ^ 128
  hWi_sub : maskSet st.Wi ⊆ W
  hW_sub : W ⊆ maskSet st.Wc
  hAi_sub : maskSet st.Ai ⊆ A
  hA_sub : A ⊆ maskSet st.Ac

lemma shiftNat_int {shNeg : Bool} {shAbs a : Nat}
    (h : if shNeg then shAbs ≤ a else a + shAbs < 128) :
    (shiftNat shNeg shAbs a : ℤ) = (a : ℤ) + shiftZ shNeg shAbs := by
  unfold shiftNat shiftZ
  cases shNeg <;> simp only [↓reduceIte, Bool.false_eq_true] at h ⊢ <;> omega

lemma shiftNat_lt {shNeg : Bool} {shAbs a : Nat} (ha : a < 128)
    (h : if shNeg then shAbs ≤ a else a + shAbs < 128) :
    shiftNat shNeg shAbs a < 128 := by
  unfold shiftNat
  cases shNeg <;> simp only [↓reduceIte, Bool.false_eq_true] at h ⊢ <;> omega

lemma shiftSet_card {W A : Finset ℕ} {shNeg : Bool} {shAbs Wdom Tdom : Nat}
    (hv : Valid128 W A shNeg shAbs Wdom Tdom) :
    (shiftSet A shNeg shAbs).card = A.card := by
  unfold shiftSet
  apply Finset.card_image_of_injOn
  intro a1 ha1 a2 ha2 heq
  have h1 := shiftNat_int (hv.hAsh a1 ha1).1
  have h2 := shiftNat_int (hv.hAsh a2 ha2).1
  omega

lemma card_S_eq_T {W A : Finset ℕ} {shNeg : Bool} {shAbs Wdom Tdom : Nat}
    (hv : Valid128 W A shNeg shAbs Wdom Tdom) :
    (W ∪ A).card = (W ∪ shiftSet A shNeg shAbs).card := by
  rw [Finset.card_union_of_disjoint hv.hdisjWA,
      Finset.card_union_of_disjoint hv.hdisjWT, shiftSet_card hv]

lemma mem_maskSet_lor (a b k : Nat) :
    k ∈ maskSet (Nat.lor a b) ↔ k ∈ maskSet a ∨ k ∈ maskSet b := by
  simp only [mem_maskSet, testBit_lor', Bool.or_eq_true]
  tauto

lemma mem_maskSet_land (a b k : Nat) :
    k ∈ maskSet (Nat.land a b) ↔ k ∈ maskSet a ∧ k ∈ maskSet b := by
  simp only [mem_maskSet, testBit_land', Bool.and_eq_true]
  tauto

lemma mem_maskSet_msub (a b k : Nat) :
    k ∈ maskSet (msub a b) ↔ k ∈ maskSet a ∧ k ∉ maskSet b := by
  simp only [mem_maskSet, testBit_msub, Bool.and_eq_true, Bool.not_eq_true', not_and]
  constructor
  · rintro ⟨hk, ha, hb⟩
    exact ⟨⟨hk, ha⟩, fun _ => by rw [hb]; exact Bool.noConfusion⟩
  · rintro ⟨⟨hk, ha⟩, hnb⟩
    refine ⟨hk, ha, ?_⟩
    cases hb : b.testBit k
    · rfl
    · exact absurd hb (hnb hk)

lemma maskSet_lor (a b : Nat) : maskSet (Nat.lor a b) = maskSet a ∪ maskSet b := by
  ext k; rw [mem_maskSet_lor, Finset.mem_union]

lemma maskSet_land (a b : Nat) : maskSet (Nat.land a b) = maskSet a ∩ maskSet b := by
  ext k; rw [mem_maskSet_land, Finset.mem_inter]

lemma maskSet_msub (a b : Nat) : maskSet (msub a b) = maskSet a \ maskSet b := by
  ext k; rw [mem_maskSet_msub, Finset.mem_sdiff]

lemma maskSet_sh128_sub {W A : Finset ℕ} {shNeg : Bool} {shAbs Wdom Tdom : Nat}
    (hv : Valid128 W A shNeg shAbs Wdom Tdom) {m : Nat} (hm : m < 2 ^ 128) (hsub : maskSet m ⊆ A) :
    maskSet (sh128 m shNeg shAbs) ⊆ shiftSet A shNeg shAbs := by
  intro k hk
  obtain ⟨hklt, hktb⟩ := (mem_maskSet _ k).mp hk
  obtain ⟨x, hxlt, hxtb, heq⟩ := (testBit_sh128 m hm shNeg shAbs k hklt).mp hktb
  have hxA : x ∈ A := hsub ((mem_maskSet m x).mpr ⟨hxlt, hxtb⟩)
  have hsh := shiftNat_int (hv.hAsh x hxA).1
  refine Finset.mem_image.mpr ⟨x, hxA, ?_⟩
  unfold shiftZ at hsh
  omega

lemma shiftSet_sub_maskSet_sh128 {W A : Finset ℕ} {shNeg : Bool} {shAbs Wdom Tdom : Nat}
    (hv : Valid128 W A shNeg shAbs Wdom Tdom) {m : Nat} (hm : m < 2 ^ 128) (hsub : A ⊆ maskSet m) :
    shiftSet A shNeg shAbs ⊆ maskSet (sh128 m shNeg shAbs) := by
  intro k hk
  obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hk
  have hxM := (mem_maskSet m x).mp (hsub hxA)
  have hlt := shiftNat_lt hxM.1 (hv.hAsh x hxA).1
  have hint := shiftNat_int (hv.hAsh x hxA).1
  refine (mem_maskSet _ _).mpr ⟨hlt, (testBit_sh128 m hm shNeg shAbs _ hlt).mpr ⟨x, hxM.1, hxM.2, ?_⟩⟩
  unfold shiftZ at hint
  exact hint

lemma cleanD_sound {W A : Finset ℕ} {shNeg : Bool} {shAbs Wdom Tdom Wi Wc Ai Ac : Nat}
    (hv : Valid128 W A shNeg shAbs Wdom Tdom)
    (hf : Fits W A ⟨Wi, Wc, Ai, Ac⟩) :
    ∃ st', cleanD shNeg shAbs Wi Wc Ai Ac = some st' ∧ Fits W A st' := by
  unfold cleanD
  dsimp only
  set forbW := Nat.lor Ai (sh128 Ai shNeg shAbs)
  have hforbW_disj : Disjoint W (maskSet forbW) := by
    rw [maskSet_lor, Finset.disjoint_union_right]
    exact ⟨hv.hdisjWA.mono_right hf.hAi_sub,
      hv.hdisjWT.mono_right (maskSet_sh128_sub hv hf.hAi_lt hf.hAi_sub)⟩
  have hWi_forbW : Nat.land Wi forbW = 0 := by
    apply (land_eq_zero_iff Wi forbW).mpr
    intro k hk
    have hklt : k < 128 := by
      by_contra hge
      have := testBit_false_of_lt_128 Wi hf.hWi_lt k (by omega)
      rw [hk] at this; cases this
    have hkW : k ∈ W := hf.hWi_sub ((mem_maskSet Wi k).mpr ⟨hklt, hk⟩)
    cases hfk : forbW.testBit k
    · rfl
    · exact absurd ((mem_maskSet forbW k).mpr ⟨hklt, hfk⟩)
        (Finset.disjoint_left.mp hforbW_disj hkW)
  have hbeq1 : Nat.beq (Nat.land Wi forbW) 0 = true := by rw [hWi_forbW]; rfl
  simp only [hbeq1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  set Wc' := msub Wc forbW
  have hW_sub' : W ⊆ maskSet Wc' := by
    rw [maskSet_msub]
    intro k hkW
    exact Finset.mem_sdiff.mpr ⟨hf.hW_sub hkW, Finset.disjoint_left.mp hforbW_disj hkW⟩
  set forbA := Nat.lor (Nat.lor Wi (sh128 Wi (!shNeg) shAbs))
                       (Nat.lor (sh128 Ai shNeg shAbs) (sh128 Ai (!shNeg) shAbs))
  have hforbA_disj : Disjoint A (maskSet forbA) := by
    rw [Finset.disjoint_left]
    intro a haA haF
    obtain ⟨halt, hatb⟩ := (mem_maskSet forbA a).mp haF
    simp only [forbA, testBit_lor', Bool.or_eq_true] at hatb
    rcases hatb with (h1 | h2) | (h3 | h4)
    · exact Finset.disjoint_left.mp hv.hdisjWA (hf.hWi_sub ((mem_maskSet Wi a).mpr ⟨halt, h1⟩)) haA
    · obtain ⟨w, hwlt, hwtb, heq⟩ := (testBit_sh128 Wi hf.hWi_lt (!shNeg) shAbs a halt).mp h2
      have hwW : w ∈ W := hf.hWi_sub ((mem_maskSet Wi w).mpr ⟨hwlt, hwtb⟩)
      have hsh := shiftNat_int (hv.hAsh a haA).1
      have hweq : shiftNat shNeg shAbs a = w := by
        unfold shiftZ at hsh; cases shNeg <;> simp at heq hsh <;> omega
      exact Finset.disjoint_left.mp hv.hdisjWT hwW (Finset.mem_image.mpr ⟨a, haA, hweq⟩)
    · have haT : a ∈ shiftSet A shNeg shAbs :=
        maskSet_sh128_sub hv hf.hAi_lt hf.hAi_sub ((mem_maskSet _ a).mpr ⟨halt, h3⟩)
      exact Finset.disjoint_left.mp hv.hdisjAT haA haT
    · obtain ⟨x, hxlt, hxtb, heq⟩ := (testBit_sh128 Ai hf.hAi_lt (!shNeg) shAbs a halt).mp h4
      have hxA : x ∈ A := hf.hAi_sub ((mem_maskSet Ai x).mpr ⟨hxlt, hxtb⟩)
      have hsh := shiftNat_int (hv.hAsh a haA).1
      have hxeq : shiftNat shNeg shAbs a = x := by
        unfold shiftZ at hsh; cases shNeg <;> simp at heq hsh <;> omega
      exact Finset.disjoint_left.mp hv.hdisjAT hxA (Finset.mem_image.mpr ⟨a, haA, hxeq⟩)
  have hAi_forbA : Nat.land Ai forbA = 0 := by
    apply (land_eq_zero_iff Ai forbA).mpr
    intro k hk
    have hklt : k < 128 := by
      by_contra hge
      have := testBit_false_of_lt_128 Ai hf.hAi_lt k (by omega)
      rw [hk] at this; cases this
    have hkA : k ∈ A := hf.hAi_sub ((mem_maskSet Ai k).mpr ⟨hklt, hk⟩)
    cases hfk : forbA.testBit k
    · rfl
    · exact absurd ((mem_maskSet forbA k).mpr ⟨hklt, hfk⟩)
        (Finset.disjoint_left.mp hforbA_disj hkA)
  have hbeq2 : Nat.beq (Nat.land Ai forbA) 0 = true := by rw [hAi_forbA]; rfl
  simp only [hbeq2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  set Ac' := msub Ac forbA
  have hA_sub' : A ⊆ maskSet Ac' := by
    rw [maskSet_msub]
    intro k hkA
    exact Finset.mem_sdiff.mpr ⟨hf.hA_sub hkA, Finset.disjoint_left.mp hforbA_disj hkA⟩
  have hsubW : msub Wi Wc' = 0 := by
    apply (msub_eq_zero_iff Wi Wc').mpr
    intro k hk
    have hklt : k < 128 := by
      by_contra hge
      have := testBit_false_of_lt_128 Wi hf.hWi_lt k (by omega)
      rw [hk] at this; cases this
    exact ((mem_maskSet Wc' k).mp (hW_sub' (hf.hWi_sub ((mem_maskSet Wi k).mpr ⟨hklt, hk⟩)))).2
  have hsubA : msub Ai Ac' = 0 := by
    apply (msub_eq_zero_iff Ai Ac').mpr
    intro k hk
    have hklt : k < 128 := by
      by_contra hge
      have := testBit_false_of_lt_128 Ai hf.hAi_lt k (by omega)
      rw [hk] at this; cases this
    exact ((mem_maskSet Ac' k).mp (hA_sub' (hf.hAi_sub ((mem_maskSet Ai k).mpr ⟨hklt, hk⟩)))).2
  have hbeq3 : Nat.beq (msub Wi Wc') 0 = true := by rw [hsubW]; rfl
  have hbeq4 : Nat.beq (msub Ai Ac') 0 = true := by rw [hsubA]; rfl
  simp only [hbeq3, hbeq4, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  exact ⟨⟨Wi, Wc', Ai, Ac'⟩, rfl,
    ⟨hf.hWi_lt, msub_lt_128 Wc forbW hf.hWc_lt, hf.hAi_lt, msub_lt_128 Ac forbA hf.hAc_lt,
     hf.hWi_sub, hW_sub', hf.hAi_sub, hA_sub'⟩⟩

lemma safeCheck_sound {mode : Nat} {W A : Finset ℕ} {shNeg : Bool} {shAbs Wdom Tdom : Nat}
    {st : St} (hv : Valid128 W A shNeg shAbs Wdom Tdom) (hf : Fits W A st)
    (hsafe : safeCheck mode shNeg shAbs st = true) :
    ¬ ModeBad mode W A shNeg shAbs := by
  unfold safeCheck at hsafe
  dsimp only at hsafe
  set Sc := Nat.lor st.Wc st.Ac
  have hSc_lt : Sc < 2 ^ 128 := lor_lt_128 st.Wc st.Ac hf.hWc_lt hf.hAc_lt
  have hS_sub_Sc : W ∪ A ⊆ maskSet Sc := by
    rw [maskSet_lor]; exact Finset.union_subset_union hf.hW_sub hf.hA_sub
  have htot_eq : pop128 Sc = (maskSet Sc).card := pop128_eq_card Sc hSc_lt
  have hS_le_tot : (W ∪ A).card ≤ pop128 Sc := by
    rw [htot_eq]; exact Finset.card_le_card hS_sub_Sc
  unfold ModeBad
  dsimp only
  by_cases hm0 : mode = 0
  · subst hm0
    simp only [Nat.beq_refl, ↓reduceIte, Nat.ble_eq] at hsafe ⊢
    omega
  · have hb0 : Nat.beq mode 0 = false := by
      cases hb : Nat.beq mode 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) hm0
    simp only [hb0, Bool.false_eq_true, ↓reduceIte, hm0] at hsafe ⊢
    by_cases hm1 : mode = 1
    · subst hm1
      simp only [Nat.beq_refl, ↓reduceIte, Nat.ble_eq] at hsafe ⊢
      omega
    · have hb1 : Nat.beq mode 1 = false := by
        cases hb : Nat.beq mode 1
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) hm1
      simp only [hb1, Bool.false_eq_true, ↓reduceIte, hm1] at hsafe ⊢
      by_cases h12 : pop128 Sc ≤ 12
      · omega
      · have hb12 : Nat.ble (pop128 Sc) 12 = false := by
          cases hb : Nat.ble (pop128 Sc) 12
          · rfl
          · exact absurd (Nat.ble_eq.mp hb) h12
        simp only [hb12, Bool.false_eq_true, ↓reduceIte] at hsafe
        by_cases h21 : 21 < pop128 Sc
        · have hb21 : Nat.blt 21 (pop128 Sc) = true := Nat.blt_eq.mpr h21
          simp only [hb21, ↓reduceIte] at hsafe
          cases hsafe
        · have hb21 : Nat.blt 21 (pop128 Sc) = false := by
            cases hb : Nat.blt 21 (pop128 Sc)
            · rfl
            · exact absurd (Nat.blt_eq.mp hb) h21
          simp only [hb21, Bool.false_eq_true, ↓reduceIte] at hsafe
          set S := W ∪ A
          set T := W ∪ shiftSet A shNeg shAbs
          set Bm := maskSet B128
          have hS_le_21 : S.card ≤ 21 := by omega
          set sOut := pop128 (msub (Nat.lor st.Wi st.Ai) B128)
          set tOut := pop128 (msub (Nat.lor st.Wi (sh128 st.Ai shNeg shAbs)) B128)
          have hsOut_le : sOut ≤ (S \ Bm).card := by
            rw [show sOut = (maskSet (msub (Nat.lor st.Wi st.Ai) B128)).card from
              pop128_eq_card _ (msub_lt_128 _ _ (lor_lt_128 _ _ hf.hWi_lt hf.hAi_lt))]
            rw [maskSet_msub, maskSet_lor]
            exact Finset.card_le_card (Finset.sdiff_subset_sdiff
              (Finset.union_subset_union hf.hWi_sub hf.hAi_sub) le_rfl)
          have htOut_le : tOut ≤ (T \ Bm).card := by
            rw [show tOut = (maskSet (msub (Nat.lor st.Wi (sh128 st.Ai shNeg shAbs)) B128)).card from
              pop128_eq_card _ (msub_lt_128 _ _ (lor_lt_128 _ _ hf.hWi_lt (sh128_lt_128 _ hf.hAi_lt _ _)))]
            rw [maskSet_msub, maskSet_lor]
            exact Finset.card_le_card (Finset.sdiff_subset_sdiff
              (Finset.union_subset_union hf.hWi_sub (maskSet_sh128_sub hv hf.hAi_lt hf.hAi_sub)) le_rfl)
          set outIn := if Nat.ble tOut sOut then sOut else tOut
          have hout_le : outIn ≤ max (S \ Bm).card (T \ Bm).card := by
            dsimp only [outIn]; split_ifs <;> omega
          by_cases ho2 : 2 < outIn
          · rintro (h | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> omega
          · have hbo2 : Nat.blt 2 outIn = false := by
              cases hb : Nat.blt 2 outIn
              · rfl
              · exact absurd (Nat.blt_eq.mp hb) ho2
            simp only [hbo2, Bool.false_eq_true, ↓reduceIte] at hsafe
            set inBS := pop128 (Nat.land Sc B128)
            set Tc := Nat.lor st.Wc (sh128 st.Ac shNeg shAbs)
            set totT := pop128 Tc
            set inBT := pop128 (Nat.land Tc B128)
            have hTc_lt : Tc < 2 ^ 128 := lor_lt_128 _ _ hf.hWc_lt (sh128_lt_128 _ hf.hAc_lt _ _)
            have hT_sub_Tc : T ⊆ maskSet Tc := by
              rw [maskSet_lor]
              exact Finset.union_subset_union hf.hW_sub (shiftSet_sub_maskSet_sh128 hv hf.hAc_lt hf.hA_sub)
            have hS_eq_T : S.card = T.card := card_S_eq_T hv
            have hT_le_totT : T.card ≤ totT := by
              rw [show totT = (maskSet Tc).card from pop128_eq_card Tc hTc_lt]
              exact Finset.card_le_card hT_sub_Tc
            have hSB_le : (S ∩ Bm).card ≤ inBS := by
              rw [show inBS = (maskSet (Nat.land Sc B128)).card from
                pop128_eq_card _ (land_lt_128_left _ _ hSc_lt), maskSet_land]
              exact Finset.card_le_card (Finset.inter_subset_inter_right hS_sub_Sc)
            have hTB_le : (T ∩ Bm).card ≤ inBT := by
              rw [show inBT = (maskSet (Nat.land Tc B128)).card from
                pop128_eq_card _ (land_lt_128_left _ _ hTc_lt), maskSet_land]
              exact Finset.card_le_card (Finset.inter_subset_inter_right hT_sub_Tc)
            have hS_split : S.card = (S ∩ Bm).card + (S \ Bm).card := by
              rw [Finset.card_inter_add_card_sdiff]
            have hT_split : T.card = (T ∩ Bm).card + (T \ Bm).card := by
              rw [Finset.card_inter_add_card_sdiff]
            set a2 := if Nat.ble (pop128 Sc) (Nat.add inBS 2) then pop128 Sc else Nat.add inBS 2
            set b2 := if Nat.ble totT (Nat.add inBT 2) then totT else Nat.add inBT 2
            have h_j2_le : (S \ Bm).card ≤ 2 → (T \ Bm).card ≤ 2 →
                S.card ≤ (if Nat.ble a2 b2 then a2 else b2) := by
              intro h1 h2
              have ha2 : S.card ≤ a2 := by
                dsimp only [a2]; split_ifs
                · omega
                · change S.card ≤ inBS + 2; omega
              have hb2 : S.card ≤ b2 := by
                dsimp only [b2]; split_ifs
                · omega
                · change S.card ≤ inBT + 2; omega
              split_ifs <;> omega
            by_cases h18 : 18 < (if Nat.ble a2 b2 then a2 else b2)
            · have hb18 : Nat.blt 18 (if Nat.ble a2 b2 then a2 else b2) = true := Nat.blt_eq.mpr h18
              simp only [hb18, ↓reduceIte] at hsafe; cases hsafe
            · have hb18 : Nat.blt 18 (if Nat.ble a2 b2 then a2 else b2) = false := by
                cases hb : Nat.blt 18 (if Nat.ble a2 b2 then a2 else b2)
                · rfl
                · exact absurd (Nat.blt_eq.mp hb) h18
              simp only [hb18, Bool.false_eq_true, ↓reduceIte] at hsafe
              by_cases ho1 : 1 < outIn
              · rintro (h | ⟨h1, h2, h3⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
                · omega
                · have := h_j2_le h1 h2; omega
                · omega
                · omega
              · have hbo1 : Nat.blt 1 outIn = false := by
                  cases hb : Nat.blt 1 outIn
                  · rfl
                  · exact absurd (Nat.blt_eq.mp hb) ho1
                simp only [hbo1, Bool.false_eq_true, ↓reduceIte] at hsafe
                set a1 := if Nat.ble (pop128 Sc) (Nat.add inBS 1) then pop128 Sc else Nat.add inBS 1
                set b1 := if Nat.ble totT (Nat.add inBT 1) then totT else Nat.add inBT 1
                have h_j1_le : (S \ Bm).card ≤ 1 → (T \ Bm).card ≤ 1 →
                    S.card ≤ (if Nat.ble a1 b1 then a1 else b1) := by
                  intro h1 h2
                  have ha1 : S.card ≤ a1 := by
                    dsimp only [a1]; split_ifs
                    · omega
                    · change S.card ≤ inBS + 1; omega
                  have hb1 : S.card ≤ b1 := by
                    dsimp only [b1]; split_ifs
                    · omega
                    · change S.card ≤ inBT + 1; omega
                  split_ifs <;> omega
                by_cases h15 : 15 < (if Nat.ble a1 b1 then a1 else b1)
                · have hb15 : Nat.blt 15 (if Nat.ble a1 b1 then a1 else b1) = true := Nat.blt_eq.mpr h15
                  simp only [hb15, ↓reduceIte] at hsafe; cases hsafe
                · have hb15 : Nat.blt 15 (if Nat.ble a1 b1 then a1 else b1) = false := by
                    cases hb : Nat.blt 15 (if Nat.ble a1 b1 then a1 else b1)
                    · rfl
                    · exact absurd (Nat.blt_eq.mp hb) h15
                  simp only [hb15, Bool.false_eq_true, ↓reduceIte] at hsafe
                  by_cases ho0 : 0 < outIn
                  · rintro (h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, _⟩)
                    · omega
                    · have := h_j2_le h1 h2; omega
                    · have := h_j1_le h1 h2; omega
                    · omega
                  · have hbo0 : Nat.blt 0 outIn = false := by
                      cases hb : Nat.blt 0 outIn
                      · rfl
                      · exact absurd (Nat.blt_eq.mp hb) ho0
                    simp only [hbo0, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at hsafe
                    set a0 := if Nat.ble (pop128 Sc) inBS then pop128 Sc else inBS
                    set b0 := if Nat.ble totT inBT then totT else inBT
                    have h_j0_le : (S \ Bm).card ≤ 0 → (T \ Bm).card ≤ 0 →
                        S.card ≤ (if Nat.ble a0 b0 then a0 else b0) := by
                      intro h1 h2
                      have ha0 : S.card ≤ a0 := by dsimp only [a0]; split_ifs <;> omega
                      have hb0 : S.card ≤ b0 := by dsimp only [b0]; split_ifs <;> omega
                      split_ifs <;> omega
                    rintro (h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
                    · omega
                    · have := h_j2_le h1 h2; omega
                    · have := h_j1_le h1 h2; omega
                    · have h0 := h_j0_le h1 h2
                      dsimp only [a0, b0] at h0
                      simp only [Nat.ble_eq] at h0
                      omega

lemma isCong128_sound {W A : Finset ℕ} {shNeg : Bool} {shAbs Wdom Tdom : Nat}
    {st : St} (hv : Valid128 W A shNeg shAbs Wdom Tdom) (hf : Fits W A st)
    (hWeq : msub st.Wc st.Wi = 0) (hAeq : msub st.Ac st.Ai = 0)
    (hcong : isCong128 shNeg shAbs st = true) : False := by
  have hW_eq : maskSet st.Wi = W := by
    apply Finset.Subset.antisymm hf.hWi_sub
    intro k hkW
    have hkWc := (mem_maskSet st.Wc k).mp (hf.hW_sub hkW)
    exact (mem_maskSet st.Wi k).mpr ⟨hkWc.1, (msub_eq_zero_iff st.Wc st.Wi).mp hWeq k hkWc.2⟩
  have hA_eq : maskSet st.Ai = A := by
    apply Finset.Subset.antisymm hf.hAi_sub
    intro k hkA
    have hkAc := (mem_maskSet st.Ac k).mp (hf.hA_sub hkA)
    exact (mem_maskSet st.Ai k).mpr ⟨hkAc.1, (msub_eq_zero_iff st.Ac st.Ai).mp hAeq k hkAc.2⟩
  set Sm := Nat.lor st.Wi st.Ai
  set Tm := Nat.lor st.Wi (sh128 st.Ai shNeg shAbs)
  have hSm_lt : Sm < 2 ^ 128 := lor_lt_128 _ _ hf.hWi_lt hf.hAi_lt
  have hTm_lt : Tm < 2 ^ 128 := lor_lt_128 _ _ hf.hWi_lt (sh128_lt_128 _ hf.hAi_lt _ _)
  have hSm_set : maskSet Sm = W ∪ A := by rw [maskSet_lor, hW_eq, hA_eq]
  have hTm_set : maskSet Tm = W ∪ shiftSet A shNeg shAbs := by
    rw [maskSet_lor, hW_eq]
    congr 1
    apply Finset.Subset.antisymm (maskSet_sh128_sub hv hf.hAi_lt hf.hAi_sub)
    exact shiftSet_sub_maskSet_sh128 hv hf.hAi_lt (by rw [hA_eq])
  have hSm_pos : 0 < Sm := by
    obtain ⟨w, hwW⟩ := hv.hWne
    have hwSm : w ∈ maskSet Sm := by rw [hSm_set]; exact Finset.mem_union_left _ hwW
    obtain ⟨_, htb⟩ := (mem_maskSet Sm w).mp hwSm
    by_contra h0
    have heq : Sm = 0 := by omega
    rw [heq, Nat.zero_testBit] at htb; cases htb
  have hTm_pos : 0 < Tm := by
    obtain ⟨w, hwW⟩ := hv.hWne
    have hwTm : w ∈ maskSet Tm := by rw [hTm_set]; exact Finset.mem_union_left _ hwW
    obtain ⟨_, htb⟩ := (mem_maskSet Tm w).mp hwTm
    by_contra h0
    have heq : Tm = 0 := by omega
    rw [heq, Nat.zero_testBit] at htb; cases htb
  have hSm_ne : Nat.beq Sm 0 = false := by
    cases hb : Nat.beq Sm 0
    · rfl
    · have := Nat.eq_of_beq_eq_true hb; omega
  have hTm_ne : Nat.beq Tm 0 = false := by
    cases hb : Nat.beq Tm 0
    · rfl
    · have := Nat.eq_of_beq_eq_true hb; omega
  unfold isCong128 at hcong
  change (if Nat.beq Sm 0 || Nat.beq Tm 0 then true else _) = true at hcong
  simp only [hSm_ne, hTm_ne, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcong
  set minS := lowBit Sm
  set minT := lowBit Tm
  have hminS := lowBit_spec Sm hSm_pos hSm_lt
  have hminT := lowBit_spec Tm hTm_pos hTm_lt
  apply hv.hncong
  by_cases htr : (if Nat.ble minS minT then Nat.beq (sh128 Sm false (Nat.sub minT minS)) Tm
                  else Nat.beq (sh128 Sm true (Nat.sub minS minT)) Tm) = true
  · by_cases hle : minS ≤ minT
    · have hble : Nat.ble minS minT = true := Nat.ble_eq.mpr hle
      simp only [hble, ↓reduceIte] at htr
      have heq := Nat.eq_of_beq_eq_true htr
      set k := minT - minS
      have hsub : maskSet Tm ⊆ (maskSet Sm).image (fun y => y + k) := by
        intro z hz
        rw [← heq] at hz
        obtain ⟨hzlt, hztb⟩ := (mem_maskSet _ z).mp hz
        obtain ⟨y, hylt, hytb, hyz⟩ := (testBit_sh128 Sm hSm_lt false k z hzlt).mp hztb
        simp only [Bool.false_eq_true, ↓reduceIte] at hyz
        exact Finset.mem_image.mpr ⟨y, (mem_maskSet Sm y).mpr ⟨hylt, hytb⟩, by omega⟩
      have hcard : ((maskSet Sm).image (fun y => y + k)).card = (maskSet Tm).card := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), hSm_set, hTm_set, card_S_eq_T hv]
      have himg : (maskSet Sm).image (fun y => y + k) = maskSet Tm :=
        (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
      rw [hSm_set, hTm_set] at himg
      refine ⟨(k : ℤ), 1, Or.inl rfl, fun x => ?_⟩
      constructor
      · rintro ⟨y, hyS, rfl⟩
        exact ⟨y + k, himg ▸ Finset.mem_image.mpr ⟨y, hyS, rfl⟩, by omega⟩
      · rintro ⟨z, hzT, rfl⟩
        rw [← himg] at hzT
        obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hzT
        exact ⟨y, hyS, by omega⟩
    · have hble : Nat.ble minS minT = false := by
        cases hb : Nat.ble minS minT
        · rfl
        · exact absurd (Nat.ble_eq.mp hb) hle
      simp only [hble, Bool.false_eq_true, ↓reduceIte] at htr
      have heq := Nat.eq_of_beq_eq_true htr
      set k := minS - minT
      have hsub : maskSet Tm ⊆ (maskSet Sm).image (fun y => y - k) := by
        intro z hz
        rw [← heq] at hz
        obtain ⟨hzlt, hztb⟩ := (mem_maskSet _ z).mp hz
        obtain ⟨y, hylt, hytb, hyz⟩ := (testBit_sh128 Sm hSm_lt true k z hzlt).mp hztb
        simp only [↓reduceIte] at hyz
        exact Finset.mem_image.mpr ⟨y, (mem_maskSet Sm y).mpr ⟨hylt, hytb⟩, by omega⟩
      have hinj : Set.InjOn (fun y => y - k) (maskSet Sm : Set ℕ) := by
        intro y1 hy1 y2 hy2 hsub_eq
        have h1ge : minS ≤ y1 := by
          by_contra hlt
          have hfb := hminS.2.2 y1 (by omega)
          have htb := ((mem_maskSet Sm y1).mp hy1).2
          rw [hfb] at htb; cases htb
        have h2ge : minS ≤ y2 := by
          by_contra hlt
          have hfb := hminS.2.2 y2 (by omega)
          have htb := ((mem_maskSet Sm y2).mp hy2).2
          rw [hfb] at htb; cases htb
        dsimp only at hsub_eq
        omega
      have hcard : ((maskSet Sm).image (fun y => y - k)).card = (maskSet Tm).card := by
        rw [Finset.card_image_of_injOn hinj, hSm_set, hTm_set, card_S_eq_T hv]
      have himg : (maskSet Sm).image (fun y => y - k) = maskSet Tm :=
        (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
      rw [hSm_set, hTm_set] at himg
      refine ⟨-(k : ℤ), 1, Or.inl rfl, fun x => ?_⟩
      constructor
      · rintro ⟨y, hyS, rfl⟩
        have hyge : minS ≤ y := by
          by_contra hlt
          have hfb := hminS.2.2 y (by omega)
          have hyM : y ∈ maskSet Sm := by rwa [hSm_set]
          have htb := ((mem_maskSet Sm y).mp hyM).2
          rw [hfb] at htb; cases htb
        exact ⟨y - k, himg ▸ Finset.mem_image.mpr ⟨y, hyS, rfl⟩, by omega⟩
      · rintro ⟨z, hzT, rfl⟩
        rw [← himg] at hzT
        obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hzT
        have hyge : minS ≤ y := by
          by_contra hlt
          have hfb := hminS.2.2 y (by omega)
          have hyM : y ∈ maskSet Sm := by rwa [hSm_set]
          have htb := ((mem_maskSet Sm y).mp hyM).2
          rw [hfb] at htb; cases htb
        exact ⟨y, hyS, by omega⟩
  · have htrf : (if Nat.ble minS minT then Nat.beq (sh128 Sm false (Nat.sub minT minS)) Tm
                 else Nat.beq (sh128 Sm true (Nat.sub minS minT)) Tm) = false :=
      Bool.eq_false_iff.mpr htr
    change (if (if Nat.ble minS minT then Nat.beq (sh128 Sm false (Nat.sub minT minS)) Tm
                else Nat.beq (sh128 Sm true (Nat.sub minS minT)) Tm) then true
            else checkRefl Sm Tm (Nat.add minS (highBit Tm)) 128) = true at hcong
    simp only [htrf, Bool.false_eq_true, ↓reduceIte] at hcong
    set c := Nat.add minS (highBit Tm)
    have hrefl := (checkRefl_spec Sm Tm c 128).mp hcong
    have hsub : (maskSet Sm).image (fun y => c - y) ⊆ maskSet Tm := by
      intro z hz
      obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hylt, hytb⟩ := (mem_maskSet Sm y).mp hyS
      obtain ⟨hyle, hztb⟩ := hrefl y hylt hytb
      have hzlt : c - y < 128 := by
        by_contra hge
        have := testBit_false_of_lt_128 Tm hTm_lt (c - y) (by omega)
        rw [hztb] at this; cases this
      exact (mem_maskSet Tm (c - y)).mpr ⟨hzlt, hztb⟩
    have hinj : Set.InjOn (fun y => c - y) (maskSet Sm : Set ℕ) := by
      intro y1 hy1 y2 hy2 heq
      have h1 := (hrefl y1 ((mem_maskSet Sm y1).mp hy1).1 ((mem_maskSet Sm y1).mp hy1).2).1
      have h2 := (hrefl y2 ((mem_maskSet Sm y2).mp hy2).1 ((mem_maskSet Sm y2).mp hy2).2).1
      dsimp only at heq
      omega
    have hcard : ((maskSet Sm).image (fun y => c - y)).card = (maskSet Tm).card := by
      rw [Finset.card_image_of_injOn hinj, hSm_set, hTm_set, card_S_eq_T hv]
    have himg : (maskSet Sm).image (fun y => c - y) = maskSet Tm :=
      Finset.eq_of_subset_of_card_le hsub hcard.ge
    rw [hSm_set, hTm_set] at himg
    refine ⟨(c : ℤ), -1, Or.inr rfl, fun x => ?_⟩
    constructor
    · rintro ⟨y, hyS, rfl⟩
      have hyM : y ∈ maskSet Sm := by rwa [hSm_set]
      have hyle := (hrefl y ((mem_maskSet Sm y).mp hyM).1 ((mem_maskSet Sm y).mp hyM).2).1
      exact ⟨c - y, himg ▸ Finset.mem_image.mpr ⟨y, hyS, rfl⟩, by omega⟩
    · rintro ⟨z, hzT, rfl⟩
      rw [← himg] at hzT
      obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hzT
      have hyM : y ∈ maskSet Sm := by rwa [hSm_set]
      have hyle := (hrefl y ((mem_maskSet Sm y).mp hyM).1 ((mem_maskSet Sm y).mp hyM).2).1
      exact ⟨y, hyS, by omega⟩

structure AsymSpec (W A : Finset ℕ) (w0 w1 a0 a1 maxD dStar : Nat) : Prop where
  hw0m : w0 ∈ W
  hw1m : w1 ∈ W
  ha0m : a0 ∈ A
  ha1m : a1 ∈ A
  hw0le : ∀ w ∈ W, w0 ≤ w
  hw1ge : ∀ w ∈ W, w ≤ w1
  ha0le : ∀ a ∈ A, a0 ≤ a
  ha1ge : ∀ a ∈ A, a ≤ a1
  hd1 : 1 ≤ dStar
  hdmax : dStar ≤ maxD
  hmaxW : 2 * maxD < w1 - w0
  hmaxA : 2 * maxD < a1 - a0
  hprev : ∀ i, 1 ≤ i → i < dStar → (w0 + i ∈ W ↔ w1 - i ∈ W) ∧ (a0 + i ∈ A ↔ a1 - i ∈ A)
  hat : (w0 + dStar ∈ W ∧ w1 - dStar ∉ W ∧ a0 + dStar ∈ A ∧ a1 - dStar ∉ A) ∨
        (w1 - dStar ∈ W ∧ w0 + dStar ∉ W ∧ a1 - dStar ∈ A ∧ a0 + dStar ∉ A)

lemma rmMask_spec {W A : Finset ℕ} {shNeg : Bool} {shAbs Wdom Tdom : Nat}
    {st : St} (hv : Valid128 W A shNeg shAbs Wdom Tdom) (hf : Fits W A st)
    (u : Nat) (hu : u ≤ 254) :
    let res := rmMask st.Wc st.Ac shNeg shAbs u
    res.1 < 2 ^ 128 ∧
    A.filter (fun (a : ℕ) => ∃ w ∈ W, (w : ℤ) - (a : ℤ) = shiftZ shNeg shAbs - ((u : ℤ) - 127)) ⊆ maskSet res.1 ∧
    (res.1 ≠ 0 → res.2 ≤ 254 ∧
      (res.2 : ℤ) - 127 = shiftZ shNeg shAbs - ((u : ℤ) - 127) ∧
      ∀ a ∈ maskSet res.1, a ∈ maskSet st.Ac ∧
        ∃ w ∈ maskSet st.Wc, (w : ℤ) - (a : ℤ) = (res.2 : ℤ) - 127) := by
  unfold rmMask
  cases shNeg
  · dsimp only
    by_cases h1 : u < shAbs
    · have hb1 : Nat.blt u shAbs = true := Nat.blt_eq.mpr h1
      simp only [hb1, ↓reduceIte]
      refine ⟨by norm_num, ?_, fun h => absurd rfl h⟩
      intro a ha
      obtain ⟨haA, w, hwW, heq⟩ := Finset.mem_filter.mp ha
      have halt := ((mem_maskSet st.Ac a).mp (hf.hA_sub haA)).1
      have hwlt := ((mem_maskSet st.Wc w).mp (hf.hW_sub hwW)).1
      unfold shiftZ at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
      omega
    · have hb1 : Nat.blt u shAbs = false := by
        cases hb : Nat.blt u shAbs
        · rfl
        · exact absurd (Nat.blt_eq.mp hb) h1
      simp only [hb1, Bool.false_eq_true, ↓reduceIte]
      set u2 := Nat.sub (Nat.add 254 shAbs) u
      by_cases h2 : 254 < u2
      · have hb2 : Nat.blt 254 u2 = true := Nat.blt_eq.mpr h2
        simp only [hb2, ↓reduceIte]
        refine ⟨by norm_num, ?_, fun h => absurd rfl h⟩
        intro a ha
        obtain ⟨haA, w, hwW, heq⟩ := Finset.mem_filter.mp ha
        have halt := ((mem_maskSet st.Ac a).mp (hf.hA_sub haA)).1
        have hwlt := ((mem_maskSet st.Wc w).mp (hf.hW_sub hwW)).1
        unfold shiftZ at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
        change 254 < (254 + shAbs) - u at h2
        omega
      · have hb2 : Nat.blt 254 u2 = false := by
          cases hb : Nat.blt 254 u2
          · rfl
          · exact absurd (Nat.blt_eq.mp hb) h2
        simp only [hb2, Bool.false_eq_true, ↓reduceIte]
        have hu2le : u2 ≤ 254 := by omega
        have hu2z : (u2 : ℤ) - 127 = shiftZ false shAbs - ((u : ℤ) - 127) := by
          unfold shiftZ; simp only [Bool.false_eq_true, ↓reduceIte]
          change ((254 + shAbs - u : Nat) : ℤ) - 127 = _
          omega
        refine ⟨land_lt_128_left _ _ hf.hAc_lt, ?_, fun _ => ⟨hu2le, hu2z, ?_⟩⟩
        · intro a ha
          obtain ⟨haA, w, hwW, heq⟩ := Finset.mem_filter.mp ha
          have haAc := hf.hA_sub haA
          have hwWc := hf.hW_sub hwW
          obtain ⟨halt, hatb⟩ := (mem_maskSet st.Ac a).mp haAc
          obtain ⟨hwlt, hwtb⟩ := (mem_maskSet st.Wc w).mp hwWc
          rw [mem_maskSet_land]
          refine ⟨haAc, (mem_maskSet _ a).mpr ⟨halt, (testBit_sh128Off st.Wc hf.hWc_lt (Nat.sub 254 u2) a halt).mpr ?_⟩⟩
          exact ⟨w, hwlt, hwtb, by change (a : ℤ) = (w : ℤ) + (((254 - u2 : Nat) : ℤ) - 127); omega⟩
        · intro a ha
          rw [mem_maskSet_land] at ha
          refine ⟨ha.1, ?_⟩
          obtain ⟨halt, hsh⟩ := (mem_maskSet _ a).mp ha.2
          obtain ⟨w, hwlt, hwtb, heq⟩ := (testBit_sh128Off st.Wc hf.hWc_lt (Nat.sub 254 u2) a halt).mp hsh
          refine ⟨w, (mem_maskSet st.Wc w).mpr ⟨hwlt, hwtb⟩, ?_⟩
          change (a : ℤ) = (w : ℤ) + (((254 - u2 : Nat) : ℤ) - 127) at heq
          omega
  · dsimp only
    by_cases h1 : 254 < Nat.add shAbs u
    · have hb1 : Nat.blt 254 (Nat.add shAbs u) = true := Nat.blt_eq.mpr h1
      simp only [hb1, ↓reduceIte]
      refine ⟨by norm_num, ?_, fun h => absurd rfl h⟩
      intro a ha
      obtain ⟨haA, w, hwW, heq⟩ := Finset.mem_filter.mp ha
      have halt := ((mem_maskSet st.Ac a).mp (hf.hA_sub haA)).1
      have hwlt := ((mem_maskSet st.Wc w).mp (hf.hW_sub hwW)).1
      unfold shiftZ at heq; simp only [↓reduceIte] at heq
      change 254 < shAbs + u at h1
      omega
    · have hb1 : Nat.blt 254 (Nat.add shAbs u) = false := by
        cases hb : Nat.blt 254 (Nat.add shAbs u)
        · rfl
        · exact absurd (Nat.blt_eq.mp hb) h1
      simp only [hb1, Bool.false_eq_true, ↓reduceIte]
      set u2 := Nat.sub (Nat.sub 254 shAbs) u
      have h1' : shAbs + u ≤ 254 := by change ¬ (254 < shAbs + u) at h1; omega
      have hu2le : u2 ≤ 254 := by change (254 - shAbs) - u ≤ 254; omega
      have hu2z : (u2 : ℤ) - 127 = shiftZ true shAbs - ((u : ℤ) - 127) := by
        unfold shiftZ; simp only [↓reduceIte]
        change (((254 - shAbs) - u : Nat) : ℤ) - 127 = _
        omega
      refine ⟨land_lt_128_left _ _ hf.hAc_lt, ?_, fun _ => ⟨hu2le, hu2z, ?_⟩⟩
      · intro a ha
        obtain ⟨haA, w, hwW, heq⟩ := Finset.mem_filter.mp ha
        have haAc := hf.hA_sub haA
        have hwWc := hf.hW_sub hwW
        obtain ⟨halt, hatb⟩ := (mem_maskSet st.Ac a).mp haAc
        obtain ⟨hwlt, hwtb⟩ := (mem_maskSet st.Wc w).mp hwWc
        rw [mem_maskSet_land]
        refine ⟨haAc, (mem_maskSet _ a).mpr ⟨halt, (testBit_sh128Off st.Wc hf.hWc_lt (Nat.sub 254 u2) a halt).mpr ?_⟩⟩
        exact ⟨w, hwlt, hwtb, by change (a : ℤ) = (w : ℤ) + (((254 - u2 : Nat) : ℤ) - 127); omega⟩
      · intro a ha
        rw [mem_maskSet_land] at ha
        refine ⟨ha.1, ?_⟩
        obtain ⟨halt, hsh⟩ := (mem_maskSet _ a).mp ha.2
        obtain ⟨w, hwlt, hwtb, heq⟩ := (testBit_sh128Off st.Wc hf.hWc_lt (Nat.sub 254 u2) a halt).mp hsh
        refine ⟨w, (mem_maskSet st.Wc w).mpr ⟨hwlt, hwtb⟩, ?_⟩
        change (a : ℤ) = (w : ℤ) + (((254 - u2 : Nat) : ℤ) - 127) at heq
        omega

lemma lmMask_sub {W A : Finset ℕ} {st : St} (hf : Fits W A st) (u : Nat) (hu : u ≤ 254) :
    maskSet (Nat.land st.Ai (sh128Off st.Wi (Nat.sub 254 u))) ⊆
      A.filter (fun a => ∃ w ∈ W, (w : ℤ) - (a : ℤ) = (u : ℤ) - 127) := by
  intro a ha
  rw [mem_maskSet_land] at ha
  have haA : a ∈ A := hf.hAi_sub ha.1
  obtain ⟨halt, hsh⟩ := (mem_maskSet _ a).mp ha.2
  obtain ⟨w, hwlt, hwtb, heq⟩ := (testBit_sh128Off st.Wi hf.hWi_lt (Nat.sub 254 u) a halt).mp hsh
  have hwW : w ∈ W := hf.hWi_sub ((mem_maskSet st.Wi w).mpr ⟨hwlt, hwtb⟩)
  refine Finset.mem_filter.mpr ⟨haA, w, hwW, ?_⟩
  change (a : ℤ) = (w : ℤ) + (((254 - u : Nat) : ℤ) - 127) at heq
  omega

lemma symProp_fits {W A : Finset ℕ} {st : St} (hf : Fits W A st)
    {w1 w2 a1 a2 : Nat} (hw1 : w1 < 128) (hw2 : w2 < 128) (ha1 : a1 < 128) (ha2 : a2 < 128)
    (hWsym : w1 ∈ W ↔ w2 ∈ W) (hAsym : a1 ∈ A ↔ a2 ∈ A) :
    let bw1 := bitAt w1
    let bw2 := bitAt w2
    let ba1 := bitAt a1
    let ba2 := bitAt a2
    let Wi := if !(Nat.beq (Nat.land st.Wi (Nat.lor bw1 bw2)) 0) then Nat.lor st.Wi (Nat.lor bw1 bw2) else st.Wi
    let Wc := if Nat.beq (Nat.land st.Wc bw1) 0 || Nat.beq (Nat.land st.Wc bw2) 0 then msub st.Wc (Nat.lor bw1 bw2) else st.Wc
    let Ai := if !(Nat.beq (Nat.land st.Ai (Nat.lor ba1 ba2)) 0) then Nat.lor st.Ai (Nat.lor ba1 ba2) else st.Ai
    let Ac := if Nat.beq (Nat.land st.Ac ba1) 0 || Nat.beq (Nat.land st.Ac ba2) 0 then msub st.Ac (Nat.lor ba1 ba2) else st.Ac
    Fits W A ⟨Wi, Wc, Ai, Ac⟩ := by
  dsimp only
  have hbit_pair : ∀ (m p1 p2 : Nat), p1 < 128 → p2 < 128 →
      Nat.land m (Nat.lor (bitAt p1) (bitAt p2)) ≠ 0 → m.testBit p1 = true ∨ m.testBit p2 = true := by
    intro m p1 p2 _ _ hne
    by_contra h
    push Not at h
    apply hne
    apply (land_eq_zero_iff _ _).mpr
    intro k hmk
    rw [testBit_lor', testBit_bitAt, testBit_bitAt]
    by_cases h1 : k = p1
    · subst h1; exact absurd hmk h.1
    · by_cases h2 : k = p2
      · subst h2; exact absurd hmk h.2
      · simp [h1, h2]
  have hbit_zero : ∀ (m p : Nat), Nat.land m (bitAt p) = 0 → m.testBit p = false := by
    intro m p hz
    cases h : m.testBit p
    · rfl
    · have := (land_eq_zero_iff m (bitAt p)).mp hz p h
      rw [testBit_bitAt] at this; simp at this
  have hW_i_lt : (if !(Nat.beq (Nat.land st.Wi (Nat.lor (bitAt w1) (bitAt w2))) 0)
      then Nat.lor st.Wi (Nat.lor (bitAt w1) (bitAt w2)) else st.Wi) < 2 ^ 128 := by
    split_ifs
    · exact lor_lt_128 _ _ hf.hWi_lt (lor_lt_128 _ _ (bitAt_lt_128 w1 hw1) (bitAt_lt_128 w2 hw2))
    · exact hf.hWi_lt
  have hW_c_lt : (if Nat.beq (Nat.land st.Wc (bitAt w1)) 0 || Nat.beq (Nat.land st.Wc (bitAt w2)) 0
      then msub st.Wc (Nat.lor (bitAt w1) (bitAt w2)) else st.Wc) < 2 ^ 128 := by
    split_ifs
    · exact msub_lt_128 _ _ hf.hWc_lt
    · exact hf.hWc_lt
  have hA_i_lt : (if !(Nat.beq (Nat.land st.Ai (Nat.lor (bitAt a1) (bitAt a2))) 0)
      then Nat.lor st.Ai (Nat.lor (bitAt a1) (bitAt a2)) else st.Ai) < 2 ^ 128 := by
    split_ifs
    · exact lor_lt_128 _ _ hf.hAi_lt (lor_lt_128 _ _ (bitAt_lt_128 a1 ha1) (bitAt_lt_128 a2 ha2))
    · exact hf.hAi_lt
  have hA_c_lt : (if Nat.beq (Nat.land st.Ac (bitAt a1)) 0 || Nat.beq (Nat.land st.Ac (bitAt a2)) 0
      then msub st.Ac (Nat.lor (bitAt a1) (bitAt a2)) else st.Ac) < 2 ^ 128 := by
    split_ifs
    · exact msub_lt_128 _ _ hf.hAc_lt
    · exact hf.hAc_lt
  refine ⟨hW_i_lt, hW_c_lt, hA_i_lt, hA_c_lt, ?_, ?_, ?_, ?_⟩
  · dsimp only; split_ifs with h
    · simp only [Bool.not_eq_true'] at h
      have hne : Nat.land st.Wi (Nat.lor (bitAt w1) (bitAt w2)) ≠ 0 := by
        intro h0; rw [h0] at h; cases h
      have hmem : w1 ∈ W ∧ w2 ∈ W := by
        rcases hbit_pair st.Wi w1 w2 hw1 hw2 hne with h1 | h2
        · have hw1W : w1 ∈ W := hf.hWi_sub ((mem_maskSet st.Wi w1).mpr ⟨hw1, h1⟩)
          exact ⟨hw1W, hWsym.mp hw1W⟩
        · have hw2W : w2 ∈ W := hf.hWi_sub ((mem_maskSet st.Wi w2).mpr ⟨hw2, h2⟩)
          exact ⟨hWsym.mpr hw2W, hw2W⟩
      intro k hk
      rw [mem_maskSet_lor, mem_maskSet_lor] at hk
      rcases hk with hk | hk | hk
      · exact hf.hWi_sub hk
      · obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp hk
        rw [testBit_bitAt, decide_eq_true_eq] at htb; subst htb; exact hmem.1
      · obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp hk
        rw [testBit_bitAt, decide_eq_true_eq] at htb; subst htb; exact hmem.2
    · exact hf.hWi_sub
  · dsimp only; split_ifs with h
    · simp only [Bool.or_eq_true] at h
      have hnot : w1 ∉ W ∧ w2 ∉ W := by
        rcases h with h1 | h2
        · have hf1 := hbit_zero st.Wc w1 (Nat.eq_of_beq_eq_true h1)
          have hn1 : w1 ∉ W := fun hw => by
            have := ((mem_maskSet st.Wc w1).mp (hf.hW_sub hw)).2; rw [hf1] at this; cases this
          exact ⟨hn1, mt hWsym.mpr hn1⟩
        · have hf2 := hbit_zero st.Wc w2 (Nat.eq_of_beq_eq_true h2)
          have hn2 : w2 ∉ W := fun hw => by
            have := ((mem_maskSet st.Wc w2).mp (hf.hW_sub hw)).2; rw [hf2] at this; cases this
          exact ⟨mt hWsym.mp hn2, hn2⟩
      intro k hkW
      rw [mem_maskSet_msub]
      refine ⟨hf.hW_sub hkW, ?_⟩
      rw [mem_maskSet_lor]
      rintro (h1 | h2)
      · obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp h1
        rw [testBit_bitAt, decide_eq_true_eq] at htb; subst htb; exact hnot.1 hkW
      · obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp h2
        rw [testBit_bitAt, decide_eq_true_eq] at htb; subst htb; exact hnot.2 hkW
    · exact hf.hW_sub
  · dsimp only; split_ifs with h
    · simp only [Bool.not_eq_true'] at h
      have hne : Nat.land st.Ai (Nat.lor (bitAt a1) (bitAt a2)) ≠ 0 := by
        intro h0; rw [h0] at h; cases h
      have hmem : a1 ∈ A ∧ a2 ∈ A := by
        rcases hbit_pair st.Ai a1 a2 ha1 ha2 hne with h1 | h2
        · have ha1A : a1 ∈ A := hf.hAi_sub ((mem_maskSet st.Ai a1).mpr ⟨ha1, h1⟩)
          exact ⟨ha1A, hAsym.mp ha1A⟩
        · have ha2A : a2 ∈ A := hf.hAi_sub ((mem_maskSet st.Ai a2).mpr ⟨ha2, h2⟩)
          exact ⟨hAsym.mpr ha2A, ha2A⟩
      intro k hk
      rw [mem_maskSet_lor, mem_maskSet_lor] at hk
      rcases hk with hk | hk | hk
      · exact hf.hAi_sub hk
      · obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp hk
        rw [testBit_bitAt, decide_eq_true_eq] at htb; subst htb; exact hmem.1
      · obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp hk
        rw [testBit_bitAt, decide_eq_true_eq] at htb; subst htb; exact hmem.2
    · exact hf.hAi_sub
  · dsimp only; split_ifs with h
    · simp only [Bool.or_eq_true] at h
      have hnot : a1 ∉ A ∧ a2 ∉ A := by
        rcases h with h1 | h2
        · have hf1 := hbit_zero st.Ac a1 (Nat.eq_of_beq_eq_true h1)
          have hn1 : a1 ∉ A := fun ha => by
            have := ((mem_maskSet st.Ac a1).mp (hf.hA_sub ha)).2; rw [hf1] at this; cases this
          exact ⟨hn1, mt hAsym.mpr hn1⟩
        · have hf2 := hbit_zero st.Ac a2 (Nat.eq_of_beq_eq_true h2)
          have hn2 : a2 ∉ A := fun ha => by
            have := ((mem_maskSet st.Ac a2).mp (hf.hA_sub ha)).2; rw [hf2] at this; cases this
          exact ⟨mt hAsym.mp hn2, hn2⟩
      intro k hkA
      rw [mem_maskSet_msub]
      refine ⟨hf.hA_sub hkA, ?_⟩
      rw [mem_maskSet_lor]
      rintro (h1 | h2)
      · obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp h1
        rw [testBit_bitAt, decide_eq_true_eq] at htb; subst htb; exact hnot.1 hkA
      · obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp h2
        rw [testBit_bitAt, decide_eq_true_eq] at htb; subst htb; exact hnot.2 hkA
    · exact hf.hA_sub

end Gz01
