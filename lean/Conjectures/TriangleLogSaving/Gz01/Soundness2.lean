import Mathlib
import Conjectures.TriangleLogSaving.Gz01.Soundness

namespace Gz01

lemma skipOk_le_dStar {W A : Finset ℕ} {w0 w1 a0 a1 maxD dStar curD d : Nat} {st : St}
    (hasym : AsymSpec W A w0 w1 a0 a1 maxD dStar)
    (hcurD : curD ≤ dStar) (hd_ge : curD ≤ d) (hd_le : d ≤ maxD) (hf : Fits W A st)
    (hskip : (if Nat.ble d curD then true
      else Nat.beq (Nat.land st.Wc (intMask (Nat.add w0 curD) (Nat.sub (Nat.add w0 d) 1))) 0 &&
           Nat.beq (Nat.land st.Wc (intMask (Nat.add (Nat.sub w1 d) 1) (Nat.sub w1 curD))) 0 &&
           Nat.beq (Nat.land st.Ac (intMask (Nat.add a0 curD) (Nat.sub (Nat.add a0 d) 1))) 0 &&
           Nat.beq (Nat.land st.Ac (intMask (Nat.add (Nat.sub a1 d) 1) (Nat.sub a1 curD))) 0) = true) :
    d ≤ dStar := by
  by_contra hgt
  have hlt : dStar < d := by omega
  have hble : Nat.ble d curD = false := by
    cases hb : Nat.ble d curD
    · rfl
    · have := Nat.ble_eq.mp hb; omega
  simp only [hble, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hskip
  have hz1 : Nat.land st.Wc (intMask (Nat.add w0 curD) (Nat.sub (Nat.add w0 d) 1)) = 0 :=
    Nat.eq_of_beq_eq_true hskip.1.1.1
  have hz2 : Nat.land st.Wc (intMask (Nat.add (Nat.sub w1 d) 1) (Nat.sub w1 curD)) = 0 :=
    Nat.eq_of_beq_eq_true hskip.1.1.2
  have hw1lt : w1 < 128 := ((mem_maskSet st.Wc w1).mp (hf.hW_sub hasym.hw1m)).1
  have hw01 : w0 ≤ w1 := hasym.hw0le w1 hasym.hw1m
  have hmaxW := hasym.hmaxW
  rcases hasym.hat with ⟨hw, _, _, _⟩ | ⟨hw, _, _, _⟩
  · have hWc := (mem_maskSet st.Wc (w0 + dStar)).mp (hf.hW_sub hw)
    have hf0 := (land_eq_zero_iff _ _).mp hz1 (w0 + dStar) hWc.2
    have htr : (intMask (Nat.add w0 curD) (Nat.sub (Nat.add w0 d) 1)).testBit (w0 + dStar) = true :=
      (testBit_intMask _ _ _ hWc.1).mpr ⟨by change w0 + curD ≤ w0 + dStar; omega,
        by change w0 + dStar ≤ (w0 + d) - 1; omega⟩
    rw [htr] at hf0; cases hf0
  · have hWc := (mem_maskSet st.Wc (w1 - dStar)).mp (hf.hW_sub hw)
    have hf0 := (land_eq_zero_iff _ _).mp hz2 (w1 - dStar) hWc.2
    have htr : (intMask (Nat.add (Nat.sub w1 d) 1) (Nat.sub w1 curD)).testBit (w1 - dStar) = true :=
      (testBit_intMask _ _ _ hWc.1).mpr ⟨by change (w1 - d) + 1 ≤ w1 - dStar; omega,
        by change w1 - dStar ≤ w1 - curD; omega⟩
    rw [htr] at hf0; cases hf0

lemma canPos_of_asym {W A : Finset ℕ} {w0 w1 a0 a1 d : Nat} {st : St}
    (hf : Fits W A st)
    (hw1 : w0 + d ∈ W) (hw2 : w1 - d ∉ W) (ha1 : a0 + d ∈ A) (ha2 : a1 - d ∉ A) :
    (!(Nat.beq (Nat.land st.Wc (bitAt (Nat.add w0 d))) 0) &&
      Nat.beq (Nat.land st.Wi (bitAt (Nat.sub w1 d))) 0 &&
     !(Nat.beq (Nat.land st.Ac (bitAt (Nat.add a0 d))) 0) &&
      Nat.beq (Nat.land st.Ai (bitAt (Nat.sub a1 d))) 0) = true := by
  have h1 : Nat.land st.Wc (bitAt (Nat.add w0 d)) ≠ 0 := by
    intro hz
    have htb := ((mem_maskSet st.Wc (w0 + d)).mp (hf.hW_sub hw1)).2
    have := (land_eq_zero_iff _ _).mp hz (w0 + d) htb
    rw [testBit_bitAt] at this; simp at this
  have h2 : Nat.land st.Wi (bitAt (Nat.sub w1 d)) = 0 := by
    apply (land_eq_zero_iff _ _).mpr
    intro k htb
    rw [testBit_bitAt]
    by_cases he : k = w1 - d
    · rw [he] at htb
      have hklt : w1 - d < 128 := by
        by_contra hge
        have := testBit_false_of_lt_128 st.Wi hf.hWi_lt (w1 - d) (by omega)
        rw [htb] at this; cases this
      exact absurd (hf.hWi_sub ((mem_maskSet st.Wi (w1 - d)).mpr ⟨hklt, htb⟩)) hw2
    · simp [he]
  have h3 : Nat.land st.Ac (bitAt (Nat.add a0 d)) ≠ 0 := by
    intro hz
    have htb := ((mem_maskSet st.Ac (a0 + d)).mp (hf.hA_sub ha1)).2
    have := (land_eq_zero_iff _ _).mp hz (a0 + d) htb
    rw [testBit_bitAt] at this; simp at this
  have h4 : Nat.land st.Ai (bitAt (Nat.sub a1 d)) = 0 := by
    apply (land_eq_zero_iff _ _).mpr
    intro k htb
    rw [testBit_bitAt]
    by_cases he : k = a1 - d
    · rw [he] at htb
      have hklt : a1 - d < 128 := by
        by_contra hge
        have := testBit_false_of_lt_128 st.Ai hf.hAi_lt (a1 - d) (by omega)
        rw [htb] at this; cases this
      exact absurd (hf.hAi_sub ((mem_maskSet st.Ai (a1 - d)).mpr ⟨hklt, htb⟩)) ha2
    · simp [he]
  have hb1 : Nat.beq (Nat.land st.Wc (bitAt (Nat.add w0 d))) 0 = false := by
    cases hb : Nat.beq (Nat.land st.Wc (bitAt (Nat.add w0 d))) 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h1
  have hb3 : Nat.beq (Nat.land st.Ac (bitAt (Nat.add a0 d))) 0 = false := by
    cases hb : Nat.beq (Nat.land st.Ac (bitAt (Nat.add a0 d))) 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h3
  rw [hb1, h2, hb3, h4]; rfl

lemma canNeg_of_asym {W A : Finset ℕ} {w0 w1 a0 a1 d : Nat} {st : St}
    (hf : Fits W A st)
    (hw1 : w1 - d ∈ W) (hw2 : w0 + d ∉ W) (ha1 : a1 - d ∈ A) (ha2 : a0 + d ∉ A) :
    (!(Nat.beq (Nat.land st.Wc (bitAt (Nat.sub w1 d))) 0) &&
      Nat.beq (Nat.land st.Wi (bitAt (Nat.add w0 d))) 0 &&
     !(Nat.beq (Nat.land st.Ac (bitAt (Nat.sub a1 d))) 0) &&
      Nat.beq (Nat.land st.Ai (bitAt (Nat.add a0 d))) 0) = true := by
  have h1 : Nat.land st.Wc (bitAt (Nat.sub w1 d)) ≠ 0 := by
    intro hz
    have htb := ((mem_maskSet st.Wc (w1 - d)).mp (hf.hW_sub hw1)).2
    have := (land_eq_zero_iff _ _).mp hz (w1 - d) htb
    rw [testBit_bitAt] at this; simp at this
  have h2 : Nat.land st.Wi (bitAt (Nat.add w0 d)) = 0 := by
    apply (land_eq_zero_iff _ _).mpr
    intro k htb
    rw [testBit_bitAt]
    by_cases he : k = w0 + d
    · rw [he] at htb
      have hklt : w0 + d < 128 := by
        by_contra hge
        have := testBit_false_of_lt_128 st.Wi hf.hWi_lt (w0 + d) (by omega)
        rw [htb] at this; cases this
      exact absurd (hf.hWi_sub ((mem_maskSet st.Wi (w0 + d)).mpr ⟨hklt, htb⟩)) hw2
    · simp [he]
  have h3 : Nat.land st.Ac (bitAt (Nat.sub a1 d)) ≠ 0 := by
    intro hz
    have htb := ((mem_maskSet st.Ac (a1 - d)).mp (hf.hA_sub ha1)).2
    have := (land_eq_zero_iff _ _).mp hz (a1 - d) htb
    rw [testBit_bitAt] at this; simp at this
  have h4 : Nat.land st.Ai (bitAt (Nat.add a0 d)) = 0 := by
    apply (land_eq_zero_iff _ _).mpr
    intro k htb
    rw [testBit_bitAt]
    by_cases he : k = a0 + d
    · rw [he] at htb
      have hklt : a0 + d < 128 := by
        by_contra hge
        have := testBit_false_of_lt_128 st.Ai hf.hAi_lt (a0 + d) (by omega)
        rw [htb] at this; cases this
      exact absurd (hf.hAi_sub ((mem_maskSet st.Ai (a0 + d)).mpr ⟨hklt, htb⟩)) ha2
    · simp [he]
  have hb1 : Nat.beq (Nat.land st.Wc (bitAt (Nat.sub w1 d))) 0 = false := by
    cases hb : Nat.beq (Nat.land st.Wc (bitAt (Nat.sub w1 d))) 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h1
  have hb3 : Nat.beq (Nat.land st.Ac (bitAt (Nat.sub a1 d))) 0 = false := by
    cases hb : Nat.beq (Nat.land st.Ac (bitAt (Nat.sub a1 d))) 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h3
  rw [hb1, h2, hb3, h4]; rfl

theorem applyOp_sound {W A : Finset ℕ} {shNeg : Bool} {shAbs Wdom Tdom w0 w1 a0 a1 maxD dStar curD tok : Nat}
    {st : St} (hv : Valid128 W A shNeg shAbs Wdom Tdom)
    (hasym : AsymSpec W A w0 w1 a0 a1 maxD dStar)
    (hcur1 : 1 ≤ curD) (hcurD : curD ≤ dStar) (hf : Fits W A st) :
    applyOp shNeg shAbs w0 w1 a0 a1 maxD curD st tok ≠ OpRes.dead ∧
    ∀ curD' st', applyOp shNeg shAbs w0 w1 a0 a1 maxD curD st tok = OpRes.ok curD' st' →
      1 ≤ curD' ∧ curD' ≤ dStar ∧ Fits W A st' := by
  unfold applyOp
  by_cases ht1 : tok ≤ 255
  · have hb1 : Nat.ble tok 255 = true := Nat.ble_eq.mpr ht1
    simp only [hb1, ↓reduceIte]
    set u := Nat.sub tok 1
    have hule : u ≤ 254 := by change tok - 1 ≤ 254; omega
    have hrm := rmMask_spec hv hf u hule
    set rmm := (rmMask st.Wc st.Ac shNeg shAbs u).1
    by_cases hrm0 : rmm = 0
    · have hbeq0 : Nat.beq rmm 0 = true := by rw [hrm0]; rfl
      simp only [hbeq0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hRempty : (A.filter fun (a : ℕ) => ∃ w ∈ W, (w : ℤ) - (a : ℤ) = shiftZ shNeg shAbs - ((u : ℤ) - 127)).card = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_of_forall_notMem
        intro a ha
        have hm := hrm.2.1 ha
        rw [show (rmMask st.Wc st.Ac shNeg shAbs u).1 = 0 from hrm0] at hm
        have := ((mem_maskSet 0 a).mp hm).2
        rw [Nat.zero_testBit] at this; cases this
      have hLempty : (A.filter fun (a : ℕ) => ∃ w ∈ W, (w : ℤ) - (a : ℤ) = (u : ℤ) - 127).card = 0 := by
        rw [hv.hmix ((u : ℤ) - 127)]; exact hRempty
      have hnoPair : ∀ a ∈ A, ∀ w ∈ W, (w : ℤ) - (a : ℤ) ≠ (u : ℤ) - 127 := by
        intro a haA w hwW heq
        have hmem : a ∈ A.filter (fun (a : ℕ) => ∃ w ∈ W, (w : ℤ) - (a : ℤ) = (u : ℤ) - 127) :=
          Finset.mem_filter.mpr ⟨haA, w, hwW, heq⟩
        have := Finset.card_pos.mpr ⟨a, hmem⟩
        omega
      have hlm0 : Nat.land st.Ai (sh128Off st.Wi (Nat.sub 254 u)) = 0 := by
        apply (land_eq_zero_iff _ _).mpr
        intro a ha
        have halt : a < 128 := by
          by_contra hge
          have := testBit_false_of_lt_128 st.Ai hf.hAi_lt a (by omega)
          rw [ha] at this; cases this
        cases hsh : (sh128Off st.Wi (Nat.sub 254 u)).testBit a
        · rfl
        · have hmem := lmMask_sub hf u hule ((mem_maskSet_land _ _ a).mpr
            ⟨(mem_maskSet st.Ai a).mpr ⟨halt, ha⟩, (mem_maskSet _ a).mpr ⟨halt, hsh⟩⟩)
          obtain ⟨haA, w, hwW, heq⟩ := Finset.mem_filter.mp hmem
          exact absurd heq (hnoPair a haA w hwW)
      have hbeql : Nat.beq (Nat.land st.Ai (sh128Off st.Wi (Nat.sub 254 u))) 0 = true := by rw [hlm0]; rfl
      simp only [hbeql, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      set Wc' := msub st.Wc (sh128Off st.Ai u)
      set Ac' := msub st.Ac (sh128Off st.Wi (Nat.sub 254 u))
      have hW_sub' : W ⊆ maskSet Wc' := by
        intro w hwW
        rw [mem_maskSet_msub]
        refine ⟨hf.hW_sub hwW, ?_⟩
        intro hsh
        obtain ⟨hwlt, htb⟩ := (mem_maskSet _ w).mp hsh
        obtain ⟨a, halt, hatb, heq⟩ := (testBit_sh128Off st.Ai hf.hAi_lt u w hwlt).mp htb
        exact hnoPair a (hf.hAi_sub ((mem_maskSet st.Ai a).mpr ⟨halt, hatb⟩)) w hwW (by omega)
      have hA_sub' : A ⊆ maskSet Ac' := by
        intro a haA
        rw [mem_maskSet_msub]
        refine ⟨hf.hA_sub haA, ?_⟩
        intro hsh
        obtain ⟨halt, htb⟩ := (mem_maskSet _ a).mp hsh
        obtain ⟨w, hwlt, hwtb, heq⟩ := (testBit_sh128Off st.Wi hf.hWi_lt (Nat.sub 254 u) a halt).mp htb
        change (a : ℤ) = (w : ℤ) + (((254 - u : Nat) : ℤ) - 127) at heq
        exact hnoPair a haA w (hf.hWi_sub ((mem_maskSet st.Wi w).mpr ⟨hwlt, hwtb⟩)) (by omega)
      have hsubW : msub st.Wi Wc' = 0 := by
        apply (msub_eq_zero_iff _ _).mpr
        intro k hk
        have hklt : k < 128 := by
          by_contra hge
          have := testBit_false_of_lt_128 st.Wi hf.hWi_lt k (by omega)
          rw [hk] at this; cases this
        exact ((mem_maskSet Wc' k).mp (hW_sub' (hf.hWi_sub ((mem_maskSet st.Wi k).mpr ⟨hklt, hk⟩)))).2
      have hsubA : msub st.Ai Ac' = 0 := by
        apply (msub_eq_zero_iff _ _).mpr
        intro k hk
        have hklt : k < 128 := by
          by_contra hge
          have := testBit_false_of_lt_128 st.Ai hf.hAi_lt k (by omega)
          rw [hk] at this; cases this
        exact ((mem_maskSet Ac' k).mp (hA_sub' (hf.hAi_sub ((mem_maskSet st.Ai k).mpr ⟨hklt, hk⟩)))).2
      have hbW : Nat.beq (msub st.Wi Wc') 0 = true := by rw [hsubW]; rfl
      have hbA : Nat.beq (msub st.Ai Ac') 0 = true := by rw [hsubA]; rfl
      simp only [hbW, hbA, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      refine ⟨(by intro h; cases h), fun curD' st' heq => ?_⟩
      cases heq
      exact ⟨hcur1, hcurD, ⟨hf.hWi_lt, msub_lt_128 _ _ hf.hWc_lt, hf.hAi_lt, msub_lt_128 _ _ hf.hAc_lt,
        hf.hWi_sub, hW_sub', hf.hAi_sub, hA_sub'⟩⟩
    · have hbeq0 : Nat.beq rmm 0 = false := by
        cases hb : Nat.beq rmm 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) hrm0
      simp only [hbeq0, Bool.not_false, ↓reduceIte]
      exact ⟨(by intro h; cases h), fun _ _ h => by cases h⟩
  · have hb1 : Nat.ble tok 255 = false := by
      cases hb : Nat.ble tok 255
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) ht1
    simp only [hb1, Bool.false_eq_true, ↓reduceIte]
    by_cases ht2 : tok ≤ 510
    · have hb2 : Nat.ble tok 510 = true := Nat.ble_eq.mpr ht2
      simp only [hb2, ↓reduceIte]
      set u := Nat.sub tok 256
      have hule : u ≤ 254 := by change tok - 256 ≤ 254; omega
      set lmMask := Nat.land st.Ai (sh128Off st.Wi (Nat.sub 254 u))
      have hlm_lt : lmMask < 2 ^ 128 := land_lt_128_left _ _ hf.hAi_lt
      have hrm := rmMask_spec hv hf u hule
      set rmm := (rmMask st.Wc st.Ac shNeg shAbs u).1
      set u2 := (rmMask st.Wc st.Ac shNeg shAbs u).2
      set Lset := A.filter fun (a : ℕ) => ∃ w ∈ W, (w : ℤ) - (a : ℤ) = (u : ℤ) - 127
      set Rset := A.filter fun (a : ℕ) => ∃ w ∈ W, (w : ℤ) - (a : ℤ) = shiftZ shNeg shAbs - ((u : ℤ) - 127)
      have hlm_sub : maskSet lmMask ⊆ Lset := lmMask_sub hf u hule
      have hrm_sub : Rset ⊆ maskSet rmm := hrm.2.1
      have hLR : Lset.card = Rset.card := hv.hmix ((u : ℤ) - 127)
      have hlm_eq : pop128 lmMask = (maskSet lmMask).card := pop128_eq_card lmMask hlm_lt
      have hrm_eq : pop128 rmm = (maskSet rmm).card := pop128_eq_card rmm hrm.1
      have hlm_le_rm : pop128 lmMask ≤ pop128 rmm := by
        rw [hlm_eq, hrm_eq]
        calc (maskSet lmMask).card ≤ Lset.card := Finset.card_le_card hlm_sub
          _ = Rset.card := hLR
          _ ≤ (maskSet rmm).card := Finset.card_le_card hrm_sub
      have hblt_f : Nat.blt (pop128 rmm) (pop128 lmMask) = false := by
        cases hb : Nat.blt (pop128 rmm) (pop128 lmMask)
        · rfl
        · have := Nat.blt_eq.mp hb; omega
      simp only [hblt_f, Bool.false_eq_true, ↓reduceIte]
      by_cases heq_pop : pop128 rmm = pop128 lmMask
      · have hbeq_pop : Nat.beq (pop128 rmm) (pop128 lmMask) = true := by rw [heq_pop]; exact Nat.beq_refl _
        simp only [hbeq_pop, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hL_eq : maskSet lmMask = Lset :=
          Finset.eq_of_subset_of_card_le hlm_sub (by
            have := Finset.card_le_card hrm_sub; omega)
        have hR_eq : Rset = maskSet rmm :=
          Finset.eq_of_subset_of_card_le hrm_sub (by
            have := Finset.card_le_card hlm_sub; omega)
        set Ai1 := if Nat.beq rmm 0 then st.Ai else Nat.lor st.Ai rmm
        set Wi1 := if Nat.beq rmm 0 then st.Wi else Nat.lor st.Wi (sh128Off rmm u2)
        have hAi1_lt : Ai1 < 2 ^ 128 := by
          dsimp only [Ai1]; split_ifs
          · exact hf.hAi_lt
          · exact lor_lt_128 _ _ hf.hAi_lt hrm.1
        have hWi1_lt : Wi1 < 2 ^ 128 := by
          dsimp only [Wi1]; split_ifs
          · exact hf.hWi_lt
          · exact lor_lt_128 _ _ hf.hWi_lt (sh128Off_lt_128 _ hrm.1 u2)
        have hAi1_sub : maskSet Ai1 ⊆ A := by
          dsimp only [Ai1]; split_ifs
          · exact hf.hAi_sub
          · rw [maskSet_lor, ← hR_eq]
            exact Finset.union_subset hf.hAi_sub (Finset.filter_subset _ _)
        have hWi1_sub : maskSet Wi1 ⊆ W := by
          dsimp only [Wi1]; split_ifs with h0
          · exact hf.hWi_sub
          · have hrm_ne : rmm ≠ 0 := by intro hz; rw [hz] at h0; exact h0 rfl
            obtain ⟨hu2le, hu2z, _⟩ := hrm.2.2 hrm_ne
            rw [maskSet_lor]
            refine Finset.union_subset hf.hWi_sub ?_
            intro w hw
            obtain ⟨hwlt, hwtb⟩ := (mem_maskSet _ w).mp hw
            obtain ⟨a, halt, hatb, heq⟩ := (testBit_sh128Off rmm hrm.1 u2 w hwlt).mp hwtb
            have haR : a ∈ Rset := by rw [hR_eq]; exact (mem_maskSet rmm a).mpr ⟨halt, hatb⟩
            obtain ⟨_, w', hw'W, heq'⟩ := Finset.mem_filter.mp haR
            rwa [show w = w' by omega]
        have hWi_le_Wi1 : maskSet st.Wi ⊆ maskSet Wi1 := by
          dsimp only [Wi1]; split_ifs
          · exact le_rfl
          · rw [maskSet_lor]; exact Finset.subset_union_left
        have hAi_le_Ai1 : maskSet st.Ai ⊆ maskSet Ai1 := by
          dsimp only [Ai1]; split_ifs
          · exact le_rfl
          · rw [maskSet_lor]; exact Finset.subset_union_left
        set Wc1 := msub st.Wc (msub (sh128Off Ai1 u) Wi1)
        set Ac1 := msub st.Ac (msub (sh128Off Wi1 (Nat.sub 254 u)) Ai1)
        have hW_sub1 : W ⊆ maskSet Wc1 := by
          intro w hwW
          rw [mem_maskSet_msub]
          refine ⟨hf.hW_sub hwW, ?_⟩
          rw [mem_maskSet_msub]
          rintro ⟨hsh, hnotWi1⟩
          obtain ⟨hwlt, hwtb⟩ := (mem_maskSet _ w).mp hsh
          obtain ⟨a, halt, hatb, heq⟩ := (testBit_sh128Off Ai1 hAi1_lt u w hwlt).mp hwtb
          have haA : a ∈ A := hAi1_sub ((mem_maskSet Ai1 a).mpr ⟨halt, hatb⟩)
          have haL : a ∈ Lset := Finset.mem_filter.mpr ⟨haA, w, hwW, by omega⟩
          rw [← hL_eq, mem_maskSet_land] at haL
          obtain ⟨_, ha_sh⟩ := (mem_maskSet _ a).mp haL.2
          obtain ⟨w', hw'lt, hw'tb, heq'⟩ := (testBit_sh128Off st.Wi hf.hWi_lt (Nat.sub 254 u) a halt).mp ha_sh
          change (a : ℤ) = (w' : ℤ) + (((254 - u : Nat) : ℤ) - 127) at heq'
          have hweq : w = w' := by omega
          exact hnotWi1 (hWi_le_Wi1 (hweq ▸ (mem_maskSet st.Wi w').mpr ⟨hw'lt, hw'tb⟩))
        have hA_sub1 : A ⊆ maskSet Ac1 := by
          intro a haA
          rw [mem_maskSet_msub]
          refine ⟨hf.hA_sub haA, ?_⟩
          rw [mem_maskSet_msub]
          rintro ⟨hsh, hnotAi1⟩
          obtain ⟨halt, hatb⟩ := (mem_maskSet _ a).mp hsh
          obtain ⟨w, hwlt, hwtb, heq⟩ := (testBit_sh128Off Wi1 hWi1_lt (Nat.sub 254 u) a halt).mp hatb
          change (a : ℤ) = (w : ℤ) + (((254 - u : Nat) : ℤ) - 127) at heq
          have hwW : w ∈ W := hWi1_sub ((mem_maskSet Wi1 w).mpr ⟨hwlt, hwtb⟩)
          have haL : a ∈ Lset := Finset.mem_filter.mpr ⟨haA, w, hwW, by omega⟩
          rw [← hL_eq, mem_maskSet_land] at haL
          exact hnotAi1 (hAi_le_Ai1 haL.1)
        have hf1 : Fits W A ⟨Wi1, Wc1, Ai1, Ac1⟩ :=
          ⟨hWi1_lt, msub_lt_128 _ _ hf.hWc_lt, hAi1_lt, msub_lt_128 _ _ hf.hAc_lt,
           hWi1_sub, hW_sub1, hAi1_sub, hA_sub1⟩
        obtain ⟨st2, hclean, hf2⟩ := cleanD_sound hv hf1
        rw [hclean]
        refine ⟨(by intro h; cases h), fun curD' st' heq => ?_⟩
        cases heq
        exact ⟨hcur1, hcurD, hf2⟩
      · have hbeq_pop : Nat.beq (pop128 rmm) (pop128 lmMask) = false := by
          cases hb : Nat.beq (pop128 rmm) (pop128 lmMask)
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb) heq_pop
        simp only [hbeq_pop, Bool.not_false, ↓reduceIte]
        exact ⟨(by intro h; cases h), fun _ _ h => by cases h⟩
    · have hb2 : Nat.ble tok 510 = false := by
        cases hb : Nat.ble tok 510
        · rfl
        · exact absurd (Nat.ble_eq.mp hb) ht2
      simp only [hb2, Bool.false_eq_true, ↓reduceIte]
      by_cases ht3 : tok ≤ 575
      · have hb3 : Nat.ble tok 575 = true := Nat.ble_eq.mpr ht3
        simp only [hb3, ↓reduceIte]
        set i := Nat.sub tok 512
        by_cases hi : i = 0 ∨ curD ≤ i
        · have hcond : (Nat.beq i 0 || Nat.ble curD i) = true := by
            rcases hi with h0 | hle
            · rw [h0]; rfl
            · rw [Nat.ble_eq.mpr hle, Bool.or_true]
          simp only [hcond, ↓reduceIte]
          exact ⟨(by intro h; cases h), fun _ _ h => by cases h⟩
        · push Not at hi
          have hcond : (Nat.beq i 0 || Nat.ble curD i) = false := by
            have h1 : Nat.beq i 0 = false := by
              cases hb : Nat.beq i 0
              · rfl
              · exact absurd (Nat.eq_of_beq_eq_true hb) hi.1
            have h2 : Nat.ble curD i = false := by
              cases hb : Nat.ble curD i
              · rfl
              · have := Nat.ble_eq.mp hb; omega
            rw [h1, h2]; rfl
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          have hw1lt : w1 < 128 := ((mem_maskSet st.Wc w1).mp (hf.hW_sub hasym.hw1m)).1
          have ha1lt : a1 < 128 := ((mem_maskSet st.Ac a1).mp (hf.hA_sub hasym.ha1m)).1
          have hw01 := hasym.hw0le w1 hasym.hw1m
          have ha01 := hasym.ha0le a1 hasym.ha1m
          have hmaxW := hasym.hmaxW
          have hmaxA := hasym.hmaxA
          have hdmax := hasym.hdmax
          have hsym := hasym.hprev i (by omega) (by omega)
          have hf1 := symProp_fits hf (w1 := Nat.add w0 i) (w2 := Nat.sub w1 i)
            (a1 := Nat.add a0 i) (a2 := Nat.sub a1 i)
            (by change w0 + i < 128; omega) (by change w1 - i < 128; omega)
            (by change a0 + i < 128; omega) (by change a1 - i < 128; omega)
            hsym.1 hsym.2
          obtain ⟨st2, hclean, hf2⟩ := cleanD_sound hv hf1
          rw [hclean]
          refine ⟨(by intro h; cases h), fun curD' st' heq => ?_⟩
          cases heq
          exact ⟨hcur1, hcurD, hf2⟩
      · have hb3 : Nat.ble tok 575 = false := by
          cases hb : Nat.ble tok 575
          · rfl
          · exact absurd (Nat.ble_eq.mp hb) ht3
        simp only [hb3, Bool.false_eq_true, ↓reduceIte]
        set d := Nat.sub tok 576
        by_cases hd_bad : d < curD ∨ maxD < d
        · have hcond : (Nat.blt d curD || Nat.blt maxD d) = true := by
            rcases hd_bad with h1 | h2
            · rw [Nat.blt_eq.mpr h1, Bool.true_or]
            · rw [Nat.blt_eq.mpr h2, Bool.or_true]
          simp only [hcond, ↓reduceIte]
          exact ⟨(by intro h; cases h), fun _ _ h => by cases h⟩
        · push Not at hd_bad
          have hcond : (Nat.blt d curD || Nat.blt maxD d) = false := by
            have h1 : Nat.blt d curD = false := by
              cases hb : Nat.blt d curD
              · rfl
              · exact absurd (Nat.blt_eq.mp hb) (by omega)
            have h2 : Nat.blt maxD d = false := by
              cases hb : Nat.blt maxD d
              · rfl
              · exact absurd (Nat.blt_eq.mp hb) (by omega)
            rw [h1, h2]; rfl
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          set skipOk := if Nat.ble d curD then true
            else Nat.beq (Nat.land st.Wc (intMask (Nat.add w0 curD) (Nat.sub (Nat.add w0 d) 1))) 0 &&
                 Nat.beq (Nat.land st.Wc (intMask (Nat.add (Nat.sub w1 d) 1) (Nat.sub w1 curD))) 0 &&
                 Nat.beq (Nat.land st.Ac (intMask (Nat.add a0 curD) (Nat.sub (Nat.add a0 d) 1))) 0 &&
                 Nat.beq (Nat.land st.Ac (intMask (Nat.add (Nat.sub a1 d) 1) (Nat.sub a1 curD))) 0
          cases hsk : skipOk
          · simp only [Bool.not_false, ↓reduceIte]
            exact ⟨(by intro h; cases h), fun _ _ h => by cases h⟩
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hd_le_star : d ≤ dStar := skipOk_le_dStar hasym hcurD hd_bad.1 hd_bad.2 hf hsk
            set canPos := !(Nat.beq (Nat.land st.Wc (bitAt (Nat.add w0 d))) 0) &&
              Nat.beq (Nat.land st.Wi (bitAt (Nat.sub w1 d))) 0 &&
              !(Nat.beq (Nat.land st.Ac (bitAt (Nat.add a0 d))) 0) &&
              Nat.beq (Nat.land st.Ai (bitAt (Nat.sub a1 d))) 0
            set canNeg := !(Nat.beq (Nat.land st.Wc (bitAt (Nat.sub w1 d))) 0) &&
              Nat.beq (Nat.land st.Wi (bitAt (Nat.add w0 d))) 0 &&
              !(Nat.beq (Nat.land st.Ac (bitAt (Nat.sub a1 d))) 0) &&
              Nat.beq (Nat.land st.Ai (bitAt (Nat.add a0 d))) 0
            cases hcn : (canPos || canNeg)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hcp : canPos = false := (Bool.or_eq_false_iff.mp hcn).1
              have hcg : canNeg = false := (Bool.or_eq_false_iff.mp hcn).2
              have hd_lt_star : d < dStar := by
                by_contra hge
                have heq : d = dStar := by omega
                subst heq
                rcases hasym.hat with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
                · have hc1 := canPos_of_asym hf h1 h2 h3 h4; dsimp only [canPos] at hcp; rw [hc1] at hcp; cases hcp
                · have hc2 := canNeg_of_asym hf h1 h2 h3 h4; dsimp only [canNeg] at hcg; rw [hc2] at hcg; cases hcg
              have hw1lt : w1 < 128 := ((mem_maskSet st.Wc w1).mp (hf.hW_sub hasym.hw1m)).1
              have ha1lt : a1 < 128 := ((mem_maskSet st.Ac a1).mp (hf.hA_sub hasym.ha1m)).1
              have hw01 := hasym.hw0le w1 hasym.hw1m
              have ha01 := hasym.ha0le a1 hasym.ha1m
              have hmaxW := hasym.hmaxW
              have hmaxA := hasym.hmaxA
              have hsym := hasym.hprev d (by omega) hd_lt_star
              have hf1 := symProp_fits hf (w1 := Nat.add w0 d) (w2 := Nat.sub w1 d)
                (a1 := Nat.add a0 d) (a2 := Nat.sub a1 d)
                (by change w0 + d < 128; omega) (by change w1 - d < 128; omega)
                (by change a0 + d < 128; omega) (by change a1 - d < 128; omega)
                hsym.1 hsym.2
              obtain ⟨st2, hclean, hf2⟩ := cleanD_sound hv hf1
              rw [hclean]
              refine ⟨(by intro h; cases h), fun curD' st' heq => ?_⟩
              cases heq
              exact ⟨by change 1 ≤ d + 1; omega, by change d + 1 ≤ dStar; omega, hf2⟩
            · simp only [↓reduceIte]
              exact ⟨(by intro h; cases h), fun _ _ h => by cases h⟩

lemma runWord_sound {W A : Finset ℕ} {shNeg : Bool} {shAbs Wdom Tdom w0 w1 a0 a1 maxD dStar : Nat}
    (hv : Valid128 W A shNeg shAbs Wdom Tdom)
    (hasym : AsymSpec W A w0 w1 a0 a1 maxD dStar) :
    ∀ k w curD st, 1 ≤ curD → curD ≤ dStar → Fits W A st →
      runWord shNeg shAbs w0 w1 a0 a1 maxD k w curD st ≠ OpRes.dead ∧
      ∀ curD' st', runWord shNeg shAbs w0 w1 a0 a1 maxD k w curD st = OpRes.ok curD' st' →
        1 ≤ curD' ∧ curD' ≤ dStar ∧ Fits W A st'
  | 0, w, curD, st, h1, hd, hf => by
    unfold runWord
    refine ⟨(by intro h; cases h), fun _ _ h => ?_⟩
    cases h; exact ⟨h1, hd, hf⟩
  | k + 1, w, curD, st, h1, hd, hf => by
    unfold runWord
    by_cases hw : w = 0
    · have hbeq : Nat.beq w 0 = true := by rw [hw]; rfl
      simp only [hbeq, ↓reduceIte]
      refine ⟨(by intro h; cases h), fun _ _ h => ?_⟩
      cases h; exact ⟨h1, hd, hf⟩
    · have hbeq : Nat.beq w 0 = false := by
        cases hb : Nat.beq w 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) hw
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hop := applyOp_sound (tok := Nat.land w 1023) hv hasym h1 hd hf
      cases hres : applyOp shNeg shAbs w0 w1 a0 a1 maxD curD st (Nat.land w 1023) with
      | dead => exact absurd hres hop.1
      | fail => exact ⟨(by intro h; cases h), fun _ _ h => by cases h⟩
      | ok curD1 st1 =>
        obtain ⟨h1', hd', hf'⟩ := hop.2 curD1 st1 hres
        exact runWord_sound hv hasym k (Nat.shiftRight w 10) curD1 st1 h1' hd' hf'

lemma runWords_sound {W A : Finset ℕ} {shNeg : Bool} {shAbs Wdom Tdom w0 w1 a0 a1 maxD dStar : Nat}
    (hv : Valid128 W A shNeg shAbs Wdom Tdom)
    (hasym : AsymSpec W A w0 w1 a0 a1 maxD dStar) :
    ∀ ops curD st, 1 ≤ curD → curD ≤ dStar → Fits W A st →
      runWords shNeg shAbs w0 w1 a0 a1 maxD ops curD st ≠ OpRes.dead ∧
      ∀ curD' st', runWords shNeg shAbs w0 w1 a0 a1 maxD ops curD st = OpRes.ok curD' st' →
        1 ≤ curD' ∧ curD' ≤ dStar ∧ Fits W A st'
  | [], curD, st, h1, hd, hf => by
    unfold runWords
    refine ⟨(by intro h; cases h), fun _ _ h => ?_⟩
    cases h; exact ⟨h1, hd, hf⟩
  | w :: ws, curD, st, h1, hd, hf => by
    unfold runWords
    have hrw := runWord_sound hv hasym 24 w curD st h1 hd hf
    cases hres : runWord shNeg shAbs w0 w1 a0 a1 maxD 24 w curD st with
    | dead => exact absurd hres hrw.1
    | fail => exact ⟨(by intro h; cases h), fun _ _ h => by cases h⟩
    | ok curD1 st1 =>
      obtain ⟨h1', hd', hf'⟩ := hrw.2 curD1 st1 hres
      exact runWords_sound hv hasym ws curD1 st1 h1' hd' hf'

lemma checkLeaf_sound {mode : Nat} {W A : Finset ℕ} {shNeg : Bool}
    {shAbs Wdom Tdom w0 w1 a0 a1 maxD dStar curD : Nat} {st : St}
    (hv : Valid128 W A shNeg shAbs Wdom Tdom)
    (hbad : ModeBad mode W A shNeg shAbs)
    (hasym : AsymSpec W A w0 w1 a0 a1 maxD dStar)
    (hcurD : curD ≤ dStar) (hf : Fits W A st)
    (hleaf : checkLeaf mode shNeg shAbs w0 w1 a0 a1 maxD curD st = true) : False := by
  unfold checkLeaf at hleaf
  cases hs : safeCheck mode shNeg shAbs st
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hleaf
    have hblt : Nat.blt maxD curD = false := by
      cases hb : Nat.blt maxD curD
      · rfl
      · have := Nat.blt_eq.mp hb; have := hasym.hdmax; omega
    simp only [hblt, Bool.false_eq_true, ↓reduceIte] at hleaf
    by_cases hempty : (Nat.beq (Nat.land st.Wc (intMask (Nat.add w0 curD) (Nat.add w0 maxD))) 0 &&
        Nat.beq (Nat.land st.Wc (intMask (Nat.sub w1 maxD) (Nat.sub w1 curD))) 0 &&
        Nat.beq (Nat.land st.Ac (intMask (Nat.add a0 curD) (Nat.add a0 maxD))) 0 &&
        Nat.beq (Nat.land st.Ac (intMask (Nat.sub a1 maxD) (Nat.sub a1 curD))) 0) = true
    · simp only [Bool.and_eq_true] at hempty
      have hz1 := Nat.eq_of_beq_eq_true hempty.1.1.1
      have hz2 := Nat.eq_of_beq_eq_true hempty.1.1.2
      have hdmax := hasym.hdmax
      have hmaxW := hasym.hmaxW
      rcases hasym.hat with ⟨hw, _, _, _⟩ | ⟨hw, _, _, _⟩
      · have hWc := (mem_maskSet st.Wc (w0 + dStar)).mp (hf.hW_sub hw)
        have hf0 := (land_eq_zero_iff _ _).mp hz1 (w0 + dStar) hWc.2
        have htr : (intMask (Nat.add w0 curD) (Nat.add w0 maxD)).testBit (w0 + dStar) = true :=
          (testBit_intMask _ _ _ hWc.1).mpr ⟨by change w0 + curD ≤ w0 + dStar; omega,
            by change w0 + dStar ≤ w0 + maxD; omega⟩
        rw [htr] at hf0; cases hf0
      · have hWc := (mem_maskSet st.Wc (w1 - dStar)).mp (hf.hW_sub hw)
        have hf0 := (land_eq_zero_iff _ _).mp hz2 (w1 - dStar) hWc.2
        have htr : (intMask (Nat.sub w1 maxD) (Nat.sub w1 curD)).testBit (w1 - dStar) = true :=
          (testBit_intMask _ _ _ hWc.1).mpr ⟨by change w1 - maxD ≤ w1 - dStar; omega,
            by change w1 - dStar ≤ w1 - curD; omega⟩
        rw [htr] at hf0; cases hf0
    · have hempty_f := Bool.eq_false_iff.mpr hempty
      simp only [hempty_f, Bool.false_eq_true, ↓reduceIte] at hleaf
      cases hdet : (Nat.beq (msub st.Wc st.Wi) 0 && Nat.beq (msub st.Ac st.Ai) 0)
      · rw [hdet] at hleaf; cases hleaf
      · rw [hdet] at hleaf
        simp only [↓reduceIte] at hleaf
        simp only [Bool.and_eq_true] at hdet
        exact isCong128_sound hv hf (Nat.eq_of_beq_eq_true hdet.1) (Nat.eq_of_beq_eq_true hdet.2) hleaf
  · exact safeCheck_sound hv hf hs hbad

theorem checkCert_sound {mode : Nat} {W A : Finset ℕ} {shNeg : Bool}
    {shAbs Wdom Tdom w0 w1 a0 a1 maxD dStar : Nat}
    (hv : Valid128 W A shNeg shAbs Wdom Tdom)
    (hbad : ModeBad mode W A shNeg shAbs)
    (hasym : AsymSpec W A w0 w1 a0 a1 maxD dStar) :
    ∀ (c : Cert) (curD : Nat) (st : St),
      1 ≤ curD → curD ≤ dStar → Fits W A st →
      checkCert mode shNeg shAbs w0 w1 a0 a1 maxD curD st c = true → False
  | Cert.E, curD, st, _, hcurD, hf, hc =>
    checkLeaf_sound hv hbad hasym hcurD hf hc
  | Cert.L1 w, curD, st, hcur1, hcurD, hf, hc => by
    unfold checkCert at hc
    have hr := runWord_sound hv hasym 24 w curD st hcur1 hcurD hf
    cases hres : runWord shNeg shAbs w0 w1 a0 a1 maxD 24 w curD st with
    | dead => exact absurd hres hr.1
    | fail => rw [hres] at hc; cases hc
    | ok curD' st' =>
      rw [hres] at hc
      obtain ⟨_, hd', hf'⟩ := hr.2 curD' st' hres
      exact checkLeaf_sound hv hbad hasym hd' hf' hc
  | Cert.L ops, curD, st, hcur1, hcurD, hf, hc => by
    unfold checkCert at hc
    have hr := runWords_sound hv hasym ops curD st hcur1 hcurD hf
    cases hres : runWords shNeg shAbs w0 w1 a0 a1 maxD ops curD st with
    | dead => exact absurd hres hr.1
    | fail => rw [hres] at hc; cases hc
    | ok curD' st' =>
      rw [hres] at hc
      obtain ⟨_, hd', hf'⟩ := hr.2 curD' st' hres
      exact checkLeaf_sound hv hbad hasym hd' hf' hc
  | Cert.B ops btag l r, curD, st, hcur1, hcurD, hf, hc => by
    unfold checkCert at hc
    have hr := runWords_sound hv hasym ops curD st hcur1 hcurD hf
    cases hres : runWords shNeg shAbs w0 w1 a0 a1 maxD ops curD st with
    | dead => exact absurd hres hr.1
    | fail => rw [hres] at hc; cases hc
    | ok curD' st' =>
      rw [hres] at hc
      obtain ⟨h1', hd', hf'⟩ := hr.2 curD' st' hres
      cases hs : safeCheck mode shNeg shAbs st'
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hc
        by_cases hbt : btag < 128
        · have hblt : Nat.blt btag 128 = true := Nat.blt_eq.mpr hbt
          simp only [hblt, ↓reduceIte, Bool.and_eq_true] at hc
          by_cases hmem : btag ∈ A
          · have hf_l : Fits W A ⟨st'.Wi, st'.Wc, Nat.lor st'.Ai (bitAt btag), st'.Ac⟩ := by
              refine ⟨hf'.hWi_lt, hf'.hWc_lt, lor_lt_128 _ _ hf'.hAi_lt (bitAt_lt_128 btag hbt), hf'.hAc_lt,
                hf'.hWi_sub, hf'.hW_sub, ?_, hf'.hA_sub⟩
              intro k hk
              rw [mem_maskSet_lor] at hk
              rcases hk with hk | hk
              · exact hf'.hAi_sub hk
              · obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp hk
                rw [testBit_bitAt, decide_eq_true_eq] at htb; subst htb; exact hmem
            obtain ⟨st1, hcl, hf1⟩ := cleanD_sound hv hf_l
            have hc1 := hc.1
            rw [hcl] at hc1
            exact checkCert_sound hv hbad hasym l curD' st1 h1' hd' hf1 hc1
          · set Ac2 := msub st'.Ac (bitAt btag)
            have hA_sub2 : A ⊆ maskSet Ac2 := by
              intro k hkA
              rw [mem_maskSet_msub]
              refine ⟨hf'.hA_sub hkA, ?_⟩
              intro hb
              obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp hb
              rw [testBit_bitAt, decide_eq_true_eq] at htb; subst htb; exact hmem hkA
            have hsubA : msub st'.Ai Ac2 = 0 := by
              apply (msub_eq_zero_iff _ _).mpr
              intro k hk
              have hklt : k < 128 := by
                by_contra hge
                have := testBit_false_of_lt_128 st'.Ai hf'.hAi_lt k (by omega)
                rw [hk] at this; cases this
              exact ((mem_maskSet Ac2 k).mp (hA_sub2 (hf'.hAi_sub ((mem_maskSet st'.Ai k).mpr ⟨hklt, hk⟩)))).2
            have hbeq : Nat.beq (msub st'.Ai Ac2) 0 = true := by rw [hsubA]; rfl
            have hc2 := hc.2
            simp only [hbeq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc2
            have hf2 : Fits W A ⟨st'.Wi, st'.Wc, st'.Ai, Ac2⟩ :=
              ⟨hf'.hWi_lt, hf'.hWc_lt, hf'.hAi_lt, msub_lt_128 _ _ hf'.hAc_lt,
               hf'.hWi_sub, hf'.hW_sub, hf'.hAi_sub, hA_sub2⟩
            exact checkCert_sound hv hbad hasym r curD' ⟨st'.Wi, st'.Wc, st'.Ai, Ac2⟩ h1' hd' hf2 hc2
        · have hblt : Nat.blt btag 128 = false := by
            cases hb : Nat.blt btag 128
            · rfl
            · exact absurd (Nat.blt_eq.mp hb) hbt
          simp only [hblt, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
          set k0 := Nat.sub btag 128
          by_cases hmem : k0 ∈ W
          · have hk0lt : k0 < 128 := ((mem_maskSet st'.Wc k0).mp (hf'.hW_sub hmem)).1
            have hf_l : Fits W A ⟨Nat.lor st'.Wi (bitAt k0), st'.Wc, st'.Ai, st'.Ac⟩ := by
              refine ⟨lor_lt_128 _ _ hf'.hWi_lt (bitAt_lt_128 k0 hk0lt), hf'.hWc_lt, hf'.hAi_lt, hf'.hAc_lt,
                ?_, hf'.hW_sub, hf'.hAi_sub, hf'.hA_sub⟩
              intro k hk
              rw [mem_maskSet_lor] at hk
              rcases hk with hk | hk
              · exact hf'.hWi_sub hk
              · obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp hk
                rw [testBit_bitAt, decide_eq_true_eq] at htb; rw [htb]; exact hmem
            obtain ⟨st1, hcl, hf1⟩ := cleanD_sound hv hf_l
            have hc1 := hc.1
            rw [hcl] at hc1
            exact checkCert_sound hv hbad hasym l curD' st1 h1' hd' hf1 hc1
          · set Wc2 := msub st'.Wc (bitAt k0)
            have hW_sub2 : W ⊆ maskSet Wc2 := by
              intro k hkW
              rw [mem_maskSet_msub]
              refine ⟨hf'.hW_sub hkW, ?_⟩
              intro hb
              obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp hb
              rw [testBit_bitAt, decide_eq_true_eq] at htb; rw [htb] at hkW; exact hmem hkW
            have hsubW : msub st'.Wi Wc2 = 0 := by
              apply (msub_eq_zero_iff _ _).mpr
              intro k hk
              have hklt : k < 128 := by
                by_contra hge
                have := testBit_false_of_lt_128 st'.Wi hf'.hWi_lt k (by omega)
                rw [hk] at this; cases this
              exact ((mem_maskSet Wc2 k).mp (hW_sub2 (hf'.hWi_sub ((mem_maskSet st'.Wi k).mpr ⟨hklt, hk⟩)))).2
            have hbeq : Nat.beq (msub st'.Wi Wc2) 0 = true := by rw [hsubW]; rfl
            have hc2 := hc.2
            simp only [hbeq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc2
            have hf2 : Fits W A ⟨st'.Wi, Wc2, st'.Ai, st'.Ac⟩ :=
              ⟨hf'.hWi_lt, msub_lt_128 _ _ hf'.hWc_lt, hf'.hAi_lt, hf'.hAc_lt,
               hf'.hWi_sub, hW_sub2, hf'.hAi_sub, hf'.hA_sub⟩
            exact checkCert_sound hv hbad hasym r curD' ⟨st'.Wi, Wc2, st'.Ai, st'.Ac⟩ h1' hd' hf2 hc2
      · exact safeCheck_sound hv hf' hs hbad
  | Cert.D ops d pos neg nxt, curD, st, hcur1, hcurD, hf, hc => by
    unfold checkCert at hc
    have hr := runWords_sound hv hasym ops curD st hcur1 hcurD hf
    cases hres : runWords shNeg shAbs w0 w1 a0 a1 maxD ops curD st with
    | dead => exact absurd hres hr.1
    | fail => rw [hres] at hc; cases hc
    | ok curD' st' =>
      rw [hres] at hc
      obtain ⟨h1', hd', hf'⟩ := hr.2 curD' st' hres
      cases hs : safeCheck mode shNeg shAbs st'
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hc
        cases hdbad : (Nat.blt d curD' || Nat.blt maxD d)
        · simp only [hdbad, Bool.false_eq_true, ↓reduceIte] at hc
          have hd_ge : curD' ≤ d := by
            have hbf := (Bool.or_eq_false_iff.mp hdbad).1
            by_contra hlt; have hbt := Nat.blt_eq.mpr (by omega : d < curD'); rw [hbt] at hbf; cases hbf
          have hd_le : d ≤ maxD := by
            have hbf := (Bool.or_eq_false_iff.mp hdbad).2
            by_contra hlt; have hbt := Nat.blt_eq.mpr (by omega : maxD < d); rw [hbt] at hbf; cases hbf
          set skipOk := if Nat.ble d curD' then true
            else Nat.beq (Nat.land st'.Wc (intMask (Nat.add w0 curD') (Nat.sub (Nat.add w0 d) 1))) 0 &&
                 Nat.beq (Nat.land st'.Wc (intMask (Nat.add (Nat.sub w1 d) 1) (Nat.sub w1 curD'))) 0 &&
                 Nat.beq (Nat.land st'.Ac (intMask (Nat.add a0 curD') (Nat.sub (Nat.add a0 d) 1))) 0 &&
                 Nat.beq (Nat.land st'.Ac (intMask (Nat.add (Nat.sub a1 d) 1) (Nat.sub a1 curD'))) 0
          cases hsk : skipOk
          · simp only [hsk, Bool.not_false, ↓reduceIte] at hc; cases hc
          · simp only [hsk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
            have hd_le_star : d ≤ dStar := skipOk_le_dStar hasym hd' hd_ge hd_le hf' hsk
            set bw1 := bitAt (Nat.add w0 d)
            set bw2 := bitAt (Nat.sub w1 d)
            set ba1 := bitAt (Nat.add a0 d)
            set ba2 := bitAt (Nat.sub a1 d)
            set okPos := if !(Nat.beq (Nat.land st'.Wc bw1) 0) && Nat.beq (Nat.land st'.Wi bw2) 0 &&
                !(Nat.beq (Nat.land st'.Ac ba1) 0) && Nat.beq (Nat.land st'.Ai ba2) 0 then
              match cleanD shNeg shAbs (Nat.lor st'.Wi bw1) (msub st'.Wc bw2) (Nat.lor st'.Ai ba1) (msub st'.Ac ba2) with
              | none => true
              | some stp => checkCert mode shNeg shAbs w0 w1 a0 a1 maxD d stp pos
              else true
            set okNeg := if okPos then
              if !(Nat.beq (Nat.land st'.Wc bw2) 0) && Nat.beq (Nat.land st'.Wi bw1) 0 &&
                 !(Nat.beq (Nat.land st'.Ac ba2) 0) && Nat.beq (Nat.land st'.Ai ba1) 0 then
                match cleanD shNeg shAbs (Nat.lor st'.Wi bw2) (msub st'.Wc bw1) (Nat.lor st'.Ai ba2) (msub st'.Ac ba1) with
                | none => true
                | some stn => checkCert mode shNeg shAbs w0 w1 a0 a1 maxD d stn neg
              else true
              else false
            have hokNeg : okNeg = true := by
              change (if !okNeg then false else _) = true at hc
              cases hn : okNeg
              · simp only [hn, Bool.not_false, ↓reduceIte] at hc; cases hc
              · rfl
            have hokPos : okPos = true := by
              cases hp : okPos
              · dsimp only [okNeg] at hokNeg; rw [hp] at hokNeg; cases hokNeg
              · rfl
            have hw1lt : w1 < 128 := ((mem_maskSet st'.Wc w1).mp (hf'.hW_sub hasym.hw1m)).1
            have ha1lt : a1 < 128 := ((mem_maskSet st'.Ac a1).mp (hf'.hA_sub hasym.ha1m)).1
            have hmaxW := hasym.hmaxW
            have hmaxA := hasym.hmaxA
            by_cases hdeq : d = dStar
            · subst hdeq
              rcases hasym.hat with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
              · have hcp := canPos_of_asym hf' h1 h2 h3 h4
                dsimp only [okPos] at hokPos
                rw [hcp] at hokPos
                simp only [↓reduceIte] at hokPos
                have hf_p : Fits W A ⟨Nat.lor st'.Wi bw1, msub st'.Wc bw2, Nat.lor st'.Ai ba1, msub st'.Ac ba2⟩ := by
                  refine ⟨lor_lt_128 _ _ hf'.hWi_lt (bitAt_lt_128 _ (by change w0 + d < 128; omega)),
                    msub_lt_128 _ _ hf'.hWc_lt,
                    lor_lt_128 _ _ hf'.hAi_lt (bitAt_lt_128 _ (by change a0 + d < 128; omega)),
                    msub_lt_128 _ _ hf'.hAc_lt, ?_, ?_, ?_, ?_⟩
                  · intro k hk; rw [mem_maskSet_lor] at hk
                    rcases hk with hk | hk
                    · exact hf'.hWi_sub hk
                    · obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp hk
                      rw [testBit_bitAt, decide_eq_true_eq] at htb; subst htb; exact h1
                  · intro k hkW; rw [mem_maskSet_msub]
                    refine ⟨hf'.hW_sub hkW, fun hb => ?_⟩
                    obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp hb
                    rw [testBit_bitAt, decide_eq_true_eq] at htb; subst htb; exact h2 hkW
                  · intro k hk; rw [mem_maskSet_lor] at hk
                    rcases hk with hk | hk
                    · exact hf'.hAi_sub hk
                    · obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp hk
                      rw [testBit_bitAt, decide_eq_true_eq] at htb; subst htb; exact h3
                  · intro k hkA; rw [mem_maskSet_msub]
                    refine ⟨hf'.hA_sub hkA, fun hb => ?_⟩
                    obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp hb
                    rw [testBit_bitAt, decide_eq_true_eq] at htb; subst htb; exact h4 hkA
                obtain ⟨stp, hcl, hfp⟩ := cleanD_sound hv hf_p
                rw [hcl] at hokPos
                exact checkCert_sound hv hbad hasym pos d stp (by omega) le_rfl hfp hokPos
              · have hcg := canNeg_of_asym hf' h1 h2 h3 h4
                dsimp only [okNeg] at hokNeg
                rw [hokPos, hcg] at hokNeg
                simp only [↓reduceIte] at hokNeg
                have hf_n : Fits W A ⟨Nat.lor st'.Wi bw2, msub st'.Wc bw1, Nat.lor st'.Ai ba2, msub st'.Ac ba1⟩ := by
                  refine ⟨lor_lt_128 _ _ hf'.hWi_lt (bitAt_lt_128 _ (by change w1 - d < 128; omega)),
                    msub_lt_128 _ _ hf'.hWc_lt,
                    lor_lt_128 _ _ hf'.hAi_lt (bitAt_lt_128 _ (by change a1 - d < 128; omega)),
                    msub_lt_128 _ _ hf'.hAc_lt, ?_, ?_, ?_, ?_⟩
                  · intro k hk; rw [mem_maskSet_lor] at hk
                    rcases hk with hk | hk
                    · exact hf'.hWi_sub hk
                    · obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp hk
                      rw [testBit_bitAt, decide_eq_true_eq] at htb; subst htb; exact h1
                  · intro k hkW; rw [mem_maskSet_msub]
                    refine ⟨hf'.hW_sub hkW, fun hb => ?_⟩
                    obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp hb
                    rw [testBit_bitAt, decide_eq_true_eq] at htb; subst htb; exact h2 hkW
                  · intro k hk; rw [mem_maskSet_lor] at hk
                    rcases hk with hk | hk
                    · exact hf'.hAi_sub hk
                    · obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp hk
                      rw [testBit_bitAt, decide_eq_true_eq] at htb; subst htb; exact h3
                  · intro k hkA; rw [mem_maskSet_msub]
                    refine ⟨hf'.hA_sub hkA, fun hb => ?_⟩
                    obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp hb
                    rw [testBit_bitAt, decide_eq_true_eq] at htb; subst htb; exact h4 hkA
                obtain ⟨stn, hcl, hfn⟩ := cleanD_sound hv hf_n
                rw [hcl] at hokNeg
                exact checkCert_sound hv hbad hasym neg d stn (by omega) le_rfl hfn hokNeg
            · have hd_lt : d < dStar := by omega
              change (if !okNeg then false else _) = true at hc
              simp only [hokNeg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
              have hw01 := hasym.hw0le w1 hasym.hw1m
              have ha01 := hasym.ha0le a1 hasym.ha1m
              have hsym := hasym.hprev d (by omega) hd_lt
              have hf1 := symProp_fits hf' (w1 := Nat.add w0 d) (w2 := Nat.sub w1 d)
                (a1 := Nat.add a0 d) (a2 := Nat.sub a1 d)
                (by change w0 + d < 128; omega) (by change w1 - d < 128; omega)
                (by change a0 + d < 128; omega) (by change a1 - d < 128; omega)
                hsym.1 hsym.2
              obtain ⟨stx, hcl, hfx⟩ := cleanD_sound hv hf1
              rw [hcl] at hc
              exact checkCert_sound hv hbad hasym nxt (Nat.add d 1) stx
                (by change 1 ≤ d + 1; omega) (by change d + 1 ≤ dStar; omega) hfx hc
        · simp only [hdbad, ↓reduceIte] at hc; cases hc
      · exact safeCheck_sound hv hf' hs hbad

lemma wPairsAcc_sub (Wdom : Nat) (Wlist : List Nat) (cW a0 a1 : Nat) :
    ∀ acc q, q ∈ acc → q ∈ wPairsAcc Wdom Wlist cW a0 a1 acc := by
  induction Wlist with
  | nil => intro acc q hq; exact hq
  | cons x xs ih =>
    intro acc q hq
    unfold wPairsAcc
    simp only [List.foldr_cons]
    have h1 := ih acc q hq
    unfold wPairsAcc at h1
    split_ifs
    · exact h1
    · exact List.mem_cons_of_mem _ h1
    · exact h1

lemma wPairsAcc_mem (Wdom : Nat) (Wlist : List Nat) (cW a0 a1 w0 w1 : Nat) (acc : List (Nat × Nat × Nat × Nat))
    (hw0 : w0 ∈ Wlist) (hle : w0 ≤ cW) (heq : w1 = cW - w0)
    (hlt : w0 < w1) (hw1lt : w1 < 128) (hbit : Wdom.testBit w1 = true)
    (hmid : Nat.land Wdom (intMask (Nat.add w0 1) (Nat.sub w1 1)) ≠ 0) :
    (w0, w1, a0, a1) ∈ wPairsAcc Wdom Wlist cW a0 a1 acc := by
  induction Wlist generalizing acc with
  | nil => cases hw0
  | cons x xs ih =>
    unfold wPairsAcc
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hw0 with rfl | hxs
    · have h1 : Nat.blt cW w0 = false := by
        cases hb : Nat.blt cW w0
        · rfl
        · have := Nat.blt_eq.mp hb; omega
      have h2 : Nat.blt w0 (Nat.sub cW w0) = true := Nat.blt_eq.mpr (by change w0 < cW - w0; omega)
      have h3 : Nat.blt (Nat.sub cW w0) 128 = true := Nat.blt_eq.mpr (by change cW - w0 < 128; omega)
      have h4 : hasBit Wdom (Nat.sub cW w0) = true := by
        rw [hasBit_eq_testBit]; change Wdom.testBit (cW - w0) = true; rwa [← heq]
      have h5 : Nat.beq (Nat.land Wdom (intMask (Nat.add w0 1) (Nat.sub (Nat.sub cW w0) 1))) 0 = false := by
        cases hb : Nat.beq (Nat.land Wdom (intMask (Nat.add w0 1) (Nat.sub (Nat.sub cW w0) 1))) 0
        · rfl
        · have hz := Nat.eq_of_beq_eq_true hb
          have : Nat.sub cW w0 = w1 := heq.symm
          rw [this] at hz; exact absurd hz hmid
      simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3, h4, h5, Bool.not_false, Bool.and_self]
      have hsub : Nat.sub cW w0 = w1 := heq.symm
      rw [hsub]
      exact List.mem_cons_self
    · have hrec := ih acc hxs
      unfold wPairsAcc at hrec
      split_ifs
      · exact hrec
      · exact List.mem_cons_of_mem _ hrec
      · exact hrec

lemma a1Acc_sub (shNeg : Bool) (shAbs Wdom : Nat) (Wlist : List Nat) (a0 : Nat) (a1s : List Nat) :
    ∀ acc q, q ∈ acc → q ∈ a1Acc shNeg shAbs Wdom Wlist a0 a1s acc := by
  induction a1s with
  | nil => intro acc q hq; exact hq
  | cons x xs ih =>
    intro acc q hq
    unfold a1Acc
    simp only [List.foldr_cons]
    have h1 : q ∈ a1Acc shNeg shAbs Wdom Wlist a0 xs acc := ih acc q hq
    unfold a1Acc at h1
    by_cases hc1 : (Nat.beq (if shNeg then Nat.sub a0 shAbs else Nat.add a0 shAbs) x ||
                    Nat.beq (if shNeg then Nat.sub x shAbs else Nat.add x shAbs) a0) = true
    · simp only [hc1, ↓reduceIte]; exact h1
    · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
      by_cases hc2 : (!(if shNeg then Nat.ble shAbs (Nat.add a0 x)
                         else Nat.ble (Nat.add (Nat.add a0 x) shAbs) 254)) = true
      · simp only [hc2, ↓reduceIte]; exact h1
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
        exact wPairsAcc_sub Wdom Wlist _ a0 x _ q h1

lemma a1Acc_mem (shNeg : Bool) (shAbs Wdom : Nat) (Wlist : List Nat) (a0 a1 w0 w1 : Nat)
    (a1s : List Nat) (acc : List (Nat × Nat × Nat × Nat))
    (ha1 : a1 ∈ a1s)
    (hneq1 : (if shNeg then Nat.sub a0 shAbs else Nat.add a0 shAbs) ≠ a1)
    (hneq2 : (if shNeg then Nat.sub a1 shAbs else Nat.add a1 shAbs) ≠ a0)
    (hokCW : if shNeg then shAbs ≤ a0 + a1 else a0 + a1 + shAbs ≤ 254)
    (hw0 : w0 ∈ Wlist)
    (hcW : (if shNeg then (a0 + a1) - shAbs else a0 + a1 + shAbs) = w0 + w1)
    (hlt : w0 < w1) (hw1lt : w1 < 128) (hbit : Wdom.testBit w1 = true)
    (hmid : Nat.land Wdom (intMask (Nat.add w0 1) (Nat.sub w1 1)) ≠ 0) :
    (w0, w1, a0, a1) ∈ a1Acc shNeg shAbs Wdom Wlist a0 a1s acc := by
  induction a1s generalizing acc with
  | nil => cases ha1
  | cons x xs ih =>
    unfold a1Acc
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha1 with rfl | hxs
    · have hb1 : Nat.beq (if shNeg then Nat.sub a0 shAbs else Nat.add a0 shAbs) a1 = false := by
        cases hb : Nat.beq (if shNeg then Nat.sub a0 shAbs else Nat.add a0 shAbs) a1
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) hneq1
      have hb2 : Nat.beq (if shNeg then Nat.sub a1 shAbs else Nat.add a1 shAbs) a0 = false := by
        cases hb : Nat.beq (if shNeg then Nat.sub a1 shAbs else Nat.add a1 shAbs) a0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) hneq2
      have hbok : (if shNeg then Nat.ble shAbs (Nat.add a0 a1) else Nat.ble (Nat.add (Nat.add a0 a1) shAbs) 254) = true := by
        cases shNeg <;> simp only [↓reduceIte, Bool.false_eq_true] at hokCW ⊢ <;> exact Nat.ble_eq.mpr hokCW
      simp only [hb1, hb2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hbok, Bool.not_true]
      apply wPairsAcc_mem Wdom Wlist _ a0 a1 w0 w1 _ hw0
      · cases shNeg <;> simp only [↓reduceIte, Bool.false_eq_true] at hcW ⊢
        · change w0 ≤ (a0 + a1) + shAbs; omega
        · change w0 ≤ (a0 + a1) - shAbs; omega
      · cases shNeg <;> simp only [↓reduceIte, Bool.false_eq_true] at hcW ⊢
        · change w1 = ((a0 + a1) + shAbs) - w0; omega
        · change w1 = ((a0 + a1) - shAbs) - w0; omega
      · exact hlt
      · exact hw1lt
      · exact hbit
      · exact hmid
    · have hrec : (w0, w1, a0, a1) ∈ a1Acc shNeg shAbs Wdom Wlist a0 xs acc := ih acc hxs
      unfold a1Acc at hrec
      by_cases hc1 : (Nat.beq (if shNeg then Nat.sub a0 shAbs else Nat.add a0 shAbs) x ||
                      Nat.beq (if shNeg then Nat.sub x shAbs else Nat.add x shAbs) a0) = true
      · simp only [hc1, ↓reduceIte]; exact hrec
      · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
        by_cases hc2 : (!(if shNeg then Nat.ble shAbs (Nat.add a0 x)
                           else Nat.ble (Nat.add (Nat.add a0 x) shAbs) 254)) = true
        · simp only [hc2, ↓reduceIte]; exact hrec
        · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
          exact wPairsAcc_sub Wdom Wlist _ a0 x _ _ hrec

lemma aPairsAcc_mem (shNeg : Bool) (shAbs Wdom : Nat) (Wlist : List Nat) :
    ∀ (Alist : List Nat) (acc : List (Nat × Nat × Nat × Nat)) (a0 am a1 w0 w1 : Nat),
      Alist.Pairwise (· < ·) →
      a0 ∈ Alist → am ∈ Alist → a1 ∈ Alist → a0 < am → am < a1 →
      (if shNeg then Nat.sub a0 shAbs else Nat.add a0 shAbs) ≠ a1 →
      (if shNeg then Nat.sub a1 shAbs else Nat.add a1 shAbs) ≠ a0 →
      (if shNeg then shAbs ≤ a0 + a1 else a0 + a1 + shAbs ≤ 254) →
      w0 ∈ Wlist →
      (if shNeg then (a0 + a1) - shAbs else a0 + a1 + shAbs) = w0 + w1 →
      w0 < w1 → w1 < 128 → Wdom.testBit w1 = true →
      Nat.land Wdom (intMask (Nat.add w0 1) (Nat.sub w1 1)) ≠ 0 →
      (w0, w1, a0, a1) ∈ aPairsAcc shNeg shAbs Wdom Wlist Alist acc
  | [], _, _, _, _, _, _, _, ha0, _, _, _, _, _, _, _, _, _, _, _, _, _ => by cases ha0
  | x :: rest, acc, a0, am, a1, w0, w1, hpw, ha0, ham, ha1, hlt1, hlt2,
    hn1, hn2, hok, hw0, hcW, hwlt, hw1lt, hbit, hmid => by
    unfold aPairsAcc
    obtain ⟨hhead, hpw_rest⟩ := List.pairwise_cons.mp hpw
    cases rest with
    | nil =>
      rcases List.mem_cons.mp ha0 with rfl | h
      · rcases List.mem_cons.mp ham with rfl | h
        · omega
        · cases h
      · cases h
    | cons y tail =>
      rcases List.mem_cons.mp ha0 with rfl | ha0_rest
      · have ham_rest : am ∈ y :: tail := by
          rcases List.mem_cons.mp ham with rfl | h
          · omega
          · exact h
        have ha1_rest : a1 ∈ y :: tail := by
          rcases List.mem_cons.mp ha1 with rfl | h
          · omega
          · exact h
        have ha1_tail : a1 ∈ tail := by
          rcases List.mem_cons.mp ha1_rest with rfl | h
          · rcases List.mem_cons.mp ham_rest with rfl | h'
            · omega
            · have hy_lt := (List.pairwise_cons.mp hpw_rest).1 am h'
              omega
          · exact h
        exact a1Acc_mem shNeg shAbs Wdom Wlist a0 a1 w0 w1 tail _ ha1_tail hn1 hn2 hok hw0 hcW hwlt hw1lt hbit hmid
      · have ham_rest : am ∈ y :: tail := by
          rcases List.mem_cons.mp ham with rfl | h
          · have := hhead a0 ha0_rest; omega
          · exact h
        have ha1_rest : a1 ∈ y :: tail := by
          rcases List.mem_cons.mp ha1 with rfl | h
          · have := hhead a0 ha0_rest; omega
          · exact h
        have hrec := aPairsAcc_mem shNeg shAbs Wdom Wlist (y :: tail) acc a0 am a1 w0 w1
          hpw_rest ha0_rest ham_rest ha1_rest hlt1 hlt2 hn1 hn2 hok hw0 hcW hwlt hw1lt hbit hmid
        exact a1Acc_sub shNeg shAbs Wdom Wlist x tail _ _ hrec

lemma exists_mid_of_card_ge_three (X : Finset ℕ) (hX : X.Nonempty) (h3 : 3 ≤ X.card) :
    ∃ m ∈ X, X.min' hX < m ∧ m < X.max' hX := by
  by_contra h
  push Not at h
  have hsub : X ⊆ {X.min' hX, X.max' hX} := by
    intro x hx
    have hlo := X.min'_le x hx
    have hhi := X.le_max' x hx
    by_cases h1 : x = X.min' hX
    · exact Finset.mem_insert.mpr (Or.inl h1)
    · have h2 : X.max' hX ≤ x := h x hx (by omega)
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by omega)))
  have hle := Finset.card_le_card hsub
  have h2 : ({X.min' hX, X.max' hX} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  omega

lemma shiftQuads_mem {W A : Finset ℕ} {shNeg : Bool} {shAbs Wdom Tdom : Nat}
    (Wlist : List Nat) (hWpw : Wlist.Pairwise (· < ·))
    (hWlist : ∀ k < 128, k ∈ Wlist ↔ Wdom.testBit k = true)
    (hv : Valid128 W A shNeg shAbs Wdom Tdom) :
    (W.min' hv.hWne, W.max' hv.hWne, A.min' hv.hAne, A.max' hv.hAne) ∈
      shiftQuads shNeg shAbs Wdom Tdom Wlist := by
  unfold shiftQuads
  dsimp only
  set Adom := Nat.land Wdom (sh128 Tdom (!shNeg) shAbs)
  have hAdom_lt : Adom < 2 ^ 128 := land_lt_128_left _ _ hv.hWdom
  have hA_sub_Adom : A ⊆ maskSet Adom := by
    intro a haA
    have haW := (mem_maskSet Wdom a).mp (hv.hAsub haA)
    have haSh := hv.hAsh a haA
    have hsh_lt := shiftNat_lt haW.1 haSh.1
    have hsh_int := shiftNat_int haSh.1
    rw [mem_maskSet_land]
    refine ⟨hv.hAsub haA, (mem_maskSet _ a).mpr ⟨haW.1, (testBit_sh128 Tdom hv.hTdom (!shNeg) shAbs a haW.1).mpr ?_⟩⟩
    refine ⟨shiftNat shNeg shAbs a, hsh_lt, haSh.2, ?_⟩
    unfold shiftZ at hsh_int
    cases shNeg <;> simp at hsh_int ⊢ <;> omega
  have hpop3 : 3 ≤ pop128 Adom := by
    rw [pop128_eq_card Adom hAdom_lt]
    exact le_trans hv.hAcard (Finset.card_le_card hA_sub_Adom)
  have hblt3 : Nat.blt (pop128 Adom) 3 = false := by
    cases hb : Nat.blt (pop128 Adom) 3
    · rfl
    · have := Nat.blt_eq.mp hb; omega
  simp only [hblt3, Bool.false_eq_true, ↓reduceIte]
  set Alist := Wlist.filter (fun x => hasBit Adom x)
  have hApw : Alist.Pairwise (· < ·) := hWpw.filter _
  have hA_in : ∀ a ∈ A, a ∈ Alist := by
    intro a haA
    have haW := (mem_maskSet Wdom a).mp (hv.hAsub haA)
    have haAd := (mem_maskSet Adom a).mp (hA_sub_Adom haA)
    exact List.mem_filter.mpr ⟨(hWlist a haW.1).mpr haW.2, by rw [hasBit_eq_testBit]; exact haAd.2⟩
  obtain ⟨am, hamA, ha0m, hma1⟩ := exists_mid_of_card_ge_three A hv.hAne hv.hAcard
  obtain ⟨wm, hwmW, hw0m, hmw1⟩ := exists_mid_of_card_ge_three W hv.hWne hv.hWcard
  set w0 := W.min' hv.hWne
  set w1 := W.max' hv.hWne
  set a0 := A.min' hv.hAne
  set a1 := A.max' hv.hAne
  have hw0W : w0 ∈ W := W.min'_mem hv.hWne
  have hw1W : w1 ∈ W := W.max'_mem hv.hWne
  have ha0A : a0 ∈ A := A.min'_mem hv.hAne
  have ha1A : a1 ∈ A := A.max'_mem hv.hAne
  have hw0m_dom := (mem_maskSet Wdom w0).mp (hv.hWsub hw0W)
  have hw1m_dom := (mem_maskSet Wdom w1).mp (hv.hWsub hw1W)
  have hwm_dom := (mem_maskSet Wdom wm).mp (hv.hWsub hwmW)
  have hmid_ne : Nat.land Wdom (intMask (Nat.add w0 1) (Nat.sub w1 1)) ≠ 0 := by
    intro hz
    have hf := (land_eq_zero_iff _ _).mp hz wm hwm_dom.2
    have htr := (testBit_intMask (Nat.add w0 1) (Nat.sub w1 1) wm hwm_dom.1).mpr
      ⟨by change w0 + 1 ≤ wm; omega, by change wm ≤ w1 - 1; omega⟩
    rw [htr] at hf; cases hf
  have hn1 : (if shNeg then Nat.sub a0 shAbs else Nat.add a0 shAbs) ≠ a1 := by
    intro heq
    have hsh : shiftNat shNeg shAbs a0 = a1 := heq
    exact Finset.disjoint_left.mp hv.hdisjAT ha1A (Finset.mem_image.mpr ⟨a0, ha0A, hsh⟩)
  have hn2 : (if shNeg then Nat.sub a1 shAbs else Nat.add a1 shAbs) ≠ a0 := by
    intro heq
    have hsh : shiftNat shNeg shAbs a1 = a0 := heq
    exact Finset.disjoint_left.mp hv.hdisjAT ha0A (Finset.mem_image.mpr ⟨a1, ha1A, hsh⟩)
  have hend := hv.hend
  unfold shiftZ at hend
  have hokCW : if shNeg then shAbs ≤ a0 + a1 else a0 + a1 + shAbs ≤ 254 := by
    cases shNeg <;> simp only [↓reduceIte, Bool.false_eq_true] at hend ⊢ <;> omega
  have hcW : (if shNeg then (a0 + a1) - shAbs else a0 + a1 + shAbs) = w0 + w1 := by
    cases shNeg <;> simp only [↓reduceIte, Bool.false_eq_true] at hend ⊢ <;> omega
  exact aPairsAcc_mem shNeg shAbs Wdom Wlist Alist [] a0 am a1 w0 w1
    hApw (hA_in a0 ha0A) (hA_in am hamA) (hA_in a1 ha1A) ha0m hma1
    hn1 hn2 hokCW ((hWlist w0 hw0m_dom.1).mpr hw0m_dom.2) hcW
    (by omega) hw1m_dom.1 hw1m_dom.2 hmid_ne

lemma initQuad_sound {mode : Nat} {W A : Finset ℕ} {shNeg : Bool} {shAbs Wdom Tdom : Nat}
    (hv : Valid128 W A shNeg shAbs Wdom Tdom) (hbad : ModeBad mode W A shNeg shAbs) :
    let Adom := Nat.land Wdom (sh128 Tdom (!shNeg) shAbs)
    ∃ st, initQuad mode shNeg shAbs Wdom Adom (W.min' hv.hWne) (W.max' hv.hWne) (A.min' hv.hAne) (A.max' hv.hAne) = some st ∧
      Fits W A st := by
  dsimp only
  set w0 := W.min' hv.hWne
  set w1 := W.max' hv.hWne
  set a0 := A.min' hv.hAne
  set a1 := A.max' hv.hAne
  set Adom := Nat.land Wdom (sh128 Tdom (!shNeg) shAbs)
  have hw0W : w0 ∈ W := W.min'_mem hv.hWne
  have hw1W : w1 ∈ W := W.max'_mem hv.hWne
  have ha0A : a0 ∈ A := A.min'_mem hv.hAne
  have ha1A : a1 ∈ A := A.max'_mem hv.hAne
  have ha0s_in : shiftNat shNeg shAbs a0 ∈ shiftSet A shNeg shAbs := Finset.mem_image.mpr ⟨a0, ha0A, rfl⟩
  have ha1s_in : shiftNat shNeg shAbs a1 ∈ shiftSet A shNeg shAbs := Finset.mem_image.mpr ⟨a1, ha1A, rfl⟩
  have hne : ∀ (x y : Nat), x ≠ y → Nat.beq x y = false := by
    intro x y h
    cases hb : Nat.beq x y
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h
  have h1 : w0 ≠ a0 := fun h => Finset.disjoint_left.mp hv.hdisjWA hw0W (h ▸ ha0A)
  have h2 : w0 ≠ a1 := fun h => Finset.disjoint_left.mp hv.hdisjWA hw0W (h ▸ ha1A)
  have h3 : w1 ≠ a0 := fun h => Finset.disjoint_left.mp hv.hdisjWA hw1W (h ▸ ha0A)
  have h4 : w1 ≠ a1 := fun h => Finset.disjoint_left.mp hv.hdisjWA hw1W (h ▸ ha1A)
  have h5 : w0 ≠ shiftNat shNeg shAbs a0 := fun h => Finset.disjoint_left.mp hv.hdisjWT hw0W (h ▸ ha0s_in)
  have h6 : w0 ≠ shiftNat shNeg shAbs a1 := fun h => Finset.disjoint_left.mp hv.hdisjWT hw0W (h ▸ ha1s_in)
  have h7 : w1 ≠ shiftNat shNeg shAbs a0 := fun h => Finset.disjoint_left.mp hv.hdisjWT hw1W (h ▸ ha0s_in)
  have h8 : w1 ≠ shiftNat shNeg shAbs a1 := fun h => Finset.disjoint_left.mp hv.hdisjWT hw1W (h ▸ ha1s_in)
  have h9 : shiftNat shNeg shAbs a0 ≠ a1 := fun h => Finset.disjoint_left.mp hv.hdisjAT ha1A (h ▸ ha0s_in)
  have h10 : shiftNat shNeg shAbs a1 ≠ a0 := fun h => Finset.disjoint_left.mp hv.hdisjAT ha0A (h ▸ ha1s_in)
  unfold initQuad
  dsimp only
  have h1' : Nat.beq w0 a0 = false := hne _ _ h1
  have h2' : Nat.beq w0 a1 = false := hne _ _ h2
  have h3' : Nat.beq w1 a0 = false := hne _ _ h3
  have h4' : Nat.beq w1 a1 = false := hne _ _ h4
  have h5' : Nat.beq w0 (if shNeg then Nat.sub a0 shAbs else Nat.add a0 shAbs) = false := hne _ _ h5
  have h6' : Nat.beq w0 (if shNeg then Nat.sub a1 shAbs else Nat.add a1 shAbs) = false := hne _ _ h6
  have h7' : Nat.beq w1 (if shNeg then Nat.sub a0 shAbs else Nat.add a0 shAbs) = false := hne _ _ h7
  have h8' : Nat.beq w1 (if shNeg then Nat.sub a1 shAbs else Nat.add a1 shAbs) = false := hne _ _ h8
  have h9' : Nat.beq (if shNeg then Nat.sub a0 shAbs else Nat.add a0 shAbs) a1 = false := hne _ _ h9
  have h10' : Nat.beq (if shNeg then Nat.sub a1 shAbs else Nat.add a1 shAbs) a0 = false := hne _ _ h10
  rw [h1', h2', h3', h4', h5', h6', h7', h8', h9', h10']
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hw0lt := ((mem_maskSet Wdom w0).mp (hv.hWsub hw0W)).1
  have hw1lt := ((mem_maskSet Wdom w1).mp (hv.hWsub hw1W)).1
  have ha0lt := ((mem_maskSet Wdom a0).mp (hv.hAsub ha0A)).1
  have ha1lt := ((mem_maskSet Wdom a1).mp (hv.hAsub ha1A)).1
  have hf0 : Fits W A ⟨Nat.lor (bitAt w0) (bitAt w1), Nat.land Wdom (intMask w0 w1),
      Nat.lor (bitAt a0) (bitAt a1), Nat.land Adom (intMask a0 a1)⟩ := by
    refine ⟨lor_lt_128 _ _ (bitAt_lt_128 w0 hw0lt) (bitAt_lt_128 w1 hw1lt),
      land_lt_128_left _ _ hv.hWdom,
      lor_lt_128 _ _ (bitAt_lt_128 a0 ha0lt) (bitAt_lt_128 a1 ha1lt),
      land_lt_128_left _ _ (land_lt_128_left _ _ hv.hWdom), ?_, ?_, ?_, ?_⟩
    · intro k hk; rw [mem_maskSet_lor] at hk
      rcases hk with hk | hk
      · obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp hk; rw [testBit_bitAt, decide_eq_true_eq] at htb; subst htb; exact hw0W
      · obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp hk; rw [testBit_bitAt, decide_eq_true_eq] at htb; subst htb; exact hw1W
    · intro w hwW
      rw [mem_maskSet_land]
      refine ⟨hv.hWsub hwW, (mem_maskSet _ w).mpr ⟨((mem_maskSet Wdom w).mp (hv.hWsub hwW)).1, ?_⟩⟩
      exact (testBit_intMask w0 w1 w ((mem_maskSet Wdom w).mp (hv.hWsub hwW)).1).mpr ⟨W.min'_le w hwW, W.le_max' w hwW⟩
    · intro k hk; rw [mem_maskSet_lor] at hk
      rcases hk with hk | hk
      · obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp hk; rw [testBit_bitAt, decide_eq_true_eq] at htb; subst htb; exact ha0A
      · obtain ⟨_, htb⟩ := (mem_maskSet _ k).mp hk; rw [testBit_bitAt, decide_eq_true_eq] at htb; subst htb; exact ha1A
    · intro a haA
      have haW := (mem_maskSet Wdom a).mp (hv.hAsub haA)
      have haSh := hv.hAsh a haA
      have hsh_lt := shiftNat_lt haW.1 haSh.1
      have hsh_int := shiftNat_int haSh.1
      rw [mem_maskSet_land, mem_maskSet_land]
      refine ⟨⟨hv.hAsub haA, (mem_maskSet _ a).mpr ⟨haW.1, (testBit_sh128 Tdom hv.hTdom (!shNeg) shAbs a haW.1).mpr ?_⟩⟩,
        (mem_maskSet _ a).mpr ⟨haW.1, (testBit_intMask a0 a1 a haW.1).mpr ⟨A.min'_le a haA, A.le_max' a haA⟩⟩⟩
      refine ⟨shiftNat shNeg shAbs a, hsh_lt, haSh.2, ?_⟩
      unfold shiftZ at hsh_int
      cases shNeg <;> simp at hsh_int ⊢ <;> omega
  obtain ⟨st, hcl, hfst⟩ := cleanD_sound hv hf0
  rw [hcl]
  dsimp only
  cases hs : safeCheck mode shNeg shAbs st
  · exact ⟨st, rfl, hfst⟩
  · exact absurd hbad (safeCheck_sound hv hfst hs)

lemma checkQuads_sound {mode : Nat} {W A : Finset ℕ} {shNeg : Bool} {shAbs Wdom Tdom dStar : Nat}
    (hv : Valid128 W A shNeg shAbs Wdom Tdom) (hbad : ModeBad mode W A shNeg shAbs)
    (hasym : AsymSpec W A (W.min' hv.hWne) (W.max' hv.hWne) (A.min' hv.hAne) (A.max' hv.hAne)
      (if Nat.ble (Nat.div (Nat.sub (Nat.sub (W.max' hv.hWne) (W.min' hv.hWne)) 1) 2)
                  (Nat.div (Nat.sub (Nat.sub (A.max' hv.hAne) (A.min' hv.hAne)) 1) 2)
       then Nat.div (Nat.sub (Nat.sub (W.max' hv.hWne) (W.min' hv.hWne)) 1) 2
       else Nat.div (Nat.sub (Nat.sub (A.max' hv.hAne) (A.min' hv.hAne)) 1) 2) dStar) :
    ∀ (qs : List (Nat × Nat × Nat × Nat)) (cs : List Cert),
      (W.min' hv.hWne, W.max' hv.hWne, A.min' hv.hAne, A.max' hv.hAne) ∈ qs →
      checkQuads mode shNeg shAbs Wdom (Nat.land Wdom (sh128 Tdom (!shNeg) shAbs)) qs cs = true → False
  | [], _, hmem, _ => by cases hmem
  | (w0, w1, a0, a1) :: qs, cs, hmem, hchk => by
    unfold checkQuads at hchk
    rcases List.mem_cons.mp hmem with heq | htail
    · rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨st, hinit, hfst⟩ := initQuad_sound (mode := mode) hv hbad
      rw [hinit] at hchk
      cases cs with
      | nil => cases hchk
      | cons c cs' =>
        simp only [Bool.and_eq_true] at hchk
        exact checkCert_sound hv hbad hasym c 1 st le_rfl hasym.hd1 hfst hchk.1
    · cases hinit : initQuad mode shNeg shAbs Wdom (Nat.land Wdom (sh128 Tdom (!shNeg) shAbs)) w0 w1 a0 a1 with
      | none =>
        rw [hinit] at hchk
        exact checkQuads_sound hv hbad hasym qs cs htail hchk
      | some st =>
        rw [hinit] at hchk
        cases cs with
        | nil => cases hchk
        | cons c cs' =>
          simp only [Bool.and_eq_true] at hchk
          exact checkQuads_sound hv hbad hasym qs cs' htail hchk.2

theorem checkShift_sound {mode : Nat} {W A : Finset ℕ} {shNeg : Bool} {shAbs Wdom Tdom : Nat}
    (Wlist : List Nat) (cs : List Cert)
    (hWpw : Wlist.Pairwise (· < ·))
    (hWlist : ∀ k < 128, k ∈ Wlist ↔ Wdom.testBit k = true)
    (hv : Valid128 W A shNeg shAbs Wdom Tdom)
    (hbad : ModeBad mode W A shNeg shAbs)
    (hchk : checkShift mode Wdom Tdom Wlist shNeg shAbs cs = true) : False := by
  obtain ⟨dStar, hd1, h2dw, h2da, hprev, hat⟩ :=
    first_asym_nat W A (shiftZ shNeg shAbs) hv.hWne hv.hAne hv.hnsW hv.hnsA hv.hmix hv.hend
  set w0 := W.min' hv.hWne
  set w1 := W.max' hv.hWne
  set a0 := A.min' hv.hAne
  set a1 := A.max' hv.hAne
  set dw := Nat.div (Nat.sub (Nat.sub w1 w0) 1) 2
  set da := Nat.div (Nat.sub (Nat.sub a1 a0) 1) 2
  set maxD := if Nat.ble dw da then dw else da
  have hdw_eq : dw = (w1 - w0 - 1) / 2 := rfl
  have hda_eq : da = (a1 - a0 - 1) / 2 := rfl
  have hd_le_dw : dStar ≤ dw := by rw [hdw_eq]; omega
  have hd_le_da : dStar ≤ da := by rw [hda_eq]; omega
  have hd_le_max : dStar ≤ maxD := by dsimp only [maxD]; split_ifs <;> omega
  have hmaxW : 2 * maxD < w1 - w0 := by
    have : maxD ≤ dw := by
      dsimp only [maxD]; split_ifs with h
      · exact le_rfl
      · by_contra hgt
        have hle : dw ≤ da := by omega
        exact h (Nat.ble_eq.mpr hle)
    rw [hdw_eq] at this; omega
  have hmaxA : 2 * maxD < a1 - a0 := by
    have : maxD ≤ da := by
      dsimp only [maxD]; split_ifs with h
      · exact Nat.ble_eq.mp h
      · exact le_rfl
    rw [hda_eq] at this; omega
  have hasym : AsymSpec W A w0 w1 a0 a1 maxD dStar :=
    ⟨W.min'_mem hv.hWne, W.max'_mem hv.hWne, A.min'_mem hv.hAne, A.max'_mem hv.hAne,
     fun w hw => W.min'_le w hw, fun w hw => W.le_max' w hw,
     fun a ha => A.min'_le a ha, fun a ha => A.le_max' a ha,
     hd1, hd_le_max, hmaxW, hmaxA, hprev, hat⟩
  have hmem := shiftQuads_mem Wlist hWpw hWlist hv
  exact checkQuads_sound hv hbad hasym _ cs hmem hchk

end Gz01
