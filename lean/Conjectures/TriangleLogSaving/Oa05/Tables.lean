import Conjectures.TriangleLogSaving.Oa05.CokerZ

namespace OA05Proof

open Finset

-- Exact characterization of tested = the 64 distinct tables tableOfIdx t
def isTQ0Mask (m : ℕ) : Bool :=
  !m.testBit 4 && (m.testBit 1 != m.testBit 5) && (m.testBit 2 != m.testBit 6) &&
  (m.testBit 3 != m.testBit 7) && !m.testBit 3 && (m.testBit 1 != m.testBit 2) &&
  (m.testBit 5 != m.testBit 6)

def isTQ1Mask (m : ℕ) : Bool :=
  !m.testBit 6 && (m.testBit 1 != m.testBit 5) && (m.testBit 2 != m.testBit 3)

def isTQ2Mask (m : ℕ) : Bool :=
  !m.testBit 3 && !m.testBit 4 && (m.testBit 1 != m.testBit 5) &&
  (m.testBit 2 != m.testBit 8) && (m.testBit 7 != m.testBit 8)

lemma tq0_mask_iff : ∀ m ∈ sp0Masks, isTQ0Mask m = decide (m ∈ tq0Masks) := by decide +kernel
lemma tq1_mask_iff : ∀ m ∈ sp1Masks, isTQ1Mask m = decide (m ∈ tq1Masks) := by decide +kernel
lemma tq2_mask_iff : ∀ m ∈ sp2Masks, isTQ2Mask m = decide (m ∈ tq2Masks) := by decide +kernel
lemma tq0_sub_sp0 : ∀ m ∈ tq0Masks, m ∈ sp0Masks := by decide +kernel
lemma tq1_sub_sp1 : ∀ m ∈ tq1Masks, m ∈ sp1Masks := by decide +kernel
lemma tq2_sub_sp2 : ∀ m ∈ tq2Masks, m ∈ sp2Masks := by decide +kernel
lemma tq0_len : tq0Masks.length = 2 := by decide +kernel
lemma tq1_len : tq1Masks.length = 8 := by decide +kernel
lemma tq2_len : tq2Masks.length = 4 := by decide +kernel

lemma isTQ0_iff (m : ℕ) : isTQ0Mask m = true ↔ tri0P (subSet H0L m) ∧ quad0P (subSet H0L m) := by
  have b1 : 21 ∈ subSet H0L m ↔ m.testBit 1 = true := mem_subSet_iff H0L H0_nodup m 1 (by decide)
  have b2 : 22 ∈ subSet H0L m ↔ m.testBit 2 = true := mem_subSet_iff H0L H0_nodup m 2 (by decide)
  have b3 : 46 ∈ subSet H0L m ↔ m.testBit 3 = true := mem_subSet_iff H0L H0_nodup m 3 (by decide)
  have b4 : 103 ∈ subSet H0L m ↔ m.testBit 4 = true := mem_subSet_iff H0L H0_nodup m 4 (by decide)
  have b5 : 106 ∈ subSet H0L m ↔ m.testBit 5 = true := mem_subSet_iff H0L H0_nodup m 5 (by decide)
  have b6 : 110 ∈ subSet H0L m ↔ m.testBit 6 = true := mem_subSet_iff H0L H0_nodup m 6 (by decide)
  have b7 : 112 ∈ subSet H0L m ↔ m.testBit 7 = true := mem_subSet_iff H0L H0_nodup m 7 (by decide)
  simp only [isTQ0Mask, tri0P, quad0P, b1, b2, b3, b4, b5, b6, b7]
  cases m.testBit 1 <;> cases m.testBit 2 <;> cases m.testBit 3 <;> cases m.testBit 4 <;>
    cases m.testBit 5 <;> cases m.testBit 6 <;> cases m.testBit 7 <;> decide

lemma isTQ1_iff (m : ℕ) : isTQ1Mask m = true ↔ tri1P (subSet H1L m) := by
  have b1 : 52 ∈ subSet H1L m ↔ m.testBit 1 = true := mem_subSet_iff H1L H1_nodup m 1 (by decide)
  have b2 : 93 ∈ subSet H1L m ↔ m.testBit 2 = true := mem_subSet_iff H1L H1_nodup m 2 (by decide)
  have b3 : 111 ∈ subSet H1L m ↔ m.testBit 3 = true := mem_subSet_iff H1L H1_nodup m 3 (by decide)
  have b5 : 134 ∈ subSet H1L m ↔ m.testBit 5 = true := mem_subSet_iff H1L H1_nodup m 5 (by decide)
  have b6 : 150 ∈ subSet H1L m ↔ m.testBit 6 = true := mem_subSet_iff H1L H1_nodup m 6 (by decide)
  simp only [isTQ1Mask, tri1P, b1, b2, b3, b5, b6]
  cases m.testBit 1 <;> cases m.testBit 2 <;> cases m.testBit 3 <;>
    cases m.testBit 5 <;> cases m.testBit 6 <;> decide

lemma isTQ2_iff (m : ℕ) : isTQ2Mask m = true ↔ tri2P (subSet H2L m) ∧ quad2P (subSet H2L m) := by
  have b1 : 34 ∈ subSet H2L m ↔ m.testBit 1 = true := mem_subSet_iff H2L H2_nodup m 1 (by decide)
  have b2 : 42 ∈ subSet H2L m ↔ m.testBit 2 = true := mem_subSet_iff H2L H2_nodup m 2 (by decide)
  have b3 : 89 ∈ subSet H2L m ↔ m.testBit 3 = true := mem_subSet_iff H2L H2_nodup m 3 (by decide)
  have b4 : 108 ∈ subSet H2L m ↔ m.testBit 4 = true := mem_subSet_iff H2L H2_nodup m 4 (by decide)
  have b5 : 128 ∈ subSet H2L m ↔ m.testBit 5 = true := mem_subSet_iff H2L H2_nodup m 5 (by decide)
  have b7 : 141 ∈ subSet H2L m ↔ m.testBit 7 = true := mem_subSet_iff H2L H2_nodup m 7 (by decide)
  have b8 : 169 ∈ subSet H2L m ↔ m.testBit 8 = true := mem_subSet_iff H2L H2_nodup m 8 (by decide)
  simp only [isTQ2Mask, tri2P, quad2P, b1, b2, b3, b4, b5, b7, b8]
  cases m.testBit 1 <;> cases m.testBit 2 <;> cases m.testBit 3 <;> cases m.testBit 4 <;>
    cases m.testBit 5 <;> cases m.testBit 7 <;> cases m.testBit 8 <;> decide

def inSpaceP (z : Finset ℕ × Finset ℕ × Finset ℕ) : Prop :=
  splitCond H0L.toFinset 19 z.1 ∧ splitCond H1L.toFinset 24 z.2.1 ∧ splitCond H2L.toFinset 7 z.2.2

def rankOKP (z : Finset ℕ × Finset ℕ × Finset ℕ) : Prop :=
  ∀ e ∈ I, ∀ w : ℕ → ℝ, (∀ i ∈ I.erase e, linOf (tabOf z i) w = 0) → ∀ x ∈ D, w x = 0

def survivesP (z : Finset ℕ × Finset ℕ × Finset ℕ) (e : ℕ) : Prop :=
  ∀ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x) → (∀ x ∈ D, 0 < v x) →
    (∀ i ∈ I.erase e, (linOf (tabOf z i) w) ^ 2 = (linOf (tabOf z i) v) ^ 2) →
    ∀ x ∈ D, w x = v x

def strongP (z : Finset ℕ × Finset ℕ × Finset ℕ) : Prop :=
  ∀ e ∈ I, survivesP z e

def tableOfIdx (t : Fin 64) : Finset ℕ × Finset ℕ × Finset ℕ :=
  tableOf ⟨t.val / 32, by omega⟩ ⟨(t.val / 4) % 8, by omega⟩ ⟨t.val % 4, by omega⟩

lemma subSet_inj' (L : List ℕ) (hnd : L.Nodup) {m1 m2 : ℕ}
    (h1 : m1 < 2 ^ L.length) (h2 : m2 < 2 ^ L.length)
    (heq : subSet L m1 = subSet L m2) : m1 = m2 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < L.length
  · rw [Bool.eq_iff_iff, ← mem_subSet_iff L hnd m1 k hk, ← mem_subSet_iff L hnd m2 k hk, heq]
  · have hle : 2 ^ L.length ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 hle), Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 hle)]

lemma tableOfIdx_inj : Function.Injective tableOfIdx := by
  intro a b hab
  have h1 := congrArg Prod.fst hab
  have h2 := congrArg (fun p => p.2.1) hab
  have h3 := congrArg (fun p => p.2.2) hab
  dsimp only [tableOfIdx, tableOf] at h1 h2 h3
  have hm0 : ∀ u : Fin 2, tq0Masks.getD u.val 0 < 2 ^ H0L.length := by decide +kernel
  have hm1 : ∀ u : Fin 8, tq1Masks.getD u.val 0 < 2 ^ H1L.length := by decide +kernel
  have hm2 : ∀ u : Fin 4, tq2Masks.getD u.val 0 < 2 ^ H2L.length := by decide +kernel
  have e0 := subSet_inj' H0L H0_nodup (hm0 ⟨a.val / 32, by omega⟩) (hm0 ⟨b.val / 32, by omega⟩) h1
  have e1 := subSet_inj' H1L H1_nodup (hm1 ⟨(a.val / 4) % 8, by omega⟩) (hm1 ⟨(b.val / 4) % 8, by omega⟩) h2
  have e2 := subSet_inj' H2L H2_nodup (hm2 ⟨a.val % 4, by omega⟩) (hm2 ⟨b.val % 4, by omega⟩) h3
  have inj0 : ∀ u v : Fin 2, tq0Masks.getD u.val 0 = tq0Masks.getD v.val 0 → u.val = v.val := by decide +kernel
  have inj1 : ∀ u v : Fin 8, tq1Masks.getD u.val 0 = tq1Masks.getD v.val 0 → u.val = v.val := by decide +kernel
  have inj2 : ∀ u v : Fin 4, tq2Masks.getD u.val 0 = tq2Masks.getD v.val 0 → u.val = v.val := by decide +kernel
  have q0 := inj0 ⟨a.val / 32, by omega⟩ ⟨b.val / 32, by omega⟩ e0
  have q1 := inj1 ⟨(a.val / 4) % 8, by omega⟩ ⟨(b.val / 4) % 8, by omega⟩ e1
  have q2 := inj2 ⟨a.val % 4, by omega⟩ ⟨b.val % 4, by omega⟩ e2
  dsimp only at q0 q1 q2
  exact Fin.ext (by omega)

lemma tested_iff_exists_table (z : Finset ℕ × Finset ℕ × Finset ℕ) :
    (inSpaceP z ∧ triP z ∧ quadP z ∧ rankOKP z) ↔
    ∃ t : Fin 64, z = tableOfIdx t := by
  have hbase : (inSpaceP z ∧ triP z ∧ quadP z ∧ rankOKP z) ↔
      ∃ (i0 : Fin 2) (i1 : Fin 8) (i2 : Fin 4), z = tableOf i0 i1 i2 := by
    constructor
    · rintro ⟨⟨hs0, hs1, hs2⟩, ht, hq, _⟩
      obtain ⟨m0, hm0, h0eq⟩ := exists_mask H0L H0_nodup hs0.1
      obtain ⟨m1, hm1, h1eq⟩ := exists_mask H1L H1_nodup hs1.1
      obtain ⟨m2, hm2, h2eq⟩ := exists_mask H2L H2_nodup hs2.1
      have hsp0 : m0 ∈ sp0Masks := by
        have h1 := (isSplitMask_iff H0L H0_nodup H0_lt (by decide) hm0).mpr (by rwa [h0eq])
        have h2 := sp0_check ⟨m0, hm0⟩
        rw [h1] at h2; exact of_decide_eq_true h2.symm
      have hsp1 : m1 ∈ sp1Masks := by
        have h1 := (isSplitMask_iff H1L H1_nodup H1_lt (by decide) hm1).mpr (by rwa [h1eq])
        have h2 := sp1_check ⟨m1, hm1⟩
        rw [h1] at h2; exact of_decide_eq_true h2.symm
      have hsp2 : m2 ∈ sp2Masks := by
        have h1 := (isSplitMask_iff H2L H2_nodup H2_lt (by decide) hm2).mpr (by rwa [h2eq])
        have h2 := sp2_check ⟨m2, hm2⟩
        rw [h1] at h2; exact of_decide_eq_true h2.symm
      have ⟨ht0, ht1, ht2⟩ := (tri_iff hs0.1 hs1.1 hs2.1 hs0.2.1 hs1.2.1 hs2.2.1).mp ht
      have ⟨hq0, hq2⟩ := (quad_iff hs0.1 hs1.1 hs2.1 hs0.2.1).mp hq
      have htq0 : m0 ∈ tq0Masks := by
        have h1 : isTQ0Mask m0 = true := (isTQ0_iff m0).mpr ⟨by rwa [h0eq], by rwa [h0eq]⟩
        have h2 := tq0_mask_iff m0 hsp0
        rw [h1] at h2; exact of_decide_eq_true h2.symm
      have htq1 : m1 ∈ tq1Masks := by
        have h1 : isTQ1Mask m1 = true := (isTQ1_iff m1).mpr (by rwa [h1eq])
        have h2 := tq1_mask_iff m1 hsp1
        rw [h1] at h2; exact of_decide_eq_true h2.symm
      have htq2 : m2 ∈ tq2Masks := by
        have h1 : isTQ2Mask m2 = true := (isTQ2_iff m2).mpr ⟨by rwa [h2eq], by rwa [h2eq]⟩
        have h2 := tq2_mask_iff m2 hsp2
        rw [h1] at h2; exact of_decide_eq_true h2.symm
      obtain ⟨k0, hk0, rfl⟩ := List.mem_iff_getElem.mp htq0
      obtain ⟨k1, hk1, rfl⟩ := List.mem_iff_getElem.mp htq1
      obtain ⟨k2, hk2, rfl⟩ := List.mem_iff_getElem.mp htq2
      refine ⟨⟨k0, by rw [← tq0_len]; exact hk0⟩, ⟨k1, by rw [← tq1_len]; exact hk1⟩,
        ⟨k2, by rw [← tq2_len]; exact hk2⟩, ?_⟩
      rcases z with ⟨z0, z1, z2⟩
      dsimp only at h0eq h1eq h2eq
      simp only [tableOf, List.getD_eq_getElem _ _ hk0, List.getD_eq_getElem _ _ hk1,
        List.getD_eq_getElem _ _ hk2, h0eq, h1eq, h2eq]
    · rintro ⟨i0, i1, i2, rfl⟩
      have hm0_mem : tq0Masks.getD i0.val 0 ∈ tq0Masks := by
        rw [List.getD_eq_getElem _ _ (by rw [tq0_len]; exact i0.isLt)]; exact List.getElem_mem _
      have hm1_mem : tq1Masks.getD i1.val 0 ∈ tq1Masks := by
        rw [List.getD_eq_getElem _ _ (by rw [tq1_len]; exact i1.isLt)]; exact List.getElem_mem _
      have hm2_mem : tq2Masks.getD i2.val 0 ∈ tq2Masks := by
        rw [List.getD_eq_getElem _ _ (by rw [tq2_len]; exact i2.isLt)]; exact List.getElem_mem _
      have hsp0 := tq0_sub_sp0 _ hm0_mem
      have hsp1 := tq1_sub_sp1 _ hm1_mem
      have hsp2 := tq2_sub_sp2 _ hm2_mem
      have hm0_lt : tq0Masks.getD i0.val 0 < 256 := sp0_lt _ hsp0
      have hm1_lt : tq1Masks.getD i1.val 0 < 256 := sp1_lt _ hsp1
      have hm2_lt : tq2Masks.getD i2.val 0 < 512 := sp2_lt _ hsp2
      have hs0 : splitCond H0L.toFinset 19 (subSet H0L (tq0Masks.getD i0.val 0)) :=
        (isSplitMask_iff H0L H0_nodup H0_lt (by decide) hm0_lt).mp
          (by rw [sp0_check ⟨_, hm0_lt⟩, decide_eq_true hsp0])
      have hs1 : splitCond H1L.toFinset 24 (subSet H1L (tq1Masks.getD i1.val 0)) :=
        (isSplitMask_iff H1L H1_nodup H1_lt (by decide) hm1_lt).mp
          (by rw [sp1_check ⟨_, hm1_lt⟩, decide_eq_true hsp1])
      have hs2 : splitCond H2L.toFinset 7 (subSet H2L (tq2Masks.getD i2.val 0)) :=
        (isSplitMask_iff H2L H2_nodup H2_lt (by decide) hm2_lt).mp
          (by rw [sp2_check ⟨_, hm2_lt⟩, decide_eq_true hsp2])
      have ⟨ht0, hq0⟩ := (isTQ0_iff (tq0Masks.getD i0.val 0)).mp (by rw [tq0_mask_iff _ hsp0, decide_eq_true hm0_mem])
      have ht1 := (isTQ1_iff (tq1Masks.getD i1.val 0)).mp (by rw [tq1_mask_iff _ hsp1, decide_eq_true hm1_mem])
      have ⟨ht2, hq2⟩ := (isTQ2_iff (tq2Masks.getD i2.val 0)).mp (by rw [tq2_mask_iff _ hsp2, decide_eq_true hm2_mem])
      refine ⟨⟨hs0, hs1, hs2⟩, ?_, ?_, ?_⟩
      · exact (tri_iff hs0.1 hs1.1 hs2.1 hs0.2.1 hs1.2.1 hs2.2.1).mpr ⟨ht0, ht1, ht2⟩
      · exact (quad_iff hs0.1 hs1.1 hs2.1 hs0.2.1).mpr ⟨hq0, hq2⟩
      · exact rankOK_of_tq i0 i1 i2
  rw [hbase]
  constructor
  · rintro ⟨i0, i1, i2, rfl⟩
    refine ⟨⟨i0.val * 32 + i1.val * 4 + i2.val, by omega⟩, ?_⟩
    simp only [tableOfIdx]
    congr 1 <;> (ext; dsimp only; omega)
  · rintro ⟨t, rfl⟩
    exact ⟨⟨t.val / 32, by omega⟩, ⟨(t.val / 4) % 8, by omega⟩, ⟨t.val % 4, by omega⟩, rfl⟩

-- Row bitmask and fast sparse row lists for any table t < 64
def tabMask (t i : ℕ) : ℕ :=
  if i = 94 then varBmsL.getD (varIdxOf t 0) 0
  else if i = 95 then varBmsL.getD (varIdxOf t 1) 0
  else if i = 138 then varBmsL.getD (varIdxOf t 2) 0
  else if i = 140 then varBmsL.getD (varIdxOf t 3) 0
  else if i = 175 then varBmsL.getD (varIdxOf t 4) 0
  else if i = 176 then varBmsL.getD (varIdxOf t 5) 0
  else om i

lemma tabMask_iff (i0 : Fin 2) (i1 : Fin 8) (i2 : Fin 4) {i x : ℕ} (hi : i < 179) (hx : x < 171) :
    let t := i0.val * 32 + i1.val * 4 + i2.val
    (tabMask t i).testBit x = true ↔ x ∈ tabOf (tableOf i0 i1 i2) i := by
  intro t
  have hi0_eq : t / 32 = i0.val := by omega
  have hi1_eq : (t / 4) % 8 = i1.val := by omega
  have hi2_eq : t % 4 = i2.val := by omega
  have hlt0 : tq0Masks.getD i0.val 0 < 2 ^ H0L.length := by
    have : ∀ u : Fin 2, tq0Masks.getD u.val 0 < 256 := by decide +kernel
    exact this i0
  have hlt1 : tq1Masks.getD i1.val 0 < 2 ^ H1L.length := by
    have : ∀ u : Fin 8, tq1Masks.getD u.val 0 < 256 := by decide +kernel
    exact this i1
  have hlt2 : tq2Masks.getD i2.val 0 < 2 ^ H2L.length := by
    have : ∀ u : Fin 4, tq2Masks.getD u.val 0 < 512 := by decide +kernel
    exact this i2
  have h255_0 : 2 ^ H0L.length - 1 = 255 := by decide
  have h255_1 : 2 ^ H1L.length - 1 = 255 := by decide
  have h511_2 : 2 ^ H2L.length - 1 = 511 := by decide
  by_cases h94 : i = 94
  · subst h94; simp only [tabMask, tabOf, ↓reduceIte, varIdxOf, hi0_eq, tableOf]
    rw [(varBms_tq0 i0 ⟨x, hx⟩).1, decide_eq_true_iff]
  by_cases h95 : i = 95
  · subst h95; simp only [tabMask, tabOf, h94, ↓reduceIte, h0_eq, varIdxOf, hi0_eq, tableOf]
    rw [subSet_sdiff H0L H0_nodup hlt0, h255_0, (varBms_tq0 i0 ⟨x, hx⟩).2, decide_eq_true_iff]
  by_cases h138 : i = 138
  · subst h138; simp only [tabMask, tabOf, h94, h95, ↓reduceIte, varIdxOf, hi1_eq, tableOf]
    rw [(varBms_tq1 i1 ⟨x, hx⟩).1, decide_eq_true_iff]
  by_cases h140 : i = 140
  · subst h140; simp only [tabMask, tabOf, h94, h95, h138, ↓reduceIte, h1_eq, varIdxOf, hi1_eq, tableOf]
    rw [subSet_sdiff H1L H1_nodup hlt1, h255_1, (varBms_tq1 i1 ⟨x, hx⟩).2, decide_eq_true_iff]
  by_cases h175 : i = 175
  · subst h175; simp only [tabMask, tabOf, h94, h95, h138, h140, ↓reduceIte, varIdxOf, hi2_eq, tableOf]
    rw [(varBms_tq2 i2 ⟨x, hx⟩).1, decide_eq_true_iff]
  by_cases h176 : i = 176
  · subst h176; simp only [tabMask, tabOf, h94, h95, h138, h140, h175, ↓reduceIte, h2_eq, varIdxOf, hi2_eq, tableOf]
    rw [subSet_sdiff H2L H2_nodup hlt2, h511_2, (varBms_tq2 i2 ⟨x, hx⟩).2, decide_eq_true_iff]
  simp only [tabMask, tabOf, h94, h95, h138, h140, h175, h176, ↓reduceIte]
  exact om_testBit_iff hi hx

lemma tabOf_sub_D (i0 : Fin 2) (i1 : Fin 8) (i2 : Fin 4) {i : ℕ} :
    tabOf (tableOf i0 i1 i2) i ⊆ D := by
  intro x hx
  have hH0 : H0L.toFinset ⊆ D := fun a ha => Finset.mem_range.mpr (H0_lt a (List.mem_toFinset.mp ha))
  have hH1 : H1L.toFinset ⊆ D := fun a ha => Finset.mem_range.mpr (H1_lt a (List.mem_toFinset.mp ha))
  have hH2 : H2L.toFinset ⊆ D := fun a ha => Finset.mem_range.mpr (H2_lt a (List.mem_toFinset.mp ha))
  unfold tabOf tableOf at hx
  split_ifs at hx
  · exact hH0 (subSet_subset _ _ hx)
  · rw [h0_eq] at hx; exact hH0 (Finset.sdiff_subset hx)
  · exact hH1 (subSet_subset _ _ hx)
  · rw [h1_eq] at hx; exact hH1 (Finset.sdiff_subset hx)
  · exact hH2 (subSet_subset _ _ hx)
  · rw [h2_eq] at hx; exact hH2 (Finset.sdiff_subset hx)
  · exact Finset.mem_range.mpr (mem_oldRow_lt hx)

def oldRowLists : List (List ℕ) :=
  [
    [0, 2, 3, 20, 74, 75, 76, 77, 78, 79, 80],
    [1, 2, 3, 12, 55, 74, 75, 81, 82, 83, 84],
    [29, 30, 44, 48, 49, 56, 57, 73, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94],
    [10, 11, 13, 14, 15, 38, 51, 52, 95, 96, 97, 98, 99, 100, 101],
    [5, 6, 7, 18, 19, 21, 22, 28, 45, 46, 62, 70, 71, 72, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113],
    [4, 26, 27, 34, 37, 58, 68, 69, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129],
    [8, 9, 35, 36, 43, 47, 130, 131, 132, 133, 134, 135, 136],
    [23, 24, 31, 32, 33, 63, 64, 65, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152],
    [16, 17, 25, 50, 53, 54, 60, 61, 153, 154, 155, 156, 157, 158, 159, 160, 161],
    [39, 40, 41, 42, 59, 66, 67, 162, 163, 164, 165, 166, 167, 168, 169, 170],
    [5, 38, 39, 76, 77, 78, 85, 86, 130, 137, 138, 139, 140, 153, 154, 155],
    [8, 57, 58, 61, 64, 72, 81, 95, 114, 137, 138, 141, 153, 154, 162, 163, 164],
    [0, 4, 6, 7, 17, 18, 19, 30, 31, 47, 48, 59, 60, 87, 88, 89, 96, 97, 98, 102, 103, 142, 143, 156, 157],
    [13, 20, 21, 33, 40, 54, 69, 71, 73, 90, 91, 92, 104, 105, 106, 107, 115, 116, 117, 131, 132, 144, 145, 158, 159],
    [32, 34, 35, 62, 63, 67, 79, 80, 118, 119, 160, 165],
    [26, 28, 29, 53, 55, 82, 120, 121, 146, 147, 161],
    [1, 9, 10, 11, 23, 25, 27, 41, 43, 44, 45, 99, 108, 122, 133, 148, 149, 166],
    [16, 22, 24, 42, 49, 52, 83, 84, 93, 94, 100, 101, 109, 110, 111, 123, 124, 125, 126, 134, 150, 151, 152, 167, 168, 169],
    [12, 14, 15, 36, 37, 46, 50, 51, 56, 65, 66, 68, 70, 112, 113, 127, 128, 129, 135, 136, 170],
    [4, 5, 12, 13, 23, 47, 49, 100, 101, 102, 156],
    [9, 14, 15, 48, 51, 65, 67, 76, 79, 85, 86, 104, 105, 112, 113, 115, 116, 120, 123, 124, 155, 160, 161, 167, 170],
    [17, 27, 28, 36, 38, 40, 44, 46, 63, 66, 69, 70, 77, 78, 80, 117, 118, 135, 136, 146, 147, 148, 165],
    [0, 1, 21, 26, 39, 50, 52, 83, 84, 90, 106, 107, 109, 130, 134, 139, 140],
    [8, 10, 11, 20, 22, 24, 25, 54, 55, 60, 68, 87, 96, 110, 144, 145, 166, 168],
    [30, 41, 62, 64, 88, 119, 127, 150, 151, 158, 159],
    [29, 31, 35, 37, 57, 71, 81, 97, 98, 125, 126, 133, 142, 149, 152, 162],
    [2, 3, 16, 18, 19, 32, 45, 56, 58, 59, 61, 72, 73, 82, 91, 99, 114, 121, 131, 157],
    [6, 7, 33, 34, 42, 43, 53, 74, 75, 89, 92, 93, 94, 95, 103, 108, 111, 122, 128, 129, 132, 141, 143, 163, 164, 169],
    [0, 1],
    [0, 2],
    [1, 3],
    [4, 5],
    [4, 6],
    [5, 7],
    [8, 9],
    [8, 10],
    [9, 11],
    [12, 13],
    [12, 14],
    [13, 15],
    [16, 17],
    [16, 18],
    [17, 19],
    [20, 21],
    [20, 22],
    [23, 24],
    [23, 25],
    [26, 27],
    [26, 28],
    [29, 30],
    [29, 31],
    [32, 33],
    [32, 34],
    [35, 36],
    [35, 37],
    [38, 39],
    [38, 40],
    [41, 42],
    [41, 43],
    [44, 45],
    [44, 46],
    [47, 48],
    [47, 49],
    [50, 51],
    [50, 52],
    [53, 54],
    [53, 55],
    [56, 57],
    [56, 58],
    [59, 60],
    [59, 61],
    [62, 63],
    [62, 64],
    [65, 66],
    [65, 67],
    [68, 69],
    [68, 70],
    [71, 72],
    [71, 73],
    [3, 76, 80],
    [74, 77, 79],
    [75, 78],
    [2, 55, 81, 83],
    [74, 82],
    [75, 84],
    [48, 90, 93],
    [49, 88, 92],
    [73, 85, 89],
    [86, 87, 91, 94],
    [10, 51, 98, 100],
    [11, 95, 97, 101],
    [14, 52, 96, 99],
    [6, 70, 105, 109],
    [18, 28, 104, 108],
    [19, 22, 106, 112],
    [21, 46, 103, 110],
    [45, 102, 107, 111, 113],
    [34, 117, 120, 126, 127],
    [37, 116, 122],
    [58, 115, 125],
    [114, 119, 124, 128],
    [118, 121, 123, 129],
    [43, 130, 131, 136],
    [132, 133, 134, 135],
    [31, 138, 144, 148, 150],
    [63, 139, 141, 142, 151],
    [64, 140, 145, 146, 149],
    [137, 143, 147, 152],
    [25, 153, 157, 158, 160],
    [60, 154, 159, 161],
    [61, 155, 156],
    [39, 66, 164, 167],
    [40, 67, 163, 168],
    [162, 165, 166, 169, 170],
    [76, 138],
    [77, 130, 137, 155],
    [78, 86, 139, 153],
    [85, 140, 154],
    [57, 61, 95, 138],
    [58, 141, 154, 162],
    [64, 81, 114, 153, 164],
    [72, 137, 163],
    [7, 30, 98, 157],
    [18, 87, 97, 143],
    [31, 89, 96, 102],
    [88, 103, 142, 156],
    [33, 69, 105, 158],
    [40, 92, 106, 115, 145],
    [54, 90, 104, 117, 131],
    [91, 107, 116, 132, 144, 159],
    [67, 80, 119],
    [79, 118],
    [160, 165],
    [82, 120, 147],
    [121, 146, 161],
    [10, 27, 108, 149],
    [99, 122, 133, 148, 166],
    [22, 83, 100, 125, 169],
    [24, 93, 134],
    [42, 49, 84, 110, 123, 152],
    [52, 111, 126, 150, 167],
    [94, 101, 109, 124, 151, 168],
    [15, 129, 136],
    [36, 113, 128],
    [37, 112, 135],
    [46, 127, 170],
    [100, 156],
    [101, 102],
    [14, 86, 104, 123, 160],
    [15, 124, 161],
    [48, 76, 112],
    [51, 79, 85, 116, 167],
    [105, 120, 155, 170],
    [113, 115],
    [27, 63, 78, 136],
    [28, 36, 69, 77, 148],
    [66, 80, 117],
    [70, 147, 165],
    [118, 135, 146],
    [21, 134, 139],
    [39, 90, 109],
    [83, 107, 140],
    [84, 106, 130],
    [11, 55, 60, 110, 145],
    [24, 54, 87, 166],
    [25, 96, 144, 168],
    [30, 127, 151, 159],
    [88, 119, 150, 158],
    [57, 125, 142],
    [81, 98, 133, 152],
    [97, 126, 149, 162],
    [2, 45, 114, 131],
    [3, 72, 91, 121, 157],
    [19, 73, 82, 99],
    [6, 33, 43, 93, 95],
    [7, 42, 128, 141],
    [34, 89, 108, 132, 169],
    [74, 92, 111, 129, 143, 163],
    [75, 94, 103, 122, 164]
  ]

set_option maxHeartbeats 120000000 in
lemma oldRowLists_ok :
    (∀ i : Fin 179, (oldRowLists.getD i.val []).Nodup) ∧
    (∀ i : Fin 179, ∀ x ∈ oldRowLists.getD i.val [], x < 171) ∧
    (∀ i : Fin 179, ∀ x : Fin 171, decide (x.val ∈ oldRowLists.getD i.val []) = (om i.val).testBit x.val) := by
  decide +kernel

def tabRowList (t i : ℕ) : List ℕ :=
  if i = 94 then H0L.filter fun x => (tabMask t 94).testBit x
  else if i = 95 then H0L.filter fun x => (tabMask t 95).testBit x
  else if i = 138 then H1L.filter fun x => (tabMask t 138).testBit x
  else if i = 140 then H1L.filter fun x => (tabMask t 140).testBit x
  else if i = 175 then H2L.filter fun x => (tabMask t 175).testBit x
  else if i = 176 then H2L.filter fun x => (tabMask t 176).testBit x
  else oldRowLists.getD i []

lemma tabRowList_nodup (t : ℕ) {i : ℕ} (hi : i < 179) : (tabRowList t i).Nodup := by
  unfold tabRowList
  split_ifs
  · exact H0_nodup.filter _
  · exact H0_nodup.filter _
  · exact H1_nodup.filter _
  · exact H1_nodup.filter _
  · exact H2_nodup.filter _
  · exact H2_nodup.filter _
  · exact oldRowLists_ok.1 ⟨i, hi⟩

lemma tabRowList_toFinset (t : Fin 64) {i : ℕ} (hi : i < 179) :
    (tabRowList t.val i).toFinset = tabOf (tableOfIdx t) i := by
  let i0 : Fin 2 := ⟨t.val / 32, by omega⟩
  let i1 : Fin 8 := ⟨(t.val / 4) % 8, by omega⟩
  let i2 : Fin 4 := ⟨t.val % 4, by omega⟩
  have ht_eq : i0.val * 32 + i1.val * 4 + i2.val = t.val := by dsimp only [i0, i1, i2]; omega
  have htab_iff : ∀ x < 171, (tabMask t.val i).testBit x = true ↔ x ∈ tabOf (tableOfIdx t) i := by
    intro x hx
    have h := tabMask_iff i0 i1 i2 hi hx
    simpa only [ht_eq, tableOfIdx] using h
  have hsubD : tabOf (tableOfIdx t) i ⊆ D := tabOf_sub_D i0 i1 i2
  ext x
  by_cases h94 : i = 94
  · subst h94
    simp only [tabRowList, ↓reduceIte, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨hxH, hb⟩; exact (htab_iff x (H0_lt x hxH)).mp hb
    · intro hx; have hx' := Finset.mem_range.mp (hsubD hx)
      refine ⟨List.mem_toFinset.mp ?_, (htab_iff x hx').mpr hx⟩
      simp only [tabOf, ↓reduceIte, tableOfIdx, tableOf] at hx; exact subSet_subset _ _ hx
  by_cases h95 : i = 95
  · subst h95
    simp only [tabRowList, h94, ↓reduceIte, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨hxH, hb⟩; exact (htab_iff x (H0_lt x hxH)).mp hb
    · intro hx; have hx' := Finset.mem_range.mp (hsubD hx)
      refine ⟨List.mem_toFinset.mp ?_, (htab_iff x hx').mpr hx⟩
      simp only [tabOf, h94, ↓reduceIte, h0_eq] at hx; exact Finset.sdiff_subset hx
  by_cases h138 : i = 138
  · subst h138
    simp only [tabRowList, h94, h95, ↓reduceIte, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨hxH, hb⟩; exact (htab_iff x (H1_lt x hxH)).mp hb
    · intro hx; have hx' := Finset.mem_range.mp (hsubD hx)
      refine ⟨List.mem_toFinset.mp ?_, (htab_iff x hx').mpr hx⟩
      simp only [tabOf, h94, h95, ↓reduceIte, tableOfIdx, tableOf] at hx; exact subSet_subset _ _ hx
  by_cases h140 : i = 140
  · subst h140
    simp only [tabRowList, h94, h95, h138, ↓reduceIte, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨hxH, hb⟩; exact (htab_iff x (H1_lt x hxH)).mp hb
    · intro hx; have hx' := Finset.mem_range.mp (hsubD hx)
      refine ⟨List.mem_toFinset.mp ?_, (htab_iff x hx').mpr hx⟩
      simp only [tabOf, h94, h95, h138, ↓reduceIte, h1_eq] at hx; exact Finset.sdiff_subset hx
  by_cases h175 : i = 175
  · subst h175
    simp only [tabRowList, h94, h95, h138, h140, ↓reduceIte, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨hxH, hb⟩; exact (htab_iff x (H2_lt x hxH)).mp hb
    · intro hx; have hx' := Finset.mem_range.mp (hsubD hx)
      refine ⟨List.mem_toFinset.mp ?_, (htab_iff x hx').mpr hx⟩
      simp only [tabOf, h94, h95, h138, h140, ↓reduceIte, tableOfIdx, tableOf] at hx; exact subSet_subset _ _ hx
  by_cases h176 : i = 176
  · subst h176
    simp only [tabRowList, h94, h95, h138, h140, h175, ↓reduceIte, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨hxH, hb⟩; exact (htab_iff x (H2_lt x hxH)).mp hb
    · intro hx; have hx' := Finset.mem_range.mp (hsubD hx)
      refine ⟨List.mem_toFinset.mp ?_, (htab_iff x hx').mpr hx⟩
      simp only [tabOf, h94, h95, h138, h140, h175, ↓reduceIte, h2_eq] at hx; exact Finset.sdiff_subset hx
  simp only [tabRowList, h94, h95, h138, h140, h175, h176, ↓reduceIte, List.mem_toFinset]
  constructor
  · intro hx
    have hx' := oldRowLists_ok.2.1 ⟨i, hi⟩ x hx
    have hbit : (om i).testBit x = true := by
      rw [← oldRowLists_ok.2.2 ⟨i, hi⟩ ⟨x, hx'⟩, decide_eq_true hx]
    have htm : tabMask t.val i = om i := by
      simp only [tabMask, h94, h95, h138, h140, h175, h176, ↓reduceIte]
    exact (htab_iff x hx').mp (by rwa [htm])
  · intro hx
    have hx' := Finset.mem_range.mp (hsubD hx)
    have htm : tabMask t.val i = om i := by
      simp only [tabMask, h94, h95, h138, h140, h175, h176, ↓reduceIte]
    have hbit : (om i).testBit x = true := by rw [← htm]; exact (htab_iff x hx').mpr hx
    have hd := oldRowLists_ok.2.2 ⟨i, hi⟩ ⟨x, hx'⟩
    rw [hbit] at hd; exact of_decide_eq_true hd

-- Fast u24 witness verifier!
def getU24 (p x : ℕ) : ℤ := ((p >>> (24 * x)) % 16777216 : ℕ)

def checkWit1 (t e wp vp : ℕ) : Bool :=
  let totW := (List.range 171).foldl (fun acc x => acc + getU24 wp x) 0
  let totV := (List.range 171).foldl (fun acc x => acc + getU24 vp x) 0
  (List.range 171).all (fun x => decide (0 < getU24 wp x)) &&
  (List.range 171).all (fun x => decide (0 < getU24 vp x)) &&
  ((List.range 171).any fun x => getU24 wp x != getU24 vp x) &&
  (List.range 179).all fun i =>
    if i == e then true else
    let r := tabRowList t i
    let sw := totW - 2 * r.foldl (fun acc x => acc + getU24 wp x) 0
    let sv := totV - 2 * r.foldl (fun acc x => acc + getU24 vp x) 0
    sw * sw == sv * sv

lemma linOf_u24 (t : Fin 64) (p : ℕ) {i : ℕ} (hi : i < 179) :
    linOf (tabOf (tableOfIdx t) i) (fun x => (getU24 p x : ℝ)) =
      (((List.range 171).foldl (fun acc x => acc + getU24 p x) 0 -
        2 * (tabRowList t.val i).foldl (fun acc x => acc + getU24 p x) 0 : ℤ) : ℝ) := by
  let i0 : Fin 2 := ⟨t.val / 32, by omega⟩
  let i1 : Fin 8 := ⟨(t.val / 4) % 8, by omega⟩
  let i2 : Fin 4 := ⟨t.val % 4, by omega⟩
  have hsub : tabOf (tableOfIdx t) i ⊆ D := tabOf_sub_D i0 i1 i2
  have hite (x : ℕ) : (if x ∈ tabOf (tableOfIdx t) i then -(getU24 p x : ℝ) else (getU24 p x : ℝ)) =
      (getU24 p x : ℝ) - 2 * (if x ∈ tabOf (tableOfIdx t) i then (getU24 p x : ℝ) else 0) := by
    split_ifs <;> ring
  rw [linOf]
  simp_rw [hite]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
  have h1 : (∑ x ∈ D, (getU24 p x : ℝ)) =
      (((List.range 171).foldl (fun acc x => acc + getU24 p x) 0 : ℤ) : ℝ) := by
    rw [D, ← Int.cast_sum, foldl_range_int_eq_sum]
  have h2 : (∑ x ∈ tabOf (tableOfIdx t) i, (getU24 p x : ℝ)) =
      (((tabRowList t.val i).foldl (fun acc x => acc + getU24 p x) 0 : ℤ) : ℝ) := by
    rw [← tabRowList_toFinset t hi, ← Int.cast_sum, foldl_fn_int_eq_sum, zero_add,
        List.sum_toFinset _ (tabRowList_nodup t.val hi)]
  rw [h1, h2]
  push_cast; ring

lemma not_survives_of_checkWit1 (t : Fin 64) (e wp vp : ℕ)
    (hchk : checkWit1 t.val e wp vp = true) : ¬ survivesP (tableOfIdx t) e := by
  dsimp only [checkWit1] at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hwpos, hvpos⟩, hne⟩, hrows⟩ := hchk
  intro hsurv
  have hwp : ∀ x ∈ D, 0 < (getU24 wp x : ℝ) := fun x hx =>
    Int.cast_pos.mpr (of_decide_eq_true (List.all_eq_true.mp hwpos x (List.mem_range.mpr (Finset.mem_range.mp hx))))
  have hvp : ∀ x ∈ D, 0 < (getU24 vp x : ℝ) := fun x hx =>
    Int.cast_pos.mpr (of_decide_eq_true (List.all_eq_true.mp hvpos x (List.mem_range.mpr (Finset.mem_range.mp hx))))
  have heq_all := hsurv (fun x => (getU24 wp x : ℝ)) (fun x => (getU24 vp x : ℝ)) hwp hvp ?_
  · obtain ⟨x, hx, hnx⟩ := List.any_eq_true.mp hne
    have h1 := heq_all x (Finset.mem_range.mpr (List.mem_range.mp hx))
    have h2 : getU24 wp x = getU24 vp x := Int.cast_injective h1
    exact (bne_iff_ne.mp hnx) h2
  · intro i hi
    obtain ⟨hie, hiI⟩ := Finset.mem_erase.mp hi
    have hi' : i < 179 := Finset.mem_range.mp hiI
    have hr := List.all_eq_true.mp hrows i (List.mem_range.mpr hi')
    rw [beq_false_of_ne hie] at hr
    simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hr
    rw [linOf_u24 t wp hi', linOf_u24 t vp hi']
    have hsq : ((List.range 171).foldl (fun acc x => acc + getU24 wp x) 0 -
        2 * (tabRowList t.val i).foldl (fun acc x => acc + getU24 wp x) 0) ^ 2 =
      ((List.range 171).foldl (fun acc x => acc + getU24 vp x) 0 -
        2 * (tabRowList t.val i).foldl (fun acc x => acc + getU24 vp x) 0) ^ 2 := by
      simpa only [sq] using hr
    exact_mod_cast hsq

-- Fixed parent ownership, noFour, and table geometry
def ownersL : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 22, 0, 1, 19, 12, 4, 6, 23, 16, 19, 18, 3, 8, 26, 12, 13, 23, 7, 16, 5, 15, 2, 25, 7, 14, 6, 25, 10, 21, 9, 16, 16, 21, 12, 19, 18, 22, 8, 15, 2, 26, 12, 26, 14, 24, 18, 20, 5, 18, 4, 13, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 7, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 13, 13, 14, 14, 14, 15, 15, 16, 16, 17, 17, 17, 17, 17, 18, 18, 18, 18, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 22, 22, 22, 22, 23, 23, 23, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27]
def owner (i : ℕ) : ℕ := ownersL.getD i 0

lemma owner_lt : ∀ i : Fin 179, owner i.val < 28 := by decide +kernel

def parTouch (p q : ℕ) : Bool := (p != q) && ((om p &&& om q) != 0)

def noFourParBool : Bool :=
  (List.range 28).all fun a =>
    let adjA := ((List.range 28).drop (a + 1)).filter fun b => parTouch a b
    adjA.all fun b =>
      let adjAB := adjA.filter fun c => b < c && parTouch b c
      adjAB.all fun c =>
        adjAB.all fun d => !(c < d && parTouch c d)

lemma noFourParBool_ok : noFourParBool = true := by decide +kernel

lemma parTouch_symm {p q : ℕ} (h : parTouch p q = true) : parTouch q p = true := by
  simp only [parTouch, Bool.and_eq_true, bne_iff_ne, ne_eq] at h ⊢
  exact ⟨Ne.symm h.1, by rw [Nat.and_comm]; exact h.2⟩

lemma noFour_par :
    ∀ a b c d : Fin 28,
      parTouch a.val b.val = true → parTouch a.val c.val = true →
      parTouch a.val d.val = true → parTouch b.val c.val = true →
      parTouch b.val d.val = true → parTouch c.val d.val = true → False := by
  intro a b c d hab hac had hbc hbd hcd
  have hne : ∀ {x y : Fin 28}, parTouch x.val y.val = true → x.val ≠ y.val := fun h => by
    simp only [parTouch, Bool.and_eq_true, bne_iff_ne, ne_eq] at h; exact h.1
  let S : Finset ℕ := {a.val, b.val, c.val, d.val}
  have hcard : S.card = 4 := by
    have h1 := hne hab; have h2 := hne hac; have h3 := hne had
    have h4 := hne hbc; have h5 := hne hbd; have h6 := hne hcd
    simp [S, h1, h2, h3, h4, h5, h6]
  let f := S.orderEmbOfFin hcard
  let x0 := f ⟨0, by omega⟩; let x1 := f ⟨1, by omega⟩
  let x2 := f ⟨2, by omega⟩; let x3 := f ⟨3, by omega⟩
  have hlt01 : x0 < x1 := f.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hlt12 : x1 < x2 := f.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hlt23 : x2 < x3 := f.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hmemS : ∀ z ∈ S, z < 28 := by
    intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> exact Fin.isLt _
  have htouchS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → parTouch u v = true := by
    intro u hu v hv huv
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    · exact absurd rfl huv
    · exact hab
    · exact hac
    · exact had
    · exact parTouch_symm hab
    · exact absurd rfl huv
    · exact hbc
    · exact hbd
    · exact parTouch_symm hac
    · exact parTouch_symm hbc
    · exact absurd rfl huv
    · exact hcd
    · exact parTouch_symm had
    · exact parTouch_symm hbd
    · exact parTouch_symm hcd
    · exact absurd rfl huv
  have h0S : x0 ∈ S := S.orderEmbOfFin_mem hcard ⟨0, by omega⟩
  have h1S : x1 ∈ S := S.orderEmbOfFin_mem hcard ⟨1, by omega⟩
  have h2S : x2 ∈ S := S.orderEmbOfFin_mem hcard ⟨2, by omega⟩
  have h3S : x3 ∈ S := S.orderEmbOfFin_mem hcard ⟨3, by omega⟩
  have hok := noFourParBool_ok
  dsimp only [noFourParBool] at hok
  have ha_ok := List.all_eq_true.mp hok x0 (List.mem_range.mpr (hmemS x0 h0S))
  have hmkA : ∀ z ∈ S, x0 < z → z ∈ ((List.range 28).drop (x0 + 1)).filter fun y => parTouch x0 y := by
    intro z hz hlt
    rw [List.mem_filter]
    refine ⟨?_, htouchS x0 h0S z hz (by omega)⟩
    rw [List.mem_iff_getElem]
    exact ⟨z - (x0 + 1), by simp; have := hmemS z hz; omega, by simp; omega⟩
  have hb_ok := List.all_eq_true.mp ha_ok x1 (hmkA x1 h1S hlt01)
  have hmkAB : ∀ z ∈ S, x1 < z → z ∈ (((List.range 28).drop (x0 + 1)).filter fun y => parTouch x0 y).filter
      fun y => decide (x1 < y) && parTouch x1 y := by
    intro z hz hlt
    rw [List.mem_filter]
    exact ⟨hmkA z hz (hlt01.trans hlt), by simp [hlt, htouchS x1 h1S z hz (by omega)]⟩
  have hc_ok := List.all_eq_true.mp hb_ok x2 (hmkAB x2 h2S hlt12)
  have hd_ok := List.all_eq_true.mp hc_ok x3 (hmkAB x3 h3S (hlt12.trans hlt23))
  simp [hlt23, htouchS x2 h2S x3 h3S (by omega)] at hd_ok

def isVarRow (i : ℕ) : Bool :=
  i == 94 || i == 95 || i == 138 || i == 140 || i == 175 || i == 176

def varOwner (u : ℕ) : ℕ :=
  if u < 4 then 4 else if u < 20 then 17 else 27

def checkFixGeomBool : Bool :=
  (List.range 179).all fun i =>
    if isVarRow i then true else
    let mi := om i
    let pi := owner i
    ((mi &&& om pi) == mi) &&
    decide (((List.range 171).countP fun x => mi.testBit x) ≤ 26) &&
    (mi < 2 ^ 171) &&
    (List.range 179).all fun j =>
      if isVarRow j then true else
      (i == j || mi != om j) &&
      (if owner j != pi then true else
        let mj := om j
        ((mi &&& mj) == 0) || ((mi &&& mj) == mi) || ((mi &&& mj) == mj))

def checkVarGeomBool : Bool :=
  (List.range 28).all fun u =>
    let mu := varBmsL.getD u 0
    let pu := varOwner u
    ((mu &&& om pu) == mu) &&
    decide (((List.range 171).countP fun x => mu.testBit x) ≤ 26) &&
    (mu < 2 ^ 171) &&
    ((mu &&& varBmsL.getD (u ^^^ 1) 0) == 0) &&
    (mu != varBmsL.getD (u ^^^ 1) 0) &&
    ((List.range 179).all fun j =>
      if isVarRow j then true else
      (mu != om j) &&
      (if owner j != pu then true else
        let mj := om j
        ((mu &&& mj) == 0) || ((mu &&& mj) == mu) || ((mu &&& mj) == mj))) &&
    ((List.range 28).all fun v =>
      if varOwner v == pu then true else mu != varBmsL.getD v 0)

set_option maxHeartbeats 120000000 in
lemma checkFixGeomBool_ok : checkFixGeomBool = true := by decide +kernel

set_option maxHeartbeats 120000000 in
lemma checkVarGeomBool_ok : checkVarGeomBool = true := by decide +kernel

lemma varIdx_lt28 (t : Fin 64) (k : Fin 6) : varIdxOf t.val k.val < 28 := by
  dsimp only [varIdxOf]
  have : t.val / 32 < 2 := by omega
  have : (t.val / 4) % 8 < 8 := by omega
  have : t.val % 4 < 4 := by omega
  fin_cases k <;> simp <;> omega

lemma tabMask_var_cases (t : Fin 64) {i : ℕ} (hi : i < 179) :
    (isVarRow i = false ∧ tabMask t.val i = om i) ∨
    (∃ k : Fin 6, i = varRowId k ∧ tabMask t.val i = varBmsL.getD (varIdxOf t.val k.val) 0 ∧
      owner i = varOwner (varIdxOf t.val k.val)) := by
  have ho94 : owner 94 = 4 := by decide
  have ho95 : owner 95 = 4 := by decide
  have ho138 : owner 138 = 17 := by decide
  have ho140 : owner 140 = 17 := by decide
  have ho175 : owner 175 = 27 := by decide
  have ho176 : owner 176 = 27 := by decide
  by_cases h94 : i = 94
  · right; refine ⟨⟨0, by omega⟩, h94, by simp [tabMask, h94], ?_⟩
    have : t.val / 32 < 2 := by omega
    rw [h94, ho94]; simp only [varOwner, varIdxOf]; split_ifs <;> omega
  by_cases h95 : i = 95
  · right; refine ⟨⟨1, by omega⟩, h95, by simp [tabMask, h94, h95], ?_⟩
    have : t.val / 32 < 2 := by omega
    rw [h95, ho95]; simp only [varOwner, varIdxOf]; split_ifs <;> omega
  by_cases h138 : i = 138
  · right; refine ⟨⟨2, by omega⟩, h138, by simp [tabMask, h94, h95, h138], ?_⟩
    have : (t.val / 4) % 8 < 8 := by omega
    rw [h138, ho138]; simp only [varOwner, varIdxOf]; split_ifs <;> omega
  by_cases h140 : i = 140
  · right; refine ⟨⟨3, by omega⟩, h140, by simp [tabMask, h94, h95, h138, h140], ?_⟩
    have : (t.val / 4) % 8 < 8 := by omega
    rw [h140, ho140]; simp only [varOwner, varIdxOf]; split_ifs <;> omega
  by_cases h175 : i = 175
  · right; refine ⟨⟨4, by omega⟩, h175, by simp [tabMask, h94, h95, h138, h140, h175], ?_⟩
    have : t.val % 4 < 4 := by omega
    rw [h175, ho175]; simp only [varOwner, varIdxOf]; split_ifs <;> omega
  by_cases h176 : i = 176
  · right; refine ⟨⟨5, by omega⟩, h176, by simp [tabMask, h94, h95, h138, h140, h175, h176], ?_⟩
    have : t.val % 4 < 4 := by omega
    rw [h176, ho176]; simp only [varOwner, varIdxOf]; split_ifs <;> omega
  left
  refine ⟨by simp [isVarRow, h94, h95, h138, h140, h175, h176],
          by simp [tabMask, h94, h95, h138, h140, h175, h176]⟩

lemma varPair_xor : ∀ t : Fin 64, ∀ k1 k2 : Fin 6, k1 ≠ k2 →
    varOwner (varIdxOf t.val k1.val) = varOwner (varIdxOf t.val k2.val) →
    varIdxOf t.val k2.val = (varIdxOf t.val k1.val) ^^^ 1 := by
  decide +kernel

lemma tabGeom_props (t : Fin 64) :
    (∀ i : Fin 179, (tabMask t.val i.val &&& om (owner i.val)) = tabMask t.val i.val ∧
      (List.range 171).countP (fun x => (tabMask t.val i.val).testBit x) ≤ 26 ∧
      tabMask t.val i.val < 2 ^ 171) ∧
    (∀ i j : Fin 179, i ≠ j → tabMask t.val i.val ≠ tabMask t.val j.val) ∧
    (∀ i j : Fin 179, owner i.val = owner j.val →
      (tabMask t.val i.val &&& tabMask t.val j.val) = 0 ∨
      (tabMask t.val i.val &&& tabMask t.val j.val) = tabMask t.val i.val ∨
      (tabMask t.val i.val &&& tabMask t.val j.val) = tabMask t.val j.val) := by
  have hF := checkFixGeomBool_ok; dsimp only [checkFixGeomBool] at hF
  have hV := checkVarGeomBool_ok; dsimp only [checkVarGeomBool] at hV
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rcases tabMask_var_cases t i.isLt with ⟨hnv, htm⟩ | ⟨k, _, htm, ho⟩
    · have hi := List.all_eq_true.mp hF i.val (List.mem_range.mpr i.isLt)
      simp only [hnv, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
      rw [htm]; exact ⟨hi.1.1.1, hi.1.1.2, hi.1.2⟩
    · have hu := List.all_eq_true.mp hV (varIdxOf t.val k.val) (List.mem_range.mpr (varIdx_lt28 t k))
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hu
      rw [htm, ho]; exact ⟨hu.1.1.1.1.1.1, hu.1.1.1.1.1.2, hu.1.1.1.1.2⟩
  · intro i j hij
    rcases tabMask_var_cases t i.isLt with ⟨hnvi, htmi⟩ | ⟨ki, hri, htmi, hoi⟩ <;>
    rcases tabMask_var_cases t j.isLt with ⟨hnvj, htmj⟩ | ⟨kj, hrj, htmj, hoj⟩
    · have hi := List.all_eq_true.mp hF i.val (List.mem_range.mpr i.isLt)
      simp only [hnvi, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hi
      have hj := List.all_eq_true.mp hi.2 j.val (List.mem_range.mpr j.isLt)
      simp only [hnvj, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq, bne_iff_ne, ne_eq] at hj
      rw [htmi, htmj]; exact hj.1.resolve_left (fun h => hij (Fin.ext h))
    · have hv := List.all_eq_true.mp hV (varIdxOf t.val kj.val) (List.mem_range.mpr (varIdx_lt28 t kj))
      simp only [Bool.and_eq_true] at hv
      have hi := List.all_eq_true.mp hv.1.2 i.val (List.mem_range.mpr i.isLt)
      simp only [hnvi, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
      rw [htmi, htmj]; exact Ne.symm hi.1
    · have hv := List.all_eq_true.mp hV (varIdxOf t.val ki.val) (List.mem_range.mpr (varIdx_lt28 t ki))
      simp only [Bool.and_eq_true] at hv
      have hj := List.all_eq_true.mp hv.1.2 j.val (List.mem_range.mpr j.isLt)
      simp only [hnvj, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at hj
      rw [htmi, htmj]; exact hj.1
    · have hkne : ki ≠ kj := fun h => hij (Fin.ext (by rw [hri, hrj, h]))
      rw [htmi, htmj]
      have hv := List.all_eq_true.mp hV (varIdxOf t.val ki.val) (List.mem_range.mpr (varIdx_lt28 t ki))
      simp only [Bool.and_eq_true] at hv
      by_cases hoo : varOwner (varIdxOf t.val ki.val) = varOwner (varIdxOf t.val kj.val)
      · rw [varPair_xor t ki kj hkne hoo]
        exact bne_iff_ne.mp hv.1.1.2
      · have hvv := List.all_eq_true.mp hv.2 (varIdxOf t.val kj.val) (List.mem_range.mpr (varIdx_lt28 t kj))
        rw [beq_false_of_ne (Ne.symm hoo)] at hvv
        simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hvv
        exact hvv
  · intro i j hoij
    rcases tabMask_var_cases t i.isLt with ⟨hnvi, htmi⟩ | ⟨ki, hri, htmi, hoi⟩ <;>
    rcases tabMask_var_cases t j.isLt with ⟨hnvj, htmj⟩ | ⟨kj, hrj, htmj, hoj⟩
    · have hi := List.all_eq_true.mp hF i.val (List.mem_range.mpr i.isLt)
      simp only [hnvi, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hi
      have hj := List.all_eq_true.mp hi.2 j.val (List.mem_range.mpr j.isLt)
      simp only [hnvj, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hj
      have hj2 := hj.2
      rw [show (owner j.val != owner i.val) = false by rw [hoij]; simp] at hj2
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hj2
      rw [htmi, htmj]
      rcases hj2 with h12 | h3
      · rcases h12 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · have hv := List.all_eq_true.mp hV (varIdxOf t.val kj.val) (List.mem_range.mpr (varIdx_lt28 t kj))
      simp only [Bool.and_eq_true] at hv
      have hi := List.all_eq_true.mp hv.1.2 i.val (List.mem_range.mpr i.isLt)
      simp only [hnvi, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hi
      have hi2 := hi.2
      rw [show (owner i.val != varOwner (varIdxOf t.val kj.val)) = false by rw [hoij, hoj]; simp] at hi2
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hi2
      rw [htmi, htmj, Nat.and_comm]
      rcases hi2 with h12 | h3
      · rcases h12 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl h3)
    · have hv := List.all_eq_true.mp hV (varIdxOf t.val ki.val) (List.mem_range.mpr (varIdx_lt28 t ki))
      simp only [Bool.and_eq_true] at hv
      have hj := List.all_eq_true.mp hv.1.2 j.val (List.mem_range.mpr j.isLt)
      simp only [hnvj, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hj
      have hj2 := hj.2
      rw [show (owner j.val != varOwner (varIdxOf t.val ki.val)) = false by rw [← hoij, hoi]; simp] at hj2
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hj2
      rw [htmi, htmj]
      rcases hj2 with h12 | h3
      · rcases h12 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · by_cases hkeq : ki = kj
      · rw [htmi, htmj, hkeq, Nat.and_self]; exact Or.inr (Or.inl rfl)
      · have hoo : varOwner (varIdxOf t.val ki.val) = varOwner (varIdxOf t.val kj.val) := by
          rw [← hoi, ← hoj, hoij]
        have hv := List.all_eq_true.mp hV (varIdxOf t.val ki.val) (List.mem_range.mpr (varIdx_lt28 t ki))
        simp only [Bool.and_eq_true, beq_iff_eq] at hv
        rw [htmi, htmj, varPair_xor t ki kj hkeq hoo]
        exact Or.inl hv.1.1.1.2

lemma tabMask_lt : ∀ k : Fin 64, ∀ r : Fin 179, tabMask k.val r.val < 2 ^ 171 :=
  fun k r => (tabGeom_props k).1 r |>.2.2

lemma tabMask_nodup : ∀ k : Fin 64, ∀ r1 r2 : Fin 179, r1 ≠ r2 → tabMask k.val r1.val ≠ tabMask k.val r2.val :=
  fun k r1 r2 h => (tabGeom_props k).2.1 r1 r2 h

-- Two 4x8 projections W4_1, W4_2 mod P = 1000003 for ZERO-false-hit 1-erasure survival!
def W4_1 (m : Fin 4) (a : Fin 8) : ℤ :=
  match m.val, a.val with
  | 0, 0 => 1 | 0, 1 => 3 | 0, 2 => 7 | 0, 3 => 11 | 0, 4 => 13 | 0, 5 => 17 | 0, 6 => 19 | 0, _ => 23
  | 1, 0 => 2 | 1, 1 => 5 | 1, 2 => 11 | 1, 3 => 17 | 1, 4 => 23 | 1, 5 => 29 | 1, 6 => 31 | 1, _ => 37
  | 2, 0 => 3 | 2, 1 => 13 | 2, 2 => 29 | 2, 3 => 41 | 2, 4 => 53 | 2, 5 => 61 | 2, 6 => 71 | 2, _ => 83
  | _, 0 => 5 | _, 1 => 19 | _, 2 => 37 | _, 3 => 59 | _, 4 => 73 | _, 5 => 89 | _, 6 => 101 | _, _ => 107

def W4_2 (m : Fin 4) (a : Fin 8) : ℤ :=
  match m.val, a.val with
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 4 | 0, 3 => 8 | 0, 4 => 16 | 0, 5 => 32 | 0, 6 => 64 | 0, _ => 128
  | 1, 0 => 1 | 1, 1 => 5 | 1, 2 => 25 | 1, 3 => 125 | 1, 4 => 7 | 1, 5 => 35 | 1, 6 => 175 | 1, _ => 19
  | 2, 0 => 1 | 2, 1 => 7 | 2, 2 => 49 | 2, 3 => 343 | 2, 4 => 11 | 2, 5 => 77 | 2, 6 => 539 | 2, _ => 29
  | _, 0 => 1 | _, 1 => 11 | _, 2 => 121 | _, 3 => 1331 | _, 4 => 13 | _, 5 => 143 | _, 6 => 1573 | _, _ => 41

def proj4Z (W : Fin 4 → Fin 8 → ℤ) (t : ℕ) (m : Fin 4) (i : ℕ) : ℤ :=
  W m 0 * cz t 0 i + W m 1 * cz t 1 i + W m 2 * cz t 2 i + W m 3 * cz t 3 i +
  W m 4 * cz t 4 i + W m 5 * cz t 5 i + W m 6 * cz t 6 i + W m 7 * cz t 7 i

abbrev V4 := ℕ × ℕ × ℕ × ℕ

def proj4M (W : Fin 4 → Fin 8 → ℤ) (t : ℕ) (i : ℕ) : V4 :=
  (modPP (proj4Z W t 0 i), modPP (proj4Z W t 1 i), modPP (proj4Z W t 2 i), modPP (proj4Z W t 3 i))

def det2P (a b c d : ℕ) : ℕ :=
  (a * d + (1000003 - (b * c) % 1000003)) % 1000003

def rk2P (u v : V4) : Bool :=
  (det2P u.1 u.2.1 v.1 v.2.1 != 0) ||
  (det2P u.1 u.2.2.1 v.1 v.2.2.1 != 0) ||
  (det2P u.1 u.2.2.2 v.1 v.2.2.2 != 0) ||
  (det2P u.2.1 u.2.2.1 v.2.1 v.2.2.1 != 0) ||
  (det2P u.2.1 u.2.2.2 v.2.1 v.2.2.2 != 0) ||
  (det2P u.2.2.1 u.2.2.2 v.2.2.1 v.2.2.2 != 0)

def det3P (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℕ) : ℕ :=
  let m0 := det2P b1 b2 c1 c2
  let m1 := det2P b0 b2 c0 c2
  let m2 := det2P b0 b1 c0 c1
  ((a0 * m0) % 1000003 + (a2 * m2) % 1000003 + (1000003 - (a1 * m1) % 1000003)) % 1000003

def rk3P (u v w : V4) : Bool :=
  (det3P u.1 u.2.1 u.2.2.1 v.1 v.2.1 v.2.2.1 w.1 w.2.1 w.2.2.1 != 0) ||
  (det3P u.1 u.2.1 u.2.2.2 v.1 v.2.1 v.2.2.2 w.1 w.2.1 w.2.2.2 != 0) ||
  (det3P u.1 u.2.2.1 u.2.2.2 v.1 v.2.2.1 v.2.2.2 w.1 w.2.2.1 w.2.2.2 != 0) ||
  (det3P u.2.1 u.2.2.1 u.2.2.2 v.2.1 v.2.2.1 v.2.2.2 w.2.1 w.2.2.1 w.2.2.2 != 0)

def normal4P (u v w : V4) : V4 :=
  (det3P u.2.1 u.2.2.1 u.2.2.2 v.2.1 v.2.2.1 v.2.2.2 w.2.1 w.2.2.1 w.2.2.2,
   (1000003 - det3P u.1 u.2.2.1 u.2.2.2 v.1 v.2.2.1 v.2.2.2 w.1 w.2.2.1 w.2.2.2) % 1000003,
   det3P u.1 u.2.1 u.2.2.2 v.1 v.2.1 v.2.2.2 w.1 w.2.1 w.2.2.2,
   (1000003 - det3P u.1 u.2.1 u.2.2.1 v.1 v.2.1 v.2.2.1 w.1 w.2.1 w.2.2.1) % 1000003)

def dot4P (n e : V4) : ℕ :=
  (n.1 * e.1 + n.2.1 * e.2.1 + n.2.2.1 * e.2.2.1 + n.2.2.2 * e.2.2.2) % 1000003

lemma cast_det2P (a b c d : ℤ) :
    ((det2P (modPP a) (modPP b) (modPP c) (modPP d) : ℕ) : ZMod 1000003) =
    ((a * d - b * c : ℤ) : ZMod 1000003) := by
  unfold det2P
  have hle : modPP b * modPP c % 1000003 ≤ 1000003 := Nat.le_of_lt (Nat.mod_lt _ (by omega))
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle, ZMod.natCast_self,
      zero_sub, ZMod.natCast_mod, Nat.cast_mul, cast_modPP, cast_modPP, cast_modPP, cast_modPP]
  push_cast; ring

lemma cast_det3P (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℤ) :
    ((det3P (modPP a0) (modPP a1) (modPP a2) (modPP b0) (modPP b1) (modPP b2)
      (modPP c0) (modPP c1) (modPP c2) : ℕ) : ZMod 1000003) =
    ((a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0) : ℤ) : ZMod 1000003) := by
  unfold det3P
  have hle : (modPP a1 * det2P (modPP b0) (modPP b2) (modPP c0) (modPP c2)) % 1000003 ≤ 1000003 :=
    Nat.le_of_lt (Nat.mod_lt _ (by omega))
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
      Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_mod,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, cast_modPP, cast_modPP, cast_modPP,
      cast_det2P, cast_det2P, cast_det2P]
  push_cast; ring

lemma det2P_nz {a b c d : ℤ} (h : det2P (modPP a) (modPP b) (modPP c) (modPP d) ≠ 0) :
    a * d - b * c ≠ 0 := by
  apply int_ne_zero_of_zmodPP
  rw [← cast_det2P]
  have hlt : det2P (modPP a) (modPP b) (modPP c) (modPP d) < 1000003 := Nat.mod_lt _ (by omega)
  exact nat_modPP_ne_zero (by rw [Nat.mod_eq_of_lt hlt]; exact h)

lemma det3P_nz {a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℤ}
    (h : det3P (modPP a0) (modPP a1) (modPP a2) (modPP b0) (modPP b1) (modPP b2)
      (modPP c0) (modPP c1) (modPP c2) ≠ 0) :
    a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0) ≠ 0 := by
  apply int_ne_zero_of_zmodPP
  rw [← cast_det3P]
  have hlt : det3P (modPP a0) (modPP a1) (modPP a2) (modPP b0) (modPP b1) (modPP b2)
      (modPP c0) (modPP c1) (modPP c2) < 1000003 := Nat.mod_lt _ (by omega)
  exact nat_modPP_ne_zero (by rw [Nat.mod_eq_of_lt hlt]; exact h)

lemma det4P_nz {a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 e0 e1 e2 e3 : ℤ}
    (h : dot4P (normal4P (modPP a0, modPP a1, modPP a2, modPP a3)
      (modPP b0, modPP b1, modPP b2, modPP b3)
      (modPP c0, modPP c1, modPP c2, modPP c3))
      (modPP e0, modPP e1, modPP e2, modPP e3) ≠ 0) :
    e0 * (a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)) -
    e1 * (a0 * (b2 * c3 - b3 * c2) - a2 * (b0 * c3 - b3 * c0) + a3 * (b0 * c2 - b2 * c0)) +
    e2 * (a0 * (b1 * c3 - b3 * c1) - a1 * (b0 * c3 - b3 * c0) + a3 * (b0 * c1 - b1 * c0)) -
    e3 * (a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)) ≠ 0 := by
  apply int_ne_zero_of_zmodPP
  have h1 := nat_modPP_ne_zero (m :=
    (normal4P (modPP a0, modPP a1, modPP a2, modPP a3) (modPP b0, modPP b1, modPP b2, modPP b3)
      (modPP c0, modPP c1, modPP c2, modPP c3)).1 * modPP e0 +
    (normal4P (modPP a0, modPP a1, modPP a2, modPP a3) (modPP b0, modPP b1, modPP b2, modPP b3)
      (modPP c0, modPP c1, modPP c2, modPP c3)).2.1 * modPP e1 +
    (normal4P (modPP a0, modPP a1, modPP a2, modPP a3) (modPP b0, modPP b1, modPP b2, modPP b3)
      (modPP c0, modPP c1, modPP c2, modPP c3)).2.2.1 * modPP e2 +
    (normal4P (modPP a0, modPP a1, modPP a2, modPP a3) (modPP b0, modPP b1, modPP b2, modPP b3)
      (modPP c0, modPP c1, modPP c2, modPP c3)).2.2.2 * modPP e3) h
  intro h0; apply h1
  have hsub1 : det3P (modPP a0) (modPP a2) (modPP a3) (modPP b0) (modPP b2) (modPP b3)
      (modPP c0) (modPP c2) (modPP c3) ≤ 1000003 := Nat.le_of_lt (Nat.mod_lt _ (by omega))
  have hsub3 : det3P (modPP a0) (modPP a1) (modPP a2) (modPP b0) (modPP b1) (modPP b2)
      (modPP c0) (modPP c1) (modPP c2) ≤ 1000003 := Nat.le_of_lt (Nat.mod_lt _ (by omega))
  dsimp only [normal4P]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_sub hsub1, Nat.cast_sub hsub3,
      ZMod.natCast_self, zero_sub, zero_sub,
      cast_det3P, cast_det3P, cast_det3P, cast_det3P,
      cast_modPP, cast_modPP, cast_modPP, cast_modPP]
  push_cast at h0 ⊢
  linear_combination h0

lemma proj4_annihilate (W : Fin 4 → Fin 8 → ℤ) (i0 : Fin 2) (i1 : Fin 8) (i2 : Fin 4)
    (d : ℕ → ℝ) (m : Fin 4) :
    let t := i0.val * 32 + i1.val * 4 + i2.val
    let z := tableOf i0 i1 i2
    (∑ i ∈ I, (proj4Z W t m i : ℝ) * linOf (tabOf z i) d) = 0 := by
  intro t z
  have hsum : ∀ i, proj4Z W t m i = ∑ a : Fin 8, W m a * cz t a i := fun i => by
    simp only [proj4Z, Fin.sum_univ_eight]
  simp_rw [hsum]
  simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, cz_annihilate i0 i1 i2 d a, mul_zero]

lemma indep2_proj4 {W : Fin 4 → Fin 8 → ℤ} {t a e : ℕ} {x u : ℝ}
    (hrk : rk2P (proj4M W t a) (proj4M W t e) = true)
    (heq : ∀ m : Fin 4, (proj4Z W t m a : ℝ) * x + (proj4Z W t m e : ℝ) * u = 0) :
    x = 0 := by
  simp only [rk2P, proj4M, Bool.or_eq_true, bne_iff_ne, ne_eq] at hrk
  rcases hrk with (((((h | h) | h) | h) | h) | h)
  · exact (indep2_int (det2P_nz h) (heq 0) (heq 1)).1
  · exact (indep2_int (det2P_nz h) (heq 0) (heq 2)).1
  · exact (indep2_int (det2P_nz h) (heq 0) (heq 3)).1
  · exact (indep2_int (det2P_nz h) (heq 1) (heq 2)).1
  · exact (indep2_int (det2P_nz h) (heq 1) (heq 3)).1
  · exact (indep2_int (det2P_nz h) (heq 2) (heq 3)).1

lemma indep3_proj4 {W : Fin 4 → Fin 8 → ℤ} {t a b e : ℕ} {x y u : ℝ}
    (hrk : rk3P (proj4M W t a) (proj4M W t b) (proj4M W t e) = true)
    (heq : ∀ m : Fin 4, (proj4Z W t m a : ℝ) * x + (proj4Z W t m b : ℝ) * y + (proj4Z W t m e : ℝ) * u = 0) :
    x = 0 := by
  simp only [rk3P, proj4M, Bool.or_eq_true, bne_iff_ne, ne_eq] at hrk
  rcases hrk with (((h | h) | h) | h)
  · exact (indep3_int (det3P_nz h) (heq 0) (heq 1) (heq 2)).1
  · exact (indep3_int (det3P_nz h) (heq 0) (heq 1) (heq 3)).1
  · exact (indep3_int (det3P_nz h) (heq 0) (heq 2) (heq 3)).1
  · exact (indep3_int (det3P_nz h) (heq 1) (heq 2) (heq 3)).1

lemma indep4_proj4 {W : Fin 4 → Fin 8 → ℤ} {t a b c e : ℕ} {x y z u : ℝ}
    (hd : dot4P (normal4P (proj4M W t a) (proj4M W t b) (proj4M W t c)) (proj4M W t e) ≠ 0)
    (heq : ∀ m : Fin 4, (proj4Z W t m a : ℝ) * x + (proj4Z W t m b : ℝ) * y +
      (proj4Z W t m c : ℝ) * z + (proj4Z W t m e : ℝ) * u = 0) :
    x = 0 :=
  indep4_first_int (det4P_nz hd) (heq 0) (heq 1) (heq 2) (heq 3)

-- Fast table 1-erasure survival verifier (ZERO List.getD inside loops!)
abbrev RowInfo := ℕ × ℕ × ℕ × V4 × V4

def mkRowInfo (t i : ℕ) : RowInfo :=
  (i, tabMask t i, owner i, proj4M W4_1 t i, proj4M W4_2 t i)

def checkSurvTable (t : ℕ) (skip : List ℕ) : Bool :=
  let allR := (List.range 179).map (mkRowInfo t)
  let es := allR.filter fun r => !skip.contains r.1
  (allR.all fun ra =>
    es.all fun re => re.1 == ra.1 || rk2P ra.2.2.2.1 re.2.2.2.1 || rk2P ra.2.2.2.2 re.2.2.2.2) &&
  (allR.all fun ra =>
    let adj := allR.filter fun rb =>
      ra.1 < rb.1 && rb.2.2.1 != ra.2.2.1 && ((ra.2.1 &&& rb.2.1) != 0)
    adj.all fun rb =>
      (es.all fun re => re.1 == ra.1 || re.1 == rb.1 ||
        rk3P ra.2.2.2.1 rb.2.2.2.1 re.2.2.2.1 || rk3P ra.2.2.2.2 rb.2.2.2.2 re.2.2.2.2) &&
      adj.all fun rc =>
        if rc.1 ≤ rb.1 || rc.2.2.1 == rb.2.2.1 || ((rb.2.1 &&& rc.2.1) == 0) then true
        else
          let n1 := normal4P ra.2.2.2.1 rb.2.2.2.1 rc.2.2.2.1
          es.all fun re =>
            if re.1 == ra.1 || re.1 == rb.1 || re.1 == rc.1 then true
            else if dot4P n1 re.2.2.2.1 != 0 then true
            else dot4P (normal4P ra.2.2.2.2 rb.2.2.2.2 rc.2.2.2.2) re.2.2.2.2 != 0)

set_option maxHeartbeats 1600000 in
lemma survives_of_checkSurv (t : Fin 64) (skip : List ℕ)
    (hchk : checkSurvTable t.val skip = true) :
    ∀ e ∈ I, e ∉ skip → survivesP (tableOfIdx t) e := by
  classical
  intro e heI he_ns w v hw hv hsq
  let i0 : Fin 2 := ⟨t.val / 32, by omega⟩
  let i1 : Fin 8 := ⟨(t.val / 4) % 8, by omega⟩
  let i2 : Fin 4 := ⟨t.val % 4, by omega⟩
  have ht_eq : i0.val * 32 + i1.val * 4 + i2.val = t.val := by dsimp only [i0, i1, i2]; omega
  have htab_eq : tableOfIdx t = tableOf i0 i1 i2 := rfl
  rw [htab_eq] at hsq
  have heI' : e < 179 := Finset.mem_range.mp heI
  let m : ℕ → ℝ := fun x => w x + v x
  let d : ℕ → ℝ := fun x => w x - v x
  let F : Finset ℕ := (I.erase e).filter fun i => linOf (tabOf (tableOf i0 i1 i2) i) d ≠ 0
  have hm_pos : ∀ x ∈ D, 0 < m x := fun x hx => add_pos (hw x hx) (hv x hx)
  have hlin_sub : ∀ i, linOf (tabOf (tableOf i0 i1 i2) i) d =
      linOf (tabOf (tableOf i0 i1 i2) i) w - linOf (tabOf (tableOf i0 i1 i2) i) v := by
    intro i; simp only [linOf, d, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> ring
  have hlin_add : ∀ i, linOf (tabOf (tableOf i0 i1 i2) i) m =
      linOf (tabOf (tableOf i0 i1 i2) i) w + linOf (tabOf (tableOf i0 i1 i2) i) v := by
    intro i; simp only [linOf, m, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> ring
  have hHalf : ∀ i ∈ F, 2 * ∑ x ∈ tabOf (tableOf i0 i1 i2) i, m x = ∑ x ∈ D, m x := by
    intro i hi
    obtain ⟨hi_er, hdnz⟩ := Finset.mem_filter.mp hi
    have hsqi := sq_eq_sq_iff_eq_or_eq_neg.mp (hsq i hi_er)
    have hadd0 : linOf (tabOf (tableOf i0 i1 i2) i) m = 0 := by
      rw [hlin_add]
      rcases hsqi with h1 | h1
      · exfalso; exact hdnz (by rw [hlin_sub, h1, sub_self])
      · linarith
    have he' (x : ℕ) : (if x ∈ tabOf (tableOf i0 i1 i2) i then -m x else m x) =
        m x - 2 * (if x ∈ tabOf (tableOf i0 i1 i2) i then m x else 0) := by split_ifs <;> ring
    rw [linOf] at hadd0
    simp_rw [he'] at hadd0
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr (tabOf_sub_D i0 i1 i2)] at hadd0
    linarith
  have hgeom := tabGeom_props t
  have hget_m : ∀ k, k < 179 → (((List.range 179).map (tabMask t.val)).getD k 0) = tabMask t.val k := by
    intro k hk; rw [List.getD_eq_getElem _ _ (by simp [hk])]; simp
  have htab_m : ∀ {i x : ℕ}, i < 179 → x < 171 →
      ((tabMask t.val i).testBit x = true ↔ x ∈ tabOf (tableOf i0 i1 i2) i) := by
    intro i x hi hx; have := tabMask_iff i0 i1 i2 hi hx; rwa [ht_eq] at this
  have hF_touch : ∀ a ∈ F, ∀ b ∈ F, a ≠ b →
      owner a ≠ owner b ∧ (tabMask t.val a &&& tabMask t.val b) ≠ 0 := by
    intro a ha b hb hab
    have haI : a < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).2
    have hbI : b < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).2
    have hRa := tabOf_sub_D i0 i1 i2 (i := a)
    have hRb := tabOf_sub_D i0 i1 i2 (i := b)
    have hHa := hHalf a ha
    have hHb := hHalf b hb
    have hcard_le26 : ∀ r, r < 179 → (tabOf (tableOf i0 i1 i2) r).card ≤ 26 := by
      intro r hrI
      have hcard_eq : (tabOf (tableOf i0 i1 i2) r).card =
          (List.range 171).countP fun x => (tabMask t.val r).testBit x := by
        have h1 : tabOf (tableOf i0 i1 i2) r =
            ((List.range 171).filter fun x => (tabMask t.val r).testBit x).toFinset := by
          ext x; simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
          constructor
          · intro hx; have hx' := Finset.mem_range.mp (tabOf_sub_D i0 i1 i2 hx); exact ⟨hx', (htab_m hrI hx').mpr hx⟩
          · rintro ⟨hx', hb'⟩; exact (htab_m hrI hx').mp hb'
        rw [h1, List.toFinset_card_of_nodup (List.nodup_range.filter _), List.countP_eq_length_filter]
      rw [hcard_eq]; exact (hgeom.1 ⟨r, hrI⟩).2.1
    have hnot_disj : ¬ Disjoint (tabOf (tableOf i0 i1 i2) a) (tabOf (tableOf i0 i1 i2) b) := by
      intro hd
      have hunion_lt : (tabOf (tableOf i0 i1 i2) a ∪ tabOf (tableOf i0 i1 i2) b).card < D.card := by
        have := Finset.card_union_le (tabOf (tableOf i0 i1 i2) a) (tabOf (tableOf i0 i1 i2) b)
        have := hcard_le26 a haI; have := hcard_le26 b hbI; rw [D, Finset.card_range]; omega
      have hne_sdiff : (D \ (tabOf (tableOf i0 i1 i2) a ∪ tabOf (tableOf i0 i1 i2) b)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
      obtain ⟨z0, hz0⟩ := hne_sdiff
      have hs0 : ∑ x ∈ D \ (tabOf (tableOf i0 i1 i2) a ∪ tabOf (tableOf i0 i1 i2) b), m x = 0 := by
        have hsum_u := Finset.sum_sdiff (Finset.union_subset hRa hRb) (f := m)
        rw [Finset.sum_union hd] at hsum_u; linarith
      have hpos_sum := Finset.sum_pos (fun x hx => hm_pos x (Finset.mem_sdiff.mp hx).1) ⟨z0, hz0⟩
      linarith
    have hbit_nz : (tabMask t.val a &&& tabMask t.val b) ≠ 0 := by
      obtain ⟨x, hxa, hxb⟩ := Finset.not_disjoint_iff.mp hnot_disj
      have hx' : x < 171 := Finset.mem_range.mp (hRa hxa)
      intro h0
      have hbit : (tabMask t.val a &&& tabMask t.val b).testBit x = true := by
        rw [Nat.testBit_and, (htab_m haI hx').mpr hxa, (htab_m hbI hx').mpr hxb]; rfl
      rw [h0] at hbit; simp at hbit
    have hnot_sub : ∀ {u v : ℕ}, u ∈ F → v ∈ F → u ≠ v →
        ¬ (tabOf (tableOf i0 i1 i2) u ⊆ tabOf (tableOf i0 i1 i2) v) := by
      intro u v hu hv huv hsub
      have hHu := hHalf u hu; have hHv := hHalf v hv
      have hRv := tabOf_sub_D i0 i1 i2 (i := v)
      have hs0 : ∑ x ∈ tabOf (tableOf i0 i1 i2) v \ tabOf (tableOf i0 i1 i2) u, m x = 0 := by
        have := Finset.sum_sdiff hsub (f := m); linarith
      have hemp : tabOf (tableOf i0 i1 i2) v \ tabOf (tableOf i0 i1 i2) u = ∅ := by
        by_contra hne'
        obtain ⟨z0, hz0⟩ := Finset.nonempty_iff_ne_empty.mpr hne'
        have := Finset.sum_pos (fun x hx => hm_pos x (hRv (Finset.mem_sdiff.mp hx).1)) ⟨z0, hz0⟩; linarith
      have heq_set := Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      have huI : u < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).2
      have hvI : v < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).2
      have hmask_eq : tabMask t.val u = tabMask t.val v := by
        apply Nat.eq_of_testBit_eq; intro x
        by_cases hx : x < 171
        · rw [Bool.eq_iff_iff, htab_m huI hx, htab_m hvI hx, heq_set]
        · have hle : 2 ^ 171 ≤ 2 ^ x := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (tabMask_lt t ⟨u, huI⟩) hle),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (tabMask_lt t ⟨v, hvI⟩) hle)]
      exact tabMask_nodup t ⟨u, huI⟩ ⟨v, hvI⟩ (fun h => huv (congrArg Fin.val h)) hmask_eq
    refine ⟨?_, hbit_nz⟩
    intro hpar_eq
    rcases hgeom.2.2 ⟨a, haI⟩ ⟨b, hbI⟩ hpar_eq with h0 | hsub_a | hsub_b
    · exact hbit_nz h0
    · apply hnot_sub ha hb hab; intro x hxa
      have hx' := Finset.mem_range.mp (hRa hxa)
      have hband : (tabMask t.val a &&& tabMask t.val b).testBit x = true := by rw [hsub_a]; exact (htab_m haI hx').mpr hxa
      rw [Nat.testBit_and, Bool.and_eq_true] at hband; exact (htab_m hbI hx').mp hband.2
    · apply hnot_sub hb ha hab.symm; intro x hxb
      have hx' := Finset.mem_range.mp (hRb hxb)
      have hband : (tabMask t.val a &&& tabMask t.val b).testBit x = true := by rw [hsub_b]; exact (htab_m hbI hx').mpr hxb
      rw [Nat.testBit_and, Bool.and_eq_true] at hband; exact (htab_m haI hx').mp hband.1
  have hpar_touch : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → parTouch (owner a) (owner b) = true := by
    intro a ha b hb hab
    obtain ⟨hne_p, hnz⟩ := hF_touch a ha b hb hab
    have haI : a < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).2
    have hbI : b < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).2
    have hga := (hgeom.1 ⟨a, haI⟩).1
    have hgb := (hgeom.1 ⟨b, hbI⟩).1
    have hpar_nz : (om (owner a) &&& om (owner b)) ≠ 0 := by
      intro h0; apply hnz; apply Nat.eq_of_testBit_eq; intro x; rw [Nat.zero_testBit]
      by_contra h1
      have htrue := Bool.eq_true_of_not_eq_false h1
      rw [Nat.testBit_and, Bool.and_eq_true] at htrue
      have hp1 : (om (owner a)).testBit x = true := by
        have := congrArg (fun n : ℕ => n.testBit x) hga; rw [Nat.testBit_and, htrue.1, Bool.true_and] at this; exact this
      have hp2 : (om (owner b)).testBit x = true := by
        have := congrArg (fun n : ℕ => n.testBit x) hgb; rw [Nat.testBit_and, htrue.2, Bool.true_and] at this; exact this
      have := congrArg (fun n : ℕ => n.testBit x) h0; rw [Nat.testBit_and, hp1, hp2] at this; simp at this
    simp [parTouch, hne_p, hpar_nz]
  have hF_le3 : F.card ≤ 3 := by
    by_contra hbig; push Not at hbig
    obtain ⟨a, b, c, r, ha, hb, hc, hr, ab, ac, ar, bc, br, cr⟩ := Finset.three_lt_card_iff.mp hbig
    have haI : a < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).2
    have hbI : b < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).2
    have hcI : c < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hc).1).2
    have hrI : r < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).2
    exact noFour_par ⟨owner a, owner_lt ⟨a, haI⟩⟩ ⟨owner b, owner_lt ⟨b, hbI⟩⟩
      ⟨owner c, owner_lt ⟨c, hcI⟩⟩ ⟨owner r, owner_lt ⟨r, hrI⟩⟩
      (hpar_touch a ha b hb ab) (hpar_touch a ha c hc ac) (hpar_touch a ha r hr ar)
      (hpar_touch b hb c hc bc) (hpar_touch b hb r hr br) (hpar_touch c hc r hr cr)
  -- Show F = ∅!
  have hF_empty : F = ∅ := by
    by_contra hneF
    have hcard_cases : F.card = 1 ∨ F.card = 2 ∨ F.card = 3 := by
      have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hneF); omega
    have hsumFe : ∀ (W : Fin 4 → Fin 8 → ℤ) (m : Fin 4),
        (∑ i ∈ insert e F, (proj4Z W t.val m i : ℝ) * linOf (tabOf (tableOf i0 i1 i2) i) d) = 0 := by
      intro W m
      have hsub : insert e F ⊆ I := Finset.insert_subset heI ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
      rw [Finset.sum_subset hsub]
      · have h := proj4_annihilate W i0 i1 i2 d m; rwa [ht_eq] at h
      · intro i hi hni
        have hne_e : i ≠ e := fun h => hni (by rw [h]; exact Finset.mem_insert_self e F)
        have h0 : linOf (tabOf (tableOf i0 i1 i2) i) d = 0 := by
          by_contra hnz'; exact hni (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne_e, hi⟩, hnz'⟩))
        rw [h0, mul_zero]
    dsimp only [checkSurvTable] at hchk
    obtain ⟨hchk1, hchk2⟩ := Bool.and_eq_true_iff.mp hchk
    have hmem_all : ∀ k, k < 179 → mkRowInfo t.val k ∈ (List.range 179).map (mkRowInfo t.val) :=
      fun k hk => List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
    have he_in_es : mkRowInfo t.val e ∈ ((List.range 179).map (mkRowInfo t.val)).filter fun r => !skip.contains r.1 := by
      rw [List.mem_filter]
      exact ⟨hmem_all e heI', by simp [mkRowInfo, he_ns]⟩
    rcases hcard_cases with h1 | h2 | h3
    · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
      have haF : a ∈ F := by rw [ha_eq]; simp
      have ha_ne : a ≠ e := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).1
      have haI : a < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).2
      have hc := List.all_eq_true.mp (List.all_eq_true.mp hchk1 (mkRowInfo t.val a) (hmem_all a haI)) (mkRowInfo t.val e) he_in_es
      dsimp only [mkRowInfo] at hc
      rw [beq_false_of_ne ha_ne.symm] at hc
      simp only [Bool.false_or, Bool.or_eq_true] at hc
      have heq2 : ∀ (W : Fin 4 → Fin 8 → ℤ) (m : Fin 4),
          (proj4Z W t.val m a : ℝ) * linOf (tabOf (tableOf i0 i1 i2) a) d +
          (proj4Z W t.val m e : ℝ) * linOf (tabOf (tableOf i0 i1 i2) e) d = 0 := by
        intro W m
        have h := hsumFe W m
        rw [ha_eq, Finset.sum_pair ha_ne.symm] at h; linarith
      rcases hc with hr1 | hr2
      · exact (Finset.mem_filter.mp haF).2 (indep2_proj4 hr1 (heq2 W4_1))
      · exact (Finset.mem_filter.mp haF).2 (indep2_proj4 hr2 (heq2 W4_2))
    · obtain ⟨a0, b0, hab0, hF2⟩ := Finset.card_eq_two.mp h2
      obtain ⟨a, b, hab, hFeq⟩ : ∃ a b, a < b ∧ F = {a, b} := by
        rcases lt_or_gt_of_ne hab0 with hlt | hlt
        · exact ⟨a0, b0, hlt, hF2⟩
        · exact ⟨b0, a0, hlt, by rw [hF2, Finset.pair_comm]⟩
      have haF : a ∈ F := by rw [hFeq]; simp
      have hbF : b ∈ F := by rw [hFeq]; simp
      have ha_ne : a ≠ e := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).1
      have hb_ne : b ≠ e := (Finset.mem_erase.mp (Finset.mem_filter.mp hbF).1).1
      have haI : a < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).2
      have hbI : b < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hbF).1).2
      obtain ⟨hne_p, hnz_m⟩ := hF_touch a haF b hbF (by omega)
      have hb_adj : mkRowInfo t.val b ∈ ((List.range 179).map (mkRowInfo t.val)).filter fun rb =>
          (mkRowInfo t.val a).1 < rb.1 && rb.2.2.1 != (mkRowInfo t.val a).2.2.1 &&
            (((mkRowInfo t.val a).2.1 &&& rb.2.1) != 0) := by
        rw [List.mem_filter]
        exact ⟨hmem_all b hbI, by simp [mkRowInfo, hab, hne_p.symm, hnz_m]⟩
      have hcb := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk2 (mkRowInfo t.val a) (hmem_all a haI)) (mkRowInfo t.val b) hb_adj)).1
      have hce := List.all_eq_true.mp hcb (mkRowInfo t.val e) he_in_es
      dsimp only [mkRowInfo] at hce
      rw [beq_false_of_ne ha_ne.symm, beq_false_of_ne hb_ne.symm] at hce
      simp only [Bool.false_or, Bool.or_eq_true] at hce
      have heq3 : ∀ (W : Fin 4 → Fin 8 → ℤ) (m : Fin 4),
          (proj4Z W t.val m a : ℝ) * linOf (tabOf (tableOf i0 i1 i2) a) d +
          (proj4Z W t.val m b : ℝ) * linOf (tabOf (tableOf i0 i1 i2) b) d +
          (proj4Z W t.val m e : ℝ) * linOf (tabOf (tableOf i0 i1 i2) e) d = 0 := by
        intro W m
        have h := hsumFe W m
        rw [hFeq, Finset.sum_insert (by simp [ha_ne.symm, hb_ne.symm]), Finset.sum_pair (by omega)] at h
        linarith
      rcases hce with hr1 | hr2
      · exact (Finset.mem_filter.mp haF).2 (indep3_proj4 hr1 (heq3 W4_1))
      · exact (Finset.mem_filter.mp haF).2 (indep3_proj4 hr2 (heq3 W4_2))
    · let f := F.orderEmbOfFin h3
      let a := f ⟨0, by omega⟩; let b := f ⟨1, by omega⟩; let c := f ⟨2, by omega⟩
      have hab : a < b := f.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hbc : b < c := f.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have haF : a ∈ F := F.orderEmbOfFin_mem h3 ⟨0, by omega⟩
      have hbF : b ∈ F := F.orderEmbOfFin_mem h3 ⟨1, by omega⟩
      have hcF : c ∈ F := F.orderEmbOfFin_mem h3 ⟨2, by omega⟩
      have hFeq : F = {a, b, c} := by
        refine Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)
        · simp [Finset.insert_subset_iff, haF, hbF, hcF]
        · rw [h3, Finset.card_eq_three.mpr ⟨a, b, c, by omega, by omega, by omega, rfl⟩]
      have ha_ne : a ≠ e := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).1
      have hb_ne : b ≠ e := (Finset.mem_erase.mp (Finset.mem_filter.mp hbF).1).1
      have hc_ne : c ≠ e := (Finset.mem_erase.mp (Finset.mem_filter.mp hcF).1).1
      have haI : a < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).2
      have hbI : b < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hbF).1).2
      have hcI : c < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hcF).1).2
      obtain ⟨hp_ab, hm_ab⟩ := hF_touch a haF b hbF (by omega)
      obtain ⟨hp_ac, hm_ac⟩ := hF_touch a haF c hcF (by omega)
      obtain ⟨hp_bc, hm_bc⟩ := hF_touch b hbF c hcF (by omega)
      have hmk_adj : ∀ x, a < x → x < 179 → owner a ≠ owner x → (tabMask t.val a &&& tabMask t.val x) ≠ 0 →
          mkRowInfo t.val x ∈ ((List.range 179).map (mkRowInfo t.val)).filter fun rb =>
            (mkRowInfo t.val a).1 < rb.1 && rb.2.2.1 != (mkRowInfo t.val a).2.2.1 &&
              (((mkRowInfo t.val a).2.1 &&& rb.2.1) != 0) := by
        intro x hax hxI hpx hmx
        rw [List.mem_filter]
        exact ⟨hmem_all x hxI, by simp [mkRowInfo, hax, hpx.symm, hmx]⟩
      have hb_adj := hmk_adj b hab hbI hp_ab hm_ab
      have hc_adj := hmk_adj c (hab.trans hbc) hcI hp_ac hm_ac
      have hcb := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk2 (mkRowInfo t.val a) (hmem_all a haI)) (mkRowInfo t.val b) hb_adj)).2
      have hcc := List.all_eq_true.mp hcb (mkRowInfo t.val c) hc_adj
      simp only [mkRowInfo, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
        show ¬ c ≤ b by omega, hp_bc.symm, hm_bc, or_self, ↓reduceIte] at hcc
      have hce := List.all_eq_true.mp hcc (mkRowInfo t.val e) he_in_es
      simp only [mkRowInfo, Bool.or_eq_true, beq_iff_eq, ha_ne.symm, hb_ne.symm, hc_ne.symm,
        or_self, ↓reduceIte] at hce
      have heq4 : ∀ (W : Fin 4 → Fin 8 → ℤ) (m : Fin 4),
          (proj4Z W t.val m a : ℝ) * linOf (tabOf (tableOf i0 i1 i2) a) d +
          (proj4Z W t.val m b : ℝ) * linOf (tabOf (tableOf i0 i1 i2) b) d +
          (proj4Z W t.val m c : ℝ) * linOf (tabOf (tableOf i0 i1 i2) c) d +
          (proj4Z W t.val m e : ℝ) * linOf (tabOf (tableOf i0 i1 i2) e) d = 0 := by
        intro W m
        have h := hsumFe W m
        rw [hFeq, Finset.sum_insert (by simp [ha_ne.symm, hb_ne.symm, hc_ne.symm]),
            Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)] at h
        linarith
      by_cases hd1 : dot4P (normal4P (proj4M W4_1 t.val a) (proj4M W4_1 t.val b) (proj4M W4_1 t.val c)) (proj4M W4_1 t.val e) ≠ 0
      · exact (Finset.mem_filter.mp haF).2 (indep4_proj4 hd1 (heq4 W4_1))
      · push Not at hd1
        simp only [hd1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hce
        exact (Finset.mem_filter.mp haF).2 (indep4_proj4 hce (heq4 W4_2))
  -- Since F = ∅, linOf (tab i) d = 0 for all i ∈ I.erase e, so rankOK forces d = 0!
  have hall0 : ∀ i ∈ I.erase e, linOf (tabOf (tableOf i0 i1 i2) i) d = 0 := by
    intro i hi
    by_contra hnz
    have hmem : i ∈ F := Finset.mem_filter.mpr ⟨hi, hnz⟩
    rw [hF_empty] at hmem; exact Finset.notMem_empty i hmem
  have hd0 := rankOK_of_tq i0 i1 i2 e heI d hall0
  exact fun x hx => sub_eq_zero.mp (hd0 x hx)

end OA05Proof
