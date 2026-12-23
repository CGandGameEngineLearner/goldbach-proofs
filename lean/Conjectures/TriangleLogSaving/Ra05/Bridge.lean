import Conjectures.TriangleLogSaving.Ra05.Soundness


namespace Ra05Bridge

open Finset PhaseRows JR11Code JG11 Conjectures.TriangleLogSaving.Rg01Aux Ra05Aux Ra05Graph Ra05Data
open scoped Classical

abbrev ProdPerm :=
  Equiv.Perm (Fin 48) × Equiv.Perm (Fin 43) × Equiv.Perm (Fin 43) × Equiv.Perm (Fin 37)

def G0 : Fin 48 → Fin 48 → Bool := gFn gMasks0 48
def G1 : Fin 43 → Fin 43 → Bool := gFn gMasks1 43
def G2 : Fin 43 → Fin 43 → Bool := gFn gMasks2 43
def G3 : Fin 37 → Fin 37 → Bool := gFn gMasks3 37

lemma cert0 :
    (∀ i, G0 i i = false) ∧ (∀ i j, G0 i j = G0 j i) ∧ 0 < dmax0 ∧
    ∀ r (hr : r ≤ 13) (hr3 : 3 * r ≤ 48), (canonGoodPerms G0 r hr3).card * dmax0 ≤ snum0.getD r 0 * (48 : ℕ).factorial :=
  class_cert_sound cert_core_ok.1 cert_dd_ok.1

lemma cert1 :
    (∀ i, G1 i i = false) ∧ (∀ i j, G1 i j = G1 j i) ∧ 0 < dmax1 ∧
    ∀ r (hr : r ≤ 8) (hr3 : 3 * r ≤ 43), (canonGoodPerms G1 r hr3).card * dmax1 ≤ snum1.getD r 0 * (43 : ℕ).factorial :=
  class_cert_sound cert_core_ok.2.1 cert_dd_ok.2.1

lemma cert2 :
    (∀ i, G2 i i = false) ∧ (∀ i j, G2 i j = G2 j i) ∧ 0 < dmax2 ∧
    ∀ r (hr : r ≤ 8) (hr3 : 3 * r ≤ 43), (canonGoodPerms G2 r hr3).card * dmax2 ≤ snum2.getD r 0 * (43 : ℕ).factorial :=
  class_cert_sound cert_core_ok.2.2.1 cert_dd_ok.2.2.1

lemma cert3 :
    (∀ i, G3 i i = false) ∧ (∀ i j, G3 i j = G3 j i) ∧ 0 < dmax3 ∧
    ∀ r (hr : r ≤ 8) (hr3 : 3 * r ≤ 37), (canonGoodPerms G3 r hr3).card * dmax3 ≤ snum3.getD r 0 * (37 : ℕ).factorial :=
  class_cert_sound cert_core_ok.2.2.2.1 cert_dd_ok.2.2.2

lemma cls_data_props :
    (∀ c < 4, ∀ i < clsLenOf c,
      (clsListOf c).getD i 0 < 171 ∧ Ra05Aux.code ((clsListOf c).getD i 0) = c ∧
      posOfList.getD ((clsListOf c).getD i 0) 0 = i) ∧
    (∀ x < 171, Ra05Aux.code x < 4 ∧ posOfList.getD x 0 < clsLenOf (Ra05Aux.code x) ∧
      (clsListOf (Ra05Aux.code x)).getD (posOfList.getD x 0) 0 = x) := by
  have h := cert_core_ok.2.2.2.2.1
  simp only [chkClassData, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨fun c hc i hi => ?_, fun x hx => ?_⟩
  · have h1 := allFinAux_sound h.1.2 c hc
    have h2 := allFinAux_sound h1 i hi
    simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h2
    exact ⟨h2.1.1, h2.1.2, h2.2⟩
  · have h1 := allFinAux_sound h.2 x hx
    simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩

lemma pos_cls0 (i : Fin 48) : posOfList.getD (clsList0.getD i.1 0) 0 = i.1 :=
  (cls_data_props.1 0 (by omega) i.1 i.2).2.2
lemma pos_cls1 (i : Fin 43) : posOfList.getD (clsList1.getD i.1 0) 0 = i.1 :=
  (cls_data_props.1 1 (by omega) i.1 i.2).2.2
lemma pos_cls2 (i : Fin 43) : posOfList.getD (clsList2.getD i.1 0) 0 = i.1 :=
  (cls_data_props.1 2 (by omega) i.1 i.2).2.2
lemma pos_cls3 (i : Fin 37) : posOfList.getD (clsList3.getD i.1 0) 0 = i.1 :=
  (cls_data_props.1 3 (by omega) i.1 i.2).2.2

def chX (idx : Fin 40) : ℕ := (cherriesData.getD idx.1 (0, 0, 0, 0, 0)).1
def chL1 (idx : Fin 40) : ℕ := (cherriesData.getD idx.1 (0, 0, 0, 0, 0)).2.1
def chL2 (idx : Fin 40) : ℕ := (cherriesData.getD idx.1 (0, 0, 0, 0, 0)).2.2.1
def chR1 (idx : Fin 40) : ℕ := (cherriesData.getD idx.1 (0, 0, 0, 0, 0)).2.2.2.1
def chR2 (idx : Fin 40) : ℕ := (cherriesData.getD idx.1 (0, 0, 0, 0, 0)).2.2.2.2

lemma row_eq_pair_of_chkPairMask {r x y : ℕ} (hr : r < 175) (hx : x < 171) (hy : y < 171)
    (h : chkPairMask (rowBits.getD r 0) x y = true) :
    row r = {x, y} := by
  rw [row_eq_rowBits hr]
  ext z
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hzD, hbit⟩
    have h1 := allFinAux_sound h z (mem_range.mp hzD)
    rw [hbit] at h1
    simpa [Bool.or_eq_true, beq_iff_eq] using h1.symm
  · rintro (rfl | rfl)
    · refine ⟨mem_range.mpr hx, ?_⟩
      have h1 := allFinAux_sound h z hx
      simpa using h1
    · refine ⟨mem_range.mpr hy, ?_⟩
      have h1 := allFinAux_sound h z hy
      simpa using h1

lemma cherries_props (idx : Fin 40) :
    chX idx < 171 ∧ chL1 idx < 171 ∧ chL2 idx < 171 ∧
    chR1 idx < 175 ∧ chR2 idx < 175 ∧
    Ra05Aux.code (chX idx) = cherryExpectedClass idx.1 ∧
    Ra05Aux.code (chL1 idx) = cherryExpectedClass idx.1 ∧
    Ra05Aux.code (chL2 idx) = cherryExpectedClass idx.1 ∧
    chX idx ≠ chL1 idx ∧ chX idx ≠ chL2 idx ∧ chL1 idx ≠ chL2 idx ∧
    row (chR1 idx) = {chX idx, chL1 idx} ∧
    row (chR2 idx) = {chX idx, chL2 idx} ∧
    (row (chR1 idx)).card = 2 ∧ (row (chR2 idx)).card = 2 := by
  have h := cert_core_ok.2.2.2.2.2.1
  simp only [chkCherries, Bool.and_eq_true, beq_iff_eq] at h
  have hi := allFinAux_sound h.1.2 idx.1 idx.2
  simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, bne_iff_ne] at hi
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx, hl1⟩, hl2⟩, hr1⟩, hr2⟩, hcx⟩, hcl1⟩, hcl2⟩, hne1⟩, hne2⟩, hne3⟩, hm1⟩, hm2⟩ := hi
  have hrow1 : row (chR1 idx) = {chX idx, chL1 idx} := row_eq_pair_of_chkPairMask hr1 hx hl1 hm1
  have hrow2 : row (chR2 idx) = {chX idx, chL2 idx} := row_eq_pair_of_chkPairMask hr2 hx hl2 hm2
  have hne1' : chX idx ≠ chL1 idx := hne1
  have hne2' : chX idx ≠ chL2 idx := hne2
  refine ⟨hx, hl1, hl2, hr1, hr2, hcx, hcl1, hcl2, hne1, hne2, hne3, hrow1, hrow2, ?_, ?_⟩
  · rw [hrow1, card_pair hne1']
  · rw [hrow2, card_pair hne2']

lemma cherries_disj (a b : Fin 40) (hab : a ≠ b) :
    ({chX a, chL1 a, chL2 a} : Finset ℕ) ∩ {chX b, chL1 b, chL2 b} = ∅ := by
  have h := cert_core_ok.2.2.2.2.2.1
  simp only [chkCherries, Bool.and_eq_true] at h
  have h1 := allFinAux_sound h.2 a.1 a.2
  have h2 := allFinAux_sound h1 b.1 b.2
  have hne : (a.1 == b.1) = false := beq_false_of_ne (Fin.val_ne_of_ne hab)
  rw [if_neg (by rw [hne]; decide)] at h2
  simp only [Bool.and_eq_true, bne_iff_ne] at h2
  ext z
  simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
  rintro (rfl | rfl | rfl) (h' | h' | h') <;> simp_all [chX, chL1, chL2]

-- Clean if-based mkPerm0 / mkPerm1 (zero dependent match issues!)
def mkPerm0 (p : ProdPerm) (x : ℕ) : ℕ :=
  if hx : x < 171 then
    if hc0 : Ra05Aux.code x = 0 then
      clsList0.getD (p.1 ⟨posOfList.getD x 0, by have := (cls_data_props.2 x hx).2.1; rw [hc0] at this; exact this⟩).1 0
    else if hc1 : Ra05Aux.code x = 1 then
      clsList1.getD (p.2.1 ⟨posOfList.getD x 0, by have := (cls_data_props.2 x hx).2.1; rw [hc1] at this; exact this⟩).1 0
    else if hc2 : Ra05Aux.code x = 2 then
      clsList2.getD (p.2.2.1 ⟨posOfList.getD x 0, by have := (cls_data_props.2 x hx).2.1; rw [hc2] at this; exact this⟩).1 0
    else
      clsList3.getD (p.2.2.2 ⟨posOfList.getD x 0, by
        have h1 := (cls_data_props.2 x hx).1
        have h2 := (cls_data_props.2 x hx).2.1
        have h3 : Ra05Aux.code x = 3 := by omega
        rw [h3] at h2; exact h2⟩).1 0
  else 0

def mkPerm1 (p : ProdPerm) (x : ℕ) : ℕ :=
  if hx : x < 171 then
    if hc0 : Ra05Aux.code x = 0 then
      clsList0.getD (p.1 ⟨posOfList.getD x 0, by have := (cls_data_props.2 x hx).2.1; rw [hc0] at this; exact this⟩).1 0
    else if hc1 : Ra05Aux.code x = 1 then
      clsList2.getD (p.2.1 ⟨posOfList.getD x 0, by have := (cls_data_props.2 x hx).2.1; rw [hc1] at this; exact this⟩).1 0
    else if hc2 : Ra05Aux.code x = 2 then
      clsList1.getD (p.2.2.1 ⟨posOfList.getD x 0, by have := (cls_data_props.2 x hx).2.1; rw [hc2] at this; exact this⟩).1 0
    else
      clsList3.getD (p.2.2.2 ⟨posOfList.getD x 0, by
        have h1 := (cls_data_props.2 x hx).1
        have h2 := (cls_data_props.2 x hx).2.1
        have h3 : Ra05Aux.code x = 3 := by omega
        rw [h3] at h2; exact h2⟩).1 0
  else 0

lemma mkPerm0_lt (p : ProdPerm) (x : ℕ) (hx : x < 171) : mkPerm0 p x < 171 := by
  unfold mkPerm0; rw [dif_pos hx]
  split_ifs
  · exact (cls_data_props.1 0 (by omega) _ (p.1 _).2).1
  · exact (cls_data_props.1 1 (by omega) _ (p.2.1 _).2).1
  · exact (cls_data_props.1 2 (by omega) _ (p.2.2.1 _).2).1
  · exact (cls_data_props.1 3 (by omega) _ (p.2.2.2 _).2).1

lemma mkPerm1_lt (p : ProdPerm) (x : ℕ) (hx : x < 171) : mkPerm1 p x < 171 := by
  unfold mkPerm1; rw [dif_pos hx]
  split_ifs
  · exact (cls_data_props.1 0 (by omega) _ (p.1 _).2).1
  · exact (cls_data_props.1 2 (by omega) _ (p.2.1 _).2).1
  · exact (cls_data_props.1 1 (by omega) _ (p.2.2.1 _).2).1
  · exact (cls_data_props.1 3 (by omega) _ (p.2.2.2 _).2).1

lemma mkPerm0_code (p : ProdPerm) (x : ℕ) (hx : x < 171) : Ra05Aux.code (mkPerm0 p x) = Ra05Aux.code x := by
  unfold mkPerm0; rw [dif_pos hx]
  have hc4 := (cls_data_props.2 x hx).1
  split_ifs with hc0 hc1 hc2
  · exact ((cls_data_props.1 0 (by omega) _ (p.1 _).2).2.1).trans hc0.symm
  · exact ((cls_data_props.1 1 (by omega) _ (p.2.1 _).2).2.1).trans hc1.symm
  · exact ((cls_data_props.1 2 (by omega) _ (p.2.2.1 _).2).2.1).trans hc2.symm
  · exact ((cls_data_props.1 3 (by omega) _ (p.2.2.2 _).2).2.1).trans (by omega)

lemma mkPerm1_code (p : ProdPerm) (x : ℕ) (hx : x < 171) : Ra05Aux.code (mkPerm1 p x) = swp (Ra05Aux.code x) := by
  unfold mkPerm1; rw [dif_pos hx]
  have hc4 := (cls_data_props.2 x hx).1
  split_ifs with hc0 hc1 hc2
  · rw [hc0]; simp [swp]; exact (cls_data_props.1 0 (by omega) _ (p.1 _).2).2.1
  · rw [hc1]; simp [swp]; exact (cls_data_props.1 2 (by omega) _ (p.2.1 _).2).2.1
  · rw [hc2]; simp [swp]; exact (cls_data_props.1 1 (by omega) _ (p.2.2.1 _).2).2.1
  · have h3 : Ra05Aux.code x = 3 := by omega
    rw [h3]; simp [swp]; exact (cls_data_props.1 3 (by omega) _ (p.2.2.2 _).2).2.1

lemma mkPerm0_inj (p : ProdPerm) : Set.InjOn (mkPerm0 p) (↑D : Set ℕ) := by
  intro x hx y hy hxy
  have hx' : x < 171 := mem_range.mp hx
  have hy' : y < 171 := mem_range.mp hy
  have hcode : Ra05Aux.code x = Ra05Aux.code y := by rw [← mkPerm0_code p x hx', ← mkPerm0_code p y hy', hxy]
  have hpx := cls_data_props.2 x hx'
  have hpy := cls_data_props.2 y hy'
  have hpos_eq : posOfList.getD x 0 = posOfList.getD y 0 := by
    have hm := congrArg (fun z => posOfList.getD z 0) hxy
    have hc4 := hpx.1
    have hcases : Ra05Aux.code x = 0 ∨ Ra05Aux.code x = 1 ∨ Ra05Aux.code x = 2 ∨ Ra05Aux.code x = 3 := by omega
    rcases hcases with hc | hc | hc | hc
    · have hcy : Ra05Aux.code y = 0 := by omega
      simp only [mkPerm0, dif_pos hx', dif_pos hy', dif_pos hc, dif_pos hcy] at hm
      rw [pos_cls0 (p.1 _),
          pos_cls0 (p.1 _)] at hm
      exact congrArg Fin.val (p.1.injective (Fin.ext hm))
    · have hcy : Ra05Aux.code y = 1 := by omega
      simp only [mkPerm0, dif_pos hx', dif_pos hy', hc, hcy, Nat.one_ne_zero, ↓reduceDIte] at hm
      rw [pos_cls1 (p.2.1 _),
          pos_cls1 (p.2.1 _)] at hm
      exact congrArg Fin.val (p.2.1.injective (Fin.ext hm))
    · have hcy : Ra05Aux.code y = 2 := by omega
      simp only [mkPerm0, dif_pos hx', dif_pos hy', hc, hcy, show (2 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 1 by omega, ↓reduceDIte] at hm
      rw [pos_cls2 (p.2.2.1 _),
          pos_cls2 (p.2.2.1 _)] at hm
      exact congrArg Fin.val (p.2.2.1.injective (Fin.ext hm))
    · have hcy : Ra05Aux.code y = 3 := by omega
      simp only [mkPerm0, dif_pos hx', dif_pos hy', hc, hcy, show (3 : ℕ) ≠ 0 by omega,
        show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceDIte] at hm
      rw [pos_cls3 (p.2.2.2 _),
          pos_cls3 (p.2.2.2 _)] at hm
      exact congrArg Fin.val (p.2.2.2.injective (Fin.ext hm))
  rw [← hpx.2.2, ← hpy.2.2, hcode, hpos_eq]

lemma mkPerm1_inj (p : ProdPerm) : Set.InjOn (mkPerm1 p) (↑D : Set ℕ) := by
  intro x hx y hy hxy
  have hx' : x < 171 := mem_range.mp hx
  have hy' : y < 171 := mem_range.mp hy
  have hcode : Ra05Aux.code x = Ra05Aux.code y := by
    have h1 : swp (Ra05Aux.code x) = swp (Ra05Aux.code y) := by rw [← mkPerm1_code p x hx', ← mkPerm1_code p y hy', hxy]
    have hcx := (cls_data_props.2 x hx').1
    have hcy := (cls_data_props.2 y hy').1
    unfold swp at h1; split_ifs at h1 <;> omega
  have hpx := cls_data_props.2 x hx'
  have hpy := cls_data_props.2 y hy'
  have hpos_eq : posOfList.getD x 0 = posOfList.getD y 0 := by
    have hm := congrArg (fun z => posOfList.getD z 0) hxy
    have hc4 := hpx.1
    have hcases : Ra05Aux.code x = 0 ∨ Ra05Aux.code x = 1 ∨ Ra05Aux.code x = 2 ∨ Ra05Aux.code x = 3 := by omega
    rcases hcases with hc | hc | hc | hc
    · have hcy : Ra05Aux.code y = 0 := by omega
      simp only [mkPerm1, dif_pos hx', dif_pos hy', dif_pos hc, dif_pos hcy] at hm
      rw [pos_cls0 (p.1 _),
          pos_cls0 (p.1 _)] at hm
      exact congrArg Fin.val (p.1.injective (Fin.ext hm))
    · have hcy : Ra05Aux.code y = 1 := by omega
      simp only [mkPerm1, dif_pos hx', dif_pos hy', hc, hcy, Nat.one_ne_zero, ↓reduceDIte] at hm
      rw [pos_cls2 (p.2.1 _),
          pos_cls2 (p.2.1 _)] at hm
      exact congrArg Fin.val (p.2.1.injective (Fin.ext hm))
    · have hcy : Ra05Aux.code y = 2 := by omega
      simp only [mkPerm1, dif_pos hx', dif_pos hy', hc, hcy, show (2 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 1 by omega, ↓reduceDIte] at hm
      rw [pos_cls1 (p.2.2.1 _),
          pos_cls1 (p.2.2.1 _)] at hm
      exact congrArg Fin.val (p.2.2.1.injective (Fin.ext hm))
    · have hcy : Ra05Aux.code y = 3 := by omega
      simp only [mkPerm1, dif_pos hx', dif_pos hy', hc, hcy, show (3 : ℕ) ≠ 0 by omega,
        show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceDIte] at hm
      rw [pos_cls3 (p.2.2.2 _),
          pos_cls3 (p.2.2.2 _)] at hm
      exact congrArg Fin.val (p.2.2.2.injective (Fin.ext hm))
  rw [← hpx.2.2, ← hpy.2.2, hcode, hpos_eq]

def mkLab0 (p : ProdPerm) : Lab := labOf (mkPerm0 p) (mkPerm0_lt p)
def mkLab1 (p : ProdPerm) : Lab := labOf (mkPerm1 p) (mkPerm1_lt p)

lemma mkLab0_enc (p : ProdPerm) : Enc (fn (mkLab0 p)) :=
  enc_of_labOf_perm (mkPerm0_lt p) (mkPerm0_inj p)
    (Or.inl fun x hx => mkPerm0_code p x (mem_range.mp hx))

lemma mkLab1_enc (p : ProdPerm) : Enc (fn (mkLab1 p)) :=
  enc_of_labOf_perm (mkPerm1_lt p) (mkPerm1_inj p)
    (Or.inr fun x hx => mkPerm1_code p x (mem_range.mp hx))

lemma mkLab0_inj : Function.Injective mkLab0 := by
  intro p1 p2 h
  have hperm : ∀ x < 171, mkPerm0 p1 x = mkPerm0 p2 x := fun x hx => by
    have hq : q (mkPerm0 p1 x) = q (mkPerm0 p2 x) := by
      have h1 := fn_labOf (mkPerm0 p1) (mkPerm0_lt p1) (mem_range.mpr hx)
      have h2 := fn_labOf (mkPerm0 p2) (mkPerm0_lt p2) (mem_range.mpr hx)
      change fn (mkLab0 p1) x = q (mkPerm0 p1 x) at h1
      change fn (mkLab0 p2) x = q (mkPerm0 p2 x) at h2
      rw [← h1, ← h2, h]
    exact distinct (mem_range.mpr (mkPerm0_lt p1 x hx)) (mem_range.mpr (mkPerm0_lt p2 x hx)) hq
  have hcomp : ∀ c (hc : c < 4) (i : ℕ) (hi : i < clsLenOf c),
      posOfList.getD (mkPerm0 p1 ((clsListOf c).getD i 0)) 0 =
      posOfList.getD (mkPerm0 p2 ((clsListOf c).getD i 0)) 0 := fun c hc i hi => by
    rw [hperm _ (cls_data_props.1 c hc i hi).1]
  ext i
  · have hx := cls_data_props.1 0 (by omega) i.1 i.2
    have h0 := hcomp 0 (by omega) i.1 i.2
    simp only [mkPerm0, dif_pos hx.1, hx.2.1, hx.2.2, ↓reduceDIte] at h0
    rw [pos_cls0 (p1.1 _),
        pos_cls0 (p2.1 _)] at h0
    exact h0
  · have hx := cls_data_props.1 1 (by omega) i.1 i.2
    have h0 := hcomp 1 (by omega) i.1 i.2
    simp only [mkPerm0, dif_pos hx.1, hx.2.1, hx.2.2, Nat.one_ne_zero, ↓reduceDIte] at h0
    rw [pos_cls1 (p1.2.1 _),
        pos_cls1 (p2.2.1 _)] at h0
    exact h0
  · have hx := cls_data_props.1 2 (by omega) i.1 i.2
    have h0 := hcomp 2 (by omega) i.1 i.2
    simp only [mkPerm0, dif_pos hx.1, hx.2.1, hx.2.2, show (2 : ℕ) ≠ 0 by omega,
      show (2 : ℕ) ≠ 1 by omega, ↓reduceDIte] at h0
    rw [pos_cls2 (p1.2.2.1 _),
        pos_cls2 (p2.2.2.1 _)] at h0
    exact h0
  · have hx := cls_data_props.1 3 (by omega) i.1 i.2
    have h0 := hcomp 3 (by omega) i.1 i.2
    simp only [mkPerm0, dif_pos hx.1, hx.2.1, hx.2.2, show (3 : ℕ) ≠ 0 by omega,
      show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceDIte] at h0
    rw [pos_cls3 (p1.2.2.2 _),
        pos_cls3 (p2.2.2.2 _)] at h0
    exact h0

lemma mkLab1_inj : Function.Injective mkLab1 := by
  intro p1 p2 h
  have hperm : ∀ x < 171, mkPerm1 p1 x = mkPerm1 p2 x := fun x hx => by
    have hq : q (mkPerm1 p1 x) = q (mkPerm1 p2 x) := by
      have h1 := fn_labOf (mkPerm1 p1) (mkPerm1_lt p1) (mem_range.mpr hx)
      have h2 := fn_labOf (mkPerm1 p2) (mkPerm1_lt p2) (mem_range.mpr hx)
      change fn (mkLab1 p1) x = q (mkPerm1 p1 x) at h1
      change fn (mkLab1 p2) x = q (mkPerm1 p2 x) at h2
      rw [← h1, ← h2, h]
    exact distinct (mem_range.mpr (mkPerm1_lt p1 x hx)) (mem_range.mpr (mkPerm1_lt p2 x hx)) hq
  have hcomp : ∀ c (hc : c < 4) (i : ℕ) (hi : i < clsLenOf c),
      posOfList.getD (mkPerm1 p1 ((clsListOf c).getD i 0)) 0 =
      posOfList.getD (mkPerm1 p2 ((clsListOf c).getD i 0)) 0 := fun c hc i hi => by
    rw [hperm _ (cls_data_props.1 c hc i hi).1]
  ext i
  · have hx := cls_data_props.1 0 (by omega) i.1 i.2
    have h0 := hcomp 0 (by omega) i.1 i.2
    simp only [mkPerm1, dif_pos hx.1, hx.2.1, hx.2.2, ↓reduceDIte] at h0
    rw [pos_cls0 (p1.1 _),
        pos_cls0 (p2.1 _)] at h0
    exact h0
  · have hx := cls_data_props.1 1 (by omega) i.1 i.2
    have h0 := hcomp 1 (by omega) i.1 i.2
    simp only [mkPerm1, dif_pos hx.1, hx.2.1, hx.2.2, Nat.one_ne_zero, ↓reduceDIte] at h0
    rw [pos_cls2 (p1.2.1 _),
        pos_cls2 (p2.2.1 _)] at h0
    exact h0
  · have hx := cls_data_props.1 2 (by omega) i.1 i.2
    have h0 := hcomp 2 (by omega) i.1 i.2
    simp only [mkPerm1, dif_pos hx.1, hx.2.1, hx.2.2, show (2 : ℕ) ≠ 0 by omega,
      show (2 : ℕ) ≠ 1 by omega, ↓reduceDIte] at h0
    rw [pos_cls1 (p1.2.2.1 _),
        pos_cls1 (p2.2.2.1 _)] at h0
    exact h0
  · have hx := cls_data_props.1 3 (by omega) i.1 i.2
    have h0 := hcomp 3 (by omega) i.1 i.2
    simp only [mkPerm1, dif_pos hx.1, hx.2.1, hx.2.2, show (3 : ℕ) ≠ 0 by omega,
      show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceDIte] at h0
    rw [pos_cls3 (p1.2.2.2 _),
        pos_cls3 (p2.2.2.2 _)] at h0
    exact h0

def isKeep (a : Lab) : Prop := ∀ x ∈ D, ∀ y ∈ D, q y = fn a x → Ra05Aux.code y = Ra05Aux.code x
def isSwp (a : Lab) : Prop := ∀ x ∈ D, ∀ y ∈ D, q y = fn a x → Ra05Aux.code y = swp (Ra05Aux.code x)

lemma mkLab0_isKeep (p : ProdPerm) : isKeep (mkLab0 p) := by
  intro x hx y hy hq
  have h1 := fn_labOf (mkPerm0 p) (mkPerm0_lt p) hx
  change fn (mkLab0 p) x = q (mkPerm0 p x) at h1
  rw [h1] at hq
  have heq := distinct hy (mem_range.mpr (mkPerm0_lt p x (mem_range.mp hx))) hq
  rw [heq]; exact mkPerm0_code p x (mem_range.mp hx)

lemma mkLab1_isSwp (p : ProdPerm) : isSwp (mkLab1 p) := by
  intro x hx y hy hq
  have h1 := fn_labOf (mkPerm1 p) (mkPerm1_lt p) hx
  change fn (mkLab1 p) x = q (mkPerm1 p x) at h1
  rw [h1] at hq
  have heq := distinct hy (mem_range.mpr (mkPerm1_lt p x (mem_range.mp hx))) hq
  rw [heq]; exact mkPerm1_code p x (mem_range.mp hx)

lemma enc_not_both_keep_swp {a : Lab} (ha : Enc (fn a)) (h0 : isKeep a) (h1 : isSwp a) : False := by
  have hbij := enc_bij ha
  let x := clsList1.getD 0 0
  have hx := cls_data_props.1 1 (by omega) 0 (by decide)
  have hmem : fn a x ∈ rowset := by rw [← hbij.1]; exact mem_image_of_mem _ (mem_range.mpr hx.1)
  rw [← imageQ] at hmem
  obtain ⟨y, hy, hqy⟩ := mem_image.mp hmem
  have e0 := h0 x (mem_range.mpr hx.1) y hy hqy
  have e1 := h1 x (mem_range.mpr hx.1) y hy hqy
  have hcx : Ra05Aux.code x = 1 := hx.2.1
  rw [hcx] at e0 e1
  simp [swp] at e1
  omega

lemma exists_mkLab_of_enc {a : Lab} (ha : Enc (fn a)) :
    (isKeep a → ∃ p : ProdPerm, mkLab0 p = a) ∧ (isSwp a → ∃ p : ProdPerm, mkLab1 p = a) := by
  have hbij := enc_bij ha
  have hex : ∀ x ∈ D, ∃ y ∈ D, q y = fn a x := fun x hx => by
    have hmem : fn a x ∈ rowset := by rw [← hbij.1]; exact mem_image_of_mem _ hx
    rw [← imageQ] at hmem; exact mem_image.mp hmem
  let π : ℕ → ℕ := fun x => if hx : x ∈ D then Classical.choose (hex x hx) else 0
  have hπD : ∀ x ∈ D, π x ∈ D := fun x hx => by simp only [π, dif_pos hx]; exact (Classical.choose_spec (hex x hx)).1
  have hπq : ∀ x ∈ D, q (π x) = fn a x := fun x hx => by simp only [π, dif_pos hx]; exact (Classical.choose_spec (hex x hx)).2
  have hπinj : Set.InjOn π (↑D : Set ℕ) := fun x hx y hy hxy =>
    hbij.2 hx hy (by rw [← hπq x hx, ← hπq y hy, hxy])
  let mkClassPerm : ∀ c1 c2 (hc1 : c1 < 4) (hc2 : c2 < 4) (hlen : clsLenOf c1 = clsLenOf c2),
      (∀ x ∈ D, Ra05Aux.code x = c1 → Ra05Aux.code (π x) = c2) →
      Equiv.Perm (Fin (clsLenOf c1)) := fun c1 c2 hc1 hc2 hlen hmap => by
    let f : Fin (clsLenOf c1) → Fin (clsLenOf c1) := fun i =>
      let x := (clsListOf c1).getD i.1 0
      have hx := cls_data_props.1 c1 hc1 i.1 i.2
      have hπx : π x < 171 := mem_range.mp (hπD x (mem_range.mpr hx.1))
      have hcπ : Ra05Aux.code (π x) = c2 := hmap x (mem_range.mpr hx.1) hx.2.1
      ⟨posOfList.getD (π x) 0, by have := (cls_data_props.2 (π x) hπx).2.1; rw [hcπ, ← hlen] at this; exact this⟩
    have hfinj : Function.Injective f := fun i j hij => by
      have hxi := cls_data_props.1 c1 hc1 i.1 i.2
      have hxj := cls_data_props.1 c1 hc1 j.1 j.2
      have hπi : π ((clsListOf c1).getD i.1 0) < 171 := mem_range.mp (hπD _ (mem_range.mpr hxi.1))
      have hπj : π ((clsListOf c1).getD j.1 0) < 171 := mem_range.mp (hπD _ (mem_range.mpr hxj.1))
      have hci : Ra05Aux.code (π ((clsListOf c1).getD i.1 0)) = c2 := hmap _ (mem_range.mpr hxi.1) hxi.2.1
      have hcj : Ra05Aux.code (π ((clsListOf c1).getD j.1 0)) = c2 := hmap _ (mem_range.mpr hxj.1) hxj.2.1
      have hpos : posOfList.getD (π ((clsListOf c1).getD i.1 0)) 0 = posOfList.getD (π ((clsListOf c1).getD j.1 0)) 0 :=
        congrArg Fin.val hij
      have hπeq : π ((clsListOf c1).getD i.1 0) = π ((clsListOf c1).getD j.1 0) := by
        rw [← (cls_data_props.2 _ hπi).2.2, ← (cls_data_props.2 _ hπj).2.2, hci, hcj, hpos]
      have hxeq := hπinj (mem_range.mpr hxi.1) (mem_range.mpr hxj.1) hπeq
      exact Fin.ext (by rw [← hxi.2.2, ← hxj.2.2, hxeq])
    exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hmk_apply : ∀ c1 c2 hc1 hc2 hlen hmap (i : Fin (clsLenOf c1)),
      (mkClassPerm c1 c2 hc1 hc2 hlen hmap i).1 = posOfList.getD (π ((clsListOf c1).getD i.1 0)) 0 :=
    fun _ _ _ _ _ _ _ => rfl
  constructor
  · intro hkeep
    have hmc : ∀ x ∈ D, Ra05Aux.code (π x) = Ra05Aux.code x := fun x hx => hkeep x hx (π x) (hπD x hx) (hπq x hx)
    let p : ProdPerm := (
      mkClassPerm 0 0 (by omega) (by omega) rfl (fun x hx hc => by rw [hmc x hx, hc]),
      mkClassPerm 1 1 (by omega) (by omega) rfl (fun x hx hc => by rw [hmc x hx, hc]),
      mkClassPerm 2 2 (by omega) (by omega) rfl (fun x hx hc => by rw [hmc x hx, hc]),
      mkClassPerm 3 3 (by omega) (by omega) rfl (fun x hx hc => by rw [hmc x hx, hc]))
    refine ⟨p, ?_⟩
    funext ⟨x, hx⟩
    apply Fin.ext
    have hfn1 : (mkLab0 p ⟨x, hx⟩).val = fn (mkLab0 p) x := by simp [fn, hx]
    have hfn2 : (a ⟨x, hx⟩).val = fn a x := by simp [fn, hx]
    rw [hfn1, hfn2, ← hπq x (mem_range.mpr hx)]
    have hlab := fn_labOf (mkPerm0 p) (mkPerm0_lt p) (mem_range.mpr hx)
    change fn (mkLab0 p) x = q (mkPerm0 p x) at hlab
    rw [hlab]; congr 1
    have hpx := cls_data_props.2 x hx
    have hπx : π x < 171 := mem_range.mp (hπD x (mem_range.mpr hx))
    have hc4 := hpx.1
    have hcases : Ra05Aux.code x = 0 ∨ Ra05Aux.code x = 1 ∨ Ra05Aux.code x = 2 ∨ Ra05Aux.code x = 3 := by omega
    rcases hcases with hc | hc | hc | hc
    · simp only [mkPerm0, dif_pos hx, hc, ↓reduceDIte, p]
      change clsList0.getD (posOfList.getD (π (clsList0.getD (posOfList.getD x 0) 0)) 0) 0 = π x
      have hx0 : clsList0.getD (posOfList.getD x 0) 0 = x := by simpa [hc, clsListOf] using hpx.2.2
      rw [hx0]
      have h1 := (cls_data_props.2 (π x) hπx).2.2
      rw [hmc x (mem_range.mpr hx), hc] at h1; exact h1
    · simp only [mkPerm0, dif_pos hx, hc, Nat.one_ne_zero, ↓reduceDIte, p]
      change clsList1.getD (posOfList.getD (π (clsList1.getD (posOfList.getD x 0) 0)) 0) 0 = π x
      have hx1 : clsList1.getD (posOfList.getD x 0) 0 = x := by simpa [hc, clsListOf] using hpx.2.2
      rw [hx1]
      have h1 := (cls_data_props.2 (π x) hπx).2.2
      rw [hmc x (mem_range.mpr hx), hc] at h1; exact h1
    · simp only [mkPerm0, dif_pos hx, hc, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceDIte, p]
      change clsList2.getD (posOfList.getD (π (clsList2.getD (posOfList.getD x 0) 0)) 0) 0 = π x
      have hx2 : clsList2.getD (posOfList.getD x 0) 0 = x := by simpa [hc, clsListOf] using hpx.2.2
      rw [hx2]
      have h1 := (cls_data_props.2 (π x) hπx).2.2
      rw [hmc x (mem_range.mpr hx), hc] at h1; exact h1
    · simp only [mkPerm0, dif_pos hx, hc, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceDIte, p]
      change clsList3.getD (posOfList.getD (π (clsList3.getD (posOfList.getD x 0) 0)) 0) 0 = π x
      have hx3 : clsList3.getD (posOfList.getD x 0) 0 = x := by simpa [hc, clsListOf] using hpx.2.2
      rw [hx3]
      have h1 := (cls_data_props.2 (π x) hπx).2.2
      rw [hmc x (mem_range.mpr hx), hc] at h1; exact h1
  · intro hswp
    have hmc : ∀ x ∈ D, Ra05Aux.code (π x) = swp (Ra05Aux.code x) := fun x hx => hswp x hx (π x) (hπD x hx) (hπq x hx)
    let p : ProdPerm := (
      mkClassPerm 0 0 (by omega) (by omega) rfl (fun x hx hc => by rw [hmc x hx, hc]; rfl),
      mkClassPerm 1 2 (by omega) (by omega) rfl (fun x hx hc => by rw [hmc x hx, hc]; rfl),
      mkClassPerm 2 1 (by omega) (by omega) rfl (fun x hx hc => by rw [hmc x hx, hc]; rfl),
      mkClassPerm 3 3 (by omega) (by omega) rfl (fun x hx hc => by rw [hmc x hx, hc]; rfl))
    refine ⟨p, ?_⟩
    funext ⟨x, hx⟩
    apply Fin.ext
    have hfn1 : (mkLab1 p ⟨x, hx⟩).val = fn (mkLab1 p) x := by simp [fn, hx]
    have hfn2 : (a ⟨x, hx⟩).val = fn a x := by simp [fn, hx]
    rw [hfn1, hfn2, ← hπq x (mem_range.mpr hx)]
    have hlab := fn_labOf (mkPerm1 p) (mkPerm1_lt p) (mem_range.mpr hx)
    change fn (mkLab1 p) x = q (mkPerm1 p x) at hlab
    rw [hlab]; congr 1
    have hpx := cls_data_props.2 x hx
    have hπx : π x < 171 := mem_range.mp (hπD x (mem_range.mpr hx))
    have hc4 := hpx.1
    have hcases : Ra05Aux.code x = 0 ∨ Ra05Aux.code x = 1 ∨ Ra05Aux.code x = 2 ∨ Ra05Aux.code x = 3 := by omega
    rcases hcases with hc | hc | hc | hc
    · simp only [mkPerm1, dif_pos hx, hc, ↓reduceDIte, p]
      change clsList0.getD (posOfList.getD (π (clsList0.getD (posOfList.getD x 0) 0)) 0) 0 = π x
      have hx0 : clsList0.getD (posOfList.getD x 0) 0 = x := by simpa [hc, clsListOf] using hpx.2.2
      rw [hx0]
      have h1 := (cls_data_props.2 (π x) hπx).2.2
      rw [hmc x (mem_range.mpr hx), hc] at h1; exact h1
    · simp only [mkPerm1, dif_pos hx, hc, Nat.one_ne_zero, ↓reduceDIte, p]
      change clsList2.getD (posOfList.getD (π (clsList1.getD (posOfList.getD x 0) 0)) 0) 0 = π x
      have hx1 : clsList1.getD (posOfList.getD x 0) 0 = x := by simpa [hc, clsListOf] using hpx.2.2
      rw [hx1]
      have h1 := (cls_data_props.2 (π x) hπx).2.2
      rw [hmc x (mem_range.mpr hx), hc] at h1; simpa [swp, clsListOf] using h1
    · simp only [mkPerm1, dif_pos hx, hc, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceDIte, p]
      change clsList1.getD (posOfList.getD (π (clsList2.getD (posOfList.getD x 0) 0)) 0) 0 = π x
      have hx2 : clsList2.getD (posOfList.getD x 0) 0 = x := by simpa [hc, clsListOf] using hpx.2.2
      rw [hx2]
      have h1 := (cls_data_props.2 (π x) hπx).2.2
      rw [hmc x (mem_range.mpr hx), hc] at h1; simpa [swp, clsListOf] using h1
    · simp only [mkPerm1, dif_pos hx, hc, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceDIte, p]
      change clsList3.getD (posOfList.getD (π (clsList3.getD (posOfList.getD x 0) 0)) 0) 0 = π x
      have hx3 : clsList3.getD (posOfList.getD x 0) 0 = x := by simpa [hc, clsListOf] using hpx.2.2
      rw [hx3]
      have h1 := (cls_data_props.2 (π x) hπx).2.2
      rw [hmc x (mem_range.mpr hx), hc] at h1; exact h1

-- Cherry predicate on Lab and double counting
def cherryGood (a : Lab) (idx : Fin 40) : Prop :=
  short a (chR1 idx) ∧ short a (chR2 idx)

-- Triples per class in Fin n_c
def trip0 (i : Fin 16) : Fin 48 × Fin 48 × Fin 48 :=
  let idx : Fin 40 := ⟨i.1, by omega⟩
  have hc := cherries_props idx
  have hec : cherryExpectedClass idx.1 = 0 := by simp [cherryExpectedClass, idx, Nat.blt_eq, i.2]
  (⟨posOfList.getD (chX idx) 0, by have := (cls_data_props.2 _ hc.1).2.1; rw [hc.2.2.2.2.2.1, hec] at this; exact this⟩,
   ⟨posOfList.getD (chL1 idx) 0, by have := (cls_data_props.2 _ hc.2.1).2.1; rw [hc.2.2.2.2.2.2.1, hec] at this; exact this⟩,
   ⟨posOfList.getD (chL2 idx) 0, by have := (cls_data_props.2 _ hc.2.2.1).2.1; rw [hc.2.2.2.2.2.2.2.1, hec] at this; exact this⟩)

def trip1 (i : Fin 8) : Fin 43 × Fin 43 × Fin 43 :=
  let idx : Fin 40 := ⟨16 + i.1, by omega⟩
  have hc := cherries_props idx
  have hec : cherryExpectedClass idx.1 = 1 := by
    simp only [cherryExpectedClass, idx, Nat.blt_eq]
    rw [if_neg (by omega), if_pos (by omega)]
  (⟨posOfList.getD (chX idx) 0, by have := (cls_data_props.2 _ hc.1).2.1; rw [hc.2.2.2.2.2.1, hec] at this; exact this⟩,
   ⟨posOfList.getD (chL1 idx) 0, by have := (cls_data_props.2 _ hc.2.1).2.1; rw [hc.2.2.2.2.2.2.1, hec] at this; exact this⟩,
   ⟨posOfList.getD (chL2 idx) 0, by have := (cls_data_props.2 _ hc.2.2.1).2.1; rw [hc.2.2.2.2.2.2.2.1, hec] at this; exact this⟩)

def trip2 (i : Fin 8) : Fin 43 × Fin 43 × Fin 43 :=
  let idx : Fin 40 := ⟨24 + i.1, by omega⟩
  have hc := cherries_props idx
  have hec : cherryExpectedClass idx.1 = 2 := by
    simp only [cherryExpectedClass, idx, Nat.blt_eq]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  (⟨posOfList.getD (chX idx) 0, by have := (cls_data_props.2 _ hc.1).2.1; rw [hc.2.2.2.2.2.1, hec] at this; exact this⟩,
   ⟨posOfList.getD (chL1 idx) 0, by have := (cls_data_props.2 _ hc.2.1).2.1; rw [hc.2.2.2.2.2.2.1, hec] at this; exact this⟩,
   ⟨posOfList.getD (chL2 idx) 0, by have := (cls_data_props.2 _ hc.2.2.1).2.1; rw [hc.2.2.2.2.2.2.2.1, hec] at this; exact this⟩)

def trip3 (i : Fin 8) : Fin 37 × Fin 37 × Fin 37 :=
  let idx : Fin 40 := ⟨32 + i.1, by omega⟩
  have hc := cherries_props idx
  have hec : cherryExpectedClass idx.1 = 3 := by
    simp only [cherryExpectedClass, idx, Nat.blt_eq]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  (⟨posOfList.getD (chX idx) 0, by have := (cls_data_props.2 _ hc.1).2.1; rw [hc.2.2.2.2.2.1, hec] at this; exact this⟩,
   ⟨posOfList.getD (chL1 idx) 0, by have := (cls_data_props.2 _ hc.2.1).2.1; rw [hc.2.2.2.2.2.2.1, hec] at this; exact this⟩,
   ⟨posOfList.getD (chL2 idx) 0, by have := (cls_data_props.2 _ hc.2.2.1).2.1; rw [hc.2.2.2.2.2.2.2.1, hec] at this; exact this⟩)

lemma pos_inj_same_class {x y c : ℕ} (hx : x < 171) (hy : y < 171) (hcx : Ra05Aux.code x = c) (hcy : Ra05Aux.code y = c)
    (heq : posOfList.getD x 0 = posOfList.getD y 0) : x = y := by
  rw [← (cls_data_props.2 x hx).2.2, ← (cls_data_props.2 y hy).2.2, hcx, hcy, heq]

lemma trip_disj_dist {m n : ℕ} (off c : ℕ) (hoff : off + m ≤ 40)
    (hec : ∀ i : Fin m, cherryExpectedClass (off + i.1) = c)
    (trips : Fin m → Fin n × Fin n × Fin n)
    (ht : ∀ i : Fin m,
      (trips i).1.1 = posOfList.getD (chX ⟨off + i.1, by omega⟩) 0 ∧
      (trips i).2.1.1 = posOfList.getD (chL1 ⟨off + i.1, by omega⟩) 0 ∧
      (trips i).2.2.1 = posOfList.getD (chL2 ⟨off + i.1, by omega⟩) 0) :
    (∀ a b : Fin m, a ≠ b →
      ({(trips a).1, (trips a).2.1, (trips a).2.2} : Finset (Fin n)) ∩
      {(trips b).1, (trips b).2.1, (trips b).2.2} = ∅) ∧
    (∀ a : Fin m, (trips a).1 ≠ (trips a).2.1 ∧ (trips a).1 ≠ (trips a).2.2 ∧ (trips a).2.1 ≠ (trips a).2.2) := by
  constructor
  · intro a b hab
    let ia : Fin 40 := ⟨off + a.1, by omega⟩
    let ib : Fin 40 := ⟨off + b.1, by omega⟩
    have hne : ia ≠ ib := fun h => hab (Fin.ext (by have := congrArg Fin.val h; dsimp [ia, ib] at this; omega))
    have hdis := cherries_disj ia ib hne
    have hca := cherries_props ia
    have hcb := cherries_props ib
    have ha := ht a; have hb := ht b
    ext z
    simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
    rintro (rfl | rfl | rfl) (h' | h' | h')
    · have := pos_inj_same_class hca.1 hcb.1 (hca.2.2.2.2.2.1.trans (hec a)) (hcb.2.2.2.2.2.1.trans (hec b)) (ha.1.symm.trans ((congrArg Fin.val h').trans hb.1))
      have hm : chX ia ∈ ({chX ia, chL1 ia, chL2 ia} : Finset ℕ) ∩ {chX ib, chL1 ib, chL2 ib} := by simp [this]
      rw [hdis] at hm; exact notMem_empty _ hm
    · have := pos_inj_same_class hca.1 hcb.2.1 (hca.2.2.2.2.2.1.trans (hec a)) (hcb.2.2.2.2.2.2.1.trans (hec b)) (ha.1.symm.trans ((congrArg Fin.val h').trans hb.2.1))
      have hm : chX ia ∈ ({chX ia, chL1 ia, chL2 ia} : Finset ℕ) ∩ {chX ib, chL1 ib, chL2 ib} := by simp [this]
      rw [hdis] at hm; exact notMem_empty _ hm
    · have := pos_inj_same_class hca.1 hcb.2.2.1 (hca.2.2.2.2.2.1.trans (hec a)) (hcb.2.2.2.2.2.2.2.1.trans (hec b)) (ha.1.symm.trans ((congrArg Fin.val h').trans hb.2.2))
      have hm : chX ia ∈ ({chX ia, chL1 ia, chL2 ia} : Finset ℕ) ∩ {chX ib, chL1 ib, chL2 ib} := by simp [this]
      rw [hdis] at hm; exact notMem_empty _ hm
    · have := pos_inj_same_class hca.2.1 hcb.1 (hca.2.2.2.2.2.2.1.trans (hec a)) (hcb.2.2.2.2.2.1.trans (hec b)) (ha.2.1.symm.trans ((congrArg Fin.val h').trans hb.1))
      have hm : chL1 ia ∈ ({chX ia, chL1 ia, chL2 ia} : Finset ℕ) ∩ {chX ib, chL1 ib, chL2 ib} := by simp [this]
      rw [hdis] at hm; exact notMem_empty _ hm
    · have := pos_inj_same_class hca.2.1 hcb.2.1 (hca.2.2.2.2.2.2.1.trans (hec a)) (hcb.2.2.2.2.2.2.1.trans (hec b)) (ha.2.1.symm.trans ((congrArg Fin.val h').trans hb.2.1))
      have hm : chL1 ia ∈ ({chX ia, chL1 ia, chL2 ia} : Finset ℕ) ∩ {chX ib, chL1 ib, chL2 ib} := by simp [this]
      rw [hdis] at hm; exact notMem_empty _ hm
    · have := pos_inj_same_class hca.2.1 hcb.2.2.1 (hca.2.2.2.2.2.2.1.trans (hec a)) (hcb.2.2.2.2.2.2.2.1.trans (hec b)) (ha.2.1.symm.trans ((congrArg Fin.val h').trans hb.2.2))
      have hm : chL1 ia ∈ ({chX ia, chL1 ia, chL2 ia} : Finset ℕ) ∩ {chX ib, chL1 ib, chL2 ib} := by simp [this]
      rw [hdis] at hm; exact notMem_empty _ hm
    · have := pos_inj_same_class hca.2.2.1 hcb.1 (hca.2.2.2.2.2.2.2.1.trans (hec a)) (hcb.2.2.2.2.2.1.trans (hec b)) (ha.2.2.symm.trans ((congrArg Fin.val h').trans hb.1))
      have hm : chL2 ia ∈ ({chX ia, chL1 ia, chL2 ia} : Finset ℕ) ∩ {chX ib, chL1 ib, chL2 ib} := by simp [this]
      rw [hdis] at hm; exact notMem_empty _ hm
    · have := pos_inj_same_class hca.2.2.1 hcb.2.1 (hca.2.2.2.2.2.2.2.1.trans (hec a)) (hcb.2.2.2.2.2.2.1.trans (hec b)) (ha.2.2.symm.trans ((congrArg Fin.val h').trans hb.2.1))
      have hm : chL2 ia ∈ ({chX ia, chL1 ia, chL2 ia} : Finset ℕ) ∩ {chX ib, chL1 ib, chL2 ib} := by simp [this]
      rw [hdis] at hm; exact notMem_empty _ hm
    · have := pos_inj_same_class hca.2.2.1 hcb.2.2.1 (hca.2.2.2.2.2.2.2.1.trans (hec a)) (hcb.2.2.2.2.2.2.2.1.trans (hec b)) (ha.2.2.symm.trans ((congrArg Fin.val h').trans hb.2.2))
      have hm : chL2 ia ∈ ({chX ia, chL1 ia, chL2 ia} : Finset ℕ) ∩ {chX ib, chL1 ib, chL2 ib} := by simp [this]
      rw [hdis] at hm; exact notMem_empty _ hm
  · intro a
    let ia : Fin 40 := ⟨off + a.1, by omega⟩
    have hca := cherries_props ia
    have ha := ht a
    refine ⟨fun h => hca.2.2.2.2.2.2.2.2.1 ?_, fun h => hca.2.2.2.2.2.2.2.2.2.1 ?_, fun h => hca.2.2.2.2.2.2.2.2.2.2.1 ?_⟩
    · exact pos_inj_same_class hca.1 hca.2.1 (hca.2.2.2.2.2.1.trans (hec a)) (hca.2.2.2.2.2.2.1.trans (hec a)) (ha.1.symm.trans ((congrArg Fin.val h).trans ha.2.1))
    · exact pos_inj_same_class hca.1 hca.2.2.1 (hca.2.2.2.2.2.1.trans (hec a)) (hca.2.2.2.2.2.2.2.1.trans (hec a)) (ha.1.symm.trans ((congrArg Fin.val h).trans ha.2.2))
    · exact pos_inj_same_class hca.2.1 hca.2.2.1 (hca.2.2.2.2.2.2.1.trans (hec a)) (hca.2.2.2.2.2.2.2.1.trans (hec a)) (ha.2.1.symm.trans ((congrArg Fin.val h).trans ha.2.2))

lemma short_pair_implies_xor {a : Lab} (ha : Enc (fn a)) {π : ℕ → ℕ}
    (hπD : ∀ x ∈ D, π x ∈ D) (hπq : ∀ x ∈ D, q (π x) = fn a x)
    (hπinj : Set.InjOn π (↑D : Set ℕ))
    {r x y : ℕ} (hr : r < 175) (hx : x < 171) (hy : y < 171) (hxy : x ≠ y)
    (hrow : row r = {x, y}) (hsh : short a r) :
    popcnt169 (JG11.tag (π x) ^^^ JG11.tag (π y)) ≤ 80 ∨
    popcnt169 ((JG11.tag (π x) ^^^ JG11.tag (π y)) ^^^ JG11.ker) ≤ 80 := by
  have h1 := (short_iff ha hπD hπq (mem_range.mpr hr)).mp hsh
  rw [hrow, image_insert, image_singleton] at h1
  have hπne : π x ≠ π y := fun h => hxy (hπinj (mem_range.mpr hx) (mem_range.mpr hy) h)
  have hnotmem : π x ∉ ({π y} : Finset ℕ) := by simp [hπne]
  have hts : tagSum ({π x, π y} : Finset ℕ) = JG11.tag (π x) ^^^ JG11.tag (π y) := by
    rw [tagSum_insert hnotmem]
    change JG11.tag (π x) ^^^ tagSum (insert (π y) ∅) = _
    rw [tagSum_insert (notMem_empty _), tagSum_empty, Nat.xor_zero]
  rw [hts] at h1
  exact h1

lemma cherryGood_mkLab0_implies (p : ProdPerm) (idx : Fin 40) (hg : cherryGood (mkLab0 p) idx) :
    (∀ h0 : idx.1 < 16,
      let t := trip0 ⟨idx.1, h0⟩
      G0 (p.1 t.1) (p.1 t.2.1) = true ∧ G0 (p.1 t.1) (p.1 t.2.2) = true) ∧
    (∀ h1 : 16 ≤ idx.1 ∧ idx.1 < 24,
      let t := trip1 ⟨idx.1 - 16, by omega⟩
      G1 (p.2.1 t.1) (p.2.1 t.2.1) = true ∧ G1 (p.2.1 t.1) (p.2.1 t.2.2) = true) ∧
    (∀ h2 : 24 ≤ idx.1 ∧ idx.1 < 32,
      let t := trip2 ⟨idx.1 - 24, by omega⟩
      G2 (p.2.2.1 t.1) (p.2.2.1 t.2.1) = true ∧ G2 (p.2.2.1 t.1) (p.2.2.1 t.2.2) = true) ∧
    (∀ h3 : 32 ≤ idx.1,
      let t := trip3 ⟨idx.1 - 32, by have := idx.2; omega⟩
      G3 (p.2.2.2 t.1) (p.2.2.2 t.2.1) = true ∧ G3 (p.2.2.2 t.1) (p.2.2.2 t.2.2) = true) := by
  have hc := cherries_props idx
  have ha : Enc (fn (mkLab0 p)) := mkLab0_enc p
  have hπD : ∀ x ∈ D, mkPerm0 p x ∈ D := fun x hx => mem_range.mpr (mkPerm0_lt p x (mem_range.mp hx))
  have hπq : ∀ x ∈ D, q (mkPerm0 p x) = fn (mkLab0 p) x := fun x hx => (fn_labOf (mkPerm0 p) (mkPerm0_lt p) hx).symm
  have hsh1 := short_pair_implies_xor ha hπD hπq (mkPerm0_inj p) hc.2.2.2.1 hc.1 hc.2.1 hc.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.1 hg.1
  have hsh2 := short_pair_implies_xor ha hπD hπq (mkPerm0_inj p) hc.2.2.2.2.1 hc.1 hc.2.2.1 hc.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.1 hg.2
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
  · have hec : cherryExpectedClass idx.1 = 0 := by simp [cherryExpectedClass, Nat.blt_eq, h0]
    have hcx := hc.2.2.2.2.2.1.trans hec
    have hcl1 := hc.2.2.2.2.2.2.1.trans hec
    have hcl2 := hc.2.2.2.2.2.2.2.1.trans hec
    simp only [mkPerm0, dif_pos hc.1, dif_pos hc.2.1, dif_pos hc.2.2.1, hcx, hcl1, hcl2, ↓reduceDIte] at hsh1 hsh2
    have hdist := (trip_disj_dist 0 0 (by omega) (fun i => by simp [cherryExpectedClass, Nat.blt_eq, i.2]) trip0 (fun i => ⟨by simp [trip0], by simp [trip0], by simp [trip0]⟩)).2 ⟨idx.1, h0⟩
    exact ⟨short_implies_gFn cert0.2.1 cert_gt_ok.1 (fun h => hdist.1 (p.1.injective h)) hsh1,
           short_implies_gFn cert0.2.1 cert_gt_ok.1 (fun h => hdist.2.1 (p.1.injective h)) hsh2⟩
  · have hec : cherryExpectedClass idx.1 = 1 := by
      simp only [cherryExpectedClass, Nat.blt_eq]; rw [if_neg (by omega), if_pos (by omega)]
    have hcx := hc.2.2.2.2.2.1.trans hec
    have hcl1 := hc.2.2.2.2.2.2.1.trans hec
    have hcl2 := hc.2.2.2.2.2.2.2.1.trans hec
    have hidx : (⟨16 + (idx.1 - 16), by omega⟩ : Fin 40) = idx := Fin.ext (by dsimp only; have := idx.2; omega)
    simp only [mkPerm0, dif_pos hc.1, dif_pos hc.2.1, dif_pos hc.2.2.1, hcx, hcl1, hcl2, Nat.one_ne_zero, ↓reduceDIte] at hsh1 hsh2
    have hdist := (trip_disj_dist 16 1 (by omega) (fun i => by simp only [cherryExpectedClass, Nat.blt_eq]; rw [if_neg (by omega), if_pos (by omega)]) trip1 (fun _ => ⟨rfl, rfl, rfl⟩)).2 ⟨idx.1 - 16, by omega⟩
    dsimp only [trip1] at hdist ⊢
    simp only [hidx] at hdist ⊢
    exact ⟨short_implies_gFn cert1.2.1 cert_gt_ok.2.1 (fun h => hdist.1 (p.2.1.injective h)) hsh1,
           short_implies_gFn cert1.2.1 cert_gt_ok.2.1 (fun h => hdist.2.1 (p.2.1.injective h)) hsh2⟩
  · have hec : cherryExpectedClass idx.1 = 2 := by
      simp only [cherryExpectedClass, Nat.blt_eq]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hcx := hc.2.2.2.2.2.1.trans hec
    have hcl1 := hc.2.2.2.2.2.2.1.trans hec
    have hcl2 := hc.2.2.2.2.2.2.2.1.trans hec
    have hidx : (⟨24 + (idx.1 - 24), by omega⟩ : Fin 40) = idx := Fin.ext (by dsimp only; have := idx.2; omega)
    simp only [mkPerm0, dif_pos hc.1, dif_pos hc.2.1, dif_pos hc.2.2.1, hcx, hcl1, hcl2,
      show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceDIte] at hsh1 hsh2
    have hdist := (trip_disj_dist 24 2 (by omega) (fun i => by simp only [cherryExpectedClass, Nat.blt_eq]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]) trip2 (fun _ => ⟨rfl, rfl, rfl⟩)).2 ⟨idx.1 - 24, by omega⟩
    dsimp only [trip2] at hdist ⊢
    simp only [hidx] at hdist ⊢
    exact ⟨short_implies_gFn cert2.2.1 cert_gt_ok.2.2.1 (fun h => hdist.1 (p.2.2.1.injective h)) hsh1,
           short_implies_gFn cert2.2.1 cert_gt_ok.2.2.1 (fun h => hdist.2.1 (p.2.2.1.injective h)) hsh2⟩
  · have hec : cherryExpectedClass idx.1 = 3 := by
      simp only [cherryExpectedClass, Nat.blt_eq]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hcx := hc.2.2.2.2.2.1.trans hec
    have hcl1 := hc.2.2.2.2.2.2.1.trans hec
    have hcl2 := hc.2.2.2.2.2.2.2.1.trans hec
    have hidx : (⟨32 + (idx.1 - 32), by omega⟩ : Fin 40) = idx := Fin.ext (by dsimp only; have := idx.2; omega)
    simp only [mkPerm0, dif_pos hc.1, dif_pos hc.2.1, dif_pos hc.2.2.1, hcx, hcl1, hcl2,
      show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceDIte] at hsh1 hsh2
    have hdist := (trip_disj_dist 32 3 (by omega) (fun i => by simp only [cherryExpectedClass, Nat.blt_eq]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]) trip3 (fun _ => ⟨rfl, rfl, rfl⟩)).2 ⟨idx.1 - 32, by have := idx.2; omega⟩
    dsimp only [trip3] at hdist ⊢
    simp only [hidx] at hdist ⊢
    exact ⟨short_implies_gFn cert3.2.1 cert_gt_ok.2.2.2 (fun h => hdist.1 (p.2.2.2.injective h)) hsh1,
           short_implies_gFn cert3.2.1 cert_gt_ok.2.2.2 (fun h => hdist.2.1 (p.2.2.2.injective h)) hsh2⟩

lemma cherryGood_mkLab1_implies (p : ProdPerm) (idx : Fin 40) (hg : cherryGood (mkLab1 p) idx) :
    (∀ h0 : idx.1 < 16,
      let t := trip0 ⟨idx.1, h0⟩
      G0 (p.1 t.1) (p.1 t.2.1) = true ∧ G0 (p.1 t.1) (p.1 t.2.2) = true) ∧
    (∀ h1 : 16 ≤ idx.1 ∧ idx.1 < 24,
      let t := trip1 ⟨idx.1 - 16, by omega⟩
      G2 (p.2.1 t.1) (p.2.1 t.2.1) = true ∧ G2 (p.2.1 t.1) (p.2.1 t.2.2) = true) ∧
    (∀ h2 : 24 ≤ idx.1 ∧ idx.1 < 32,
      let t := trip2 ⟨idx.1 - 24, by omega⟩
      G1 (p.2.2.1 t.1) (p.2.2.1 t.2.1) = true ∧ G1 (p.2.2.1 t.1) (p.2.2.1 t.2.2) = true) ∧
    (∀ h3 : 32 ≤ idx.1,
      let t := trip3 ⟨idx.1 - 32, by have := idx.2; omega⟩
      G3 (p.2.2.2 t.1) (p.2.2.2 t.2.1) = true ∧ G3 (p.2.2.2 t.1) (p.2.2.2 t.2.2) = true) := by
  have hc := cherries_props idx
  have ha : Enc (fn (mkLab1 p)) := mkLab1_enc p
  have hπD : ∀ x ∈ D, mkPerm1 p x ∈ D := fun x hx => mem_range.mpr (mkPerm1_lt p x (mem_range.mp hx))
  have hπq : ∀ x ∈ D, q (mkPerm1 p x) = fn (mkLab1 p) x := fun x hx => (fn_labOf (mkPerm1 p) (mkPerm1_lt p) hx).symm
  have hsh1 := short_pair_implies_xor ha hπD hπq (mkPerm1_inj p) hc.2.2.2.1 hc.1 hc.2.1 hc.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.1 hg.1
  have hsh2 := short_pair_implies_xor ha hπD hπq (mkPerm1_inj p) hc.2.2.2.2.1 hc.1 hc.2.2.1 hc.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.1 hg.2
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
  · have hec : cherryExpectedClass idx.1 = 0 := by simp [cherryExpectedClass, Nat.blt_eq, h0]
    have hcx := hc.2.2.2.2.2.1.trans hec
    have hcl1 := hc.2.2.2.2.2.2.1.trans hec
    have hcl2 := hc.2.2.2.2.2.2.2.1.trans hec
    simp only [mkPerm1, dif_pos hc.1, dif_pos hc.2.1, dif_pos hc.2.2.1, hcx, hcl1, hcl2, ↓reduceDIte] at hsh1 hsh2
    have hdist := (trip_disj_dist 0 0 (by omega) (fun i => by simp [cherryExpectedClass, Nat.blt_eq, i.2]) trip0 (fun i => ⟨by simp [trip0], by simp [trip0], by simp [trip0]⟩)).2 ⟨idx.1, h0⟩
    exact ⟨short_implies_gFn cert0.2.1 cert_gt_ok.1 (fun h => hdist.1 (p.1.injective h)) hsh1,
           short_implies_gFn cert0.2.1 cert_gt_ok.1 (fun h => hdist.2.1 (p.1.injective h)) hsh2⟩
  · have hec : cherryExpectedClass idx.1 = 1 := by
      simp only [cherryExpectedClass, Nat.blt_eq]; rw [if_neg (by omega), if_pos (by omega)]
    have hcx := hc.2.2.2.2.2.1.trans hec
    have hcl1 := hc.2.2.2.2.2.2.1.trans hec
    have hcl2 := hc.2.2.2.2.2.2.2.1.trans hec
    have hidx : (⟨16 + (idx.1 - 16), by omega⟩ : Fin 40) = idx := Fin.ext (by dsimp only; have := idx.2; omega)
    simp only [mkPerm1, dif_pos hc.1, dif_pos hc.2.1, dif_pos hc.2.2.1, hcx, hcl1, hcl2, Nat.one_ne_zero, ↓reduceDIte] at hsh1 hsh2
    have hdist := (trip_disj_dist 16 1 (by omega) (fun i => by simp only [cherryExpectedClass, Nat.blt_eq]; rw [if_neg (by omega), if_pos (by omega)]) trip1 (fun _ => ⟨rfl, rfl, rfl⟩)).2 ⟨idx.1 - 16, by omega⟩
    dsimp only [trip1] at hdist ⊢
    simp only [hidx] at hdist ⊢
    exact ⟨short_implies_gFn cert2.2.1 cert_gt_ok.2.2.1 (fun h => hdist.1 (p.2.1.injective h)) hsh1,
           short_implies_gFn cert2.2.1 cert_gt_ok.2.2.1 (fun h => hdist.2.1 (p.2.1.injective h)) hsh2⟩
  · have hec : cherryExpectedClass idx.1 = 2 := by
      simp only [cherryExpectedClass, Nat.blt_eq]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hcx := hc.2.2.2.2.2.1.trans hec
    have hcl1 := hc.2.2.2.2.2.2.1.trans hec
    have hcl2 := hc.2.2.2.2.2.2.2.1.trans hec
    have hidx : (⟨24 + (idx.1 - 24), by omega⟩ : Fin 40) = idx := Fin.ext (by dsimp only; have := idx.2; omega)
    simp only [mkPerm1, dif_pos hc.1, dif_pos hc.2.1, dif_pos hc.2.2.1, hcx, hcl1, hcl2,
      show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceDIte] at hsh1 hsh2
    have hdist := (trip_disj_dist 24 2 (by omega) (fun i => by simp only [cherryExpectedClass, Nat.blt_eq]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]) trip2 (fun _ => ⟨rfl, rfl, rfl⟩)).2 ⟨idx.1 - 24, by omega⟩
    dsimp only [trip2] at hdist ⊢
    simp only [hidx] at hdist ⊢
    exact ⟨short_implies_gFn cert1.2.1 cert_gt_ok.2.1 (fun h => hdist.1 (p.2.2.1.injective h)) hsh1,
           short_implies_gFn cert1.2.1 cert_gt_ok.2.1 (fun h => hdist.2.1 (p.2.2.1.injective h)) hsh2⟩
  · have hec : cherryExpectedClass idx.1 = 3 := by
      simp only [cherryExpectedClass, Nat.blt_eq]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hcx := hc.2.2.2.2.2.1.trans hec
    have hcl1 := hc.2.2.2.2.2.2.1.trans hec
    have hcl2 := hc.2.2.2.2.2.2.2.1.trans hec
    have hidx : (⟨32 + (idx.1 - 32), by omega⟩ : Fin 40) = idx := Fin.ext (by dsimp only; have := idx.2; omega)
    simp only [mkPerm1, dif_pos hc.1, dif_pos hc.2.1, dif_pos hc.2.2.1, hcx, hcl1, hcl2,
      show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceDIte] at hsh1 hsh2
    have hdist := (trip_disj_dist 32 3 (by omega) (fun i => by simp only [cherryExpectedClass, Nat.blt_eq]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]) trip3 (fun _ => ⟨rfl, rfl, rfl⟩)).2 ⟨idx.1 - 32, by have := idx.2; omega⟩
    dsimp only [trip3] at hdist ⊢
    simp only [hidx] at hdist ⊢
    exact ⟨short_implies_gFn cert3.2.1 cert_gt_ok.2.2.2 (fun h => hdist.1 (p.2.2.2.injective h)) hsh1,
           short_implies_gFn cert3.2.1 cert_gt_ok.2.2.2 (fun h => hdist.2.1 (p.2.2.2.injective h)) hsh2⟩

-- Split S : Finset (Fin 40) into T0, T1, T2, T3
def split0 (S : Finset (Fin 40)) : Finset (Fin 16) := univ.filter fun i => (⟨i.1, by omega⟩ : Fin 40) ∈ S
def split1 (S : Finset (Fin 40)) : Finset (Fin 8) := univ.filter fun i => (⟨16 + i.1, by omega⟩ : Fin 40) ∈ S
def split2 (S : Finset (Fin 40)) : Finset (Fin 8) := univ.filter fun i => (⟨24 + i.1, by omega⟩ : Fin 40) ∈ S
def split3 (S : Finset (Fin 40)) : Finset (Fin 8) := univ.filter fun i => (⟨32 + i.1, by omega⟩ : Fin 40) ∈ S

def emb0 : Fin 16 → Fin 40 := fun i => ⟨i.1, by omega⟩
def emb1 : Fin 8 → Fin 40 := fun i => ⟨16 + i.1, by omega⟩
def emb2 : Fin 8 → Fin 40 := fun i => ⟨24 + i.1, by omega⟩
def emb3 : Fin 8 → Fin 40 := fun i => ⟨32 + i.1, by omega⟩

def unsplit (T0 : Finset (Fin 16)) (T1 T2 T3 : Finset (Fin 8)) : Finset (Fin 40) :=
  T0.image emb0 ∪ T1.image emb1 ∪ T2.image emb2 ∪ T3.image emb3

lemma card_unsplit (T0 : Finset (Fin 16)) (T1 T2 T3 : Finset (Fin 8)) :
    (unsplit T0 T1 T2 T3).card = T0.card + T1.card + T2.card + T3.card := by
  unfold unsplit
  have h1 : Disjoint (T0.image emb0) (T1.image emb1) := by
    rw [disjoint_left]; intro z hz1 hz2
    obtain ⟨a, _, rfl⟩ := mem_image.mp hz1; obtain ⟨b, _, heq⟩ := mem_image.mp hz2
    have := congrArg Fin.val heq; dsimp [emb0, emb1] at this; omega
  have h2 : Disjoint (T0.image emb0 ∪ T1.image emb1) (T2.image emb2) := by
    rw [disjoint_left]; intro z hz1 hz2
    obtain ⟨b, _, rfl⟩ := mem_image.mp hz2
    rcases mem_union.mp hz1 with h' | h'
    · obtain ⟨a, _, heq⟩ := mem_image.mp h'; have := congrArg Fin.val heq; dsimp [emb0, emb2] at this; omega
    · obtain ⟨a, _, heq⟩ := mem_image.mp h'; have := congrArg Fin.val heq; dsimp [emb1, emb2] at this; omega
  have h3 : Disjoint (T0.image emb0 ∪ T1.image emb1 ∪ T2.image emb2) (T3.image emb3) := by
    rw [disjoint_left]; intro z hz1 hz2
    obtain ⟨b, _, rfl⟩ := mem_image.mp hz2
    rcases mem_union.mp hz1 with h' | h'
    · rcases mem_union.mp h' with h'' | h''
      · obtain ⟨a, _, heq⟩ := mem_image.mp h''; have := congrArg Fin.val heq; dsimp [emb0, emb3] at this; omega
      · obtain ⟨a, _, heq⟩ := mem_image.mp h''; have := congrArg Fin.val heq; dsimp [emb1, emb3] at this; omega
    · obtain ⟨a, _, heq⟩ := mem_image.mp h'; have := congrArg Fin.val heq; dsimp [emb2, emb3] at this; omega
  have i0 : Function.Injective emb0 := fun a b h => Fin.ext (by simpa [emb0] using congrArg Fin.val h)
  have i1 : Function.Injective emb1 := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [emb1] at this; omega)
  have i2 : Function.Injective emb2 := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [emb2] at this; omega)
  have i3 : Function.Injective emb3 := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [emb3] at this; omega)
  rw [card_union_of_disjoint h3, card_union_of_disjoint h2, card_union_of_disjoint h1,
      card_image_of_injective T0 i0, card_image_of_injective T1 i1,
      card_image_of_injective T2 i2, card_image_of_injective T3 i3]

lemma unsplit_split (S : Finset (Fin 40)) :
    unsplit (split0 S) (split1 S) (split2 S) (split3 S) = S := by
  ext z
  simp only [unsplit, split0, split1, split2, split3, emb0, emb1, emb2, emb3,
    mem_union, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) <;> exact hi
  · intro hz
    by_cases h0 : z.1 < 16
    · left; left; left; exact ⟨⟨z.1, h0⟩, hz, rfl⟩
    · by_cases h1 : z.1 < 24
      · left; left; right
        have heq : (⟨16 + (z.1 - 16), by omega⟩ : Fin 40) = z := Fin.ext (by dsimp; omega)
        exact ⟨⟨z.1 - 16, by omega⟩, heq ▸ hz, heq⟩
      · by_cases h2 : z.1 < 32
        · left; right
          have heq : (⟨24 + (z.1 - 24), by omega⟩ : Fin 40) = z := Fin.ext (by dsimp; omega)
          exact ⟨⟨z.1 - 24, by omega⟩, heq ▸ hz, heq⟩
        · right
          have heq : (⟨32 + (z.1 - 32), by omega⟩ : Fin 40) = z := Fin.ext (by dsimp; omega)
          exact ⟨⟨z.1 - 32, by omega⟩, heq ▸ hz, heq⟩

lemma split_card_sum (S : Finset (Fin 40)) :
    (split0 S).card + (split1 S).card + (split2 S).card + (split3 S).card = S.card := by
  rw [← card_unsplit, unsplit_split]

lemma split_unsplit (T0 : Finset (Fin 16)) (T1 T2 T3 : Finset (Fin 8)) :
    split0 (unsplit T0 T1 T2 T3) = T0 ∧
    split1 (unsplit T0 T1 T2 T3) = T1 ∧
    split2 (unsplit T0 T1 T2 T3) = T2 ∧
    split3 (unsplit T0 T1 T2 T3) = T3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; simp only [split0, unsplit, emb0, emb1, emb2, emb3, mem_filter, mem_univ, true_and, mem_union, mem_image]
    constructor
    · rintro (((⟨a, ha, he⟩ | ⟨a, _, he⟩) | ⟨a, _, he⟩) | ⟨a, _, he⟩)
      · exact (Fin.ext (by simpa using congrArg Fin.val he) : a = i) ▸ ha
      · exfalso; have := congrArg Fin.val he; dsimp at this; omega
      · exfalso; have := congrArg Fin.val he; dsimp at this; omega
      · exfalso; have := congrArg Fin.val he; dsimp at this; omega
    · intro hi; left; left; left; exact ⟨i, hi, rfl⟩
  · ext i; simp only [split1, unsplit, emb0, emb1, emb2, emb3, mem_filter, mem_univ, true_and, mem_union, mem_image]
    constructor
    · rintro (((⟨a, _, he⟩ | ⟨a, ha, he⟩) | ⟨a, _, he⟩) | ⟨a, _, he⟩)
      · exfalso; have := congrArg Fin.val he; dsimp at this; omega
      · exact (Fin.ext (by have := congrArg Fin.val he; dsimp at this; omega) : a = i) ▸ ha
      · exfalso; have := congrArg Fin.val he; dsimp at this; omega
      · exfalso; have := congrArg Fin.val he; dsimp at this; omega
    · intro hi; left; left; right; exact ⟨i, hi, rfl⟩
  · ext i; simp only [split2, unsplit, emb0, emb1, emb2, emb3, mem_filter, mem_univ, true_and, mem_union, mem_image]
    constructor
    · rintro (((⟨a, _, he⟩ | ⟨a, _, he⟩) | ⟨a, ha, he⟩) | ⟨a, _, he⟩)
      · exfalso; have := congrArg Fin.val he; dsimp at this; omega
      · exfalso; have := congrArg Fin.val he; dsimp at this; omega
      · exact (Fin.ext (by have := congrArg Fin.val he; dsimp at this; omega) : a = i) ▸ ha
      · exfalso; have := congrArg Fin.val he; dsimp at this; omega
    · intro hi; left; right; exact ⟨i, hi, rfl⟩
  · ext i; simp only [split3, unsplit, emb0, emb1, emb2, emb3, mem_filter, mem_univ, true_and, mem_union, mem_image]
    constructor
    · rintro (((⟨a, _, he⟩ | ⟨a, _, he⟩) | ⟨a, _, he⟩) | ⟨a, ha, he⟩)
      · exfalso; have := congrArg Fin.val he; dsimp at this; omega
      · exfalso; have := congrArg Fin.val he; dsimp at this; omega
      · exfalso; have := congrArg Fin.val he; dsimp at this; omega
      · exact (Fin.ext (by have := congrArg Fin.val he; dsimp at this; omega) : a = i) ▸ ha
    · intro hi; right; exact ⟨i, hi, rfl⟩

lemma sumRange_eq_sum (n : ℕ) (f : ℕ → ℕ) :
    sumRange n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => rw [sumRange, sum_range_succ, ih]

lemma sum_powerset13_eq_sumFinalNum (F : ℕ → ℕ → ℕ → ℕ → ℕ) :
    ∑ S ∈ (univ : Finset (Fin 40)).powersetCard 13,
      F (split0 S).card (split1 S).card (split2 S).card (split3 S).card =
    ∑ r0 ∈ range 14, ∑ r1 ∈ range 9, ∑ r2 ∈ range 9,
      if r0 + r1 + r2 ≤ 13 ∧ 13 - (r0 + r1 + r2) ≤ 8 then
        Nat.choose 16 r0 * Nat.choose 8 r1 * Nat.choose 8 r2 * Nat.choose 8 (13 - (r0 + r1 + r2)) *
        F r0 r1 r2 (13 - (r0 + r1 + r2))
      else 0 := by
  let idxSet : Finset (ℕ × ℕ × ℕ) :=
    (range 14 ×ˢ (range 9 ×ˢ range 9)).filter fun t => t.1 + t.2.1 + t.2.2 ≤ 13 ∧ 13 - (t.1 + t.2.1 + t.2.2) ≤ 8
  let key : Finset (Fin 40) → ℕ × ℕ × ℕ := fun S => ((split0 S).card, (split1 S).card, (split2 S).card)
  have hmaps : ∀ S ∈ (univ : Finset (Fin 40)).powersetCard 13, key S ∈ idxSet := by
    intro S hS
    have hcard := (mem_powersetCard.mp hS).2
    have hsum := (split_card_sum S).trans hcard
    have h0 : (split0 S).card < 14 := by omega
    have h1 : (split1 S).card < 9 := Nat.lt_succ_of_le ((card_le_univ _).trans (by simp))
    have h2 : (split2 S).card < 9 := Nat.lt_succ_of_le ((card_le_univ _).trans (by simp))
    have h3 : (split3 S).card ≤ 8 := (card_le_univ _).trans (by simp)
    simp only [idxSet, key, mem_filter, mem_product, mem_range]
    exact ⟨⟨h0, h1, h2⟩, by omega, by omega⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ t ∈ idxSet,
      (∑ S ∈ ((univ : Finset (Fin 40)).powersetCard 13).filter (fun S => key S = t),
        F (split0 S).card (split1 S).card (split2 S).card (split3 S).card) =
      Nat.choose 16 t.1 * Nat.choose 8 t.2.1 * Nat.choose 8 t.2.2 * Nat.choose 8 (13 - (t.1 + t.2.1 + t.2.2)) *
      F t.1 t.2.1 t.2.2 (13 - (t.1 + t.2.1 + t.2.2)) := by
    intro ⟨r0, r1, r2⟩ ht
    simp only [idxSet, mem_filter, mem_product, mem_range] at ht
    let r3 := 13 - (r0 + r1 + r2)
    have hconst : ∀ S ∈ ((univ : Finset (Fin 40)).powersetCard 13).filter (fun S => key S = (r0, r1, r2)),
        F (split0 S).card (split1 S).card (split2 S).card (split3 S).card = F r0 r1 r2 r3 := by
      intro S hS
      obtain ⟨hS13, hk⟩ := mem_filter.mp hS
      have hcard := (mem_powersetCard.mp hS13).2
      have hsum := (split_card_sum S).trans hcard
      have e0 := (Prod.mk.inj hk).1
      have e1 := (Prod.mk.inj (Prod.mk.inj hk).2).1
      have e2 := (Prod.mk.inj (Prod.mk.inj hk).2).2
      have e3 : (split3 S).card = r3 := by omega
      rw [e0, e1, e2, e3]
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
    let P := (univ : Finset (Fin 16)).powersetCard r0 ×ˢ
      ((univ : Finset (Fin 8)).powersetCard r1 ×ˢ
       ((univ : Finset (Fin 8)).powersetCard r2 ×ˢ
        (univ : Finset (Fin 8)).powersetCard r3))
    have hcard_eq : (((univ : Finset (Fin 40)).powersetCard 13).filter (fun S => key S = (r0, r1, r2))).card = P.card := by
      refine card_bij (fun S _ => (split0 S, split1 S, split2 S, split3 S))
        (fun S hS => ?_) (fun S1 _ S2 _ h => ?_) (fun q hq => ?_)
      · obtain ⟨hS13, hk⟩ := mem_filter.mp hS
        have hcard := (mem_powersetCard.mp hS13).2
        have hsum := (split_card_sum S).trans hcard
        have e0 := (Prod.mk.inj hk).1
        have e1 := (Prod.mk.inj (Prod.mk.inj hk).2).1
        have e2 := (Prod.mk.inj (Prod.mk.inj hk).2).2
        simp only [P, mem_product, mem_powersetCard, subset_univ, true_and]
        exact ⟨e0, e1, e2, by omega⟩
      · have e0 := (Prod.mk.inj h).1
        have e1 := (Prod.mk.inj (Prod.mk.inj h).2).1
        have e2 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
        have e3 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
        rw [← unsplit_split S1, ← unsplit_split S2, e0, e1, e2, e3]
      · rcases q with ⟨T0, T1, T2, T3⟩
        simp only [P, mem_product, mem_powersetCard, subset_univ, true_and] at hq
        obtain ⟨hs0, hs1, hs2, hs3⟩ := split_unsplit T0 T1 T2 T3
        refine ⟨unsplit T0 T1 T2 T3, ?_, by simp only [hs0, hs1, hs2, hs3]⟩
        simp only [mem_filter, mem_powersetCard, subset_univ, true_and, key, card_unsplit,
          hs0, hs1, hs2, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2]
        exact ⟨by omega, trivial⟩
    rw [hcard_eq]
    simp only [P, card_product, card_powersetCard, card_univ, Fintype.card_fin]
    ring
  rw [sum_congr rfl hfib, sum_filter, sum_product]
  refine sum_congr rfl fun r0 _ => ?_
  rw [sum_product]

lemma sumFinalNum_eq_sum :
    sumFinalNum =
      ∑ r0 ∈ range 14, ∑ r1 ∈ range 9, ∑ r2 ∈ range 9,
        if r0 + r1 + r2 ≤ 13 ∧ 13 - (r0 + r1 + r2) ≤ 8 then
          Nat.choose 16 r0 * Nat.choose 8 r1 * Nat.choose 8 r2 * Nat.choose 8 (13 - (r0 + r1 + r2)) *
          (snum0.getD r0 0 * snum1.getD r1 0 * snum2.getD r2 0 * snum3.getD (13 - (r0 + r1 + r2)) 0)
        else 0 := by
  unfold sumFinalNum
  simp_rw [sumRange_eq_sum]
  refine sum_congr rfl fun r0 hr0 => sum_congr rfl fun r1 hr1 => sum_congr rfl fun r2 hr2 => ?_
  rw [mem_range] at hr0 hr1 hr2
  by_cases hc : r0 + r1 + r2 ≤ 13 ∧ 13 - (r0 + r1 + r2) ≤ 8
  · have hb : (Nat.ble (r0 + r1 + r2) 13 && Nat.ble (13 - (r0 + r1 + r2)) 8) = true := by
      simp [Nat.ble_eq, hc.1, hc.2]
    rw [if_pos hb, if_pos hc]
    rw [ch16_eq r0 (by omega), ch8_eq r1 (by omega), ch8_eq r2 (by omega), ch8_eq (13 - (r0 + r1 + r2)) hc.2]
  · have hb : (Nat.ble (r0 + r1 + r2) 13 && Nat.ble (13 - (r0 + r1 + r2)) 8) = false := by
      cases h' : (Nat.ble (r0 + r1 + r2) 13 && Nat.ble (13 - (r0 + r1 + r2)) 8)
      · rfl
      · simp only [Bool.and_eq_true, Nat.ble_eq] at h'; exact absurd h' hc
    rw [if_neg (by rw [hb]; decide), if_neg hc]

lemma sumFinalNum_swap_eq :
    (∑ r0 ∈ range 14, ∑ r1 ∈ range 9, ∑ r2 ∈ range 9,
      if r0 + r1 + r2 ≤ 13 ∧ 13 - (r0 + r1 + r2) ≤ 8 then
        Nat.choose 16 r0 * Nat.choose 8 r1 * Nat.choose 8 r2 * Nat.choose 8 (13 - (r0 + r1 + r2)) *
        (snum0.getD r0 0 * snum2.getD r1 0 * snum1.getD r2 0 * snum3.getD (13 - (r0 + r1 + r2)) 0)
      else 0) = sumFinalNum := by
  rw [sumFinalNum_eq_sum]
  refine sum_congr rfl fun r0 _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r1 _ => sum_congr rfl fun r2 _ => ?_
  have hadd : r0 + r2 + r1 = r0 + r1 + r2 := by omega
  rw [hadd]
  split_ifs <;> ring

-- Abstract section parameterized by popA, pairOKA, closeA (NEVER touches univ : Finset Lab!)
section MainAbstract

variable (popA pairOKA closeA : Finset (Fin 171 → Fin 16814))
  (hpop : ∀ a, a ∈ popA ↔ Enc (fn a))
  (hpair : ∀ a, a ∈ pairOKA ↔ a ∈ popA ∧ ∀ i ∈ range 175, (row i).card = 2 → short a i)
  (hclose : ∀ a, a ∈ closeA ↔ a ∈ popA ∧ ∃ b ∈ pairOKA, (D.filter fun x => fn a x ≠ fn b x).card ≤ 18)

include hpop hpair hclose

lemma closeA_many_good {a : Lab} (ha : a ∈ closeA) :
    22 ≤ ((univ : Finset (Fin 40)).filter fun idx => cherryGood a idx).card := by
  obtain ⟨_, b, hb, hdiff⟩ := (hclose a).mp ha
  have hb_pairs := ((hpair b).mp hb).2
  let diff := D.filter fun x => fn a x ≠ fn b x
  let bad := (univ : Finset (Fin 40)).filter fun idx => ¬ cherryGood a idx
  have hbad_le : bad.card ≤ diff.card := by
    have hex : ∀ idx ∈ bad, ∃ x ∈ diff, x ∈ ({chX idx, chL1 idx, chL2 idx} : Finset ℕ) := by
      intro idx hidx
      simp only [bad, mem_filter, mem_univ, true_and, cherryGood, not_and_or] at hidx
      have hc := cherries_props idx
      by_contra hall
      push_neg at hall
      have hsame_r : ∀ r, row r ⊆ {chX idx, chL1 idx, chL2 idx} → r < 175 → (row r).card = 2 → short a r := by
        intro r hrsub hrlt hrcard
        obtain ⟨V, hVm, hVmr, hVcard⟩ := hb_pairs r (mem_range.mpr hrlt) hrcard
        have him : (row r).image (fn a) = (row r).image (fn b) := by
          refine image_congr fun x hx => ?_
          have hxD : x ∈ D := (filter_subset _ _) hx
          by_contra hne
          exact hall x (mem_filter.mpr ⟨hxD, hne⟩) (hrsub hx)
        exact ⟨V, hVm, by simpa only [matchR, him] using hVmr, hVcard⟩
      rcases hidx with h1 | h2
      · exact h1 (hsame_r (chR1 idx) (by rw [hc.2.2.2.2.2.2.2.2.2.2.2.1]; intro z hz; simp at hz ⊢; tauto) hc.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      · exact h2 (hsame_r (chR2 idx) (by rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.1]; intro z hz; simp at hz ⊢; tauto) hc.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    have hinj : Set.InjOn (fun idx => if h : idx ∈ bad then Classical.choose (hex idx h) else 0) (↑bad : Set (Fin 40)) := by
      intro i hi j hj heq
      have hi' : i ∈ bad := mem_coe.mp hi
      have hj' : j ∈ bad := mem_coe.mp hj
      simp only [dif_pos hi', dif_pos hj'] at heq
      by_contra hne
      have hdis := cherries_disj i j hne
      have hm : Classical.choose (hex i hi') ∈ ({chX i, chL1 i, chL2 i} : Finset ℕ) ∩ {chX j, chL1 j, chL2 j} :=
        mem_inter.mpr ⟨(Classical.choose_spec (hex i hi')).2, heq ▸ (Classical.choose_spec (hex j hj')).2⟩
      rw [hdis] at hm; exact notMem_empty _ hm
    refine card_le_card_of_injOn (fun idx => if h : idx ∈ bad then Classical.choose (hex idx h) else 0)
      (fun idx hidx => by
        have hidx' : idx ∈ bad := mem_coe.mp hidx
        simp only [mem_coe, dif_pos hidx']
        exact (Classical.choose_spec (hex idx hidx')).1) hinj
  have hdisj : Disjoint ((univ : Finset (Fin 40)).filter fun idx => cherryGood a idx) bad := by
    rw [disjoint_left]; intro idx h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hunion : ((univ : Finset (Fin 40)).filter fun idx => cherryGood a idx) ∪ bad = univ := by
    ext idx; simp only [bad, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
  have hcomp : ((univ : Finset (Fin 40)).filter fun idx => cherryGood a idx).card + bad.card = 40 := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  have hdiff' : diff.card ≤ 18 := hdiff
  omega

lemma double_count_closeA :
    497420 * closeA.card ≤
      ∑ S ∈ (univ : Finset (Fin 40)).powersetCard 13,
        (popA.filter fun a => ∀ idx ∈ S, cherryGood a idx).card := by
  rw [← choose_22_13]
  have hsub_pop : closeA ⊆ popA := fun a ha => ((hclose a).mp ha).1
  have h1 : ∀ a ∈ closeA, Nat.choose 22 13 ≤
      (((univ : Finset (Fin 40)).powersetCard 13).filter fun S => ∀ idx ∈ S, cherryGood a idx).card := by
    intro a ha
    let Gset := (univ : Finset (Fin 40)).filter fun idx => cherryGood a idx
    have heq : (((univ : Finset (Fin 40)).powersetCard 13).filter fun S => ∀ idx ∈ S, cherryGood a idx) =
        Gset.powersetCard 13 := by
      ext S
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, Gset]
      constructor
      · rintro ⟨hcard, hall⟩; exact ⟨fun idx hidx => mem_filter.mpr ⟨mem_univ _, hall idx hidx⟩, hcard⟩
      · rintro ⟨hsub, hcard⟩; exact ⟨hcard, fun idx hidx => (mem_filter.mp (hsub hidx)).2⟩
    rw [heq, card_powersetCard]
    exact Nat.choose_le_choose 13 (closeA_many_good popA pairOKA closeA hpop hpair hclose ha)
  calc Nat.choose 22 13 * closeA.card
      = ∑ _ ∈ closeA, Nat.choose 22 13 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ a ∈ closeA, (((univ : Finset (Fin 40)).powersetCard 13).filter fun S => ∀ idx ∈ S, cherryGood a idx).card :=
        sum_le_sum h1
    _ ≤ ∑ a ∈ popA, (((univ : Finset (Fin 40)).powersetCard 13).filter fun S => ∀ idx ∈ S, cherryGood a idx).card :=
        sum_le_sum_of_subset hsub_pop
    _ = ∑ S ∈ (univ : Finset (Fin 40)).powersetCard 13,
          (popA.filter fun a => ∀ idx ∈ S, cherryGood a idx).card := by
        simp_rw [card_filter]
        rw [sum_comm]

lemma pop0_filter_bound (S : Finset (Fin 40)) (hS : S.card = 13) :
    ((popA.filter isKeep).filter fun a => ∀ idx ∈ S, cherryGood a idx).card * denAll ≤
      (snum0.getD (split0 S).card 0 * snum1.getD (split1 S).card 0 *
       snum2.getD (split2 S).card 0 * snum3.getD (split3 S).card 0) *
      ((48 : ℕ).factorial * (43 : ℕ).factorial * (43 : ℕ).factorial * (37 : ℕ).factorial) := by
  let T0 := split0 S; let T1 := split1 S; let T2 := split2 S; let T3 := split3 S
  have hsum : T0.card + T1.card + T2.card + T3.card = 13 := (split_card_sum S).trans hS
  have hT0 : T0.card ≤ 13 := by omega
  have hT1 : T1.card ≤ 8 := (card_le_univ T1).trans (by simp)
  have hT2 : T2.card ≤ 8 := (card_le_univ T2).trans (by simp)
  have hT3 : T3.card ≤ 8 := (card_le_univ T3).trans (by simp)
  let F0 := (univ : Finset (Equiv.Perm (Fin 48))).filter fun π =>
    ∀ j ∈ T0, G0 (π (trip0 j).1) (π (trip0 j).2.1) = true ∧ G0 (π (trip0 j).1) (π (trip0 j).2.2) = true
  let F1 := (univ : Finset (Equiv.Perm (Fin 43))).filter fun π =>
    ∀ j ∈ T1, G1 (π (trip1 j).1) (π (trip1 j).2.1) = true ∧ G1 (π (trip1 j).1) (π (trip1 j).2.2) = true
  let F2 := (univ : Finset (Equiv.Perm (Fin 43))).filter fun π =>
    ∀ j ∈ T2, G2 (π (trip2 j).1) (π (trip2 j).2.1) = true ∧ G2 (π (trip2 j).1) (π (trip2 j).2.2) = true
  let F3 := (univ : Finset (Equiv.Perm (Fin 37))).filter fun π =>
    ∀ j ∈ T3, G3 (π (trip3 j).1) (π (trip3 j).2.1) = true ∧ G3 (π (trip3 j).1) (π (trip3 j).2.2) = true
  let Aset := (popA.filter isKeep).filter fun a => ∀ idx ∈ S, cherryGood a idx
  have hex : ∀ a ∈ Aset, ∃ p : ProdPerm, mkLab0 p = a := fun a ha => by
    have ha1 := (mem_filter.mp (mem_filter.mp ha).1)
    exact (exists_mkLab_of_enc ((hpop a).mp ha1.1)).1 ha1.2
  let dec : Lab → ProdPerm := fun a =>
    if h : a ∈ Aset then Classical.choose (hex a h) else (1, 1, 1, 1)
  have hsub : Aset.card ≤ (F0 ×ˢ (F1 ×ˢ (F2 ×ˢ F3))).card := by
    refine card_le_card_of_injOn dec (fun a ha => ?_) (fun a ha b hb hab => ?_)
    · have ha' : a ∈ Aset := mem_coe.mp ha
      simp only [mem_coe, dec, dif_pos ha']
      set p := Classical.choose (hex a ha')
      have hp : mkLab0 p = a := Classical.choose_spec (hex a ha')
      have hgood : ∀ idx ∈ S, cherryGood (mkLab0 p) idx := by rw [hp]; exact (mem_filter.mp ha').2
      simp only [mem_product, F0, F1, F2, F3, mem_filter, mem_univ, true_and]
      refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · have hm : (⟨j.1, by omega⟩ : Fin 40) ∈ S := (mem_filter.mp hj).2
        exact (cherryGood_mkLab0_implies p ⟨j.1, by omega⟩ (hgood _ hm)).1 j.2
      · have hm : (⟨16 + j.1, by omega⟩ : Fin 40) ∈ S := (mem_filter.mp hj).2
        have h1 := (cherryGood_mkLab0_implies p ⟨16 + j.1, by omega⟩ (hgood _ hm)).2.1 ⟨by dsimp only; omega, by dsimp only; have := j.2; omega⟩
        have heq : (⟨16 + j.1 - 16, by have := j.2; omega⟩ : Fin 8) = j := Fin.ext (by dsimp only; omega)
        simpa only [heq] using h1
      · have hm : (⟨24 + j.1, by omega⟩ : Fin 40) ∈ S := (mem_filter.mp hj).2
        have h2 := (cherryGood_mkLab0_implies p ⟨24 + j.1, by omega⟩ (hgood _ hm)).2.2.1 ⟨by dsimp only; omega, by dsimp only; have := j.2; omega⟩
        have heq : (⟨24 + j.1 - 24, by have := j.2; omega⟩ : Fin 8) = j := Fin.ext (by dsimp only; omega)
        simpa only [heq] using h2
      · have hm : (⟨32 + j.1, by omega⟩ : Fin 40) ∈ S := (mem_filter.mp hj).2
        have h3 := (cherryGood_mkLab0_implies p ⟨32 + j.1, by omega⟩ (hgood _ hm)).2.2.2 (by dsimp only; omega)
        have heq : (⟨32 + j.1 - 32, by have := j.2; omega⟩ : Fin 8) = j := Fin.ext (by dsimp only; omega)
        simpa only [heq] using h3
    · have ha' : a ∈ Aset := mem_coe.mp ha
      have hb' : b ∈ Aset := mem_coe.mp hb
      simp only [dec, dif_pos ha', dif_pos hb'] at hab
      rw [← Classical.choose_spec (hex a ha'), ← Classical.choose_spec (hex b hb'), hab]
  have hF0 : F0.card = (canonGoodPerms G0 T0.card (by omega)).card := by
    have hd := trip_disj_dist 0 0 (by omega) (fun i => by simp [cherryExpectedClass, Nat.blt_eq, i.2]) trip0 (fun i => ⟨by simp [trip0], by simp [trip0], by simp [trip0]⟩)
    exact goodPerms_eq_canon G0 trip0 hd.1 hd.2 T0 (by omega)
  have hF1 : F1.card = (canonGoodPerms G1 T1.card (by omega)).card := by
    have hd := trip_disj_dist 16 1 (by omega) (fun i => by simp only [cherryExpectedClass, Nat.blt_eq]; rw [if_neg (by omega), if_pos (by omega)]) trip1 (fun _ => ⟨rfl, rfl, rfl⟩)
    exact goodPerms_eq_canon G1 trip1 hd.1 hd.2 T1 (by omega)
  have hF2 : F2.card = (canonGoodPerms G2 T2.card (by omega)).card := by
    have hd := trip_disj_dist 24 2 (by omega) (fun i => by simp only [cherryExpectedClass, Nat.blt_eq]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]) trip2 (fun _ => ⟨rfl, rfl, rfl⟩)
    exact goodPerms_eq_canon G2 trip2 hd.1 hd.2 T2 (by omega)
  have hF3 : F3.card = (canonGoodPerms G3 T3.card (by omega)).card := by
    have hd := trip_disj_dist 32 3 (by omega) (fun i => by simp only [cherryExpectedClass, Nat.blt_eq]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]) trip3 (fun _ => ⟨rfl, rfl, rfl⟩)
    exact goodPerms_eq_canon G3 trip3 hd.1 hd.2 T3 (by omega)
  have hb0 := cert0.2.2.2 T0.card hT0 (by omega)
  have hb1 := cert1.2.2.2 T1.card hT1 (by omega)
  have hb2 := cert2.2.2.2 T2.card hT2 (by omega)
  have hb3 := cert3.2.2.2 T3.card hT3 (by omega)
  simp only [card_product] at hsub
  rw [hF0, hF1, hF2, hF3] at hsub
  have hprod : ((canonGoodPerms G0 T0.card (by omega)).card *
      ((canonGoodPerms G1 T1.card (by omega)).card *
       ((canonGoodPerms G2 T2.card (by omega)).card *
        (canonGoodPerms G3 T3.card (by omega)).card))) * denAll ≤
      (snum0.getD T0.card 0 * snum1.getD T1.card 0 * snum2.getD T2.card 0 * snum3.getD T3.card 0) *
      ((48 : ℕ).factorial * (43 : ℕ).factorial * (43 : ℕ).factorial * (37 : ℕ).factorial) := by
    have hmul4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb0 hb1) hb2) hb3
    calc _ = ((canonGoodPerms G0 T0.card (by omega)).card * dmax0) *
              ((canonGoodPerms G1 T1.card (by omega)).card * dmax1) *
              ((canonGoodPerms G2 T2.card (by omega)).card * dmax2) *
              ((canonGoodPerms G3 T3.card (by omega)).card * dmax3) := by unfold denAll; ring
      _ ≤ (snum0.getD T0.card 0 * (48 : ℕ).factorial) *
          (snum1.getD T1.card 0 * (43 : ℕ).factorial) *
          (snum2.getD T2.card 0 * (43 : ℕ).factorial) *
          (snum3.getD T3.card 0 * (37 : ℕ).factorial) := hmul4
      _ = _ := by ring
  exact le_trans (Nat.mul_le_mul_right denAll hsub) hprod

lemma pop1_filter_bound (S : Finset (Fin 40)) (hS : S.card = 13) :
    ((popA.filter isSwp).filter fun a => ∀ idx ∈ S, cherryGood a idx).card * denAll ≤
      (snum0.getD (split0 S).card 0 * snum2.getD (split1 S).card 0 *
       snum1.getD (split2 S).card 0 * snum3.getD (split3 S).card 0) *
      ((48 : ℕ).factorial * (43 : ℕ).factorial * (43 : ℕ).factorial * (37 : ℕ).factorial) := by
  let T0 := split0 S; let T1 := split1 S; let T2 := split2 S; let T3 := split3 S
  have hsum : T0.card + T1.card + T2.card + T3.card = 13 := (split_card_sum S).trans hS
  have hT0 : T0.card ≤ 13 := by omega
  have hT1 : T1.card ≤ 8 := (card_le_univ T1).trans (by simp)
  have hT2 : T2.card ≤ 8 := (card_le_univ T2).trans (by simp)
  have hT3 : T3.card ≤ 8 := (card_le_univ T3).trans (by simp)
  let F0 := (univ : Finset (Equiv.Perm (Fin 48))).filter fun π =>
    ∀ j ∈ T0, G0 (π (trip0 j).1) (π (trip0 j).2.1) = true ∧ G0 (π (trip0 j).1) (π (trip0 j).2.2) = true
  let F1 := (univ : Finset (Equiv.Perm (Fin 43))).filter fun π =>
    ∀ j ∈ T1, G2 (π (trip1 j).1) (π (trip1 j).2.1) = true ∧ G2 (π (trip1 j).1) (π (trip1 j).2.2) = true
  let F2 := (univ : Finset (Equiv.Perm (Fin 43))).filter fun π =>
    ∀ j ∈ T2, G1 (π (trip2 j).1) (π (trip2 j).2.1) = true ∧ G1 (π (trip2 j).1) (π (trip2 j).2.2) = true
  let F3 := (univ : Finset (Equiv.Perm (Fin 37))).filter fun π =>
    ∀ j ∈ T3, G3 (π (trip3 j).1) (π (trip3 j).2.1) = true ∧ G3 (π (trip3 j).1) (π (trip3 j).2.2) = true
  let Aset := (popA.filter isSwp).filter fun a => ∀ idx ∈ S, cherryGood a idx
  have hex : ∀ a ∈ Aset, ∃ p : ProdPerm, mkLab1 p = a := fun a ha => by
    have ha1 := (mem_filter.mp (mem_filter.mp ha).1)
    exact (exists_mkLab_of_enc ((hpop a).mp ha1.1)).2 ha1.2
  let dec : Lab → ProdPerm := fun a =>
    if h : a ∈ Aset then Classical.choose (hex a h) else (1, 1, 1, 1)
  have hsub : Aset.card ≤ (F0 ×ˢ (F1 ×ˢ (F2 ×ˢ F3))).card := by
    refine card_le_card_of_injOn dec (fun a ha => ?_) (fun a ha b hb hab => ?_)
    · have ha' : a ∈ Aset := mem_coe.mp ha
      simp only [mem_coe, dec, dif_pos ha']
      set p := Classical.choose (hex a ha')
      have hp : mkLab1 p = a := Classical.choose_spec (hex a ha')
      have hgood : ∀ idx ∈ S, cherryGood (mkLab1 p) idx := by rw [hp]; exact (mem_filter.mp ha').2
      simp only [mem_product, F0, F1, F2, F3, mem_filter, mem_univ, true_and]
      refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · have hm : (⟨j.1, by omega⟩ : Fin 40) ∈ S := (mem_filter.mp hj).2
        exact (cherryGood_mkLab1_implies p ⟨j.1, by omega⟩ (hgood _ hm)).1 j.2
      · have hm : (⟨16 + j.1, by omega⟩ : Fin 40) ∈ S := (mem_filter.mp hj).2
        have h1 := (cherryGood_mkLab1_implies p ⟨16 + j.1, by omega⟩ (hgood _ hm)).2.1 ⟨by dsimp only; omega, by dsimp only; have := j.2; omega⟩
        have heq : (⟨16 + j.1 - 16, by have := j.2; omega⟩ : Fin 8) = j := Fin.ext (by dsimp only; omega)
        simpa only [heq] using h1
      · have hm : (⟨24 + j.1, by omega⟩ : Fin 40) ∈ S := (mem_filter.mp hj).2
        have h2 := (cherryGood_mkLab1_implies p ⟨24 + j.1, by omega⟩ (hgood _ hm)).2.2.1 ⟨by dsimp only; omega, by dsimp only; have := j.2; omega⟩
        have heq : (⟨24 + j.1 - 24, by have := j.2; omega⟩ : Fin 8) = j := Fin.ext (by dsimp only; omega)
        simpa only [heq] using h2
      · have hm : (⟨32 + j.1, by omega⟩ : Fin 40) ∈ S := (mem_filter.mp hj).2
        have h3 := (cherryGood_mkLab1_implies p ⟨32 + j.1, by omega⟩ (hgood _ hm)).2.2.2 (by dsimp only; omega)
        have heq : (⟨32 + j.1 - 32, by have := j.2; omega⟩ : Fin 8) = j := Fin.ext (by dsimp only; omega)
        simpa only [heq] using h3
    · have ha' : a ∈ Aset := mem_coe.mp ha
      have hb' : b ∈ Aset := mem_coe.mp hb
      simp only [dec, dif_pos ha', dif_pos hb'] at hab
      rw [← Classical.choose_spec (hex a ha'), ← Classical.choose_spec (hex b hb'), hab]
  have hF0 : F0.card = (canonGoodPerms G0 T0.card (by omega)).card := by
    have hd := trip_disj_dist 0 0 (by omega) (fun i => by simp [cherryExpectedClass, Nat.blt_eq, i.2]) trip0 (fun i => ⟨by simp [trip0], by simp [trip0], by simp [trip0]⟩)
    exact goodPerms_eq_canon G0 trip0 hd.1 hd.2 T0 (by omega)
  have hF1 : F1.card = (canonGoodPerms G2 T1.card (by omega)).card := by
    have hd := trip_disj_dist 16 1 (by omega) (fun i => by simp only [cherryExpectedClass, Nat.blt_eq]; rw [if_neg (by omega), if_pos (by omega)]) trip1 (fun _ => ⟨rfl, rfl, rfl⟩)
    exact goodPerms_eq_canon G2 trip1 hd.1 hd.2 T1 (by omega)
  have hF2 : F2.card = (canonGoodPerms G1 T2.card (by omega)).card := by
    have hd := trip_disj_dist 24 2 (by omega) (fun i => by simp only [cherryExpectedClass, Nat.blt_eq]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]) trip2 (fun _ => ⟨rfl, rfl, rfl⟩)
    exact goodPerms_eq_canon G1 trip2 hd.1 hd.2 T2 (by omega)
  have hF3 : F3.card = (canonGoodPerms G3 T3.card (by omega)).card := by
    have hd := trip_disj_dist 32 3 (by omega) (fun i => by simp only [cherryExpectedClass, Nat.blt_eq]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]) trip3 (fun _ => ⟨rfl, rfl, rfl⟩)
    exact goodPerms_eq_canon G3 trip3 hd.1 hd.2 T3 (by omega)
  have hb0 := cert0.2.2.2 T0.card hT0 (by omega)
  have hb1 := cert2.2.2.2 T1.card hT1 (by omega)
  have hb2 := cert1.2.2.2 T2.card hT2 (by omega)
  have hb3 := cert3.2.2.2 T3.card hT3 (by omega)
  simp only [card_product] at hsub
  rw [hF0, hF1, hF2, hF3] at hsub
  have hprod : ((canonGoodPerms G0 T0.card (by omega)).card *
      ((canonGoodPerms G2 T1.card (by omega)).card *
       ((canonGoodPerms G1 T2.card (by omega)).card *
        (canonGoodPerms G3 T3.card (by omega)).card))) * denAll ≤
      (snum0.getD T0.card 0 * snum2.getD T1.card 0 * snum1.getD T2.card 0 * snum3.getD T3.card 0) *
      ((48 : ℕ).factorial * (43 : ℕ).factorial * (43 : ℕ).factorial * (37 : ℕ).factorial) := by
    have hmul4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb0 hb1) hb2) hb3
    calc _ = ((canonGoodPerms G0 T0.card (by omega)).card * dmax0) *
              ((canonGoodPerms G2 T1.card (by omega)).card * dmax2) *
              ((canonGoodPerms G1 T2.card (by omega)).card * dmax1) *
              ((canonGoodPerms G3 T3.card (by omega)).card * dmax3) := by unfold denAll; ring
      _ ≤ (snum0.getD T0.card 0 * (48 : ℕ).factorial) *
          (snum2.getD T1.card 0 * (43 : ℕ).factorial) *
          (snum1.getD T2.card 0 * (43 : ℕ).factorial) *
          (snum3.getD T3.card 0 * (37 : ℕ).factorial) := hmul4
      _ = _ := by ring
  exact le_trans (Nat.mul_le_mul_right denAll hsub) hprod

lemma main_bridge : 0 < pairOKA.card ∧ 1000 * closeA.card ≤ popA.card := by
  constructor
  · exact card_pos.mpr ⟨a0, (hpair a0).mpr ⟨(hpop a0).mpr a0_enc, a0_pairs⟩⟩
  · let Mfact := (48 : ℕ).factorial * (43 : ℕ).factorial * (43 : ℕ).factorial * (37 : ℕ).factorial
    have hdisj : Disjoint (popA.filter isKeep) (popA.filter isSwp) := by
      rw [disjoint_left]
      intro a h0 h1
      exact enc_not_both_keep_swp ((hpop a).mp (mem_filter.mp h0).1) (mem_filter.mp h0).2 (mem_filter.mp h1).2
    have hunion : popA = popA.filter isKeep ∪ popA.filter isSwp := by
      ext a
      simp only [mem_union, mem_filter]
      constructor
      · intro ha
        have he := (hpop a).mp ha
        rcases classMap (enc_bij he) he with hk | hs
        · left; exact ⟨ha, hk⟩
        · right; exact ⟨ha, hs⟩
      · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    let Puniv : Finset ProdPerm :=
      (univ : Finset (Equiv.Perm (Fin 48))) ×ˢ
      ((univ : Finset (Equiv.Perm (Fin 43))) ×ˢ
       ((univ : Finset (Equiv.Perm (Fin 43))) ×ˢ
        (univ : Finset (Equiv.Perm (Fin 37)))))
    have hPcard : Puniv.card = Mfact := by
      simp only [Puniv, card_product, card_univ, Fintype.card_perm, Fintype.card_fin, Mfact]; ring
    have hcard0 : (popA.filter isKeep).card = Mfact := by
      rw [← hPcard]
      symm
      refine card_bij (fun p _ => mkLab0 p)
        (fun p _ => mem_filter.mpr ⟨(hpop _).mpr (mkLab0_enc p), mkLab0_isKeep p⟩)
        (fun a _ b _ h => mkLab0_inj h)
        (fun a ha => by
          obtain ⟨p, rfl⟩ := (exists_mkLab_of_enc ((hpop a).mp (mem_filter.mp ha).1)).1 (mem_filter.mp ha).2
          exact ⟨p, by simp [Puniv], rfl⟩)
    have hcard1 : (popA.filter isSwp).card = Mfact := by
      rw [← hPcard]
      symm
      refine card_bij (fun p _ => mkLab1 p)
        (fun p _ => mem_filter.mpr ⟨(hpop _).mpr (mkLab1_enc p), mkLab1_isSwp p⟩)
        (fun a _ b _ h => mkLab1_inj h)
        (fun a ha => by
          obtain ⟨p, rfl⟩ := (exists_mkLab_of_enc ((hpop a).mp (mem_filter.mp ha).1)).2 (mem_filter.mp ha).2
          exact ⟨p, by simp [Puniv], rfl⟩)
    have hcardPop : popA.card = 2 * Mfact := by
      rw [hunion, card_union_of_disjoint hdisj, hcard0, hcard1]; ring
    have hsplit : ∀ S ∈ (univ : Finset (Fin 40)).powersetCard 13,
        (popA.filter fun a => ∀ idx ∈ S, cherryGood a idx).card =
        ((popA.filter isKeep).filter fun a => ∀ idx ∈ S, cherryGood a idx).card +
        ((popA.filter isSwp).filter fun a => ∀ idx ∈ S, cherryGood a idx).card := fun S _ => by
      have hu : (popA.filter fun a => ∀ idx ∈ S, cherryGood a idx) =
          ((popA.filter isKeep).filter fun a => ∀ idx ∈ S, cherryGood a idx) ∪
          ((popA.filter isSwp).filter fun a => ∀ idx ∈ S, cherryGood a idx) := by
        rw [← filter_union, ← hunion]
      rw [hu]
      exact card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))
    have hsum0 : (∑ S ∈ (univ : Finset (Fin 40)).powersetCard 13,
        ((popA.filter isKeep).filter fun a => ∀ idx ∈ S, cherryGood a idx).card) * denAll ≤ sumFinalNum * Mfact := by
      rw [sum_mul]
      calc ∑ S ∈ (univ : Finset (Fin 40)).powersetCard 13,
            ((popA.filter isKeep).filter fun a => ∀ idx ∈ S, cherryGood a idx).card * denAll
          ≤ ∑ S ∈ (univ : Finset (Fin 40)).powersetCard 13,
            (snum0.getD (split0 S).card 0 * snum1.getD (split1 S).card 0 *
             snum2.getD (split2 S).card 0 * snum3.getD (split3 S).card 0) * Mfact :=
            sum_le_sum fun S hS => pop0_filter_bound popA pairOKA closeA hpop hpair hclose S (mem_powersetCard.mp hS).2
        _ = (∑ S ∈ (univ : Finset (Fin 40)).powersetCard 13,
            snum0.getD (split0 S).card 0 * snum1.getD (split1 S).card 0 *
            snum2.getD (split2 S).card 0 * snum3.getD (split3 S).card 0) * Mfact := (sum_mul _ _ _).symm
        _ = sumFinalNum * Mfact := by
            rw [sum_powerset13_eq_sumFinalNum (fun r0 r1 r2 r3 => snum0.getD r0 0 * snum1.getD r1 0 * snum2.getD r2 0 * snum3.getD r3 0),
                ← sumFinalNum_eq_sum]
    have hsum1 : (∑ S ∈ (univ : Finset (Fin 40)).powersetCard 13,
        ((popA.filter isSwp).filter fun a => ∀ idx ∈ S, cherryGood a idx).card) * denAll ≤ sumFinalNum * Mfact := by
      rw [sum_mul]
      calc ∑ S ∈ (univ : Finset (Fin 40)).powersetCard 13,
            ((popA.filter isSwp).filter fun a => ∀ idx ∈ S, cherryGood a idx).card * denAll
          ≤ ∑ S ∈ (univ : Finset (Fin 40)).powersetCard 13,
            (snum0.getD (split0 S).card 0 * snum2.getD (split1 S).card 0 *
             snum1.getD (split2 S).card 0 * snum3.getD (split3 S).card 0) * Mfact :=
            sum_le_sum fun S hS => pop1_filter_bound popA pairOKA closeA hpop hpair hclose S (mem_powersetCard.mp hS).2
        _ = (∑ S ∈ (univ : Finset (Fin 40)).powersetCard 13,
            snum0.getD (split0 S).card 0 * snum2.getD (split1 S).card 0 *
            snum1.getD (split2 S).card 0 * snum3.getD (split3 S).card 0) * Mfact := (sum_mul _ _ _).symm
        _ = sumFinalNum * Mfact := by
            rw [sum_powerset13_eq_sumFinalNum (fun r0 r1 r2 r3 => snum0.getD r0 0 * snum2.getD r1 0 * snum1.getD r2 0 * snum3.getD r3 0),
                sumFinalNum_swap_eq]
    have hsumA : (∑ S ∈ (univ : Finset (Fin 40)).powersetCard 13,
        (popA.filter fun a => ∀ idx ∈ S, cherryGood a idx).card) * denAll ≤ sumFinalNum * popA.card := by
      rw [sum_congr rfl hsplit, sum_add_distrib, add_mul, hcardPop]
      calc _ ≤ sumFinalNum * Mfact + sumFinalNum * Mfact := Nat.add_le_add hsum0 hsum1
        _ = sumFinalNum * (2 * Mfact) := by ring
    have hfin : 1000 * sumFinalNum ≤ 497420 * denAll := Nat.ble_eq.mp cert_core_ok.2.2.2.2.2.2
    have hden_pos : 0 < denAll :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos cert0.2.2.1 cert1.2.2.1) cert2.2.2.1) cert3.2.2.1
    have hpos : 0 < 497420 * denAll := Nat.mul_pos (by norm_num) hden_pos
    have hchain : (497420 * denAll) * (1000 * closeA.card) ≤ (497420 * denAll) * popA.card := by
      calc (497420 * denAll) * (1000 * closeA.card)
          = 1000 * ((497420 * closeA.card) * denAll) := by ring
        _ ≤ 1000 * ((∑ S ∈ (univ : Finset (Fin 40)).powersetCard 13,
              (popA.filter fun a => ∀ idx ∈ S, cherryGood a idx).card) * denAll) :=
            Nat.mul_le_mul_left 1000 (Nat.mul_le_mul_right denAll
              (double_count_closeA popA pairOKA closeA hpop hpair hclose))
        _ ≤ 1000 * (sumFinalNum * popA.card) := Nat.mul_le_mul_left 1000 hsumA
        _ = (1000 * sumFinalNum) * popA.card := by ring
        _ ≤ (497420 * denAll) * popA.card := Nat.mul_le_mul_right popA.card hfin
    exact Nat.le_of_mul_le_mul_left hchain hpos

end MainAbstract

end Ra05Bridge

