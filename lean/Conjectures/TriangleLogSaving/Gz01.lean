import Mathlib
import Conjectures.TriangleLogSaving.Gz01.Witness
import Conjectures.TriangleLogSaving.Gz01.Reduction
import Conjectures.TriangleLogSaving.Gz01.AllCerts

private lemma Gz01_filter_eq {α : Type*} (s : Finset α) (p : α → Prop)
    (d1 d2 : DecidablePred p) :
    @Finset.filter α p d1 s = @Finset.filter α p d2 s := by
  ext x; simp only [Finset.mem_filter]

private lemma Gz01_shAbs_bounds {W A : Finset ℕ} {shNeg : Bool} {shAbs Wdom Tdom : Nat}
    (hv : Gz01.Valid128 W A shNeg shAbs Wdom Tdom) : 1 ≤ shAbs ∧ shAbs ≤ 127 := by
  obtain ⟨a, haA⟩ := hv.hAne
  have halt := (Gz01.mem_maskSet Wdom a).mp (hv.hAsub haA)
  have hsh := (hv.hAsh a haA).1
  have hpos := hv.hshPos
  cases shNeg <;> simp only [↓reduceIte, Bool.false_eq_true] at hsh <;> omega

private lemma Gz01_bound_BI (S T : Finset ℕ)
    (hSI : S ⊆ Gz01.GzI) (hTI : T ⊆ Gz01.GzI) (hcard : S.card = T.card)
    (hncong : ¬ Gz01.GzCong S T) (hmove : ∃ s : ℤ, s ≠ 0 ∧ Gz01.GzTrans (S \ T) (T \ S) s)
    (hR : ∀ d ∈ Finset.Icc 1 255, (S.filter fun x => x + d ∈ S).card = (T.filter fun x => x + d ∈ T).card)
    (hSB : S ⊆ Gz01.GzI.filter fun x => (1024 - x).Prime) : S.card ≤ 21 := by
  by_contra hgt
  obtain ⟨s, hs, htr⟩ := hmove
  have hSW : ∀ x ∈ S, Nat.mod x 2 = 1 ∧ Gz01.B128.testBit ((x - 257) / 2) = true := by
    intro x hx
    obtain ⟨hxI, hp⟩ := Finset.mem_filter.mp (hSB hx)
    exact (Gz01.B_mem_iff x hxI).mp hp
  obtain ⟨W, A, shNeg, shAbs, _, hv, hS_eq, _, _⟩ :=
    Gz01.pair_to_valid128 (Wdom := Gz01.B128) (Tdom := Gz01.I128)
      (by decide) (by decide) hSI hTI hcard hncong hs htr hR hSW (Or.inl rfl)
  obtain ⟨h1, h2⟩ := Gz01_shAbs_bounds hv
  have hbad : Gz01.ModeBad 1 W A shNeg shAbs := by
    simp only [Gz01.ModeBad, Nat.one_ne_zero, ↓reduceIte]; omega
  have hpw : Gz01.Blist.Pairwise (· < ·) := by decide
  have hlist : ∀ k < 128, k ∈ Gz01.Blist ↔ Gz01.B128.testBit k = true :=
    fun k hk => Gz01.Blist_iff k (Finset.mem_range.mpr hk)
  cases shNeg
  · obtain ⟨cs, hcs⟩ := Gz01.all_m1_p shAbs h1 h2
    exact Gz01.checkShift_sound Gz01.Blist cs hpw hlist hv hbad hcs
  · obtain ⟨cs, hcs⟩ := Gz01.all_m1_n shAbs h1 h2
    exact Gz01.checkShift_sound Gz01.Blist cs hpw hlist hv hbad hcs

private lemma Gz01_bound_BU (S T : Finset ℕ)
    (hSI : S ⊆ Gz01.GzI) (hTI : T ⊆ Gz01.GzI) (hcard : S.card = T.card)
    (hncong : ¬ Gz01.GzCong S T) (hmove : ∃ s : ℤ, s ≠ 0 ∧ Gz01.GzTrans (S \ T) (T \ S) s)
    (hR : ∀ d ∈ Finset.Icc 1 255, (S.filter fun x => x + d ∈ S).card = (T.filter fun x => x + d ∈ T).card)
    (hSB : S ⊆ Gz01.GzI.filter fun x => (1024 - x).Prime)
    (hTU : T ⊆ Gz01.GzI.filter fun x => 13 < (1024 - x).minFac) : S.card ≤ 18 := by
  by_contra hgt
  obtain ⟨s, hs, htr⟩ := hmove
  have hSW : ∀ x ∈ S, Nat.mod x 2 = 1 ∧ Gz01.B128.testBit ((x - 257) / 2) = true := by
    intro x hx
    obtain ⟨hxI, hp⟩ := Finset.mem_filter.mp (hSB hx)
    exact (Gz01.B_mem_iff x hxI).mp hp
  have hTW : ∀ x ∈ T, Nat.mod x 2 = 1 ∧ Gz01.U128.testBit ((x - 257) / 2) = true := by
    intro x hx
    obtain ⟨hxI, hu⟩ := Finset.mem_filter.mp (hTU hx)
    exact (Gz01.U_mem_iff x hxI).mp hu
  obtain ⟨W, A, shNeg, shAbs, _, hv, hS_eq, _, _⟩ :=
    Gz01.pair_to_valid128 (Wdom := Gz01.B128) (Tdom := Gz01.U128)
      (by decide) (by decide) hSI hTI hcard hncong hs htr hR hSW (Or.inr hTW)
  obtain ⟨h1, h2⟩ := Gz01_shAbs_bounds hv
  have hbad : Gz01.ModeBad 0 W A shNeg shAbs := by
    simp only [Gz01.ModeBad, ↓reduceIte]; omega
  have hpw : Gz01.Blist.Pairwise (· < ·) := by decide
  have hlist : ∀ k < 128, k ∈ Gz01.Blist ↔ Gz01.B128.testBit k = true :=
    fun k hk => Gz01.Blist_iff k (Finset.mem_range.mpr hk)
  cases shNeg
  · obtain ⟨cs, hcs⟩ := Gz01.all_m0_p shAbs h1 h2
    exact Gz01.checkShift_sound Gz01.Blist cs hpw hlist hv hbad hcs
  · obtain ⟨cs, hcs⟩ := Gz01.all_m0_n shAbs h1 h2
    exact Gz01.checkShift_sound Gz01.Blist cs hpw hlist hv hbad hcs

private lemma Gz01_bound_UU_pos (S T : Finset ℕ) (s : ℤ)
    (hSI : S ⊆ Gz01.GzI) (hTI : T ⊆ Gz01.GzI) (hcard : S.card = T.card)
    (hncong : ¬ Gz01.GzCong S T) (hspos : 0 < s) (htr : Gz01.GzTrans (S \ T) (T \ S) s)
    (hR : ∀ d ∈ Finset.Icc 1 255, (S.filter fun x => x + d ∈ S).card = (T.filter fun x => x + d ∈ T).card)
    (hSU : S ⊆ Gz01.GzI.filter fun x => 13 < (1024 - x).minFac)
    (hTU : T ⊆ Gz01.GzI.filter fun x => 13 < (1024 - x).minFac) :
    S.card ≤ 21 ∧
    ((S \ Gz01.GzI.filter fun x => (1024 - x).Prime).card ≤ 2 →
     (T \ Gz01.GzI.filter fun x => (1024 - x).Prime).card ≤ 2 → S.card ≤ 18) ∧
    ((S \ Gz01.GzI.filter fun x => (1024 - x).Prime).card ≤ 1 →
     (T \ Gz01.GzI.filter fun x => (1024 - x).Prime).card ≤ 1 → S.card ≤ 15) ∧
    ((S \ Gz01.GzI.filter fun x => (1024 - x).Prime).card ≤ 0 →
     (T \ Gz01.GzI.filter fun x => (1024 - x).Prime).card ≤ 0 → S.card ≤ 12) := by
  have hSW : ∀ x ∈ S, Nat.mod x 2 = 1 ∧ Gz01.U128.testBit ((x - 257) / 2) = true := by
    intro x hx
    obtain ⟨hxI, hu⟩ := Finset.mem_filter.mp (hSU hx)
    exact (Gz01.U_mem_iff x hxI).mp hu
  have hTW : ∀ x ∈ T, Nat.mod x 2 = 1 ∧ Gz01.U128.testBit ((x - 257) / 2) = true := by
    intro x hx
    obtain ⟨hxI, hu⟩ := Finset.mem_filter.mp (hTU hx)
    exact (Gz01.U_mem_iff x hxI).mp hu
  obtain ⟨W, A, shNeg, shAbs, hsh_eq, hv, hS_eq, hSB_eq, hTB_eq⟩ :=
    Gz01.pair_to_valid128 (Wdom := Gz01.U128) (Tdom := Gz01.U128)
      (by decide) (by decide) hSI hTI hcard hncong (by omega) htr hR hSW (Or.inr hTW)
  have hneg_false : shNeg = false := by
    cases shNeg
    · rfl
    · simp only [↓reduceIte] at hsh_eq; omega
  subst hneg_false
  obtain ⟨h1, h2⟩ := Gz01_shAbs_bounds hv
  have hpw : Gz01.Ulist.Pairwise (· < ·) := by decide
  have hlist : ∀ k < 128, k ∈ Gz01.Ulist ↔ Gz01.U128.testBit k = true :=
    fun k hk => Gz01.Ulist_iff k (Finset.mem_range.mpr hk)
  obtain ⟨cs, hcs⟩ := Gz01.all_m2_p shAbs h1 h2
  have hnotbad : ¬ Gz01.ModeBad 2 W A false shAbs :=
    fun hbad => Gz01.checkShift_sound Gz01.Ulist cs hpw hlist hv hbad hcs
  unfold Gz01.ModeBad at hnotbad
  dsimp only at hnotbad
  rw [hS_eq, hSB_eq, hTB_eq] at hnotbad
  refine ⟨by by_contra h; exact hnotbad (Or.inl (by omega)),
    fun h1 h2 => by by_contra h; exact hnotbad (Or.inr (Or.inl ⟨h1, h2, by omega⟩)),
    fun h1 h2 => by by_contra h; exact hnotbad (Or.inr (Or.inr (Or.inl ⟨h1, h2, by omega⟩))),
    fun h1 h2 => by by_contra h; exact hnotbad (Or.inr (Or.inr (Or.inr ⟨h1, h2, by omega⟩)))⟩

private lemma Gz01_bound_UU (S T : Finset ℕ)
    (hSI : S ⊆ Gz01.GzI) (hTI : T ⊆ Gz01.GzI) (hcard : S.card = T.card)
    (hncong : ¬ Gz01.GzCong S T) (hmove : ∃ s : ℤ, s ≠ 0 ∧ Gz01.GzTrans (S \ T) (T \ S) s)
    (hR : ∀ d ∈ Finset.Icc 1 255, (S.filter fun x => x + d ∈ S).card = (T.filter fun x => x + d ∈ T).card)
    (hSU : S ⊆ Gz01.GzI.filter fun x => 13 < (1024 - x).minFac)
    (hTU : T ⊆ Gz01.GzI.filter fun x => 13 < (1024 - x).minFac) :
    S.card ≤ 21 ∧
    ((S \ Gz01.GzI.filter fun x => (1024 - x).Prime).card ≤ 2 →
     (T \ Gz01.GzI.filter fun x => (1024 - x).Prime).card ≤ 2 → S.card ≤ 18) ∧
    ((S \ Gz01.GzI.filter fun x => (1024 - x).Prime).card ≤ 1 →
     (T \ Gz01.GzI.filter fun x => (1024 - x).Prime).card ≤ 1 → S.card ≤ 15) ∧
    ((S \ Gz01.GzI.filter fun x => (1024 - x).Prime).card ≤ 0 →
     (T \ Gz01.GzI.filter fun x => (1024 - x).Prime).card ≤ 0 → S.card ≤ 12) := by
  obtain ⟨s, hs, htr⟩ := hmove
  by_cases hpos : 0 < s
  · exact Gz01_bound_UU_pos S T s hSI hTI hcard hncong hpos htr hR hSU hTU
  · have h := Gz01_bound_UU_pos T S (-s) hTI hSI hcard.symm
      (fun hc => hncong (Gz01.cong_symm hc)) (by omega) (Gz01.trans_symm htr)
      (fun d hd => (hR d hd).symm) hTU hSU
    rw [← hcard] at h
    exact ⟨h.1, fun h1 h2 => h.2.1 h2 h1, fun h1 h2 => h.2.2.1 h2 h1, fun h1 h2 => h.2.2.2 h2 h1⟩

theorem Conjectures.TriangleLogSaving.Gz01 : (open scoped Classical in
let I := Finset.Ico 256 512
let B := I.filter fun (x : ℕ) => (1024-x).Prime
let U := I.filter fun x => 13 < (1024-x).minFac
let cong := fun S T : Finset ℕ => ∃ a : ℤ, ∃ s : ℤ,
   (s=1 ∨ s= -1) ∧ (∀ x : ℤ, (∃ y ∈ S, x = a+s*(y:ℤ)) ↔ ∃ z ∈ T, x = (z:ℤ))
let R := fun (S : Finset ℕ) (d : ℕ) => (S.filter fun x => x+d ∈ S).card
let trans := fun (X Y : Finset ℕ) (s : ℤ) =>
    ∀ z : ℤ, (∃ x ∈ X, z = (x:ℤ)+s) ↔ (∃ y ∈ Y, z = (y:ℤ))
let move := fun (S T : Finset ℕ) => ∃ s : ℤ, s ≠ 0 ∧ trans (S \ T) (T \ S) s
let pair := fun (S T : Finset ℕ) =>
  S ⊆ I ∧ T ⊆ I ∧ S.card = T.card ∧ ¬ cong S T ∧ move S T ∧
   (∀ d ∈ Finset.Icc 1 255, R S d = R T d)
let top := fun (F : Finset ℕ → Finset ℕ → Prop) (m : ℕ) =>
  (∃ S T, pair S T ∧ F S T ∧ S.card = m) ∧
  (∀ S T, pair S T → F S T → S.card ≤ m)
top (fun S T => S ⊆ B ∧ T ⊆ I) 21 ∧
top (fun S T => S ⊆ B ∧ T ⊆ U) 18 ∧
(∀ j ∈ Finset.Icc 0 3,
  top (fun S T => S ⊆ U ∧ T ⊆ U ∧ (S \ B).card ≤ j ∧ (T \ B).card ≤ j) (12+3*j)) ∧
top (fun S T => S ⊆ U ∧ T ⊆ U) 21) := by
  dsimp only
  have hBeq : (open scoped Classical in (Finset.Ico 256 512).filter fun (x : ℕ) => (1024 - x).Prime) =
      (Finset.Ico 256 512).filter (fun x => (1024 - x).Prime) := Gz01_filter_eq _ _ _ _
  have hUeq : (open scoped Classical in (Finset.Ico 256 512).filter fun x => 13 < (1024 - x).minFac) =
      (Finset.Ico 256 512).filter (fun x => 13 < (1024 - x).minFac) := Gz01_filter_eq _ _ _ _
  rw [hBeq, hUeq]
  refine ⟨⟨⟨Gz01.wBI_S, Gz01.wBI_T, Gz01.wit_BI⟩, fun S T hp hf =>
      Gz01_bound_BI S T hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 hf.1⟩,
    ⟨⟨Gz01.wBU_S, Gz01.wBU_T, Gz01.wit_BU⟩, fun S T hp hf =>
      Gz01_bound_BU S T hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 hf.1 hf.2⟩,
    ?_,
    ⟨⟨Gz01.wU3_S, Gz01.wU3_T, Gz01.wit_U3.1, ⟨Gz01.wit_U3.2.1.1, Gz01.wit_U3.2.1.2.1⟩, Gz01.wit_U3.2.2⟩,
      fun S T hp hf => (Gz01_bound_UU S T hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 hf.1 hf.2).1⟩⟩
  intro j hj
  have hj1 := (Finset.mem_Icc.mp hj).1
  have hj2 := (Finset.mem_Icc.mp hj).2
  interval_cases j
  · exact ⟨⟨Gz01.wU0_S, Gz01.wU0_T, Gz01.wit_U0⟩, fun S T hp hf =>
      (Gz01_bound_UU S T hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 hf.1 hf.2.1).2.2.2 hf.2.2.1 hf.2.2.2⟩
  · exact ⟨⟨Gz01.wU1_S, Gz01.wU1_T, Gz01.wit_U1⟩, fun S T hp hf =>
      (Gz01_bound_UU S T hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 hf.1 hf.2.1).2.2.1 hf.2.2.1 hf.2.2.2⟩
  · exact ⟨⟨Gz01.wU2_S, Gz01.wU2_T, Gz01.wit_U2⟩, fun S T hp hf =>
      (Gz01_bound_UU S T hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 hf.1 hf.2.1).2.1 hf.2.2.1 hf.2.2.2⟩
  · exact ⟨⟨Gz01.wU3_S, Gz01.wU3_T, Gz01.wit_U3⟩, fun S T hp hf =>
      (Gz01_bound_UU S T hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 hf.1 hf.2.1).1⟩
