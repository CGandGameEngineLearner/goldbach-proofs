import Mathlib
import Conjectures.TriangleLogSaving.Gz01.Algebra

namespace Gz01

def wBI_S : Finset ℕ :=
  {291, 305, 333, 347, 351, 363, 365, 377, 383, 393, 405, 407, 411, 423, 425, 437, 447, 453, 455, 477, 483}
def wBI_T : Finset ℕ :=
  {261, 275, 291, 305, 321, 333, 335, 347, 351, 353, 365, 375, 381, 383, 393, 405, 407, 411, 425, 447, 453}

def wBU_S : Finset ℕ :=
  {267, 281, 297, 333, 347, 351, 363, 365, 381, 393, 407, 417, 423, 431, 447, 453, 467, 483}
def wBU_T : Finset ℕ :=
  {281, 297, 311, 347, 363, 365, 377, 381, 395, 407, 423, 431, 437, 447, 461, 467, 483, 497}

def wU0_S : Finset ℕ :=
  {305, 347, 351, 365, 371, 377, 393, 407, 417, 423, 431, 437}
def wU0_T : Finset ℕ :=
  {351, 365, 393, 407, 411, 417, 423, 431, 437, 453, 477, 483}

def wU1_S : Finset ℕ :=
  {263, 273, 281, 291, 305, 315, 363, 365, 381, 383, 393, 405, 407, 411, 435}
def wU1_T : Finset ℕ :=
  {281, 291, 305, 315, 323, 333, 381, 383, 405, 407, 411, 423, 425, 435, 453}

def wU2_S : Finset ℕ :=
  {291, 305, 327, 333, 341, 347, 357, 363, 371, 377, 381, 393, 407, 417, 423, 447, 453, 483}
def wU2_T : Finset ℕ :=
  {305, 341, 347, 371, 377, 381, 395, 407, 417, 423, 431, 437, 447, 453, 461, 467, 483, 497}

def wU3_S : Finset ℕ :=
  {267, 273, 281, 321, 327, 333, 341, 351, 357, 363, 365, 371, 377, 381, 405, 423, 431, 437, 447, 455, 461}
def wU3_T : Finset ℕ :=
  {267, 273, 281, 323, 327, 333, 341, 351, 357, 363, 365, 371, 377, 383, 407, 423, 431, 437, 447, 455, 461}

lemma sub_I_of_forall (S : Finset ℕ) (h : ∀ x ∈ S, 256 ≤ x ∧ x < 512) :
    S ⊆ Finset.Ico 256 512 :=
  fun x hx => Finset.mem_Ico.mpr (h x hx)

lemma sub_B_of_forall (S : Finset ℕ)
    (h : ∀ x ∈ S, 256 ≤ x ∧ x < 512 ∧ Nat.mod x 2 = 1 ∧ B128.testBit ((x - 257) / 2) = true) :
    S ⊆ (Finset.Ico 256 512).filter (fun x => (1024 - x).Prime) := by
  intro x hx
  obtain ⟨h1, h2, h3, h4⟩ := h x hx
  have hI : x ∈ Finset.Ico 256 512 := Finset.mem_Ico.mpr ⟨h1, h2⟩
  exact Finset.mem_filter.mpr ⟨hI, (B_mem_iff x hI).mpr ⟨h3, h4⟩⟩

lemma sub_U_of_forall (S : Finset ℕ)
    (h : ∀ x ∈ S, 256 ≤ x ∧ x < 512 ∧ Nat.mod x 2 = 1 ∧ U128.testBit ((x - 257) / 2) = true) :
    S ⊆ (Finset.Ico 256 512).filter (fun x => 13 < (1024 - x).minFac) := by
  intro x hx
  obtain ⟨h1, h2, h3, h4⟩ := h x hx
  have hI : x ∈ Finset.Ico 256 512 := Finset.mem_Ico.mpr ⟨h1, h2⟩
  exact Finset.mem_filter.mpr ⟨hI, (U_mem_iff x hI).mpr ⟨h3, h4⟩⟩

lemma sdiff_B_card_le (S : Finset ℕ) (j : ℕ)
    (hI : ∀ x ∈ S, 256 ≤ x ∧ x < 512)
    (hc : (S.filter fun x => !(Nat.mod x 2 == 1 && B128.testBit ((x - 257) / 2))).card ≤ j) :
    (S \ (Finset.Ico 256 512).filter (fun x => (1024 - x).Prime)).card ≤ j := by
  have heq : S \ (Finset.Ico 256 512).filter (fun x => (1024 - x).Prime) =
      S.filter fun x => !(Nat.mod x 2 == 1 && B128.testBit ((x - 257) / 2)) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨hxS, hnot⟩
      have hxI : x ∈ Finset.Ico 256 512 := Finset.mem_Ico.mpr (hI x hxS)
      refine ⟨hxS, ?_⟩
      by_contra h1
      simp only [Bool.not_eq_true'] at h1
      have h2 := Bool.eq_true_of_not_eq_false h1
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      exact hnot ⟨hxI, (B_mem_iff x hxI).mpr h2⟩
    · rintro ⟨hxS, hbad⟩
      have hxI : x ∈ Finset.Ico 256 512 := Finset.mem_Ico.mpr (hI x hxS)
      refine ⟨hxS, ?_⟩
      rintro ⟨_, hp⟩
      have h1 := (B_mem_iff x hxI).mp hp
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hbad
      rcases hbad with hbad | hbad
      · exact hbad h1.1
      · rw [h1.2] at hbad; exact Bool.noConfusion hbad
  rw [heq]; exact hc

def checkRAt (S T : List ℕ) (d : ℕ) : Bool :=
  if d == 0 then true
  else
    let rs := (S.filter fun x => S.elem (Nat.add x d)).length
    let rt := (T.filter fun x => T.elem (Nat.add x d)).length
    Nat.beq rs rt

lemma list_filter_card (l : List ℕ) (hl : l.Nodup) (p : ℕ → Bool) :
    (l.toFinset.filter fun x => p x = true).card = (l.filter p).length := by
  have hnd : (l.filter p).Nodup := hl.filter p
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter]

lemma R_eq_of_checkRTree (lS lT : List ℕ) (hS : lS.Nodup) (hT : lT.Nodup)
    (h : checkTree (checkRAt lS lT) 8 0 = true) :
    ∀ d ∈ Finset.Icc 1 255,
      (lS.toFinset.filter fun x => x + d ∈ lS.toFinset).card =
      (lT.toFinset.filter fun x => x + d ∈ lT.toFinset).card := by
  intro d hd
  have h1 := (Finset.mem_Icc.mp hd).1
  have h2 := (Finset.mem_Icc.mp hd).2
  have hc := checkTree_ok (checkRAt lS lT) 8 0 h d (by omega) (by omega)
  unfold checkRAt at hc
  have hd0 : (d == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  rw [hd0] at hc
  dsimp only at hc
  have heqS : (lS.toFinset.filter fun x => x + d ∈ lS.toFinset) =
      lS.toFinset.filter (fun x => lS.elem (Nat.add x d) = true) := by
    ext x; simp only [Finset.mem_filter, List.mem_toFinset, List.elem_eq_mem, decide_eq_true_eq]; rfl
  have heqT : (lT.toFinset.filter fun x => x + d ∈ lT.toFinset) =
      lT.toFinset.filter (fun x => lT.elem (Nat.add x d) = true) := by
    ext x; simp only [Finset.mem_filter, List.mem_toFinset, List.elem_eq_mem, decide_eq_true_eq]; rfl
  rw [heqS, heqT, list_filter_card lS hS, list_filter_card lT hT]
  exact Nat.eq_of_beq_eq_true hc

lemma not_cong_of_witness (S T : Finset ℕ) (hS : S.Nonempty) (hT : T.Nonempty)
    (htr : ¬(∀ y ∈ S, ∃ z ∈ T, (T.min' hT : ℤ) - (S.min' hS : ℤ) + (y : ℤ) = (z : ℤ)))
    (href : ¬(∀ y ∈ S, ∃ z ∈ T, (T.max' hT : ℤ) + (S.min' hS : ℤ) - (y : ℤ) = (z : ℤ))) :
    ¬(∃ a : ℤ, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (∀ x : ℤ, (∃ y ∈ S, x = a + s * (y : ℤ)) ↔ ∃ z ∈ T, x = (z : ℤ))) := by
  rintro ⟨a, s, rfl | rfl, hiff⟩
  · have ha : a = (T.min' hT : ℤ) - (S.min' hS : ℤ) := by
      obtain ⟨z, hzT, hz⟩ := (hiff (a + 1 * (S.min' hS : ℤ))).mp ⟨S.min' hS, S.min'_mem hS, rfl⟩
      obtain ⟨y, hyS, hy⟩ := (hiff (T.min' hT : ℤ)).mpr ⟨T.min' hT, T.min'_mem hT, rfl⟩
      have h1 := T.min'_le z hzT
      have h2 := S.min'_le y hyS
      omega
    apply htr
    intro y hyS
    obtain ⟨z, hzT, hz⟩ := (hiff (a + 1 * (y : ℤ))).mp ⟨y, hyS, rfl⟩
    exact ⟨z, hzT, by omega⟩
  · have ha : a = (T.max' hT : ℤ) + (S.min' hS : ℤ) := by
      obtain ⟨z, hzT, hz⟩ := (hiff (a + (-1) * (S.min' hS : ℤ))).mp ⟨S.min' hS, S.min'_mem hS, rfl⟩
      obtain ⟨y, hyS, hy⟩ := (hiff (T.max' hT : ℤ)).mpr ⟨T.max' hT, T.max'_mem hT, rfl⟩
      have h1 := T.le_max' z hzT
      have h2 := S.min'_le y hyS
      omega
    apply href
    intro y hyS
    obtain ⟨z, hzT, hz⟩ := (hiff (a + (-1) * (y : ℤ))).mp ⟨y, hyS, rfl⟩
    exact ⟨z, hzT, by omega⟩

lemma trans_of_finset_check (X Y : Finset ℕ) (s : ℤ)
    (h1 : ∀ x ∈ X, ∃ y ∈ Y, (y : ℤ) = (x : ℤ) + s)
    (h2 : ∀ y ∈ Y, ∃ x ∈ X, (y : ℤ) = (x : ℤ) + s) :
    ∀ z : ℤ, (∃ x ∈ X, z = (x : ℤ) + s) ↔ (∃ y ∈ Y, z = (y : ℤ)) := by
  intro z
  constructor
  · rintro ⟨x, hxX, rfl⟩
    obtain ⟨y, hyY, hy⟩ := h1 x hxX
    exact ⟨y, hyY, hy.symm⟩
  · rintro ⟨y, hyY, rfl⟩
    obtain ⟨x, hxX, hx⟩ := h2 y hyY
    exact ⟨x, hxX, hx⟩

lemma witness_core (lS lT : List ℕ) (S T : Finset ℕ) (s : ℤ) (m : ℕ)
    (heS : lS.toFinset = S) (heT : lT.toFinset = T)
    (hndS : lS.Nodup) (hndT : lT.Nodup)
    (hS : S.Nonempty) (hT : T.Nonempty)
    (hs : s ≠ 0)
    (hSI : ∀ x ∈ S, 256 ≤ x ∧ x < 512)
    (hTI : ∀ x ∈ T, 256 ≤ x ∧ x < 512)
    (hcard : S.card = T.card)
    (hm : S.card = m)
    (htr : ¬(∀ y ∈ S, ∃ z ∈ T, (T.min' hT : ℤ) - (S.min' hS : ℤ) + (y : ℤ) = (z : ℤ)))
    (href : ¬(∀ y ∈ S, ∃ z ∈ T, (T.max' hT : ℤ) + (S.min' hS : ℤ) - (y : ℤ) = (z : ℤ)))
    (h1 : ∀ x ∈ S \ T, ∃ y ∈ T \ S, (y : ℤ) = (x : ℤ) + s)
    (h2 : ∀ y ∈ T \ S, ∃ x ∈ S \ T, (y : ℤ) = (x : ℤ) + s)
    (hR : checkTree (checkRAt lS lT) 8 0 = true) :
    (S ⊆ Finset.Ico 256 512 ∧ T ⊆ Finset.Ico 256 512 ∧ S.card = T.card ∧
     ¬(∃ a : ℤ, ∃ sg : ℤ, (sg = 1 ∨ sg = -1) ∧
        (∀ x : ℤ, (∃ y ∈ S, x = a + sg * (y : ℤ)) ↔ ∃ z ∈ T, x = (z : ℤ))) ∧
     (∃ sv : ℤ, sv ≠ 0 ∧ ∀ z : ℤ, (∃ x ∈ S \ T, z = (x : ℤ) + sv) ↔ (∃ y ∈ T \ S, z = (y : ℤ))) ∧
     (∀ d ∈ Finset.Icc 1 255, (S.filter fun x => x + d ∈ S).card = (T.filter fun x => x + d ∈ T).card)) ∧
    S.card = m := by
  have hReq := R_eq_of_checkRTree lS lT hndS hndT hR
  rw [heS, heT] at hReq
  exact ⟨⟨sub_I_of_forall S hSI, sub_I_of_forall T hTI, hcard, not_cong_of_witness S T hS hT htr href,
    ⟨s, hs, trans_of_finset_check (S \ T) (T \ S) s h1 h2⟩, hReq⟩, hm⟩

def lBI_S : List ℕ := [291, 305, 333, 347, 351, 363, 365, 377, 383, 393, 405, 407, 411, 423, 425, 437, 447, 453, 455, 477, 483]
def lBI_T : List ℕ := [261, 275, 291, 305, 321, 333, 335, 347, 351, 353, 365, 375, 381, 383, 393, 405, 407, 411, 425, 447, 453]
def lBU_S : List ℕ := [267, 281, 297, 333, 347, 351, 363, 365, 381, 393, 407, 417, 423, 431, 447, 453, 467, 483]
def lBU_T : List ℕ := [281, 297, 311, 347, 363, 365, 377, 381, 395, 407, 423, 431, 437, 447, 461, 467, 483, 497]
def lU0_S : List ℕ := [305, 347, 351, 365, 371, 377, 393, 407, 417, 423, 431, 437]
def lU0_T : List ℕ := [351, 365, 393, 407, 411, 417, 423, 431, 437, 453, 477, 483]
def lU1_S : List ℕ := [263, 273, 281, 291, 305, 315, 363, 365, 381, 383, 393, 405, 407, 411, 435]
def lU1_T : List ℕ := [281, 291, 305, 315, 323, 333, 381, 383, 405, 407, 411, 423, 425, 435, 453]
def lU2_S : List ℕ := [291, 305, 327, 333, 341, 347, 357, 363, 371, 377, 381, 393, 407, 417, 423, 447, 453, 483]
def lU2_T : List ℕ := [305, 341, 347, 371, 377, 381, 395, 407, 417, 423, 431, 437, 447, 453, 461, 467, 483, 497]
def lU3_S : List ℕ := [267, 273, 281, 321, 327, 333, 341, 351, 357, 363, 365, 371, 377, 381, 405, 423, 431, 437, 447, 455, 461]
def lU3_T : List ℕ := [267, 273, 281, 323, 327, 333, 341, 351, 357, 363, 365, 371, 377, 383, 407, 423, 431, 437, 447, 455, 461]

theorem wit_BI :
    (wBI_S ⊆ Finset.Ico 256 512 ∧ wBI_T ⊆ Finset.Ico 256 512 ∧ wBI_S.card = wBI_T.card ∧
     ¬(∃ a : ℤ, ∃ sg : ℤ, (sg = 1 ∨ sg = -1) ∧
        (∀ x : ℤ, (∃ y ∈ wBI_S, x = a + sg * (y : ℤ)) ↔ ∃ z ∈ wBI_T, x = (z : ℤ))) ∧
     (∃ sv : ℤ, sv ≠ 0 ∧ ∀ z : ℤ, (∃ x ∈ wBI_S \ wBI_T, z = (x : ℤ) + sv) ↔ (∃ y ∈ wBI_T \ wBI_S, z = (y : ℤ))) ∧
     (∀ d ∈ Finset.Icc 1 255, (wBI_S.filter fun x => x + d ∈ wBI_S).card = (wBI_T.filter fun x => x + d ∈ wBI_T).card)) ∧
    (wBI_S ⊆ (Finset.Ico 256 512).filter (fun x => (1024 - x).Prime) ∧ wBI_T ⊆ Finset.Ico 256 512) ∧
    wBI_S.card = 21 := by
  have hc := witness_core lBI_S lBI_T wBI_S wBI_T (-102) 21 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ⟨hc.1, ⟨sub_B_of_forall wBI_S (by decide), hc.1.2.1⟩, hc.2⟩

theorem wit_BU :
    (wBU_S ⊆ Finset.Ico 256 512 ∧ wBU_T ⊆ Finset.Ico 256 512 ∧ wBU_S.card = wBU_T.card ∧
     ¬(∃ a : ℤ, ∃ sg : ℤ, (sg = 1 ∨ sg = -1) ∧
        (∀ x : ℤ, (∃ y ∈ wBU_S, x = a + sg * (y : ℤ)) ↔ ∃ z ∈ wBU_T, x = (z : ℤ))) ∧
     (∃ sv : ℤ, sv ≠ 0 ∧ ∀ z : ℤ, (∃ x ∈ wBU_S \ wBU_T, z = (x : ℤ) + sv) ↔ (∃ y ∈ wBU_T \ wBU_S, z = (y : ℤ))) ∧
     (∀ d ∈ Finset.Icc 1 255, (wBU_S.filter fun x => x + d ∈ wBU_S).card = (wBU_T.filter fun x => x + d ∈ wBU_T).card)) ∧
    (wBU_S ⊆ (Finset.Ico 256 512).filter (fun x => (1024 - x).Prime) ∧
     wBU_T ⊆ (Finset.Ico 256 512).filter (fun x => 13 < (1024 - x).minFac)) ∧
    wBU_S.card = 18 := by
  have hc := witness_core lBU_S lBU_T wBU_S wBU_T 44 18 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ⟨hc.1, ⟨sub_B_of_forall wBU_S (by decide), sub_U_of_forall wBU_T (by decide)⟩, hc.2⟩

theorem wit_U0 :
    (wU0_S ⊆ Finset.Ico 256 512 ∧ wU0_T ⊆ Finset.Ico 256 512 ∧ wU0_S.card = wU0_T.card ∧
     ¬(∃ a : ℤ, ∃ sg : ℤ, (sg = 1 ∨ sg = -1) ∧
        (∀ x : ℤ, (∃ y ∈ wU0_S, x = a + sg * (y : ℤ)) ↔ ∃ z ∈ wU0_T, x = (z : ℤ))) ∧
     (∃ sv : ℤ, sv ≠ 0 ∧ ∀ z : ℤ, (∃ x ∈ wU0_S \ wU0_T, z = (x : ℤ) + sv) ↔ (∃ y ∈ wU0_T \ wU0_S, z = (y : ℤ))) ∧
     (∀ d ∈ Finset.Icc 1 255, (wU0_S.filter fun x => x + d ∈ wU0_S).card = (wU0_T.filter fun x => x + d ∈ wU0_T).card)) ∧
    (wU0_S ⊆ (Finset.Ico 256 512).filter (fun x => 13 < (1024 - x).minFac) ∧
     wU0_T ⊆ (Finset.Ico 256 512).filter (fun x => 13 < (1024 - x).minFac) ∧
     (wU0_S \ (Finset.Ico 256 512).filter (fun x => (1024 - x).Prime)).card ≤ 0 ∧
     (wU0_T \ (Finset.Ico 256 512).filter (fun x => (1024 - x).Prime)).card ≤ 0) ∧
    wU0_S.card = 12 := by
  have hc := witness_core lU0_S lU0_T wU0_S wU0_T 106 12 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ⟨hc.1, ⟨sub_U_of_forall wU0_S (by decide), sub_U_of_forall wU0_T (by decide),
    sdiff_B_card_le wU0_S 0 (by decide) (by decide), sdiff_B_card_le wU0_T 0 (by decide) (by decide)⟩, hc.2⟩

theorem wit_U1 :
    (wU1_S ⊆ Finset.Ico 256 512 ∧ wU1_T ⊆ Finset.Ico 256 512 ∧ wU1_S.card = wU1_T.card ∧
     ¬(∃ a : ℤ, ∃ sg : ℤ, (sg = 1 ∨ sg = -1) ∧
        (∀ x : ℤ, (∃ y ∈ wU1_S, x = a + sg * (y : ℤ)) ↔ ∃ z ∈ wU1_T, x = (z : ℤ))) ∧
     (∃ sv : ℤ, sv ≠ 0 ∧ ∀ z : ℤ, (∃ x ∈ wU1_S \ wU1_T, z = (x : ℤ) + sv) ↔ (∃ y ∈ wU1_T \ wU1_S, z = (y : ℤ))) ∧
     (∀ d ∈ Finset.Icc 1 255, (wU1_S.filter fun x => x + d ∈ wU1_S).card = (wU1_T.filter fun x => x + d ∈ wU1_T).card)) ∧
    (wU1_S ⊆ (Finset.Ico 256 512).filter (fun x => 13 < (1024 - x).minFac) ∧
     wU1_T ⊆ (Finset.Ico 256 512).filter (fun x => 13 < (1024 - x).minFac) ∧
     (wU1_S \ (Finset.Ico 256 512).filter (fun x => (1024 - x).Prime)).card ≤ 1 ∧
     (wU1_T \ (Finset.Ico 256 512).filter (fun x => (1024 - x).Prime)).card ≤ 1) ∧
    wU1_S.card = 15 := by
  have hc := witness_core lU1_S lU1_T wU1_S wU1_T 60 15 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ⟨hc.1, ⟨sub_U_of_forall wU1_S (by decide), sub_U_of_forall wU1_T (by decide),
    sdiff_B_card_le wU1_S 1 (by decide) (by decide), sdiff_B_card_le wU1_T 1 (by decide) (by decide)⟩, hc.2⟩

theorem wit_U2 :
    (wU2_S ⊆ Finset.Ico 256 512 ∧ wU2_T ⊆ Finset.Ico 256 512 ∧ wU2_S.card = wU2_T.card ∧
     ¬(∃ a : ℤ, ∃ sg : ℤ, (sg = 1 ∨ sg = -1) ∧
        (∀ x : ℤ, (∃ y ∈ wU2_S, x = a + sg * (y : ℤ)) ↔ ∃ z ∈ wU2_T, x = (z : ℤ))) ∧
     (∃ sv : ℤ, sv ≠ 0 ∧ ∀ z : ℤ, (∃ x ∈ wU2_S \ wU2_T, z = (x : ℤ) + sv) ↔ (∃ y ∈ wU2_T \ wU2_S, z = (y : ℤ))) ∧
     (∀ d ∈ Finset.Icc 1 255, (wU2_S.filter fun x => x + d ∈ wU2_S).card = (wU2_T.filter fun x => x + d ∈ wU2_T).card)) ∧
    (wU2_S ⊆ (Finset.Ico 256 512).filter (fun x => 13 < (1024 - x).minFac) ∧
     wU2_T ⊆ (Finset.Ico 256 512).filter (fun x => 13 < (1024 - x).minFac) ∧
     (wU2_S \ (Finset.Ico 256 512).filter (fun x => (1024 - x).Prime)).card ≤ 2 ∧
     (wU2_T \ (Finset.Ico 256 512).filter (fun x => (1024 - x).Prime)).card ≤ 2) ∧
    wU2_S.card = 18 := by
  have hc := witness_core lU2_S lU2_T wU2_S wU2_T 104 18 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ⟨hc.1, ⟨sub_U_of_forall wU2_S (by decide), sub_U_of_forall wU2_T (by decide),
    sdiff_B_card_le wU2_S 2 (by decide) (by decide), sdiff_B_card_le wU2_T 2 (by decide) (by decide)⟩, hc.2⟩

theorem wit_U3 :
    (wU3_S ⊆ Finset.Ico 256 512 ∧ wU3_T ⊆ Finset.Ico 256 512 ∧ wU3_S.card = wU3_T.card ∧
     ¬(∃ a : ℤ, ∃ sg : ℤ, (sg = 1 ∨ sg = -1) ∧
        (∀ x : ℤ, (∃ y ∈ wU3_S, x = a + sg * (y : ℤ)) ↔ ∃ z ∈ wU3_T, x = (z : ℤ))) ∧
     (∃ sv : ℤ, sv ≠ 0 ∧ ∀ z : ℤ, (∃ x ∈ wU3_S \ wU3_T, z = (x : ℤ) + sv) ↔ (∃ y ∈ wU3_T \ wU3_S, z = (y : ℤ))) ∧
     (∀ d ∈ Finset.Icc 1 255, (wU3_S.filter fun x => x + d ∈ wU3_S).card = (wU3_T.filter fun x => x + d ∈ wU3_T).card)) ∧
    (wU3_S ⊆ (Finset.Ico 256 512).filter (fun x => 13 < (1024 - x).minFac) ∧
     wU3_T ⊆ (Finset.Ico 256 512).filter (fun x => 13 < (1024 - x).minFac) ∧
     (wU3_S \ (Finset.Ico 256 512).filter (fun x => (1024 - x).Prime)).card ≤ 3 ∧
     (wU3_T \ (Finset.Ico 256 512).filter (fun x => (1024 - x).Prime)).card ≤ 3) ∧
    wU3_S.card = 21 := by
  have hc := witness_core lU3_S lU3_T wU3_S wU3_T 2 21 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ⟨hc.1, ⟨sub_U_of_forall wU3_S (by decide), sub_U_of_forall wU3_T (by decide),
    sdiff_B_card_le wU3_S 3 (by decide) (by decide), sdiff_B_card_le wU3_T 3 (by decide) (by decide)⟩, hc.2⟩

end Gz01
