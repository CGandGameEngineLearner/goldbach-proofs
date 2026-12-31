import Mathlib
import Conjectures.TriangleLogSaving.Gz01.Checker

namespace Gz01

def lagZ (U V : Finset ℤ) (d : ℤ) : ℕ :=
  (U.filter fun x => x + d ∈ V).card

lemma shift_bijZ (s : ℤ) : Function.Bijective (fun x : ℤ => x + s) := by
  constructor
  · intro x y h
    change x + s = y + s at h
    omega
  · intro x
    exact ⟨x - s, by change x - s + s = x; omega⟩

lemma lagZ_flip (U V : Finset ℤ) (d : ℤ) : lagZ U V d = lagZ V U (-d) := by
  unfold lagZ
  apply Finset.card_bijective _ (shift_bijZ d)
  intro x
  simp only [Finset.mem_filter]
  rw [show x + d + -d = x by omega, and_comm]

lemma lagZ_union (U V W : Finset ℤ) (d : ℤ) (h : Disjoint U V) :
    lagZ (U ∪ V) W d = lagZ U W d + lagZ V W d := by
  unfold lagZ
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

lemma lagZ_expand (U W : Finset ℤ) (d : ℤ) (h : Disjoint U W) :
    lagZ (U ∪ W) (U ∪ W) d =
      lagZ U U d + lagZ W W d + (lagZ U W d + lagZ U W (-d)) := by
  rw [lagZ_union U W _ _ h, lagZ_flip U (U ∪ W), lagZ_flip W (U ∪ W),
    lagZ_union U W _ _ h, lagZ_union U W _ _ h,
    lagZ_flip U U (-d), lagZ_flip W U (-d), lagZ_flip W W (-d), neg_neg]
  omega

lemma lagZ_period (f : ℤ → ℕ) (s : ℤ) (hs : s ≠ 0)
    (hzero : f 0 = f s) (hp : ∀ d : ℤ, 0 < d → f d + f (-d) = f (s + d) + f (s - d))
    (U : Finset ℤ) (hf : ∀ d, f d ≠ 0 → d ∈ U) :
    ∀ d, f d = f (s - d) := by
  have he (d : ℤ) : f d + f (-d) = f (s + d) + f (s - d) := by
    rcases lt_trichotomy 0 d with h | h | h
    · exact hp d h
    · subst d
      simp [hzero]
    · have := hp (-d) (by omega)
      rw [neg_neg, show s + -d = s - d by omega, show s - -d = s + d by omega] at this
      omega
  have period (d : ℤ) : f d = f (s - d) ↔ f (s + d) = f (s - (s + d)) := by
    rw [show s - (s + d) = -d by omega]
    have := he d
    omega
  let bad := (U ∪ U.image (fun x => s - x)).filter fun x => f x ≠ f (s - x)
  have mem (d : ℤ) : d ∈ bad ↔ f d ≠ f (s - d) := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
    by_cases h0 : f d = 0
    · exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
        ⟨s - d, hf _ (by omega), by omega⟩))
    exact Finset.mem_union.mpr (.inl (hf _ h0))
  intro d
  by_contra h
  have hn : bad.Nonempty := ⟨d, (mem d).mpr h⟩
  let x := bad.max' hn
  have hx := (mem x).mp (bad.max'_mem hn)
  by_cases hpos : 0 < s
  · have hb := bad.le_max' _ ((mem (s + x)).mpr (mt (period x).mpr hx))
    change s + x ≤ x at hb
    omega
  · have hx' := period (x - s)
    rw [show s + (x - s) = x by omega] at hx'
    have hb := bad.le_max' _ ((mem (x - s)).mpr (mt hx'.mp hx))
    change x - s ≤ x at hb
    omega

theorem mixedZ (A B W : Finset ℤ) (s : ℤ) (hs : s ≠ 0) (ha : Disjoint A W)
    (hb : Disjoint B W) (ht : ∀ x : ℤ, x ∈ A ↔ x + s ∈ B)
    (hr : ∀ d : ℤ, 0 < d → ((A ∪ W).filter fun x => x + d ∈ A ∪ W).card =
      ((B ∪ W).filter fun x => x + d ∈ B ∪ W).card) :
    ∀ d : ℤ, (A.filter fun a => a + d ∈ W).card =
      (A.filter fun a => a + (s - d) ∈ W).card := by
  have self (d : ℤ) : lagZ A A d = lagZ B B d := by
    unfold lagZ
    apply Finset.card_bijective _ (shift_bijZ s)
    intro x
    simp only [Finset.mem_filter]
    rw [show x + s + d = x + d + s by omega, ← ht x, ← ht (x + d)]
  have other (d : ℤ) : lagZ A W (s + d) = lagZ B W d := by
    unfold lagZ
    apply Finset.card_bijective _ (shift_bijZ s)
    intro x
    simp only [Finset.mem_filter]
    rw [show x + s + d = x + (s + d) by omega, ← ht x]
  have zero (V : Finset ℤ) (h : Disjoint V W) : lagZ V W 0 = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hv, hw⟩ := Finset.mem_filter.mp hx
    rw [add_zero] at hw
    exact Finset.disjoint_left.mp h hv hw
  have hzero : lagZ A W 0 = lagZ A W s := by
    have e := other 0
    rw [add_zero] at e
    rw [e, zero A ha, zero B hb]
  have hp (d : ℤ) (hd : 0 < d) :
      lagZ A W d + lagZ A W (-d) = lagZ A W (s + d) + lagZ A W (s - d) := by
    have e : lagZ (A ∪ W) (A ∪ W) d = lagZ (B ∪ W) (B ∪ W) d := hr d hd
    rw [lagZ_expand A W d ha, lagZ_expand B W d hb, self d, ← other d, ← other (-d),
      show s + -d = s - d by omega] at e
    omega
  let U := (W ×ˢ A).image fun p => p.1 - p.2
  have hf (d : ℤ) (hd : lagZ A W d ≠ 0) : d ∈ U := by
    obtain ⟨a, hm⟩ := Finset.card_ne_zero.mp hd
    obtain ⟨hA, hW⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_image.mpr ⟨(a + d, a), Finset.mem_product.mpr ⟨hW, hA⟩,
      by change a + d - a = d; omega⟩
  intro d
  exact lagZ_period (lagZ A W) s hs hzero hp U hf d

lemma symmetricZ (A W : Finset ℤ) (s c : ℤ) (hne : A.Nonempty)
    (hc : ∀ a ∈ A, c - a ∈ A)
    (hm : ∀ d : ℤ, (A.filter fun a => a + d ∈ W).card =
      (A.filter fun a => a + (s - d) ∈ W).card) :
    ∀ w : ℤ, w ∈ W ↔ c + s - w ∈ W := by
  let B := (W ∪ W.image (fun y => c + s - y)).filter fun x => ¬(x ∈ W ↔ c + s - x ∈ W)
  have hB : ∀ x : ℤ, ¬(x ∈ W ↔ c + s - x ∈ W) → x ∈ B := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr ?_, hx⟩
    by_cases h : x ∈ W
    · exact Or.inl h
    · have h' : c + s - x ∈ W := by
        by_contra hn
        exact hx (iff_of_false h hn)
      exact Or.inr (Finset.mem_image.mpr ⟨c + s - x, h', by omega⟩)
  intro w
  by_contra hw
  have hb : B.Nonempty := ⟨w, hB w hw⟩
  let x := B.min' hb
  let m := A.max' hne
  let d := x - m
  have hmA : m ∈ A := A.max'_mem hne
  have hmin : ∀ a ∈ A, a ≠ m → (a + d ∈ W ↔ c + s - (a + d) ∈ W) := by
    intro a ha ham
    by_contra hh
    have hax : x ≤ a + d := B.min'_le _ (hB _ hh)
    have hma : a ≤ m := A.le_max' _ ha
    omega
  let U := A.filter fun a => a + d ∈ W
  let V := A.filter fun a => c + s - (a + d) ∈ W
  have hcard : U.card = V.card := by
    refine (hm d).trans ?_
    refine Finset.card_bij' (fun a _ => c - a) (fun a _ => c - a) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha, hw'⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hc a ha, by
        rw [show c + s - (c - a + d) = a + (s - d) by omega]
        exact hw'⟩
    · intro a ha
      obtain ⟨ha, hw'⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hc a ha, by
        rw [show c - a + (s - d) = c + s - (a + d) by omega]
        exact hw'⟩
    · intro a _
      omega
    · intro a _
      omega
  have huv : U = V := by
    by_cases hmu : m ∈ U
    · symm
      refine Finset.eq_of_subset_of_card_le ?_ hcard.le
      intro a ha
      by_cases ham : a = m
      · exact ham.symm ▸ hmu
      obtain ⟨ha, hy⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨ha, (hmin a ha ham).mpr hy⟩
    · refine Finset.eq_of_subset_of_card_le ?_ hcard.ge
      intro a ha
      have ham : a ≠ m := by rintro rfl; exact hmu ha
      obtain ⟨ha, hy⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨ha, (hmin a ha ham).mp hy⟩
  have hbad : ¬(x ∈ W ↔ c + s - x ∈ W) := (Finset.mem_filter.mp (B.min'_mem hb)).2
  apply hbad
  have hx : m ∈ U ↔ m ∈ V := by rw [huv]
  simpa only [U, V, Finset.mem_filter, hmA, true_and, show m + d = x by omega] using hx

lemma mixedZ_swap (A W : Finset ℤ) (s : ℤ)
    (hm : ∀ d : ℤ, (A.filter fun a => a + d ∈ W).card =
      (A.filter fun a => a + (s - d) ∈ W).card) :
    ∀ d : ℤ, (W.filter fun w => w + d ∈ A).card =
      (W.filter fun w => w + (-s - d) ∈ A).card := by
  intro d
  change lagZ W A d = lagZ W A (-s - d)
  rw [lagZ_flip W A d, lagZ_flip W A (-s - d)]
  have h := hm (-d)
  change lagZ A W (-d) = lagZ A W (s - -d) at h
  rw [show -(-s - d) = s - -d by omega]
  exact h

lemma endpoints_eqZ (A W : Finset ℤ) (s : ℤ) (hA : A.Nonempty) (hW : W.Nonempty)
    (hm : ∀ d : ℤ, (A.filter fun a => a + d ∈ W).card =
      (A.filter fun a => a + (s - d) ∈ W).card) :
    W.min' hW + W.max' hW = A.min' hA + A.max' hA + s := by
  have h1 : A.min' hA + A.max' hA + s ≤ W.min' hW + W.max' hW := by
    have hp : 0 < (A.filter fun a => a + (W.min' hW - A.max' hA) ∈ W).card :=
      Finset.card_pos.mpr ⟨A.max' hA, Finset.mem_filter.mpr
        ⟨A.max'_mem hA, by rw [show A.max' hA + (W.min' hW - A.max' hA) = W.min' hW by omega]; exact W.min'_mem hW⟩⟩
    rw [hm] at hp
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hp
    obtain ⟨haA, haW⟩ := Finset.mem_filter.mp ha
    have hamin : A.min' hA ≤ a := A.min'_le a haA
    have hwmax : a + (s - (W.min' hW - A.max' hA)) ≤ W.max' hW := W.le_max' _ haW
    omega
  have h2 : W.min' hW + W.max' hW ≤ A.min' hA + A.max' hA + s := by
    have hp : 0 < (A.filter fun a => a + (W.max' hW - A.min' hA) ∈ W).card :=
      Finset.card_pos.mpr ⟨A.min' hA, Finset.mem_filter.mpr
        ⟨A.min'_mem hA, by rw [show A.min' hA + (W.max' hW - A.min' hA) = W.max' hW by omega]; exact W.max'_mem hW⟩⟩
    rw [hm] at hp
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hp
    obtain ⟨haA, haW⟩ := Finset.mem_filter.mp ha
    have hamax : a ≤ A.max' hA := A.le_max' a haA
    have hwmin : W.min' hW ≤ a + (s - (W.max' hW - A.min' hA)) := W.min'_le _ haW
    omega
  omega

lemma card_ge_three_of_not_sym (X : Finset ℤ) (hX : X.Nonempty)
    (hns : ∀ c : ℤ, ∃ x ∈ X, c - x ∉ X) : 3 ≤ X.card := by
  by_contra hlt
  have hle : X.card ≤ 2 := by omega
  rcases Nat.lt_succ_iff.mp (by omega : X.card < 3) with _
  have hmin := X.min'_mem hX
  have hmax := X.max'_mem hX
  obtain ⟨x, hxX, hxnot⟩ := hns (X.min' hX + X.max' hX)
  apply hxnot
  by_cases h1 : x = X.min' hX
  · rw [h1, show X.min' hX + X.max' hX - X.min' hX = X.max' hX by omega]; exact hmax
  by_cases h2 : x = X.max' hX
  · rw [h2, show X.min' hX + X.max' hX - X.max' hX = X.min' hX by omega]; exact hmin
  have h3 : ({X.min' hX, X.max' hX, x} : Finset ℤ) ⊆ X := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have hne12 : X.min' hX ≠ X.max' hX := by
    intro he
    have hle1 := X.min'_le x hxX
    have hle2 := X.le_max' x hxX
    omega
  have hc3 : ({X.min' hX, X.max' hX, x} : Finset ℤ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Ne.symm h2]
    · simp [hne12, Ne.symm h1]
  have := Finset.card_le_card h3
  omega

lemma first_asym_nat (W A : Finset ℕ) (sh : ℤ) (hW : W.Nonempty) (hA : A.Nonempty)
    (hnsW : ∀ c : ℤ, ∃ w ∈ W, ∀ w' ∈ W, (w' : ℤ) ≠ c - (w : ℤ))
    (hnsA : ∀ c : ℤ, ∃ a ∈ A, ∀ a' ∈ A, (a' : ℤ) ≠ c - (a : ℤ))
    (hm : ∀ d : ℤ, (A.filter fun (a : ℕ) => ∃ w ∈ W, (w : ℤ) - (a : ℤ) = d).card =
      (A.filter fun (a : ℕ) => ∃ w ∈ W, (w : ℤ) - (a : ℤ) = sh - d).card)
    (hend : (W.min' hW : ℤ) + (W.max' hW : ℤ) = (A.min' hA : ℤ) + (A.max' hA : ℤ) + sh) :
    let w0 := W.min' hW
    let w1 := W.max' hW
    let a0 := A.min' hA
    let a1 := A.max' hA
    ∃ d : ℕ, 1 ≤ d ∧ 2 * d < w1 - w0 ∧ 2 * d < a1 - a0 ∧
      (∀ i : ℕ, 1 ≤ i → i < d → (w0 + i ∈ W ↔ w1 - i ∈ W) ∧ (a0 + i ∈ A ↔ a1 - i ∈ A)) ∧
      ((w0 + d ∈ W ∧ w1 - d ∉ W ∧ a0 + d ∈ A ∧ a1 - d ∉ A) ∨
       (w1 - d ∈ W ∧ w0 + d ∉ W ∧ a1 - d ∈ A ∧ a0 + d ∉ A)) := by
  intro w0 w1 a0 a1
  let bad := (Finset.Icc 1 (max (w1 - w0) (a1 - a0))).filter fun i =>
    ¬((w0 + i ∈ W ↔ w1 - i ∈ W) ∧ (a0 + i ∈ A ↔ a1 - i ∈ A))
  have hbad_ne : bad.Nonempty := by
    obtain ⟨w, hwW, hwnot⟩ := hnsW ((w0 : ℤ) + w1)
    have hwlo : w0 ≤ w := W.min'_le w hwW
    have hwhi : w ≤ w1 := W.le_max' w hwW
    have hwne0 : w ≠ w0 := by
      intro h; subst h; exact hwnot w1 (W.max'_mem hW) (by omega)
    have hwne1 : w ≠ w1 := by
      intro h; subst h; exact hwnot w0 (W.min'_mem hW) (by omega)
    refine ⟨w - w0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
    intro h
    have hmem : w1 - (w - w0) ∈ W := h.1.mp (by rw [show w0 + (w - w0) = w by omega]; exact hwW)
    exact hwnot (w1 - (w - w0)) hmem (by omega)
  let d := bad.min' hbad_ne
  have hd_mem : d ∈ bad := bad.min'_mem hbad_ne
  have hd_icc := (Finset.mem_filter.mp hd_mem).1
  have hd_ne := (Finset.mem_filter.mp hd_mem).2
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_icc).1
  have hprev : ∀ i : ℕ, 1 ≤ i → i < d → (w0 + i ∈ W ↔ w1 - i ∈ W) ∧ (a0 + i ∈ A ↔ a1 - i ∈ A) := by
    intro i hi1 hid
    by_contra h
    have hmem : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, by
      have := (Finset.mem_Icc.mp hd_icc).2; omega⟩, h⟩
    have := bad.min'_le i hmem
    omega
  have hdw : 2 * d < w1 - w0 ∨ 2 * d ≥ w1 - w0 := lt_or_ge _ _
  have hstep : (if w0 + d ∈ W then 1 else 0) + (if a1 - d ∈ A ∧ d ≤ a1 - a0 then 1 else 0) =
               (if w1 - d ∈ W ∧ d ≤ w1 - w0 then 1 else 0) + (if a0 + d ∈ A then 1 else 0) := by
    have hm_d := hm ((w0 : ℤ) + d - a1)
    have hshd : sh - ((w0 : ℤ) + d - a1) = (w1 : ℤ) - d - a0 := by omega
    rw [hshd] at hm_d
    let L := A.filter fun (a : ℕ) => ∃ w ∈ W, (w : ℤ) - (a : ℤ) = (w0 : ℤ) + (d : ℤ) - (a1 : ℤ)
    let R := A.filter fun (a : ℕ) => ∃ w ∈ W, (w : ℤ) - (a : ℤ) = (w1 : ℤ) - (d : ℤ) - (a0 : ℤ)
    have hLR : L.card = R.card := hm_d
    let Lmid := (Finset.Ioo 0 d).filter fun i => w0 + i ∈ W ∧ a1 - (d - i) ∈ A ∧ d - i ≤ a1 - a0
    let Rmid := (Finset.Ioo 0 d).filter fun i => w1 - i ∈ W ∧ a0 + (d - i) ∈ A ∧ i ≤ w1 - w0
    have hmid_eq : Lmid.card = Rmid.card := by
      congr 1
      ext i
      simp only [Lmid, Rmid, Finset.mem_filter, Finset.mem_Ioo]
      constructor
      · rintro ⟨⟨hi0, hid⟩, hw, ha, hda⟩
        have hp1 := hprev i (by omega) hid
        have hp2 := hprev (d - i) (by omega) (by omega)
        have hiw : i ≤ w1 - w0 := by
          have := W.le_max' (w0 + i) hw; omega
        refine ⟨⟨hi0, hid⟩, hp1.1.mp hw, hp2.2.mpr ha, hiw⟩
      · rintro ⟨⟨hi0, hid⟩, hw, ha, hiw⟩
        have hp1 := hprev i (by omega) hid
        have hp2 := hprev (d - i) (by omega) (by omega)
        have hda : d - i ≤ a1 - a0 := by
          have := A.le_max' (a0 + (d - i)) ha; omega
        refine ⟨⟨hi0, hid⟩, hp1.1.mpr hw, hp2.2.mp ha, hda⟩
    let Lends := L.filter fun a => a = a1 ∨ (a + d = a1 ∧ d ≤ a1 - a0)
    let Rends := R.filter fun a => a = a0 ∨ (a = a0 + d)
    have hL_split : L.card = Lends.card + Lmid.card := by
      have hsub : Lends ⊆ L := Finset.filter_subset _ _
      rw [← Finset.card_sdiff_add_card_eq_card hsub, add_comm]
      congr 1
      refine Finset.card_bij' (fun a _ => a + d - a1) (fun i _ => a1 - (d - i)) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨haL, haNot⟩ := Finset.mem_sdiff.mp ha
        obtain ⟨haA, w, hwW, heq⟩ := Finset.mem_filter.mp haL
        have ha0le : a0 ≤ a := A.min'_le a haA
        have ha1ge : a ≤ a1 := A.le_max' a haA
        have hw0le : w0 ≤ w := W.min'_le w hwW
        have hne1 : a ≠ a1 := fun h => haNot (Finset.mem_filter.mpr ⟨haL, Or.inl h⟩)
        have hne2 : ¬(a + d = a1 ∧ d ≤ a1 - a0) := fun h => haNot (Finset.mem_filter.mpr ⟨haL, Or.inr h⟩)
        have hi0 : 0 < a + d - a1 := by omega
        have hid : a + d - a1 < d := by omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hi0, hid⟩, ?_, ?_, by omega⟩
        · rw [show w0 + (a + d - a1) = w by omega]; exact hwW
        · rw [show a1 - (d - (a + d - a1)) = a by omega]; exact haA
      · intro i hi
        obtain ⟨hiIoo, hwW, haA, hda⟩ := Finset.mem_filter.mp hi
        obtain ⟨hi0, hid⟩ := Finset.mem_Ioo.mp hiIoo
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨haA, w0 + i, hwW, by omega⟩, ?_⟩
        intro h
        obtain ⟨_, h1 | h2⟩ := Finset.mem_filter.mp h <;> omega
      · intro a ha
        obtain ⟨haL, haNot⟩ := Finset.mem_sdiff.mp ha
        obtain ⟨haA, w, hwW, heq⟩ := Finset.mem_filter.mp haL
        have ha1ge : a ≤ a1 := A.le_max' a haA
        have hw0le : w0 ≤ w := W.min'_le w hwW
        omega
      · intro i hi
        obtain ⟨hiIoo, _, _, hda⟩ := Finset.mem_filter.mp hi
        obtain ⟨hi0, hid⟩ := Finset.mem_Ioo.mp hiIoo
        have ha01 : a0 ≤ a1 := A.min'_le a1 (A.max'_mem hA)
        omega
    have hR_split : R.card = Rends.card + Rmid.card := by
      have hsub : Rends ⊆ R := Finset.filter_subset _ _
      rw [← Finset.card_sdiff_add_card_eq_card hsub, add_comm]
      congr 1
      refine Finset.card_bij' (fun a _ => a0 + d - a) (fun i _ => a0 + (d - i)) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨haR, haNot⟩ := Finset.mem_sdiff.mp ha
        obtain ⟨haA, w, hwW, heq⟩ := Finset.mem_filter.mp haR
        have ha0le : a0 ≤ a := A.min'_le a haA
        have hw0le : w0 ≤ w := W.min'_le w hwW
        have hw1ge : w ≤ w1 := W.le_max' w hwW
        have hne1 : a ≠ a0 := fun h => haNot (Finset.mem_filter.mpr ⟨haR, Or.inl h⟩)
        have hne2 : a ≠ a0 + d := fun h => haNot (Finset.mem_filter.mpr ⟨haR, Or.inr h⟩)
        have hi0 : 0 < a0 + d - a := by omega
        have hid : a0 + d - a < d := by omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hi0, hid⟩, ?_, ?_, by omega⟩
        · rw [show w1 - (a0 + d - a) = w by omega]; exact hwW
        · rw [show a0 + (d - (a0 + d - a)) = a by omega]; exact haA
      · intro i hi
        obtain ⟨hiIoo, hwW, haA, hiw⟩ := Finset.mem_filter.mp hi
        obtain ⟨hi0, hid⟩ := Finset.mem_Ioo.mp hiIoo
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨haA, w1 - i, hwW, by omega⟩, ?_⟩
        intro h
        obtain ⟨_, h1 | h2⟩ := Finset.mem_filter.mp h <;> omega
      · intro a ha
        obtain ⟨haR, _⟩ := Finset.mem_sdiff.mp ha
        obtain ⟨haA, w, hwW, heq⟩ := Finset.mem_filter.mp haR
        have ha0le : a0 ≤ a := A.min'_le a haA
        have hw1ge : w ≤ w1 := W.le_max' w hwW
        omega
      · intro i hi
        obtain ⟨hiIoo, _, _, _⟩ := Finset.mem_filter.mp hi
        obtain ⟨hi0, hid⟩ := Finset.mem_Ioo.mp hiIoo
        omega
    have hLends : Lends.card = (if w0 + d ∈ W then 1 else 0) + (if a1 - d ∈ A ∧ d ≤ a1 - a0 then 1 else 0) := by
      have hcardA : 3 ≤ A.card := by
        have h3 := card_ge_three_of_not_sym (A.image (fun x : ℕ => (x : ℤ)))
          (hA.image _) (by
            intro c
            obtain ⟨a, haA, hanot⟩ := hnsA c
            refine ⟨a, Finset.mem_image.mpr ⟨a, haA, rfl⟩, ?_⟩
            intro hmem
            obtain ⟨a', ha'A, heq⟩ := Finset.mem_image.mp hmem
            exact hanot a' ha'A heq)
        rwa [Finset.card_image_of_injective _ (fun _ _ h => Int.ofNat_inj.mp h)] at h3
      have ha01_lt : a0 < a1 := by
        by_contra hle
        have hsub : A ⊆ {a0} := fun x hx => Finset.mem_singleton.mpr (by
          have := A.min'_le x hx; have := A.le_max' x hx; omega)
        have := Finset.card_le_card hsub
        simp at this; omega
      have hne_end : a1 ≠ a1 - d := by omega
      have ha1_in : a1 ∈ Lends ↔ w0 + d ∈ W := by
        simp only [Lends, L, Finset.mem_filter]
        constructor
        · rintro ⟨⟨_, w, hwW, heq⟩, _⟩
          rwa [show w0 + d = w by omega]
        · intro hw
          exact ⟨⟨A.max'_mem hA, w0 + d, hw, by omega⟩, Or.inl trivial⟩
      have ha1d_in : a1 - d ∈ Lends ↔ a1 - d ∈ A ∧ d ≤ a1 - a0 := by
        simp only [Lends, L, Finset.mem_filter]
        constructor
        · rintro ⟨⟨haA, w, hwW, heq⟩, h1 | h2⟩
          · exact absurd h1 hne_end.symm
          · exact ⟨haA, h2.2⟩
        · rintro ⟨haA, hda⟩
          exact ⟨⟨haA, w0, W.min'_mem hW, by omega⟩, Or.inr ⟨by omega, hda⟩⟩
      have hsub : Lends ⊆ {a1, a1 - d} := by
        intro a ha
        obtain ⟨_, h1 | h2⟩ := Finset.mem_filter.mp ha
        · exact Finset.mem_insert.mpr (Or.inl h1)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by omega)))
      have heq_f : Lends = ({a1, a1 - d} : Finset ℕ).filter (fun x => x ∈ Lends) := by
        ext x; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
      rw [heq_f, Finset.filter_insert, Finset.filter_singleton]
      by_cases h1 : a1 ∈ Lends <;> by_cases h2 : a1 - d ∈ Lends
      · rw [ite_eq_left h1, ite_eq_left h2, Finset.card_pair hne_end,
            ite_eq_left (ha1_in.mp h1), ite_eq_left (ha1d_in.mp h2)]
      · rw [ite_eq_left h1, ite_eq_right h2, Finset.card_insert_of_notMem (Finset.notMem_empty _),
            Finset.card_empty, ite_eq_left (ha1_in.mp h1), ite_eq_right (mt ha1d_in.mpr h2)]
      · rw [ite_eq_right h1, ite_eq_left h2, Finset.card_singleton,
            ite_eq_right (mt ha1_in.mpr h1), ite_eq_left (ha1d_in.mp h2)]
      · rw [ite_eq_right h1, ite_eq_right h2, Finset.card_empty,
            ite_eq_right (mt ha1_in.mpr h1), ite_eq_right (mt ha1d_in.mpr h2)]
    have hRends : Rends.card = (if w1 - d ∈ W ∧ d ≤ w1 - w0 then 1 else 0) + (if a0 + d ∈ A then 1 else 0) := by
      have ha0_in : a0 ∈ Rends ↔ w1 - d ∈ W ∧ d ≤ w1 - w0 := by
        simp only [Rends, R, Finset.mem_filter]
        constructor
        · rintro ⟨⟨_, w, hwW, heq⟩, _⟩
          have hw0le := W.min'_le w hwW
          have hw1ge := W.le_max' w hwW
          have hdw0 : d ≤ w1 - w0 := by omega
          exact ⟨by rwa [show w1 - d = w by omega], hdw0⟩
        · rintro ⟨hw, hdw0⟩
          have hw01 := W.min'_le w1 (W.max'_mem hW)
          exact ⟨⟨A.min'_mem hA, w1 - d, hw, by omega⟩, Or.inl trivial⟩
      have ha0d_in : a0 + d ∈ Rends ↔ a0 + d ∈ A := by
        simp only [Rends, R, Finset.mem_filter]
        constructor
        · rintro ⟨⟨haA, _⟩, _⟩; exact haA
        · intro haA
          exact ⟨⟨haA, w1, W.max'_mem hW, by omega⟩, Or.inr trivial⟩
      have hne_end : a0 ≠ a0 + d := by omega
      have hsub : Rends ⊆ {a0, a0 + d} := by
        intro a ha
        obtain ⟨_, h1 | h2⟩ := Finset.mem_filter.mp ha
        · exact Finset.mem_insert.mpr (Or.inl h1)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h2))
      have heq_f : Rends = ({a0, a0 + d} : Finset ℕ).filter (fun x => x ∈ Rends) := by
        ext x; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
      rw [heq_f, Finset.filter_insert, Finset.filter_singleton]
      by_cases h1 : a0 ∈ Rends <;> by_cases h2 : a0 + d ∈ Rends
      · rw [ite_eq_left h1, ite_eq_left h2, Finset.card_pair hne_end,
            ite_eq_left (ha0_in.mp h1), ite_eq_left (ha0d_in.mp h2)]
      · rw [ite_eq_left h1, ite_eq_right h2, Finset.card_insert_of_notMem (Finset.notMem_empty _),
            Finset.card_empty, ite_eq_left (ha0_in.mp h1), ite_eq_right (mt ha0d_in.mpr h2)]
      · rw [ite_eq_right h1, ite_eq_left h2, Finset.card_singleton,
            ite_eq_right (mt ha0_in.mpr h1), ite_eq_left (ha0d_in.mp h2)]
      · rw [ite_eq_right h1, ite_eq_right h2, Finset.card_empty,
            ite_eq_right (mt ha0_in.mpr h1), ite_eq_right (mt ha0d_in.mpr h2)]
    omega
  have hwd_le : d ≤ w1 - w0 := by
    by_contra hgt
    obtain ⟨w, hwW, hwnot⟩ := hnsW ((w0 : ℤ) + w1)
    have hwlo := W.min'_le w hwW
    have hwhi := W.le_max' w hwW
    by_cases h0 : w = w0
    · exact hwnot w1 (W.max'_mem hW) (by omega)
    by_cases h1 : w = w1
    · exact hwnot w0 (W.min'_mem hW) (by omega)
    have hp := (hprev (w - w0) (by omega) (by omega)).1
    have hw' : w1 - (w - w0) ∈ W := hp.mp (by rwa [show w0 + (w - w0) = w by omega])
    exact hwnot (w1 - (w - w0)) hw' (by omega)
  have had_le : d ≤ a1 - a0 := by
    by_contra hgt
    obtain ⟨a, haA, hanot⟩ := hnsA ((a0 : ℤ) + a1)
    have halo := A.min'_le a haA
    have hahi := A.le_max' a haA
    by_cases h0 : a = a0
    · exact hanot a1 (A.max'_mem hA) (by omega)
    by_cases h1 : a = a1
    · exact hanot a0 (A.min'_mem hA) (by omega)
    have hp := (hprev (a - a0) (by omega) (by omega)).2
    have ha' : a1 - (a - a0) ∈ A := hp.mp (by rwa [show a0 + (a - a0) = a by omega])
    exact hanot (a1 - (a - a0)) ha' (by omega)
  have hcases : (w0 + d ∈ W ∧ w1 - d ∉ W ∧ a0 + d ∈ A ∧ a1 - d ∉ A) ∨
                (w1 - d ∈ W ∧ w0 + d ∉ W ∧ a1 - d ∈ A ∧ a0 + d ∉ A) := by
    by_cases hw1m : w0 + d ∈ W <;> by_cases hw2m : w1 - d ∈ W <;>
    by_cases ha1m : a0 + d ∈ A <;> by_cases ha2m : a1 - d ∈ A
    · exact absurd ⟨iff_of_true hw1m hw2m, iff_of_true ha1m ha2m⟩ hd_ne
    · simp only [hw1m, hw2m, ha1m, ha2m, hwd_le, had_le, and_true, and_false, ite_true, ite_false] at hstep; omega
    · simp only [hw1m, hw2m, ha1m, ha2m, hwd_le, had_le, and_true, and_false, ite_true, ite_false] at hstep; omega
    · exact absurd ⟨iff_of_true hw1m hw2m, iff_of_false ha1m ha2m⟩ hd_ne
    · simp only [hw1m, hw2m, ha1m, ha2m, hwd_le, had_le, and_true, and_false, ite_true, ite_false] at hstep; omega
    · exact Or.inl ⟨hw1m, hw2m, ha1m, ha2m⟩
    · simp only [hw1m, hw2m, ha1m, ha2m, hwd_le, had_le, and_true, and_false, ite_true, ite_false] at hstep; omega
    · simp only [hw1m, hw2m, ha1m, ha2m, hwd_le, had_le, and_true, and_false, ite_true, ite_false] at hstep; omega
    · simp only [hw1m, hw2m, ha1m, ha2m, hwd_le, had_le, and_true, and_false, ite_true, ite_false] at hstep; omega
    · simp only [hw1m, hw2m, ha1m, ha2m, hwd_le, had_le, and_true, and_false, ite_true, ite_false] at hstep; omega
    · exact Or.inr ⟨hw2m, hw1m, ha2m, ha1m⟩
    · simp only [hw1m, hw2m, ha1m, ha2m, hwd_le, had_le, and_true, and_false, ite_true, ite_false] at hstep; omega
    · exact absurd ⟨iff_of_false hw1m hw2m, iff_of_true ha1m ha2m⟩ hd_ne
    · simp only [hw1m, hw2m, ha1m, ha2m, hwd_le, had_le, and_true, and_false, ite_true, ite_false] at hstep; omega
    · simp only [hw1m, hw2m, ha1m, ha2m, hwd_le, had_le, and_true, and_false, ite_true, ite_false] at hstep; omega
    · exact absurd ⟨iff_of_false hw1m hw2m, iff_of_false ha1m ha2m⟩ hd_ne
  have h2dw : 2 * d < w1 - w0 := by
    by_contra hge
    have hw01 := W.min'_le w1 (W.max'_mem hW)
    by_cases heq : 2 * d = w1 - w0
    · have hsame : w0 + d = w1 - d := by omega
      rcases hcases with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
      · exact h2 (hsame ▸ h1)
      · exact h2 (hsame.symm ▸ h1)
    · have hlt : w1 - w0 - d < d := by omega
      have hpos : 1 ≤ w1 - w0 - d := by
        by_contra h0
        have heq2 : d = w1 - w0 := by omega
        have h1 : w0 + d = w1 := by omega
        have h2 : w1 - d = w0 := by omega
        rcases hcases with ⟨_, hnot, _, _⟩ | ⟨_, hnot, _, _⟩
        · exact hnot (h2 ▸ W.min'_mem hW)
        · exact hnot (h1 ▸ W.max'_mem hW)
      have hp := (hprev (w1 - w0 - d) hpos hlt).1
      rw [show w0 + (w1 - w0 - d) = w1 - d by omega, show w1 - (w1 - w0 - d) = w0 + d by omega] at hp
      rcases hcases with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
      · exact h2 (hp.mpr h1)
      · exact h2 (hp.mp h1)
  have h2da : 2 * d < a1 - a0 := by
    by_contra hge
    have ha01 := A.min'_le a1 (A.max'_mem hA)
    by_cases heq : 2 * d = a1 - a0
    · have hsame : a0 + d = a1 - d := by omega
      rcases hcases with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
      · exact h2 (hsame ▸ h1)
      · exact h2 (hsame.symm ▸ h1)
    · have hlt : a1 - a0 - d < d := by omega
      have hpos : 1 ≤ a1 - a0 - d := by
        by_contra h0
        have heq2 : d = a1 - a0 := by omega
        have h1 : a0 + d = a1 := by omega
        have h2 : a1 - d = a0 := by omega
        rcases hcases with ⟨_, _, _, hnot⟩ | ⟨_, _, _, hnot⟩
        · exact hnot (h2 ▸ A.min'_mem hA)
        · exact hnot (h1 ▸ A.max'_mem hA)
      have hp := (hprev (a1 - a0 - d) hpos hlt).2
      rw [show a0 + (a1 - a0 - d) = a1 - d by omega, show a1 - (a1 - a0 - d) = a0 + d by omega] at hp
      rcases hcases with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
      · exact h2 (hp.mpr h1)
      · exact h2 (hp.mp h1)
  exact ⟨d, hd1, h2dw, h2da, hprev, hcases⟩

def coprimeSmall (ps : List ℕ) (m : ℕ) : Bool :=
  ps.all fun p => !(Nat.mod m p == 0)

def checkTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => checkTree f d lo && checkTree f d (lo + 2 ^ d)

lemma checkTree_ok (f : ℕ → Bool) : ∀ d lo, checkTree f d lo = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → f k = true
  | 0, lo, h, k, h1, h2 => by
    have : k = lo := by omega
    subst this; exact h
  | d + 1, lo, h, k, h1, h2 => by
    unfold checkTree at h
    simp only [Bool.and_eq_true] at h
    by_cases hlt : k < lo + 2 ^ d
    · exact checkTree_ok f d lo h.1 k h1 hlt
    · exact checkTree_ok f d (lo + 2 ^ d) h.2 k (by omega) (by rw [pow_succ] at h2; omega)

lemma prime_iff_coprime23 (m : ℕ) (h1 : 512 ≤ m) (h2 : m ≤ 768) :
    m.Prime ↔ coprimeSmall [2, 3, 5, 7, 11, 13, 17, 19, 23] m = true := by
  constructor
  · intro hp
    unfold coprimeSmall
    simp only [List.all_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, List.mem_cons,
      List.not_mem_nil, or_false]
    intro p hpm heq
    have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero heq
    rcases hp.eq_one_or_self_of_dvd p hdvd with rfl | rfl
    · rcases hpm with h | h | h | h | h | h | h | h | h <;> omega
    · rcases hpm with h | h | h | h | h | h | h | h | h <;> omega
  · intro hc
    have hndvd : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), ¬ p ∣ m := by
      intro p hp hdvd
      unfold coprimeSmall at hc
      have := List.all_eq_true.mp hc p hp
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at this
      exact this (Nat.mod_eq_zero_of_dvd hdvd)
    by_contra hnp
    have hmf_p : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_le : m.minFac * m.minFac ≤ m := by
      have hsq := Nat.minFac_sq_le_self (by omega) hnp
      simpa only [sq] using hsq
    have hmf_lt : m.minFac ≤ 27 := by nlinarith
    have hmf_ge : 2 ≤ m.minFac := hmf_p.two_le
    have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
    interval_cases m.minFac
    all_goals first
      | exact hndvd _ (by decide) hdvd
      | (norm_num at hmf_p)

lemma minFac_gt13_iff (m : ℕ) (h1 : 512 ≤ m) :
    13 < m.minFac ↔ coprimeSmall [2, 3, 5, 7, 11, 13] m = true := by
  constructor
  · intro hgt
    unfold coprimeSmall
    simp only [List.all_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, List.mem_cons,
      List.not_mem_nil, or_false]
    intro p hpm heq
    have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero heq
    have hp2 : p ≠ 1 := by rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hle : m.minFac ≤ p := Nat.minFac_le_of_dvd (by omega) hdvd
    rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro hc
    have hndvd : ∀ p ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), ¬ p ∣ m := by
      intro p hp hdvd
      unfold coprimeSmall at hc
      have := List.all_eq_true.mp hc p hp
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at this
      exact this (Nat.mod_eq_zero_of_dvd hdvd)
    by_contra hle
    have hmf_p : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_ge : 2 ≤ m.minFac := hmf_p.two_le
    have hmf_le : m.minFac ≤ 13 := by omega
    have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
    interval_cases m.minFac
    all_goals first
      | exact hndvd _ (by decide) hdvd
      | (norm_num at hmf_p)

lemma check_B_256 : checkTree (fun k =>
    let x := 256 + k
    (coprimeSmall [2, 3, 5, 7, 11, 13, 17, 19, 23] (1024 - x)) ==
      ((Nat.mod x 2 == 1) && B128.testBit ((x - 257) / 2))) 8 0 = true := rfl

lemma check_U_256 : checkTree (fun k =>
    let x := 256 + k
    (coprimeSmall [2, 3, 5, 7, 11, 13] (1024 - x)) ==
      ((Nat.mod x 2 == 1) && U128.testBit ((x - 257) / 2))) 8 0 = true := rfl

lemma check_Blist_128 : checkTree (fun k => Blist.elem k == B128.testBit k) 7 0 = true := rfl

lemma check_Ulist_128 : checkTree (fun k => Ulist.elem k == U128.testBit k) 7 0 = true := rfl

theorem B_mem_iff : ∀ x ∈ Finset.Ico 256 512,
    (1024 - x).Prime ↔ (Nat.mod x 2 = 1 ∧ B128.testBit ((x - 257) / 2) = true) := by
  intro x hx
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hx
  rw [prime_iff_coprime23 (1024 - x) (by omega) (by omega)]
  have h := checkTree_ok _ 8 0 check_B_256 (x - 256) (by omega) (by omega)
  have hadd : 256 + (x - 256) = x := by omega
  simp only [hadd, beq_iff_eq] at h
  rw [h, Bool.and_eq_true, beq_iff_eq]

theorem U_mem_iff : ∀ x ∈ Finset.Ico 256 512,
    (13 < (1024 - x).minFac) ↔ (Nat.mod x 2 = 1 ∧ U128.testBit ((x - 257) / 2) = true) := by
  intro x hx
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hx
  rw [minFac_gt13_iff (1024 - x) (by omega)]
  have h := checkTree_ok _ 8 0 check_U_256 (x - 256) (by omega) (by omega)
  have hadd : 256 + (x - 256) = x := by omega
  simp only [hadd, beq_iff_eq] at h
  rw [h, Bool.and_eq_true, beq_iff_eq]

theorem Blist_iff : ∀ k ∈ Finset.range 128, k ∈ Blist ↔ B128.testBit k = true := by
  intro k hk
  have h := checkTree_ok _ 7 0 check_Blist_128 k (by omega) (by have := Finset.mem_range.mp hk; omega)
  simp only [beq_iff_eq] at h
  rw [← h, List.elem_eq_mem, decide_eq_true_eq]

theorem Ulist_iff : ∀ k ∈ Finset.range 128, k ∈ Ulist ↔ U128.testBit k = true := by
  intro k hk
  have h := checkTree_ok _ 7 0 check_Ulist_128 k (by omega) (by have := Finset.mem_range.mp hk; omega)
  simp only [beq_iff_eq] at h
  rw [← h, List.elem_eq_mem, decide_eq_true_eq]

end Gz01
