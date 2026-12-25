import Conjectures.TriangleLogSaving.Oa04.SimdSurv

namespace OA06Proof

open OA04Proof Finset

def isFix (i : ℕ) : Bool :=
  decide (i < 179) && i != 94 && i != 95 && i != 138 && i != 140 && i != 175 && i != 176

lemma isFix_lt {i : ℕ} (h : isFix i = true) : i < 179 := by
  simp only [isFix, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  exact h.1.1.1.1.1.1

lemma isFix_not_var {i : ℕ} (h : isFix i = true) :
    i ≠ 94 ∧ i ≠ 95 ∧ i ≠ 138 ∧ i ≠ 140 ∧ i ≠ 175 ∧ i ≠ 176 := by
  simp only [isFix, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  exact ⟨h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

lemma tabOf_eq_oldRow_of_isFix (z : Finset ℕ × Finset ℕ × Finset ℕ) {i : ℕ} (h : isFix i = true) :
    tabOf z i = oldRow i := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := isFix_not_var h
  simp [tabOf, h1, h2, h3, h4, h5, h6]

lemma tabMask_eq_om_of_isFix (t : ℕ) {i : ℕ} (h : isFix i = true) :
    tabMask t i = om i := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := isFix_not_var h
  simp [tabMask, h1, h2, h3, h4, h5, h6]

lemma tabMask_testBit_iff (t : Fin 64) {i : ℕ} (hi : i < 179) (y : ℕ) :
    (tabMask t.val i).testBit y = true ↔ y ∈ tabOf (tableOfIdx t) i := by
  let i0 : Fin 2 := ⟨t.val / 32, by omega⟩
  let i1 : Fin 8 := ⟨(t.val / 4) % 8, by omega⟩
  let i2 : Fin 4 := ⟨t.val % 4, by omega⟩
  have ht_eq : i0.val * 32 + i1.val * 4 + i2.val = t.val := by dsimp only [i0, i1, i2]; omega
  by_cases hy : y < 171
  · have h := tabMask_iff i0 i1 i2 hi hy
    rwa [ht_eq] at h
  · constructor
    · intro hb
      have hlt := tabMask_lt t ⟨i, hi⟩
      have hle : 2 ^ 171 ≤ 2 ^ y := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt hle)] at hb
      cases hb
    · intro hy'
      exact absurd (Finset.mem_range.mp (tabOf_sub_D i0 i1 i2 hy')) hy

lemma om_testBit_iff_tab (t : Fin 64) {i : ℕ} (hf : isFix i = true) (y : ℕ) :
    (om i).testBit y = true ↔ y ∈ tabOf (tableOfIdx t) i := by
  rw [← tabMask_eq_om_of_isFix t.val hf]
  exact tabMask_testBit_iff t (isFix_lt hf) y

def mask (xs : List ℕ) : ℕ :=
  xs.foldl (fun acc x => acc ||| 2 ^ x) 0

lemma mask_foldl_bit (acc : ℕ) (xs : List ℕ) (y : ℕ) :
    (xs.foldl (fun a x => a ||| 2 ^ x) acc).testBit y = (acc.testBit y || decide (y ∈ xs)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow]
    simp only [List.mem_cons]
    by_cases h : y = x
    · subst h; simp
    · simp [h, Ne.symm h]

lemma mark (xs : List ℕ) (y : ℕ) : (mask xs).testBit y = true ↔ y ∈ xs := by
  simp [mask, mask_foldl_bit]

def fixRowCols (x : ℕ) : List ℕ :=
  (fcol x).map fun j => fixIds.getD j 0

def avoids (e : ℕ) (z : ℕ × ℕ) : Bool := z.1 != e && z.2 != e

def twice : List (ℕ × ℕ) → Bool
  | [] => false
  | z :: zs => zs.any (avoids z.1) && zs.any (avoids z.2)

lemma twice_ok {ps : List (ℕ × ℕ)} (h : twice ps = true) (e : ℕ) :
    ∃ z ∈ ps, avoids e z = true := by
  rcases ps with _ | ⟨z, zs⟩
  · contradiction
  simp only [twice, Bool.and_eq_true, List.any_eq_true] at h
  by_cases ha : e = z.1
  · obtain ⟨u, hu, hw⟩ := h.1
    exact ⟨u, List.mem_cons_of_mem _ hu, ha.symm ▸ hw⟩
  by_cases hb : e = z.2
  · obtain ⟨u, hu, hw⟩ := h.2
    exact ⟨u, List.mem_cons_of_mem _ hu, hb.symm ▸ hw⟩
  exact ⟨z, by simp, by simp [avoids, Ne.symm ha, Ne.symm hb]⟩

def Clash (t : Fin 64) (S A : Finset ℕ) (e : ℕ) : Prop :=
  ∃ i ∈ I, i ≠ e ∧ ∃ j ∈ I, j ≠ e ∧
    (tabOf (tableOfIdx t) i ∩ A).card = 1 ∧
    (tabOf (tableOfIdx t) j ∩ A).card = 1 ∧
    Disjoint (tabOf (tableOfIdx t) i ∩ S) (tabOf (tableOfIdx t) j ∩ S)

def isoFix (a x i : ℕ) : Bool := isFix i && ((om i &&& a) == 2 ^ x)

lemma isoFix_ok (t : Fin 64) {A : List ℕ} {x i : ℕ} (h : isoFix (mask A) x i = true) :
    i ∈ I ∧ isFix i = true ∧ tabOf (tableOfIdx t) i ∩ A.toFinset = {x} := by
  simp only [isoFix, Bool.and_eq_true, beq_iff_eq] at h
  have hi : i ∈ I := mem_range.mpr (isFix_lt h.1)
  refine ⟨hi, h.1, ?_⟩
  ext y
  have hz := congrArg (fun n : ℕ => n.testBit y = true) h.2
  simp only [Nat.testBit_and, Bool.and_eq_true, om_testBit_iff_tab t h.1, mark,
    Nat.testBit_two_pow, decide_eq_true_eq] at hz
  rw [mem_inter, List.mem_toFinset, mem_singleton, eq_comm (a := y)]
  exact Iff.of_eq hz

def optsFix (a : ℕ) (xs : List ℕ) : List ℕ :=
  xs.flatMap fun x => (fixRowCols x).filter (isoFix a x)

def conflictsFix (s : ℕ) (v : List ℕ) : List (ℕ × ℕ) :=
  v.flatMap fun i => ((v.filter fun j => (om i &&& om j &&& s) == 0).map (fun j => (i, j)))

def readyFix (s : ℕ) (more keep : List ℕ) : Bool :=
  twice (conflictsFix s (optsFix (mask (more ++ keep)) keep))

lemma readyFix_ok (t : Fin 64) {S more keep : List ℕ} {A : Finset ℕ}
    (h : readyFix (mask S) more keep = true) (e : ℕ)
    (lo : ∀ x ∈ keep, x ∈ A) (hi : ∀ x ∈ A, x ∈ more ∨ x ∈ keep) :
    Clash t S.toFinset A e := by
  unfold readyFix at h
  obtain ⟨⟨i, j⟩, hp, hne⟩ := twice_ok h e
  simp only [conflictsFix, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq,
    beq_iff_eq] at hp
  obtain ⟨a, ha, b, ⟨hb, hd⟩, rfl, rfl⟩ := hp
  simp only [avoids, Bool.and_eq_true, bne_iff_ne] at hne
  have alone (k : ℕ) (hk : k ∈ optsFix (mask (more ++ keep)) keep) :
      k ∈ I ∧ isFix k = true ∧ (tabOf (tableOfIdx t) k ∩ A).card = 1 := by
    obtain ⟨x, hx, hh⟩ := List.mem_flatMap.mp hk
    obtain ⟨hk', hfk, he⟩ := isoFix_ok t (List.mem_filter.mp hh).2
    have sub : A ⊆ (more ++ keep).toFinset := by
      intro y hy
      exact List.mem_toFinset.mpr (List.mem_append.mpr (hi y hy))
    have eq : tabOf (tableOfIdx t) k ∩ A = {x} := by
      refine Subset.antisymm ?_ ?_
      · rw [← he]
        exact inter_subset_inter Subset.rfl sub
      · have h1 : x ∈ tabOf (tableOfIdx t) k ∩ (more ++ keep).toFinset := by rw [he]; simp
        exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp h1).1, lo _ hx⟩)
    exact ⟨hk', hfk, by rw [eq, card_singleton]⟩
  obtain ⟨hi1, hfa, hi'⟩ := alone _ ha
  obtain ⟨hj1, hfb, hj'⟩ := alone _ hb
  refine ⟨_, hi1, hne.1, _, hj1, hne.2, hi', hj', disjoint_left.mpr ?_⟩
  intro x hx hy
  have hz : (om a &&& om b &&& mask S).testBit x = true := by
    rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
      om_testBit_iff_tab t hfa, om_testBit_iff_tab t hfb, mark]
    exact ⟨⟨(mem_inter.mp hx).1, (mem_inter.mp hy).1⟩, List.mem_toFinset.mp (mem_inter.mp hx).2⟩
  rw [hd] at hz
  simp at hz

def exposedFix (s x : ℕ) : Bool := (fixRowCols x).any (isoFix s x)

lemma exposeFix (t : Fin 64) {S : List ℕ} {x : ℕ} (h : exposedFix (mask S) x = true) :
    ∃ i ∈ I, tabOf (tableOfIdx t) i ∩ S.toFinset = {x} := by
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
  obtain ⟨hiI, _, heq⟩ := isoFix_ok t hi
  exact ⟨i, hiI, heq⟩

def pruneFix (s : ℕ) : List ℕ → List ℕ → Bool
  | [], keep => keep.length < 2 || readyFix s [] keep
  | x :: xs, keep =>
    (decide (2 ≤ keep.length) && readyFix s (x :: xs) keep) ||
    (pruneFix s xs keep && pruneFix s xs (x :: keep))

lemma pruneFix_ok (t : Fin 64) {S : List ℕ} {A : Finset ℕ} (e : ℕ) (hc : 1 < A.card)
    (more keep : List ℕ) (h : pruneFix (mask S) more keep = true)
    (lo : ∀ x ∈ keep, x ∈ A) (hi : ∀ x ∈ A, x ∈ more ∨ x ∈ keep) :
    Clash t S.toFinset A e := by
  induction more generalizing keep with
  | nil =>
    have sub : A ⊆ keep.toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr ((hi x hx).resolve_left (by simp))
    have len := (card_le_card sub).trans (List.toFinset_card_le keep)
    have hs : ¬ keep.length < 2 := by omega
    simp only [pruneFix, hs, decide_false, Bool.false_or] at h
    exact readyFix_ok t h e lo hi
  | cons x xs ih =>
    rw [pruneFix, Bool.or_eq_true] at h
    rcases h with cert | branches
    · exact readyFix_ok t (Bool.and_eq_true_iff.mp cert).2 e lo hi
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp branches
    by_cases hx : x ∈ A
    · refine ih (x :: keep) right ?_ ?_
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact lo y hy
      · intro y hy
        have h' := hi y hy
        simp only [List.mem_cons] at h' ⊢
        tauto
    · refine ih keep left lo ?_
      intro y hy
      rcases hi y hy with h' | h'
      · rcases List.mem_cons.mp h' with rfl | h'
        · exact (hx hy).elim
        · exact .inl h'
      · exact .inr h'

def screenFix (s : List ℕ) : Bool :=
  let b := s.dedup
  let p := exposedFix (mask s)
  let y := b.filter p
  let z := b.filter fun x => !p x
  (List.range 2).all fun n =>
    (y.sublistsLen n).all fun u => pruneFix (mask s) z u

lemma screenFix_ok (t : Fin 64) {s : List ℕ} (h : screenFix s = true) {A : Finset ℕ}
    (ha : A ⊆ s.toFinset) (hc : 1 < A.card) (e : ℕ)
    (light : ∀ x ∈ A, ∀ i ∈ I, tabOf (tableOfIdx t) i ∩ s.toFinset = {x} → i = e) :
    Clash t s.toFinset A e := by
  let p := exposedFix (mask s)
  let y := s.dedup.filter p
  let z := s.dedup.filter fun x => !p x
  let keep := fun x => decide (x ∈ A)
  let u := y.filter keep
  have hu : ∀ x ∈ u, x ∈ A ∧ exposedFix (mask s) x = true := by
    simp [u, y, keep, p]
  have hle : u.toFinset.card ≤ 1 := by
    by_contra! hbig
    obtain ⟨x, y1, hx, hy1, hxy⟩ := one_lt_card_iff.mp hbig
    obtain ⟨ax, ex⟩ := hu x (List.mem_toFinset.mp hx)
    obtain ⟨ay, ey⟩ := hu y1 (List.mem_toFinset.mp hy1)
    obtain ⟨i, hi, ui⟩ := exposeFix t ex
    obtain ⟨j, hj, uj⟩ := exposeFix t ey
    rw [light _ ax _ hi ui] at ui
    rw [light _ ay _ hj uj] at uj
    exact hxy (singleton_inj.mp (ui.symm.trans uj))
  have hn : u.Nodup := (List.nodup_dedup _).filter _ |>.filter _
  have len : u.length < 2 := by rw [← List.toFinset_card_of_nodup hn]; omega
  have hy : u ∈ y.sublistsLen u.length := List.mem_sublistsLen.mpr ⟨List.filter_sublist, rfl⟩
  have h1 := List.all_eq_true.mp h u.length (List.mem_range.mpr len)
  have h2 := List.all_eq_true.mp h1 u hy
  refine pruneFix_ok t e hc z u h2 (fun x hx => (hu x hx).1) ?_
  intro x hx
  have hx' := List.mem_toFinset.mp (ha hx)
  simp only [z, u, y, List.mem_filter, List.mem_dedup, keep, decide_eq_true_eq]
  cases p x <;> simp [hx, hx']

def board (p q : ℕ) : List ℕ := oldRowLists.getD p [] ++ oldRowLists.getD q []

lemma parent_isFix {p : ℕ} (hp : p < 28) : isFix p = true := by
  simp only [isFix, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  omega

lemma oldRowList_toFinset_tab (t : Fin 64) {p : ℕ} (hp : p < 28) :
    (oldRowLists.getD p []).toFinset = tabOf (tableOfIdx t) p := by
  ext x
  rw [List.mem_toFinset, ← om_testBit_iff_tab t (parent_isFix hp)]
  by_cases hx : x < 171
  · have h := oldRowLists_ok.2.2 ⟨p, by omega⟩ ⟨x, hx⟩
    rw [← h, decide_eq_true_eq]
  · constructor
    · intro hm; exact absurd (oldRowLists_ok.2.1 ⟨p, by omega⟩ x hm) hx
    · intro hb
      have hlt : om p < 2 ^ 171 := by
        rw [← tabMask_eq_om_of_isFix t.val (parent_isFix hp)]
        exact tabMask_lt t ⟨p, by omega⟩
      have hle : 2 ^ 171 ≤ 2 ^ x := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt hle)] at hb
      cases hb

lemma board_eq (t : Fin 64) {p q : ℕ} (hp : p < 28) (hq : q < 28) :
    (board p q).toFinset = tabOf (tableOfIdx t) p ∪ tabOf (tableOfIdx t) q := by
  rw [board, List.toFinset_append, oldRowList_toFinset_tab t hp, oldRowList_toFinset_tab t hq]

def safeRow (p : ℕ) : Bool :=
  (List.range 28).all fun q => decide (q < p) || screenFix (board p q)

def awayCheck : Bool :=
  (List.range 28).all fun p =>
    (List.range 28).all fun q =>
      2 ≤ (fixIds.filter fun r => isFix r && ((om r &&& (om p ||| om q)) == 0)).length

set_option maxHeartbeats 20000000 in
lemma awayCheck_ok : awayCheck = true := by decide +kernel

lemma away (t : Fin 64) {p q : ℕ} (hp : p < 28) (hq : q < 28) (e : ℕ) :
    ∃ r ∈ I, r ≠ e ∧ Disjoint (tabOf (tableOfIdx t) r) (tabOf (tableOfIdx t) p ∪ tabOf (tableOfIdx t) q) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp awayCheck_ok p (List.mem_range.mpr hp)) q
    (List.mem_range.mpr hq)
  simp only [decide_eq_true_eq] at h
  set L := fixIds.filter fun r => isFix r && ((om r &&& (om p ||| om q)) == 0)
  have hnd : L.Nodup := fixIds_nodup.filter _
  obtain ⟨r, hrL, hrne⟩ : ∃ r ∈ L, r ≠ e := by
    rcases L with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at h
    · simp at h
    · simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      by_cases ha : a = e
      · exact ⟨b, by simp, fun hb => hnd.1.1 (ha.trans hb.symm)⟩
      · exact ⟨a, by simp, ha⟩
  have hmem := (List.mem_filter.mp hrL).2
  simp only [Bool.and_eq_true, beq_iff_eq] at hmem
  refine ⟨r, mem_range.mpr (isFix_lt hmem.1), hrne, disjoint_left.mpr ?_⟩
  intro x hxr hxpq
  have hx1 : (om r).testBit x = true := (om_testBit_iff_tab t hmem.1 x).mpr hxr
  have hx2 : (om p ||| om q).testBit x = true := by
    rw [Nat.testBit_or, Bool.or_eq_true, om_testBit_iff_tab t (parent_isFix hp),
      om_testBit_iff_tab t (parent_isFix hq)]
    exact mem_union.mp hxpq
  have hbit : (om r &&& (om p ||| om q)).testBit x = true := by
    rw [Nat.testBit_and, hx1, hx2]; rfl
  rw [hmem.2] at hbit
  simp at hbit

end OA06Proof
