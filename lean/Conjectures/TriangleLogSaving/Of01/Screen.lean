import Conjectures.TriangleLogSaving.Oa07.Rows

namespace OF01Proof
open OA07Frame Finset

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

def Clash (S A : Finset ℕ) (e : ℕ) : Prop :=
  ∃ i ∈ I, i ≠ e ∧ ∃ j ∈ I, j ≠ e ∧
    (R i ∩ A).card = 1 ∧ (R j ∩ A).card = 1 ∧ Disjoint (R i ∩ S) (R j ∩ S)

def iso (a x i : ℕ) : Bool := decide (i < 179) && ((rb i &&& a) == 2 ^ x)

lemma iso_ok {A : List ℕ} {x i : ℕ} (h : iso (mask A) x i = true) :
    i ∈ I ∧ R i ∩ A.toFinset = {x} := by
  simp only [iso, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hi : i ∈ I := mem_range.mpr h.1
  refine ⟨hi, ?_⟩
  ext y
  have hz := congrArg (fun n : ℕ => n.testBit y = true) h.2
  simp only [Nat.testBit_and, Bool.and_eq_true, bit hi, mark, Nat.testBit_two_pow,
    decide_eq_true_eq] at hz
  rw [mem_inter, List.mem_toFinset, mem_singleton, eq_comm (a := y)]
  exact Iff.of_eq hz

def opts (a : ℕ) (xs : List ℕ) : List ℕ :=
  xs.flatMap fun x => (cols x).filter (iso a x)

def conflicts (s : ℕ) (v : List ℕ) : List (ℕ × ℕ) :=
  v.flatMap fun i => ((v.filter fun j => (rb i &&& rb j &&& s) == 0).map (fun j => (i, j)))

def ready (s : ℕ) (more keep : List ℕ) : Bool :=
  twice (conflicts s (opts (mask (more ++ keep)) keep))

lemma ready_ok {S more keep : List ℕ} {A : Finset ℕ}
    (h : ready (mask S) more keep = true) (e : ℕ)
    (lo : ∀ x ∈ keep, x ∈ A) (hi : ∀ x ∈ A, x ∈ more ∨ x ∈ keep) :
    Clash S.toFinset A e := by
  unfold ready at h
  obtain ⟨⟨i, j⟩, hp, hne⟩ := twice_ok h e
  simp only [conflicts, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq,
    beq_iff_eq] at hp
  obtain ⟨a, ha, b, ⟨hb, hd⟩, rfl, rfl⟩ := hp
  simp only [avoids, Bool.and_eq_true, bne_iff_ne] at hne
  have alone (k : ℕ) (hk : k ∈ opts (mask (more ++ keep)) keep) :
      k ∈ I ∧ (R k ∩ A).card = 1 := by
    obtain ⟨x, hx, hh⟩ := List.mem_flatMap.mp hk
    obtain ⟨hk', he⟩ := iso_ok (List.mem_filter.mp hh).2
    have sub : A ⊆ (more ++ keep).toFinset := by
      intro y hy
      exact List.mem_toFinset.mpr (List.mem_append.mpr (hi y hy))
    have eq : R k ∩ A = {x} := by
      refine Subset.antisymm ?_ ?_
      · rw [← he]
        exact inter_subset_inter Subset.rfl sub
      · have h1 : x ∈ R k ∩ (more ++ keep).toFinset := by rw [he]; simp
        exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp h1).1, lo _ hx⟩)
    exact ⟨hk', by rw [eq, card_singleton]⟩
  obtain ⟨hi1, hi'⟩ := alone _ ha
  obtain ⟨hj1, hj'⟩ := alone _ hb
  refine ⟨_, hi1, hne.1, _, hj1, hne.2, hi', hj', disjoint_left.mpr ?_⟩
  intro x hx hy
  have hz : (rb a &&& rb b &&& mask S).testBit x = true := by
    rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
      bit hi1, bit hj1, mark]
    exact ⟨⟨(mem_inter.mp hx).1, (mem_inter.mp hy).1⟩, List.mem_toFinset.mp (mem_inter.mp hx).2⟩
  rw [hd] at hz
  simp at hz

def exposed (s x : ℕ) : Bool := (cols x).any (iso s x)

lemma expose {S : List ℕ} {x : ℕ} (h : exposed (mask S) x = true) :
    ∃ i ∈ I, R i ∩ S.toFinset = {x} := by
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
  exact ⟨i, iso_ok hi⟩

def prune (s : ℕ) : List ℕ → List ℕ → Bool
  | [], keep => keep.length < 2 || ready s [] keep
  | x :: xs, keep =>
    (decide (2 ≤ keep.length) && ready s (x :: xs) keep) ||
    (prune s xs keep && prune s xs (x :: keep))

lemma prune_ok {S : List ℕ} {A : Finset ℕ} (e : ℕ) (hc : 1 < A.card)
    (more keep : List ℕ) (h : prune (mask S) more keep = true)
    (lo : ∀ x ∈ keep, x ∈ A) (hi : ∀ x ∈ A, x ∈ more ∨ x ∈ keep) :
    Clash S.toFinset A e := by
  induction more generalizing keep with
  | nil =>
    have sub : A ⊆ keep.toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr ((hi x hx).resolve_left (by simp))
    have len := (card_le_card sub).trans (List.toFinset_card_le keep)
    have hs : ¬ keep.length < 2 := by omega
    simp only [prune, hs, decide_false, Bool.false_or] at h
    exact ready_ok h e lo hi
  | cons x xs ih =>
    rw [prune, Bool.or_eq_true] at h
    rcases h with cert | branches
    · exact ready_ok (Bool.and_eq_true_iff.mp cert).2 e lo hi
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

def screen (s : List ℕ) : Bool :=
  let b := s.dedup
  let p := exposed (mask s)
  let y := b.filter p
  let z := b.filter fun x => !p x
  (List.range 2).all fun n =>
    (y.sublistsLen n).all fun u => prune (mask s) z u

lemma screen_ok {s : List ℕ} (h : screen s = true) {A : Finset ℕ}
    (ha : A ⊆ s.toFinset) (hc : 1 < A.card) (e : ℕ)
    (light : ∀ x ∈ A, ∀ i ∈ I, R i ∩ s.toFinset = {x} → i = e) : Clash s.toFinset A e := by
  let p := exposed (mask s)
  let y := s.dedup.filter p
  let z := s.dedup.filter fun x => !p x
  let keep := fun x => decide (x ∈ A)
  let u := y.filter keep
  have hu : ∀ x ∈ u, x ∈ A ∧ exposed (mask s) x = true := by
    simp [u, y, keep, p]
  have hle : u.toFinset.card ≤ 1 := by
    by_contra! hbig
    obtain ⟨x, y1, hx, hy1, hxy⟩ := one_lt_card_iff.mp hbig
    obtain ⟨ax, ex⟩ := hu x (List.mem_toFinset.mp hx)
    obtain ⟨ay, ey⟩ := hu y1 (List.mem_toFinset.mp hy1)
    obtain ⟨i, hi, ui⟩ := expose ex
    obtain ⟨j, hj, uj⟩ := expose ey
    rw [light _ ax _ hi ui] at ui
    rw [light _ ay _ hj uj] at uj
    exact hxy (singleton_inj.mp (ui.symm.trans uj))
  have hn : u.Nodup := (List.nodup_dedup _).filter _ |>.filter _
  have len : u.length < 2 := by rw [← List.toFinset_card_of_nodup hn]; omega
  have hy : u ∈ y.sublistsLen u.length := List.mem_sublistsLen.mpr ⟨List.filter_sublist, rfl⟩
  have h1 := List.all_eq_true.mp h u.length (List.mem_range.mpr len)
  have h2 := List.all_eq_true.mp h1 u hy
  refine prune_ok e hc z u h2 (fun x hx => (hu x hx).1) ?_
  intro x hx
  have hx' := List.mem_toFinset.mp (ha hx)
  simp only [z, u, y, List.mem_filter, List.mem_dedup, keep, decide_eq_true_eq]
  cases p x <;> simp [hx, hx']

def board (p q : ℕ) : List ℕ := rows p ++ rows q

lemma board_eq {p q : ℕ} (hp : p < 28) (hq : q < 28) :
    (board p q).toFinset = R p ∪ R q := by
  have a : p ∈ I := mem_range.mpr (by omega)
  have b : q ∈ I := mem_range.mpr (by omega)
  rw [board, List.toFinset_append, tab a, tab b]

def safeRow (p : ℕ) : Bool :=
  (List.range 28).all fun q => decide (q < p) || screen (board p q)

def awayCheck : Bool :=
  (List.range 28).all fun p =>
    (List.range 28).all fun q =>
      let u := rb p ||| rb q
      let ds := (List.range 179).filter fun r => (rb r &&& u) == 0
      decide (2 ≤ ds.length)

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma awayCheck_ok : awayCheck = true := by decide +kernel

lemma away {p q : ℕ} (hp : p < 28) (hq : q < 28) (e : ℕ) :
    ∃ r ∈ I, r ≠ e ∧ Disjoint (R r) (R p ∪ R q) := by
  have h1 := List.all_eq_true.mp awayCheck_ok p (List.mem_range.mpr hp)
  have h2 := List.all_eq_true.mp h1 q (List.mem_range.mpr hq)
  dsimp only at h2
  have hlen : 2 ≤ ((List.range 179).filter fun r => (rb r &&& (rb p ||| rb q)) == 0).length :=
    of_decide_eq_true h2
  set ds := (List.range 179).filter fun r => (rb r &&& (rb p ||| rb q)) == 0
  have hnd : ds.Nodup := (List.nodup_range).filter _
  have hcard : 2 ≤ ds.toFinset.card := by rwa [List.toFinset_card_of_nodup hnd]
  obtain ⟨r1, hr1, r2, hr2, hne12⟩ := one_lt_card.mp (by omega : 1 < ds.toFinset.card)
  have pick : ∃ r ∈ ds, r ≠ e := by
    by_cases h1e : r1 = e
    · exact ⟨r2, List.mem_toFinset.mp hr2, fun h2e => hne12 (h1e.trans h2e.symm)⟩
    · exact ⟨r1, List.mem_toFinset.mp hr1, h1e⟩
  obtain ⟨r, hr, hre⟩ := pick
  obtain ⟨hrI, hdisj⟩ := List.mem_filter.mp hr
  have hrI' : r ∈ I := mem_range.mpr (List.mem_range.mp hrI)
  have hzero : rb r &&& (rb p ||| rb q) = 0 := beq_iff_eq.mp hdisj
  have hpI : p ∈ I := mem_range.mpr (by omega)
  have hqI : q ∈ I := mem_range.mpr (by omega)
  refine ⟨r, hrI', hre, disjoint_left.mpr fun x hxr hxU => ?_⟩
  have hb : (rb r &&& (rb p ||| rb q)).testBit x = true := by
    rw [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true, bit hrI', bit hpI, bit hqI]
    exact ⟨hxr, mem_union.mp hxU⟩
  rw [hzero] at hb
  simp at hb

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe0 : safeRow 0 = true := by decide +kernel
set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe1 : safeRow 1 = true := by decide +kernel
set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe2 : safeRow 2 = true := by decide +kernel
set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe3 : safeRow 3 = true := by decide +kernel
set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe4 : safeRow 4 = true := by decide +kernel
set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe5 : safeRow 5 = true := by decide +kernel
set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe6 : safeRow 6 = true := by decide +kernel
set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe7 : safeRow 7 = true := by decide +kernel
set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe8 : safeRow 8 = true := by decide +kernel
set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe9 : safeRow 9 = true := by decide +kernel

end OF01Proof
