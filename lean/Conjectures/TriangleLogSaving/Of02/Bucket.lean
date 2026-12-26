import Conjectures.TriangleLogSaving.Oa07.Rows

namespace OF02Frame
open Finset OA07Frame

def world : ℕ := 2 ^ 171 - 1

lemma world_ok {z : ℕ} (hz : z ∈ D) : world.testBit z = true := by
  have hlt := mem_range.mp hz
  unfold world
  rw [Nat.testBit_two_pow_sub_one]
  simp [hlt]

def cut (a b : ℕ) : ℕ :=
  if a &&& b = 0 then a ||| b else
  if a &&& b = a then a ||| (world ^^^ b) else world

def fits (z : ℕ) (A B : Finset ℕ) : Prop :=
  (Disjoint A B → z ∈ A ∪ B) ∧ (A ⊆ B → z ∉ B ∨ z ∈ A)

lemma cut_ok {z i j : ℕ} (hz : z ∈ D) (hi : i ∈ I) (hj : j ∈ I)
    (h : fits z (R i) (R j)) :
    (cut (rb i) (rb j)).testBit z = true := by
  unfold cut
  have hw := world_ok hz
  split
  · next he =>
    have hd : Disjoint (R i) (R j) := by
      refine disjoint_left.mpr fun x hx hy => ?_
      have e : (rb i &&& rb j).testBit x = true := by
        rw [Nat.testBit_and, Bool.and_eq_true, bit hi, bit hj]; exact ⟨hx, hy⟩
      simp [he] at e
    rw [Nat.testBit_or, Bool.or_eq_true, bit hi, bit hj]
    exact mem_union.mp (h.1 hd)
  split
  · next he =>
    have hs : R i ⊆ R j := by
      intro x hx
      have hx' : (rb i &&& rb j).testBit x = true := by rw [he, bit hi]; exact hx
      rw [Nat.testBit_and, Bool.and_eq_true, bit hi, bit hj] at hx'
      exact hx'.2
    rcases h.2 hs with h' | h'
    · have hf := Bool.eq_false_iff.mpr (mt (bit hj z).mp h')
      simp [Nat.testBit_or, Nat.testBit_xor, hw, hf]
    · simp [Nat.testBit_or, (bit hi z).mpr h']
  exact hw

def iso (a x i : ℕ) : Bool := decide (i < 179) && ((rb i &&& a) == 2 ^ x)

lemma iso_ok {A : List ℕ} {x i : ℕ} (h : iso (mask A) x i = true) :
    i ∈ I ∧ R i ∩ A.toFinset = {x} := by
  simp only [iso, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hi : i ∈ I := mem_range.mpr h.1
  refine ⟨hi, ?_⟩
  ext y
  have hz := congrArg (fun k : ℕ => k.testBit y = true) h.2
  simp only [Nat.testBit_and, Bool.and_eq_true, bit hi, mark, Nat.testBit_two_pow,
    decide_eq_true_eq] at hz
  rw [mem_inter, List.mem_toFinset, mem_singleton, eq_comm (a := y)]
  exact Iff.of_eq hz

def cutFold (m a : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | j :: js, acc => if acc == m then acc else cutFold m a js (acc &&& cut a (rb j))

lemma cutFold_ok {z m a : ℕ} {js : List ℕ} {acc : ℕ}
    (ha : acc.testBit z = true) (hjs : ∀ j ∈ js, (cut a (rb j)).testBit z = true) :
    (cutFold m a js acc).testBit z = true := by
  induction js generalizing acc with
  | nil => exact ha
  | cons j js ih =>
    unfold cutFold
    split
    · exact ha
    · apply ih
      · rw [Nat.testBit_and, Bool.and_eq_true]
        exact ⟨ha, hjs j (by simp)⟩
      · intro k hk; exact hjs k (by simp [hk])

def boxFold (m : ℕ) (V : List ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | i :: is, acc => if acc == m then acc else boxFold m V is (cutFold m (rb i) V acc)

lemma boxFold_ok {z m : ℕ} {V is : List ℕ} {acc : ℕ}
    (ha : acc.testBit z = true)
    (h : ∀ i ∈ is, ∀ j ∈ V, (cut (rb i) (rb j)).testBit z = true) :
    (boxFold m V is acc).testBit z = true := by
  induction is generalizing acc with
  | nil => exact ha
  | cons i is ih =>
    unfold boxFold
    split
    · exact ha
    · apply ih
      · exact cutFold_ok ha fun j hj => h i (by simp) j hj
      · intro k hk j hj; exact h k (by simp [hk]) j hj

def opts (a : ℕ) (xs : List ℕ) : List ℕ :=
  xs.flatMap fun x => (cols x).filter (iso a x)

def pairTest (x y : ℕ) : Bool :=
  let A := [x, y]
  let m := mask A
  let V := opts m A
  boxFold m V V world == m

def Single (x y i : ℕ) : Prop := i ∈ I ∧ (R i ∩ {x, y}).card = 1

lemma pair_ok {x y z : ℕ} (hz : z ∈ D) (h : pairTest x y = true)
    (hf : ∀ i, Single x y i → ∀ j, Single x y j → fits z (R i) (R j)) :
    z ∈ ({x, y} : Finset ℕ) := by
  let A := [x, y]
  let m := mask A
  let V := opts m A
  have eq : boxFold m V V world = m := beq_iff_eq.mp h
  have act (i : ℕ) (hi : i ∈ V) : Single x y i := by
    obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hi
    obtain ⟨hh, he⟩ := iso_ok (List.mem_filter.mp hu).2
    exact ⟨hh, by simpa [A] using congrArg Finset.card he⟩
  have ht : (boxFold m V V world).testBit z = true :=
    boxFold_ok (world_ok hz) fun i hi j hj =>
      cut_ok hz (act i hi).1 (act j hj).1 (hf i (act i hi) j (act j hj))
  rw [eq, mark] at ht
  simpa [A] using ht

def pairRow (x : ℕ) : Bool :=
  (List.range 171).all fun y => decide (y ≤ x) || pairTest x y

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma passPair0 : ∀ z : Fin 20, pairRow (0 + z.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma passPair1 : ∀ z : Fin 20, pairRow (20 + z.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma passPair2 : ∀ z : Fin 20, pairRow (40 + z.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma passPair3 : ∀ z : Fin 20, pairRow (60 + z.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma passPair4 : ∀ z : Fin 20, pairRow (80 + z.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma passPair5 : ∀ z : Fin 20, pairRow (100 + z.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma passPair6 : ∀ z : Fin 20, pairRow (120 + z.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma passPair7 : ∀ z : Fin 20, pairRow (140 + z.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma passPair8 : ∀ z : Fin 11, pairRow (160 + z.val) = true := by decide +kernel

lemma passPair {x : ℕ} (hx : x < 171) : pairRow x = true := by
  by_cases h0 : x < 20
  · simpa using passPair0 ⟨x, h0⟩
  by_cases h1 : x < 40
  · have h := passPair1 ⟨x - 20, by omega⟩; rwa [show 20 + (x - 20) = x by omega] at h
  by_cases h2 : x < 60
  · have h := passPair2 ⟨x - 40, by omega⟩; rwa [show 40 + (x - 40) = x by omega] at h
  by_cases h3 : x < 80
  · have h := passPair3 ⟨x - 60, by omega⟩; rwa [show 60 + (x - 60) = x by omega] at h
  by_cases h4 : x < 100
  · have h := passPair4 ⟨x - 80, by omega⟩; rwa [show 80 + (x - 80) = x by omega] at h
  by_cases h5 : x < 120
  · have h := passPair5 ⟨x - 100, by omega⟩; rwa [show 100 + (x - 100) = x by omega] at h
  by_cases h6 : x < 140
  · have h := passPair6 ⟨x - 120, by omega⟩; rwa [show 120 + (x - 120) = x by omega] at h
  by_cases h7 : x < 160
  · have h := passPair7 ⟨x - 140, by omega⟩; rwa [show 140 + (x - 140) = x by omega] at h
  have h := passPair8 ⟨x - 160, by omega⟩; rwa [show 160 + (x - 160) = x by omega] at h

lemma pair_core {x y z : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (hxy : x ≠ y) (hle : x ≤ y)
    (hf : ∀ i, Single x y i → ∀ j, Single x y j → fits z (R i) (R j)) :
    z ∈ ({x, y} : Finset ℕ) := by
  have h := List.all_eq_true.mp (passPair (mem_range.mp hx)) y
    (List.mem_range.mpr (mem_range.mp hy))
  have lt : ¬ y ≤ x := (lt_of_le_of_ne hle hxy).not_ge
  simp only [lt, decide_false, Bool.false_or] at h
  exact pair_ok hz h hf

-- Away check (total_zero)
def awayTest : Bool :=
  (List.range 28).all fun p => (List.range 28).all fun q =>
    (List.range 179).any fun r => (rb r &&& (rb p ||| rb q)) == 0

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma away_ok : awayTest = true := by decide +kernel

lemma away {p q : ℕ} (hp : p < 28) (hq : q < 28) :
    ∃ r ∈ I, Disjoint (R r) (R p ∪ R q) := by
  have h1 := List.all_eq_true.mp away_ok p (List.mem_range.mpr hp)
  have h2 := List.all_eq_true.mp h1 q (List.mem_range.mpr hq)
  obtain ⟨r, hr, hdisj⟩ := List.any_eq_true.mp h2
  have hrI : r ∈ I := mem_range.mpr (List.mem_range.mp hr)
  have hpI : p ∈ I := mem_range.mpr (by omega)
  have hqI : q ∈ I := mem_range.mpr (by omega)
  refine ⟨r, hrI, disjoint_left.mpr fun x hxr hxU => ?_⟩
  have hz : (rb r &&& (rb p ||| rb q)).testBit x = true := by
    rw [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true,
      bit hrI, bit hpI, bit hqI]
    exact ⟨hxr, mem_union.mp hxU⟩
  rw [beq_iff_eq.mp hdisj] at hz
  simp at hz

-- No-erasure Clash screen
def Clash (S A : Finset ℕ) : Prop :=
  ∃ i ∈ I, ∃ j ∈ I, (R i ∩ A).card = 1 ∧ (R j ∩ A).card = 1 ∧ Disjoint (R i ∩ S) (R j ∩ S)

def hasConflict (s : ℕ) (v : List ℕ) : Bool :=
  v.any fun i => v.any fun j => (rb i &&& rb j &&& s) == 0

def ready (s : ℕ) (more keep : List ℕ) : Bool :=
  hasConflict s (opts (mask (more ++ keep)) keep)

lemma ready_ok {S more keep : List ℕ} {A : Finset ℕ}
    (h : ready (mask S) more keep = true)
    (lo : ∀ x ∈ keep, x ∈ A) (hi : ∀ x ∈ A, x ∈ more ∨ x ∈ keep) :
    Clash S.toFinset A := by
  unfold ready hasConflict at h
  obtain ⟨a, ha, hb⟩ := List.any_eq_true.mp h
  obtain ⟨b, hb', hd⟩ := List.any_eq_true.mp hb
  have alone (k : ℕ) (hk : k ∈ opts (mask (more ++ keep)) keep) :
      k ∈ I ∧ (R k ∩ A).card = 1 := by
    obtain ⟨x, hx, hh⟩ := List.mem_flatMap.mp hk
    obtain ⟨hk', he⟩ := iso_ok (List.mem_filter.mp hh).2
    have sub : A ⊆ (more ++ keep).toFinset := by
      intro y hy
      exact List.mem_toFinset.mpr (List.mem_append.mpr (hi y hy))
    have eq : R k ∩ A = {x} := by
      refine Subset.antisymm ?_ ?_
      · rw [← he]; exact inter_subset_inter Subset.rfl sub
      · have h1 : x ∈ R k ∩ (more ++ keep).toFinset := by rw [he]; simp
        exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp h1).1, lo _ hx⟩)
    exact ⟨hk', by rw [eq, card_singleton]⟩
  obtain ⟨hi1, hi'⟩ := alone _ ha
  obtain ⟨hj1, hj'⟩ := alone _ hb'
  refine ⟨a, hi1, b, hj1, hi', hj', disjoint_left.mpr fun x hx hy => ?_⟩
  have hz : (rb a &&& rb b &&& mask S).testBit x = true := by
    rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
      bit hi1, bit hj1, mark]
    exact ⟨⟨(mem_inter.mp hx).1, (mem_inter.mp hy).1⟩, List.mem_toFinset.mp (mem_inter.mp hx).2⟩
  rw [beq_iff_eq.mp hd] at hz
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

lemma prune_ok {S : List ℕ} {A : Finset ℕ} (hc : 1 < A.card)
    (more keep : List ℕ) (h : prune (mask S) more keep = true)
    (lo : ∀ x ∈ keep, x ∈ A) (hi : ∀ x ∈ A, x ∈ more ∨ x ∈ keep) :
    Clash S.toFinset A := by
  induction more generalizing keep with
  | nil =>
    have sub : A ⊆ keep.toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr ((hi x hx).resolve_left (by simp))
    have len := (card_le_card sub).trans (List.toFinset_card_le keep)
    have hs : ¬ keep.length < 2 := by omega
    simp only [prune, hs, decide_false, Bool.false_or] at h
    exact ready_ok h lo hi
  | cons x xs ih =>
    rw [prune, Bool.or_eq_true] at h
    rcases h with cert | branches
    · exact ready_ok (Bool.and_eq_true_iff.mp cert).2 lo hi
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
  let z := s.dedup.filter fun x => !exposed (mask s) x
  prune (mask s) z []

lemma screen_ok {s : List ℕ} (h : screen s = true) {A : Finset ℕ}
    (ha : A ⊆ s.toFinset) (hc : 1 < A.card)
    (hlight : ∀ x ∈ A, ∀ i ∈ I, R i ∩ s.toFinset ≠ {x}) : Clash s.toFinset A := by
  let z := s.dedup.filter fun x => !exposed (mask s) x
  refine prune_ok hc z [] h (by simp) ?_
  intro x hx
  left
  have hx' := List.mem_toFinset.mp (ha hx)
  refine List.mem_filter.mpr ⟨List.mem_dedup.mpr hx', ?_⟩
  cases hex : exposed (mask s) x
  · rfl
  · obtain ⟨i, hi, heq⟩ := expose hex
    exact (hlight x hx i hi heq).elim

def board (p q : ℕ) : List ℕ := rows p ++ rows q

lemma board_eq {p q : ℕ} (hp : p < 28) (hq : q < 28) :
    (board p q).toFinset = R p ∪ R q := by
  have a : p ∈ I := mem_range.mpr (by omega)
  have b : q ∈ I := mem_range.mpr (by omega)
  rw [board, List.toFinset_append, tab a, tab b]

def safeRow (p : ℕ) : Bool :=
  (List.range 28).all fun q => decide (q < p) || screen (board p q)

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma safe0 : ∀ z : Fin 7, safeRow (0 + z.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma safe1 : ∀ z : Fin 7, safeRow (7 + z.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma safe2 : ∀ z : Fin 7, safeRow (14 + z.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma safe3 : ∀ z : Fin 7, safeRow (21 + z.val) = true := by decide +kernel

lemma safe {p : ℕ} (hp : p < 28) : safeRow p = true := by
  by_cases h0 : p < 7
  · simpa using safe0 ⟨p, h0⟩
  by_cases h1 : p < 14
  · have h := safe1 ⟨p - 7, by omega⟩; rwa [show 7 + (p - 7) = p by omega] at h
  by_cases h2 : p < 21
  · have h := safe2 ⟨p - 14, by omega⟩; rwa [show 14 + (p - 14) = p by omega] at h
  have h := safe3 ⟨p - 21, by omega⟩; rwa [show 21 + (p - 21) = p by omega] at h

lemma local_clash {p q : ℕ} (hp : p < 28) (hq : q < 28) (hpq : p ≤ q)
    {A : Finset ℕ} (ha : A ⊆ R p ∪ R q) (hc : 1 < A.card)
    (hlight : ∀ x ∈ A, ∀ i ∈ I, R i ∩ (R p ∪ R q) ≠ {x}) :
    Clash (R p ∪ R q) A := by
  have h0 := List.all_eq_true.mp (safe hp) q (List.mem_range.mpr hq)
  have h1 : screen (board p q) = true := by
    simpa only [not_lt.mpr hpq, decide_false, Bool.false_or] using h0
  rw [← board_eq hp hq] at ha hlight ⊢
  exact screen_ok h1 ha hc hlight

lemma clash {p q : ℕ} (hp : p < 28) (hq : q < 28)
    {A : Finset ℕ} (ha : A ⊆ R p ∪ R q) (hc : 1 < A.card)
    (hlight : ∀ x ∈ A, ∀ i ∈ I, R i ∩ (R p ∪ R q) ≠ {x}) :
    Clash (R p ∪ R q) A := by
  rcases le_total p q with hle | hle
  · exact local_clash hp hq hle ha hc hlight
  · rw [union_comm] at ha hlight ⊢
    exact local_clash hq hp hle ha hc hlight

-- Analytic bucket recovery (no erasure)
noncomputable section
open scoped Classical

def Half (m : ℕ → ℝ) (U : Finset ℕ) : Prop :=
  2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x

def live (m : ℕ → ℝ) : Finset ℕ := D.filter fun x => 0 < m x
def diff (d : ℕ → ℝ) : Finset ℕ := D.filter fun x => d x ≠ 0
def active (d : ℕ → ℝ) : Finset ℕ := I.filter fun i => score d i ≠ 0

lemma pos_in (m : ℕ → ℝ) : live m ⊆ D := filter_subset _ _
lemma supp_in (d : ℕ → ℝ) : diff d ⊆ D := filter_subset _ _

structure Scene (m d : ℕ → ℝ) : Prop where
  nn : ∀ x ∈ D, 0 ≤ m x
  incl : diff d ⊆ live m
  size : 3 ≤ (live m).card
  bal : ∀ i ∈ active d, Half m (R i)

variable {m d : ℕ → ℝ}

set_option maxRecDepth 4096 in
lemma full (h : Scene m d) {A B : Finset ℕ} (hA : A ⊆ D) (hB : B ⊆ D)
    (u : Half m A) (v : Half m B) (hd : Disjoint A B) : live m ⊆ A ∪ B := by
  intro x hx
  by_contra hout
  have hsub : A ∪ B ⊆ D := union_subset hA hB
  have hxD : x ∈ D := pos_in m hx
  have hxp : 0 < m x := (mem_filter.mp hx).2
  have hxS : x ∈ D \ (A ∪ B) := mem_sdiff.mpr ⟨hxD, hout⟩
  have hsum_pos : 0 < ∑ y ∈ D \ (A ∪ B), m y :=
    sum_pos' (fun y hy => h.nn y (sdiff_subset hy)) ⟨x, hxS, hxp⟩
  have hsplit : ∑ y ∈ D \ (A ∪ B), m y + ∑ y ∈ A ∪ B, m y = ∑ y ∈ D, m y :=
    sum_sdiff hsub
  rw [sum_union hd] at hsplit
  unfold Half at u v
  linarith

set_option maxRecDepth 4096 in
lemma bind (h : Scene m d) {A B : Finset ℕ} (hA : A ⊆ D) (hB : B ⊆ D)
    (u : Half m A) (v : Half m B) {z : ℕ} (hz : z ∈ live m) : fits z A B := by
  refine ⟨fun hd => full h hA hB u v hd hz, fun hs => ?_⟩
  by_contra hnot
  push Not at hnot
  have hzS : z ∈ B \ A := mem_sdiff.mpr hnot
  have hzp : 0 < m z := (mem_filter.mp hz).2
  have hsum_pos : 0 < ∑ y ∈ B \ A, m y :=
    sum_pos' (fun y hy => h.nn y (hB (sdiff_subset hy))) ⟨z, hzS, hzp⟩
  have hsplit : ∑ y ∈ B \ A, m y + ∑ y ∈ A, m y = ∑ y ∈ B, m y :=
    sum_sdiff hs
  unfold Half at u v
  linarith

set_option maxRecDepth 4096 in
lemma mass_pos (h : Scene m d) : 0 < ∑ x ∈ D, m x := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (live m).card by have := h.size; omega)
  exact sum_pos' (s := D) (f := m) h.nn ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩

set_option maxRecDepth 4096 in
lemma total_zero (h : Scene m d) {p q : ℕ} (hp : p < 28) (hq : q < 28)
    (hs : live m ⊆ R p ∪ R q) : (∑ x ∈ D, d x) = 0 := by
  obtain ⟨r, hr, hd⟩ := away hp hq
  have dz : ∑ x ∈ R r, d x = 0 := by
    refine sum_eq_zero fun x hx => by_contra fun hn => ?_
    exact disjoint_left.mp hd hx (hs (h.incl (mem_filter.mpr ⟨inside r hx, hn⟩)))
  have mz : ∑ x ∈ R r, m x = 0 := by
    refine sum_eq_zero fun x hx => le_antisymm (le_of_not_gt fun hn => ?_) (h.nn x (inside r hx))
    exact disjoint_left.mp hd hx (hs (mem_filter.mpr ⟨inside r hx, hn⟩))
  by_contra hn
  have hh := h.bal r (mem_filter.mpr ⟨hr, by simpa [score, dz] using hn⟩)
  rw [Half, mz, mul_zero] at hh
  exact (mass_pos h).ne hh

lemma restrict_sum {B C : Finset ℕ} (hb : B ⊆ D) (hc : diff d ⊆ C) :
    ∑ x ∈ B ∩ C, d x = ∑ x ∈ B, d x :=
  sum_subset inter_subset_left fun _ hx hout => by_contra fun hn =>
    hout (mem_inter.mpr ⟨hx, hc (mem_filter.mpr ⟨hb hx, hn⟩)⟩)

lemma one_nonzero {B : Finset ℕ} (hb : B ⊆ D) (hc : (B ∩ diff d).card = 1) :
    ∑ x ∈ B, d x ≠ 0 := by
  obtain ⟨x, hx⟩ := card_eq_one.mp hc
  have h : x ∈ diff d := (mem_inter.mp (show x ∈ B ∩ diff d by rw [hx]; simp)).2
  rw [← restrict_sum hb (Subset.rfl : diff d ⊆ diff d), hx, sum_singleton]
  exact (mem_filter.mp h).2

lemma iso_bal (h : Scene m d) (hz : (∑ x ∈ D, d x) = 0) {i} (hi : i ∈ I)
    (hc : (R i ∩ diff d).card = 1) : Half m (R i) := by
  apply h.bal
  refine mem_filter.mpr ⟨hi, ?_⟩
  have hn := one_nonzero (inside i) hc
  simp [score, hz, hn]

lemma pair_bad (h : Scene m d) (hz : (∑ x ∈ D, d x) = 0)
    {x y : ℕ} (hxy : diff d = {x, y}) (ne : x ≠ y) (lt : x ≤ y) : False := by
  have hsub : live m ⊆ diff d := by
    have hx : x ∈ D := supp_in d (by simp [hxy])
    have hy : y ∈ D := supp_in d (by simp [hxy])
    intro z hpos
    rw [hxy]
    apply pair_core hx hy (pos_in m hpos) ne lt
    have one (i) (hi : Single x y i) : Half m (R i) :=
      iso_bal h hz hi.1 (by rw [hxy]; exact hi.2)
    exact fun i hi j hj => bind h (inside i) (inside j) (one i hi) (one j hj) hpos
  have le := h.size.trans (card_le_card hsub)
  rw [hxy, card_pair ne] at le
  omega

lemma many (h : Scene m d) (hz : (∑ x ∈ D, d x) = 0) (ex : (diff d).Nonempty) :
    3 ≤ (diff d).card := by
  have lo := card_pos.mpr ex
  have neq : (diff d).card ≠ 1 := by
    intro one
    exact one_nonzero (Subset.rfl : D ⊆ D)
      (by rw [inter_eq_right.mpr (supp_in d), one]) hz
  by_contra lt
  obtain ⟨x, y, hn, hxy⟩ := card_eq_two.mp (show (diff d).card = 2 by omega)
  rcases le_total x y with hle | hle
  · exact pair_bad h hz hxy hn hle
  · rw [pair_comm] at hxy
    exact pair_bad h hz hxy (Ne.symm hn) hle

def light (m d : ℕ → ℝ) : Finset ℕ := (diff d).filter fun x => ¬ Half m {x}

lemma bright_unique (h : Scene m d) {x y} (hx : x ∈ diff d) (hy : y ∈ diff d)
    (u : Half m {x}) (v : Half m {y}) : x = y := by
  by_contra ne
  have hx' : ({x} : Finset ℕ) ⊆ D := singleton_subset_iff.mpr (supp_in d hx)
  have hy' : ({y} : Finset ℕ) ⊆ D := singleton_subset_iff.mpr (supp_in d hy)
  have hc := h.size.trans (card_le_card (full h hx' hy' u v (by simpa using ne)))
  simp [card_pair ne] at hc

lemma light_size (h : Scene m d) (hd : 3 ≤ (diff d).card) :
    1 < (light m d).card := by
  have hsub : light m d ⊆ diff d := filter_subset _ _
  have one : (diff d \ light m d).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    obtain ⟨hy, hm⟩ := mem_sdiff.mp hy
    exact bright_unique h hx hy (by_contra fun e1 => hn (mem_filter.mpr ⟨hx, e1⟩))
      (by_contra fun e1 => hm (mem_filter.mpr ⟨hy, e1⟩))
  have := card_sdiff_add_card_eq_card hsub
  omega

lemma expose_light (h : Scene m d) (hz : (∑ x ∈ D, d x) = 0)
    {B : Finset ℕ} (hs : live m ⊆ B) (x) (hx : x ∈ light m d)
    (i) (hi : i ∈ I) (he : R i ∩ B = {x}) : False := by
  obtain ⟨hx, hl⟩ := mem_filter.mp hx
  have hr : x ∈ R i := (mem_inter.mp (show x ∈ R i ∩ B by rw [he]; simp)).1
  have hh : R i ∩ diff d = {x} := by
    apply Subset.antisymm
    · rw [← he]; exact inter_subset_inter Subset.rfl (h.incl.trans hs)
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hr, hx⟩)
  have bal := iso_bal h hz hi (by rw [hh, card_singleton])
  have hsum : ∑ y ∈ R i ∩ B, m y = ∑ y ∈ R i, m y := by
    refine sum_subset inter_subset_left fun y hy hout =>
      le_antisymm (le_of_not_gt fun hpos => ?_) (h.nn y (inside i hy))
    exact hout (mem_inter.mpr ⟨hy, hs (mem_filter.mpr ⟨inside i hy, hpos⟩)⟩)
  unfold Half at bal
  rw [← hsum, he] at bal
  exact hl bal

lemma no_bright (h : Scene m d) (hz : (∑ x ∈ D, d x) = 0) (hc : 1 < (light m d).card)
    {i} (hi : i ∈ I) (one : (R i ∩ light m d).card = 1)
    {y} (hy : y ∈ diff d) (hy' : Half m {y}) (out : y ∉ R i) : False := by
  have eq : R i ∩ diff d = R i ∩ light m d := by
    refine Subset.antisymm ?_ (inter_subset_inter Subset.rfl (filter_subset ..))
    intro z hz1
    obtain ⟨hr, hd⟩ := mem_inter.mp hz1
    exact mem_inter.mpr ⟨hr, mem_filter.mpr ⟨hd, fun u => out ((bright_unique h hd hy u hy') ▸ hr)⟩⟩
  have hh := iso_bal h hz hi (by rw [eq, one])
  have sub := full h (inside i) (singleton_subset_iff.mpr (supp_in d hy)) hh hy' (by simpa using out)
  have inc : light m d ⊆ R i := by
    intro z hz1
    obtain ⟨hd, hn⟩ := mem_filter.mp hz1
    rcases mem_union.mp (sub (h.incl hd)) with hr | hr
    · exact hr
    · rw [mem_singleton.mp hr] at hn
      exact (hn hy').elim
  rw [inter_eq_right.mpr inc] at one
  omega

lemma restrict_bal (h : Scene m d) {B : Finset ℕ} (hs : live m ⊆ B)
    {i} (hi : Half m (R i)) : Half m (R i ∩ B) := by
  have eq : ∑ y ∈ R i ∩ B, m y = ∑ y ∈ R i, m y := by
    refine sum_subset inter_subset_left fun y hy hout =>
      le_antisymm (le_of_not_gt fun hpos => ?_) (h.nn y (inside i hy))
    exact hout (mem_inter.mpr ⟨hy, hs (mem_filter.mpr ⟨inside i hy, hpos⟩)⟩)
  rw [Half, eq]; exact hi

lemma recover_bucket (h : Scene m d) {p q : ℕ} (hp : p < 28) (hq : q < 28)
    (hs : live m ⊆ R p ∪ R q) : ∀ x ∈ D, d x = 0 := by
  intro x hx
  by_contra hn
  have hz := total_zero h hp hq hs
  have hc := many h hz ⟨x, mem_filter.mpr ⟨hx, hn⟩⟩
  have ha := light_size h hc
  have sub := h.incl.trans hs
  obtain ⟨i, hi, j, hj, oi, oj, ds⟩ :=
    clash (A := light m d) hp hq ((filter_subset ..).trans sub) ha (expose_light h hz hs)
  have hd : diff d = light m d := by
    refine Subset.antisymm ?_ (filter_subset ..)
    intro y hy
    refine mem_filter.mpr ⟨hy, fun u => ?_⟩
    by_cases iy : y ∈ R i
    · apply no_bright h hz ha hj oj hy u
      exact fun jy => disjoint_left.mp ds (mem_inter.mpr ⟨iy, sub hy⟩) (mem_inter.mpr ⟨jy, sub hy⟩)
    exact no_bright h hz ha hi oi hy u iy
  rw [← hd] at oi oj
  have hh := full h (inter_subset_left.trans (inside i)) (inter_subset_left.trans (inside j))
    (restrict_bal h hs (iso_bal h hz hi oi)) (restrict_bal h hs (iso_bal h hz hj oj)) ds
  have le : diff d ⊆ (R i ∩ diff d) ∪ (R j ∩ diff d) := by
    intro z hz1
    rcases mem_union.mp (hh (h.incl hz1)) with hi1 | hj1
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hi1).1, hz1⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hj1).1, hz1⟩)
  have le' := (hc.trans (card_le_card le)).trans (card_union_le _ _)
  omega

lemma make_scene {w v : ℕ → ℝ}
    (hw : ∀ x ∈ D, 0 ≤ w x) (hv : ∀ x ∈ D, 0 ≤ v x)
    (hc : 3 ≤ (live w).card)
    (he : ∀ i ∈ I, score w i ^ 2 = score v i ^ 2) :
    Scene (w + v) (w - v) := by
  constructor
  · exact fun x hx => add_nonneg (hw _ hx) (hv _ hx)
  · intro x hx
    obtain ⟨hx, hd⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx, ?_⟩
    change 0 < w x + v x
    change w x - v x ≠ 0 at hd
    rcases hd.lt_or_gt with a | a <;> linarith [hw x hx, hv x hx]
  · apply hc.trans
    apply card_le_card
    intro x hx
    obtain ⟨hx, hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, add_pos_of_pos_of_nonneg hp (hv _ hx)⟩
  · intro i hi
    obtain ⟨hi, hn⟩ := mem_filter.mp hi
    have eq := sq_eq_sq_iff_eq_or_eq_neg.mp (he i hi)
    simp only [score, Half, Pi.sub_apply, Pi.add_apply, sum_add_distrib, sum_sub_distrib] at eq hn ⊢
    rcases eq with eq | eq
    · exact (hn (by linarith only [eq])).elim
    · linarith only [eq]

end

end OF02Frame
