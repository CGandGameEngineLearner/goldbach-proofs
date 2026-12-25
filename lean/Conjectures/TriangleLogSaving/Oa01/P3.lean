import Conjectures.TriangleLogSaving.Oa01.P1

open Finset

namespace WOa01

abbrev sep (U : Finset ℕ) (x y : ℕ) : Prop := (x ∈ U ↔ y ∉ U)

def tab (z : Finset ℕ × Finset ℕ × Finset ℕ) (i : ℕ) : Finset ℕ :=
  if i = 94 then z.1 else if i = 95 then H1 \ z.1 else
  if i = 138 then z.2.1 else if i = 140 then H2 \ z.2.1 else
  if i = 175 then z.2.2 else if i = 176 then H3 \ z.2.2 else r0 i

lemma tab_fix (z : Finset ℕ × Finset ℕ × Finset ℕ) {i : ℕ} (hi : i ∈ Ifix) :
    tab z i = r0 i := by
  have hm : i ∉ modRows := (mem_sdiff.mp hi).2
  simp only [modRows, mem_insert, mem_singleton, not_or] at hm
  rcases hm with ⟨h1, h2, h3, h4, h5, h6⟩
  simp [tab, h1, h2, h3, h4, h5, h6]

abbrev tri1 (U : Finset ℕ) : Prop := sep U 19 103 ∧ sep U 21 106 ∧ sep U 22 110 ∧ sep U 46 112
abbrev tri2 (U : Finset ℕ) : Prop := sep U 24 150 ∧ sep U 52 134 ∧ sep U 93 111
abbrev tri3 (U : Finset ℕ) : Prop := sep U 7 89 ∧ sep U 7 108 ∧ sep U 34 128 ∧ sep U 42 169
abbrev quad1 (U : Finset ℕ) : Prop := sep U 19 46 ∧ sep U 21 22 ∧ sep U 106 110
abbrev quad3 (U : Finset ℕ) : Prop := sep U 141 169

set_option maxHeartbeats 80000000 in
lemma filter_eqs :
    S1F.filter tri1 = S1TriF ∧ S2F.filter tri2 = S2TriF ∧ S3F.filter tri3 = S3TriF ∧
    S1F.filter quad1 = S1QuadF ∧ S3F.filter quad3 = S3QuadF ∧
    S1F.filter (fun U => tri1 U ∧ quad1 U) = S1TQF ∧
    S2F.filter tri2 = S2TQF ∧
    S3F.filter (fun U => tri3 U ∧ quad3 U) = S3TQF := by decide +kernel

def place (l : List ℕ) (u s : ℕ) : ℕ :=
  l.foldr (fun i a => (u <<< (s * i)) ||| a) 0
def bars : ℕ := place (List.range 171) 1 171
def flags (i : ℕ) : ℕ :=
  place (row0 i) ((2 ^ 171) - 1) 171 ^^^ place (row0 i) bars 1
def pos (x y : ℕ) : ℕ := 171 * x + y
def actFix (x y : ℕ) : List ℕ :=
  (colFix x).filter (fun i => !(colFix y).contains i) ++
  (colFix y).filter (fun i => !(colFix x).contains i)
def cover : List ℕ → ℕ × ℕ
  | [] => ((2 ^ 29241) - 1, (2 ^ 29241) - 1)
  | i :: t => let h := cover t
              (h.1 &&& flags i, h.1 ||| (h.2 &&& flags i))

def excRow (x : ℕ) : List (ℕ × List (ℕ × ℕ)) := excTable.getD x []
def excList (x y : ℕ) : List (ℕ × ℕ) :=
  match (excRow x).find? (fun p => p.1 == y) with
  | some p => p.2
  | none => []

def excMask (x y : ℕ) : ℕ :=
  ((1 <<< pos x y) ||| (1 <<< pos y x)) |||
  (excList x y).foldr (fun p a => ((1 <<< pos p.1 p.2) ||| (1 <<< pos p.2 p.1)) ||| a) 0

def checkFix (x y : ℕ) : Bool :=
  decide (y ≤ x) || ((cover (actFix x y)).2 == excMask x y)
def sweepFix (x : ℕ) : Bool := (List.range 171).all (checkFix x)

lemma place_spec (l : List ℕ) (u s k : ℕ) :
    (place l u s).testBit k = true ↔
    ∃ a ∈ l, s * a ≤ k ∧ u.testBit (k - s * a) = true := by
  induction l with
  | nil => simp [place]
  | cons a l ih =>
    change ((u <<< (s * a)) ||| place l u s).testBit k = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq]
    simp

lemma xy_unique {x y z w : ℕ} (hy : y ∈ D) (hw : w ∈ D)
    (h : pos x y = pos z w) : x = z ∧ y = w := by
  unfold pos at h; have := mem_range.mp hy; have := mem_range.mp hw; omega

lemma bars_spec (k : ℕ) :
    bars.testBit k = true ↔ ∃ a ∈ D, k = 171 * a := by
  have h (i : ℕ) : (1 : ℕ).testBit i = true ↔ 0 = i := by
    rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_true_eq]
  unfold bars; rw [place_spec]; simp_rw [h]; simp only [D, List.mem_range, mem_range]
  constructor
  · rintro ⟨a, ha, _, he⟩; exact ⟨a, ha, by omega⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, le_rfl, by omega⟩

lemma flags_spec {x y i : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hi : r0 i ⊆ D) :
    (flags i).testBit (pos x y) = true ↔ sep (r0 i) x y := by
  have hh := mem_range.mp hy
  have ha : (place (row0 i) ((2 ^ 171) - 1) 171).testBit (pos x y) = true ↔ x ∈ r0 i := by
    rw [place_spec]
    simp only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq, r0, KAO.r, row0, List.mem_toFinset, pos]
    constructor
    · rintro ⟨a, ha, h1, h2⟩; rwa [show x = a by omega]
    · exact fun h => ⟨x, h, by omega, by omega⟩
  have hb : (place (row0 i) bars 1).testBit (pos x y) = true ↔ y ∈ r0 i := by
    rw [place_spec]; simp only [one_mul, bars_spec, r0, KAO.r, row0, List.mem_toFinset]
    constructor
    · rintro ⟨a, ha, hk, b, hb, he⟩
      have hd : a ∈ D := hi (List.mem_toFinset.mpr ha)
      have he' : pos x y = pos b a := by unfold pos at *; omega
      rw [(xy_unique hy hd he').2]; exact ha
    · intro h; refine ⟨y, h, ?_, x, hx, ?_⟩ <;> unfold pos <;> omega
  rw [flags, Nat.testBit_xor]; unfold sep
  have hiff (a b : Bool) : (a ^^ b) = true ↔ (a = true ↔ ¬ b = true) := by
    cases a <;> cases b <;> decide
  rw [hiff, ha, hb]

lemma exists_hit (l : List ℕ) (k : ℕ) (h : (cover l).1.testBit k ≠ true)
    (hk : k < 29241) : ∃ i ∈ l, (flags i).testBit k ≠ true := by
  induction l with
  | nil => simp [cover, Nat.testBit_two_pow_sub_one, hk] at h
  | cons i l ih =>
    rw [cover] at h; change ((cover l).1 &&& flags i).testBit k ≠ true at h
    by_cases ha : (flags i).testBit k = true
    · obtain ⟨j, hj, hj'⟩ := ih (fun hh => h (by rw [Nat.testBit_and, ha, hh]; rfl))
      exact ⟨j, List.mem_cons_of_mem _ hj, hj'⟩
    · exact ⟨i, List.mem_cons_self, ha⟩

lemma two_hits (l : List ℕ) (k : ℕ) (h : (cover l).2.testBit k ≠ true)
    (hk : k < 29241) (hn : l.Nodup) :
    ∃ i ∈ l, ∃ j ∈ l, i ≠ j ∧ (flags i).testBit k ≠ true ∧
      (flags j).testBit k ≠ true := by
  induction l with
  | nil => simp [cover, Nat.testBit_two_pow_sub_one, hk] at h
  | cons i l ih =>
    have ht := List.nodup_cons.mp hn
    change ((cover l).1 ||| ((cover l).2 &&& flags i)).testBit k ≠ true at h
    rw [ne_eq, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at h
    by_cases hi : (flags i).testBit k = true
    · obtain ⟨a, ha, b, hb, hab, ua, ub⟩ := ih (fun hu => h (.inr ⟨hu, hi⟩)) ht.2
      exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hab, ua, ub⟩
    · obtain ⟨j, hj, hj'⟩ := exists_hit l k (fun hh => h (.inl hh)) hk
      exact ⟨i, List.mem_cons_self, j, List.mem_cons_of_mem _ hj,
        fun e => ht.1 (e.symm ▸ hj), hi, hj'⟩

lemma foldr_sym_testBit (l : List (ℕ × ℕ)) (k : ℕ) :
    (l.foldr (fun p a => ((1 <<< pos p.1 p.2) ||| (1 <<< pos p.2 p.1)) ||| a) 0).testBit k = true ↔
    ∃ p ∈ l, pos p.1 p.2 = k ∨ pos p.2 p.1 = k := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    rw [List.foldr_cons, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, ih]
    simp only [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq,
      List.mem_cons, exists_eq_or_imp]

lemma excMask_false {x y z w : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (ne1 : ¬(x = z ∧ y = w)) (ne2 : ¬(y = z ∧ x = w))
    (hmem1 : (z, w) ∉ excList x y) (hmem2 : (w, z) ∉ excList x y)
    (hsub : ∀ p ∈ excList x y, p.1 ∈ D ∧ p.2 ∈ D) :
    (excMask x y).testBit (pos z w) ≠ true := by
  unfold excMask
  rw [ne_eq, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul,
    Nat.testBit_two_pow, Nat.testBit_two_pow, decide_eq_true_eq, decide_eq_true_eq,
    foldr_sym_testBit]
  rintro ((h | h) | ⟨p, hp, hpeq | hpeq⟩)
  · exact ne1 (xy_unique hy hw h)
  · exact ne2 (xy_unique hx hw h)
  · have hpair := xy_unique (hsub p hp).2 hw hpeq
    have hpe : p = (z, w) := Prod.ext hpair.1 hpair.2
    exact hmem1 (hpe ▸ hp)
  · have hpair := xy_unique (hsub p hp).1 hw hpeq
    have hpe : p = (w, z) := Prod.ext hpair.2 hpair.1
    exact hmem2 (hpe ▸ hp)

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part0 : ([0,1,2,3,4,5,6,7] : List ℕ).all sweepFix = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part1 : ([8,9,10,11,12,13,14,15] : List ℕ).all sweepFix = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part2 : ([16,17,18,19,20,21,22,23] : List ℕ).all sweepFix = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part3 : ([24,25,26,27,28,29,30,31] : List ℕ).all sweepFix = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part4 : ([32,33,34,35,36,37,38,39] : List ℕ).all sweepFix = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part5 : ([40,41,42,43,44,45,46,47] : List ℕ).all sweepFix = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part6 : ([48,49,50,51,52,53,54,55] : List ℕ).all sweepFix = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part7 : ([56,57,58,59,60,61,62,63] : List ℕ).all sweepFix = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part8 : ([64,65,66,67,68,69,70,71] : List ℕ).all sweepFix = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part9 : ([72,73,74,75,76,77,78,79] : List ℕ).all sweepFix = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part10 : ([80,81,82,83,84,85,86,87,88,89,90,91] : List ℕ).all sweepFix = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part11 : ([92,93,94,95,96,97,98,99,100,101,102,103] : List ℕ).all sweepFix = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part12 : ([104,105,106,107,108,109,110,111,112,113,114,115] : List ℕ).all sweepFix = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part13 : ([116,117,118,119,120,121,122,123,124,125,126,127] : List ℕ).all sweepFix = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part14 : ([128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151] : List ℕ).all sweepFix = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part15 : ([152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170] : List ℕ).all sweepFix = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def allDList : List ℕ := [0,1,2,3,4,5,6,7] ++ [8,9,10,11,12,13,14,15] ++ [16,17,18,19,20,21,22,23] ++ [24,25,26,27,28,29,30,31] ++ [32,33,34,35,36,37,38,39] ++ [40,41,42,43,44,45,46,47] ++ [48,49,50,51,52,53,54,55] ++ [56,57,58,59,60,61,62,63] ++ [64,65,66,67,68,69,70,71] ++ [72,73,74,75,76,77,78,79] ++ [80,81,82,83,84,85,86,87,88,89,90,91] ++ [92,93,94,95,96,97,98,99,100,101,102,103] ++ [104,105,106,107,108,109,110,111,112,113,114,115] ++ [116,117,118,119,120,121,122,123,124,125,126,127] ++ [128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151] ++ [152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170]

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma passFix : ∀ x ∈ D, sweepFix x = true := by
  suffices h : allDList.all sweepFix = true by
    intro x hx
    refine List.all_eq_true.mp h x ?_
    have heq : allDList = List.range 171 := by decide +kernel
    rw [heq, List.mem_range]; exact mem_range.mp hx
  unfold allDList
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨part0,part1⟩,part2⟩,part3⟩,part4⟩,part5⟩,part6⟩,part7⟩,part8⟩,part9⟩,part10⟩,part11⟩,part12⟩,part13⟩,part14⟩,part15⟩

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma indexFix_ok : ∀ x ∈ D, Ifix.filter (fun i => x ∈ r0 i) = (colFix x).toFinset := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma nodupColFix : ∀ x ∈ D, (colFix x).Nodup := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma exc_sub_D : ∀ x ∈ D, ∀ e ∈ excRow x, ∀ p ∈ e.2, p.1 ∈ D ∧ p.2 ∈ D := by decide +kernel

lemma excList_sub_D {x y : ℕ} (hx : x ∈ D) : ∀ p ∈ excList x y, p.1 ∈ D ∧ p.2 ∈ D := by
  unfold excList
  cases h : (excRow x).find? (fun p => p.1 == y) with
  | none => intro p hp; cases hp
  | some e => exact exc_sub_D x hx e (List.mem_of_find?_eq_some h)

lemma actFix_nodup {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) : (actFix x y).Nodup := by
  refine List.nodup_append.mpr ⟨(nodupColFix x hx).filter _, (nodupColFix y hy).filter _, ?_⟩
  simp only [List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
  rintro i ⟨_, h⟩ j ⟨hj, _⟩ e; exact h (e.symm ▸ hj)

lemma actFix_mem {x y i : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hi : i ∈ actFix x y) :
    i ∈ Ifix ∧ sep (r0 i) x y := by
  have hmem {a : ℕ} (ha : a ∈ D) : i ∈ colFix a ↔ i ∈ Ifix ∧ a ∈ r0 i := by
    rw [← List.mem_toFinset, ← indexFix_ok a ha, mem_filter]
  simp only [actFix, List.mem_append, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true,
    List.contains_iff_mem, hmem hx, hmem hy] at hi
  unfold sep; tauto

end WOa01
