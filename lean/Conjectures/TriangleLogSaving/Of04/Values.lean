import Conjectures.TriangleLogSaving.Of04.Fans

namespace OF04
open OA07Frame OF05

lemma compatible_comm (p q : ℕ × ℕ) : compatible p q = compatible q p := by
  simp only [compatible, Bool.and_comm]

def countPairs : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: rest => (rest.countP fun q => compatible p q) + countPairs rest

lemma countPairs_perm {l₁ l₂ : List (ℕ × ℕ)} (h : l₁.Perm l₂) :
    countPairs l₁ = countPairs l₂ := by
  induction h with
  | nil => rfl
  | cons a hp ih =>
    simp only [countPairs, ih, hp.countP_eq]
  | swap a b l =>
    simp only [countPairs, List.countP_cons, compatible_comm a b]
    omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma countPairs_eq {l : List ℕ} (hl : l.Pairwise (· < ·)) (f : ℕ → ℕ × ℕ) :
    (l.flatMap fun y => (l.filter fun z => decide (y < z) && compatible (f y) (f z)).map fun z => (y, z)).length =
    countPairs (l.map f) := by
  induction l with
  | nil => rfl
  | cons y rest ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hl
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.map_cons, countPairs]
    congr 1
    · rw [List.filter_cons]
      simp only [lt_irrefl, decide_false, Bool.false_and]
      rw [List.countP_map, List.countP_eq_length_filter]
      congr 1
      apply List.filter_congr
      intro z hz
      simp [hhead z hz]
    · rw [← ih htail]
      congr 1
      apply List.flatMap_congr
      intro u hu
      congr 1
      rw [List.filter_cons]
      have hnu : ¬ (u < y) := Nat.not_lt.mpr (Nat.le_of_lt (hhead u hu))
      simp [hnu]

structure PrePat where
  vec : ℕ
  flipsData : List (ℕ × List ℕ × List ℕ)
  isSpec : Bool

def prePat (p : Pattern) : PrePat :=
  ⟨p.vec,
   p.flips.map fun i => (rb i, (rows i).filter fun x => p.d x != 0, rows i),
   p.flips.contains 105 && p.flips.contains 11 && p.d 81 != 0⟩

def preBlocks (fd : List (ℕ × List ℕ × List ℕ)) (a b : ℕ) : Bool :=
  fd.any fun r =>
    (!r.1.testBit a && !r.1.testBit b) ||
    (r.1.testBit a && r.1.testBit b && r.2.1.any fun x => x != a && x != b)

def preContained (fd : List (ℕ × List ℕ × List ℕ)) (c : Edge) : Bool :=
  fd.any fun r =>
    r.1.testBit c.1 && r.1.testBit c.2 && r.2.2.any fun x => x != c.1 && x != c.2

lemma preBlocks_eq (p : Pattern) (a b : ℕ) :
    preBlocks (prePat p).flipsData a b = blocks p a b := by
  simp only [preBlocks, prePat, blocks, List.any_map]
  apply List.any_congr rfl
  intro i
  simp only [Function.comp_apply]
  congr 2
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true]
  grind

lemma preContained_eq (p : Pattern) (c : Edge) :
    preContained (prePat p).flipsData c = contained p c := by
  simp only [preContained, prePat, contained, List.any_map]
  rfl

lemma natFlat_eq (vec a b : ℕ) :
    (((vec >>> (20 * a)) % 1048576) + ((vec >>> (20 * b)) % 1048576) == 1048576) =
    (getS20 vec a + getS20 vec b == 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [getS20, beq_iff_eq]
  omega

def preProfAcc (rb105 : ℕ) (t s : Bool) (c : Edge) : List PrePat → ℕ × ℕ
  | [] => (0, 0)
  | pp :: pps =>
    let (r, m) := preProfAcc rb105 t s c pps
    let fl := ((pp.vec >>> (20 * c.1)) % 1048576) + ((pp.vec >>> (20 * c.2)) % 1048576) == 1048576
    let mp := fl || !(preBlocks pp.flipsData c.1 c.2 || (t && preContained pp.flipsData c))
    let sp := !fl && pp.isSpec && (c.1 == 141 || c.2 == 141) &&
      rb105.testBit c.1 && rb105.testBit c.2
    let rp := if s then fl else mp && !sp
    (Nat.bit rp r, Nat.bit mp m)

lemma preProfAcc_eq (t s : Bool) (c : Edge) (ps : List Pattern) :
    preProfAcc (rb 105) t s c (ps.map prePat) =
    (bits (fun p => risk t s p c) ps, bits (fun p => miss t p c) ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, preProfAcc, ih, bits]
    have hfl : (((prePat p).vec >>> (20 * c.1)) % 1048576 +
        ((prePat p).vec >>> (20 * c.2)) % 1048576 == 1048576) = flat p c :=
      natFlat_eq p.vec c.1 c.2
    have hmp : (flat p c || !(preBlocks (prePat p).flipsData c.1 c.2 ||
        (t && preContained (prePat p).flipsData c))) = miss t p c := by
      rw [preBlocks_eq, preContained_eq]; rfl
    have hsp : (!flat p c && (prePat p).isSpec && (c.1 == 141 || c.2 == 141) &&
        (rb 105).testBit c.1 && (rb 105).testBit c.2) = special p c := by
      simp only [prePat, special, Bool.and_assoc]
    simp only [hfl, hmp, hsp]
    cases s <;> rfl

def edgeProfsWith (rb105 : ℕ) (pps : List PrePat) (t s : Bool) : List (Edge × (ℕ × ℕ)) :=
  (candidates t).map fun c => (c, preProfAcc rb105 t s c pps)

lemma candidates_nodup (t : Bool) : (candidates t).Nodup := by
  unfold candidates
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => List.Nodup.map (fun _ _ h => congrArg Prod.snd h)
    (List.nodup_range.filter _), ?_⟩
  apply List.nodup_range.imp
  intro a b h
  apply List.disjoint_left.mpr
  intro p ha hb
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨_, _, he⟩ := List.mem_map.mp hb
  exact h (congrArg Prod.fst he.symm)

lemma hub_perm (t : Bool) {x : ℕ} (hx : x < 171) :
    (((candidates t).filter fun c => c.1 == x || c.2 == x)).Perm
    ((neighbours t x).map fun y => edge x y) := by
  have h1 : ((candidates t).filter fun c => c.1 == x || c.2 == x).Nodup :=
    (candidates_nodup t).filter _
  have h2 : ((neighbours t x).map fun y => edge x y).Nodup := by
    apply List.Nodup.map_on _ (List.nodup_range.filter _)
    intro y hy z hz heq
    simp only [edge, Prod.mk.injEq] at heq
    omega
  rw [List.perm_ext_iff_of_nodup h1 h2]
  intro c
  simp only [List.mem_filter, List.mem_map, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hc, hxy⟩
    have hb := basic hc
    rcases hxy with rfl | rfl
    · refine ⟨c.2, ?_, by simp [edge, min_eq_left hb.2.2.le, max_eq_right hb.2.2.le]⟩
      rw [neighbours, List.mem_filter, List.mem_range]
      refine ⟨Finset.mem_range.mp hb.2.1, ?_⟩
      simpa [edge, min_eq_left hb.2.2.le, max_eq_right hb.2.2.le] using (in_list.mp hc).2.2
    · refine ⟨c.1, ?_, by simp [edge, min_eq_right hb.2.2.le, max_eq_left hb.2.2.le]⟩
      rw [neighbours, List.mem_filter, List.mem_range]
      refine ⟨Finset.mem_range.mp hb.1, ?_⟩
      simpa [edge, min_eq_right hb.2.2.le, max_eq_left hb.2.2.le] using (in_list.mp hc).2.2
  · rintro ⟨y, hy, rfl⟩
    rw [neighbours, List.mem_filter, List.mem_range] at hy
    refine ⟨in_list.mpr ⟨Finset.mem_range.mpr (by simp [edge]; omega),
      Finset.mem_range.mpr (by simp [edge]; omega), hy.2⟩, ?_⟩
    rcases le_total x y with h | h <;> simp [edge, h]

def fastLenOf (ep : List (Edge × (ℕ × ℕ))) (x : ℕ) : ℕ :=
  countPairs ((ep.filter fun e => e.1.1 == x || e.1.2 == x).map Prod.snd)

lemma hub_count_from_edgeProfs (t : Bool) {x : ℕ} (hx : x < 171) :
    (fan t x).length = fastLenOf (edgeProfsWith (rb 105) (patterns.map prePat) t false) x := by
  have hl : (neighbours t x).Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  have hfan : (fan t x).length = countPairs ((neighbours t x).map fun y => profile t false (edge x y)) := by
    simpa [fan, partners, test] using countPairs_eq hl (fun y => profile t false (edge x y))
  rw [hfan, fastLenOf]
  apply countPairs_perm
  have hmap : (((edgeProfsWith (rb 105) (patterns.map prePat) t false).filter fun e =>
      e.1.1 == x || e.1.2 == x).map Prod.snd) =
      (((candidates t).filter fun c => c.1 == x || c.2 == x)).map (profile t false) := by
    simp only [edgeProfsWith, List.filter_map, List.map_map]
    have hcomp : (fun c => (c, preProfAcc (rb 105) t false c (patterns.map prePat))) =
        fun c => (c, profile t false c) := by
      funext c; rw [preProfAcc_eq]; rfl
    rw [hcomp]
    rfl
  rw [hmap]
  have hcomp2 : (List.map (fun y => profile t false (edge x y)) (neighbours t x)) =
      List.map (profile t false) ((neighbours t x).map (edge x)) := by
    rw [List.map_map]; rfl
  rw [hcomp2]
  exact ((hub_perm t hx).map (profile t false)).symm

lemma hub_count_single (t : Bool) (x : ℕ) :
    (fan t x).length =
    countPairs ((neighbours t x).map fun y => preProfAcc (rb 105) t false (edge x y) (patterns.map prePat)) := by
  have hl : (neighbours t x).Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  have hfan : (fan t x).length = countPairs ((neighbours t x).map fun y => profile t false (edge x y)) := by
    simpa [fan, partners, test] using countPairs_eq hl (fun y => profile t false (edge x y))
  rw [hfan]
  congr 1
  apply List.map_congr_left
  intro y _
  exact (preProfAcc_eq t false (edge x y) patterns).symm

def checkRange (ep : List (Edge × (ℕ × ℕ))) : List ℕ → Bool × Bool × Bool × ℕ
  | [] => (true, true, true, 0)
  | x :: xs =>
    let r := checkRange ep xs
    let len := fastLenOf ep x
    (r.1 && (if x == 133 then len == 1741 else true),
     r.2.1 && (x == 133 || decide (len < 1741)),
     r.2.2.1 && (if x == 134 then len == 660 else true),
     r.2.2.2 + if 0 < len then 1 else 0)

lemma checkRange_spec (ep : List (Edge × (ℕ × ℕ))) (xs : List ℕ) :
    checkRange ep xs =
      (xs.all (fun x => if x == 133 then fastLenOf ep x == 1741 else true),
       xs.all (fun x => x == 133 || decide (fastLenOf ep x < 1741)),
       xs.all (fun x => if x == 134 then fastLenOf ep x == 660 else true),
       (xs.filter fun x => decide (0 < fastLenOf ep x)).length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [checkRange, ih, List.all_cons, List.filter_cons, Prod.mk.injEq]
    refine ⟨by rw [Bool.and_comm], by rw [Bool.and_comm], by rw [Bool.and_comm], ?_⟩
    by_cases h : 0 < fastLenOf ep x <;> simp [h]

def fastCheck : Bool :=
  let rb105 := rb 105
  let pps := patterns.map prePat
  let r := checkRange (edgeProfsWith rb105 pps false false) (List.range 171)
  r.1 && r.2.1 && r.2.2.1 && (r.2.2.2 == 92) &&
  (countPairs ((neighbours true 134).map fun y => preProfAcc rb105 true false (edge 134 y) pps) == 660)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 240000000 in
lemma fastCheck_ok : fastCheck = true := by decide +kernel

lemma values : (fan false 133).length = 1741 ∧
    ((List.range 171).all fun x => x == 133 || decide ((fan false x).length < 1741)) = true ∧
    ((List.range 171).filter fun x => decide (0 < (fan false x).length)).length = 92 ∧
    (fan true 134).length = 660 ∧ (fan false 134).length = 660 := by
  have hc := fastCheck_ok
  dsimp only [fastCheck] at hc
  rw [checkRange_spec] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨h133all, hmax⟩, h134all⟩, hcnt⟩, h134t⟩ := hc
  have h133 : fastLenOf (edgeProfsWith (rb 105) (patterns.map prePat) false false) 133 = 1741 := by
    have h := List.all_eq_true.mp h133all 133 (List.mem_range.mpr (by decide))
    simpa using h
  have h134f : fastLenOf (edgeProfsWith (rb 105) (patterns.map prePat) false false) 134 = 660 := by
    have h := List.all_eq_true.mp h134all 134 (List.mem_range.mpr (by decide))
    simpa using h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hub_count_from_edgeProfs false (by decide)]; exact h133
  · rw [List.all_eq_true]
    intro x hx
    rw [hub_count_from_edgeProfs false (List.mem_range.mp hx)]
    exact List.all_eq_true.mp hmax x hx
  · have heq : ((List.range 171).filter fun x => decide (0 < (fan false x).length)) =
        ((List.range 171).filter fun x =>
          decide (0 < fastLenOf (edgeProfsWith (rb 105) (patterns.map prePat) false false) x)) := by
      apply List.filter_congr
      intro x hx
      exact congrArg (fun n => decide (0 < n)) (hub_count_from_edgeProfs false (List.mem_range.mp hx))
    rw [heq]; exact hcnt
  · rw [hub_count_single true 134]; exact h134t
  · rw [hub_count_from_edgeProfs false (by decide)]; exact h134f

end OF04
