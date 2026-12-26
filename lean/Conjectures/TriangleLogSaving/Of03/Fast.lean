import Conjectures.TriangleLogSaving.Of04.Values

namespace OF03
open OA07Frame OF05 OF04

def partnersTrue (t : Bool) (x y : ℕ) : List ℕ :=
  (neighbours t x).filter fun z =>
    decide (y < z) && test t true (edge x y) (edge x z)

def fanTrue (t : Bool) (x : ℕ) : List Edge :=
  (neighbours t x).flatMap fun y => (partnersTrue t x y).map fun z => (y, z)

def compatSum (p : ℕ × ℕ) : List ((ℕ × ℕ) × ℕ) → ℕ
  | [] => 0
  | (q, m) :: rest => (if compatible p q then m else 0) + compatSum p rest

def bucketInsert (p : ℕ × ℕ) : List ((ℕ × ℕ) × ℕ) → List ((ℕ × ℕ) × ℕ)
  | [] => [(p, 1)]
  | (q, m) :: rest => if p == q then (q, m + 1) :: rest else (q, m) :: bucketInsert p rest

def toBuckets : List (ℕ × ℕ) → List ((ℕ × ℕ) × ℕ)
  | [] => []
  | p :: rest => bucketInsert p (toBuckets rest)

def countBuckets : List ((ℕ × ℕ) × ℕ) → ℕ
  | [] => 0
  | (p, k) :: rest =>
    (if compatible p p then k * (k - 1) / 2 else 0) +
    k * compatSum p rest + countBuckets rest

lemma tri_succ (k : ℕ) : (k + 1) * k / 2 = k + k * (k - 1) / 2 := by
  cases k with
  | zero => rfl
  | succ m =>
    have h : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    rw [Nat.add_sub_cancel, h, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    omega

lemma compatSum_insert (p q : ℕ × ℕ) (bs : List ((ℕ × ℕ) × ℕ)) :
    compatSum p (bucketInsert q bs) = (if compatible p q then 1 else 0) + compatSum p bs := by
  induction bs with
  | nil => simp [bucketInsert, compatSum]
  | cons hd rest ih =>
    rcases hd with ⟨r, m⟩
    simp only [bucketInsert]
    by_cases hqr : q = r
    · subst hqr
      simp only [beq_self_eq_true, ↓reduceIte, compatSum]
      cases compatible p q <;> simp; omega
    · have hne : (q == r) = false := beq_false_of_ne hqr
      simp only [hne, Bool.false_eq_true, ↓reduceIte, compatSum, ih]
      omega

lemma compatSum_toBuckets (p : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    compatSum p (toBuckets l) = l.countP (compatible p) := by
  induction l with
  | nil => rfl
  | cons q rest ih =>
    simp only [toBuckets, compatSum_insert, ih, List.countP_cons]
    cases compatible p q <;> simp; omega

lemma countBuckets_insert (p : ℕ × ℕ) (bs : List ((ℕ × ℕ) × ℕ)) :
    countBuckets (bucketInsert p bs) = compatSum p bs + countBuckets bs := by
  induction bs with
  | nil => simp [bucketInsert, countBuckets, compatSum]
  | cons hd rest ih =>
    rcases hd with ⟨q, k⟩
    simp only [bucketInsert]
    by_cases hpq : p = q
    · subst hpq
      simp only [beq_self_eq_true, ↓reduceIte, countBuckets, compatSum, Nat.add_sub_cancel]
      have ht := tri_succ k
      cases compatible p p <;> simp only [↓reduceIte, Bool.false_eq_true, ht] <;> ring
    · have hne : (p == q) = false := beq_false_of_ne hpq
      simp only [hne, Bool.false_eq_true, ↓reduceIte, countBuckets, compatSum,
        compatSum_insert, ih, compatible_comm q p]
      cases compatible p q <;> simp only [↓reduceIte, Bool.false_eq_true, mul_add, mul_one, mul_zero] <;> omega

lemma countBuckets_toBuckets (l : List (ℕ × ℕ)) :
    countBuckets (toBuckets l) = countPairs l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [toBuckets, countBuckets_insert, compatSum_toBuckets, ih, countPairs]
def preProfBoth (rb105 : ℕ) (t : Bool) (c : Edge) : List PrePat → (ℕ × ℕ) × (ℕ × ℕ)
  | [] => ((0, 0), (0, 0))
  | pp :: pps =>
    let ((rT, mT), (rF, _)) := preProfBoth rb105 t c pps
    let fl := ((pp.vec >>> (20 * c.1)) % 1048576) + ((pp.vec >>> (20 * c.2)) % 1048576) == 1048576
    let mp := fl || !(preBlocks pp.flipsData c.1 c.2 || (t && preContained pp.flipsData c))
    let sp := !fl && pp.isSpec && (c.1 == 141 || c.2 == 141) &&
      rb105.testBit c.1 && rb105.testBit c.2
    let m' := Nat.bit mp mT
    ((Nat.bit fl rT, m'), (Nat.bit (mp && !sp) rF, m'))

lemma preProfBoth_eq (t : Bool) (c : Edge) (ps : List Pattern) :
    preProfBoth (rb 105) t c (ps.map prePat) =
    ((bits (fun p => risk t true p c) ps, bits (fun p => miss t p c) ps),
     (bits (fun p => risk t false p c) ps, bits (fun p => miss t p c) ps)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, preProfBoth, ih, bits]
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
    rfl

def edgeBoth (t : Bool) : List (Edge × ((ℕ × ℕ) × (ℕ × ℕ))) :=
  let rb105 := rb 105
  let pps := patterns.map prePat
  (candidates t).map fun c => (c, preProfBoth rb105 t c pps)

lemma edgeBoth_fst (t : Bool) :
    (edgeBoth t).map (fun e => e.2.1) = (candidates t).map (profile t true) := by
  simp only [edgeBoth, List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply, preProfBoth_eq]; rfl

lemma hub_count_false (t : Bool) {x : ℕ} (hx : x < 171) :
    (fan t x).length =
    countPairs (((edgeBoth t).filter fun e => e.1.1 == x || e.1.2 == x).map fun e => e.2.2) := by
  have hl : (neighbours t x).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hfan : (fan t x).length = countPairs ((neighbours t x).map fun y => profile t false (edge x y)) := by
    simpa [fan, partners, test] using countPairs_eq hl (fun y => profile t false (edge x y))
  rw [hfan]
  apply countPairs_perm
  have hmap : (((edgeBoth t).filter fun e => e.1.1 == x || e.1.2 == x).map fun e => e.2.2) =
      (((candidates t).filter fun c => c.1 == x || c.2 == x)).map (profile t false) := by
    simp only [edgeBoth, List.filter_map, List.map_map]
    have hcomp : (fun c => (c, preProfBoth (rb 105) t c (patterns.map prePat))) =
        fun c => (c, (profile t true c, profile t false c)) := by
      funext c; rw [preProfBoth_eq]; rfl
    rw [hcomp]
    rfl
  rw [hmap]
  have hcomp2 : (List.map (fun y => profile t false (edge x y)) (neighbours t x)) =
      List.map (profile t false) ((neighbours t x).map (edge x)) := by
    rw [List.map_map]; rfl
  rw [hcomp2]
  exact ((hub_perm t hx).map (profile t false)).symm

lemma hub_count_true (t : Bool) {x : ℕ} (hx : x < 171) :
    (fanTrue t x).length =
    countPairs (((edgeBoth t).filter fun e => e.1.1 == x || e.1.2 == x).map fun e => e.2.1) := by
  have hl : (neighbours t x).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hfan : (fanTrue t x).length = countPairs ((neighbours t x).map fun y => profile t true (edge x y)) := by
    simpa [fanTrue, partnersTrue, test] using countPairs_eq hl (fun y => profile t true (edge x y))
  rw [hfan]
  apply countPairs_perm
  have hmap : (((edgeBoth t).filter fun e => e.1.1 == x || e.1.2 == x).map fun e => e.2.1) =
      (((candidates t).filter fun c => c.1 == x || c.2 == x)).map (profile t true) := by
    simp only [edgeBoth, List.filter_map, List.map_map]
    have hcomp : (fun c => (c, preProfBoth (rb 105) t c (patterns.map prePat))) =
        fun c => (c, (profile t true c, profile t false c)) := by
      funext c; rw [preProfBoth_eq]; rfl
    rw [hcomp]
    rfl
  rw [hmap]
  have hcomp2 : (List.map (fun y => profile t true (edge x y)) (neighbours t x)) =
      List.map (profile t true) ((neighbours t x).map (edge x)) := by
    rw [List.map_map]; rfl
  rw [hcomp2]
  exact ((hub_perm t hx).map (profile t true)).symm

def sumHubs (eb : List (Edge × ((ℕ × ℕ) × (ℕ × ℕ)))) : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | x :: xs =>
    let r := sumHubs eb xs
    let inc := eb.filter fun e => e.1.1 == x || e.1.2 == x
    (r.1 + countPairs (inc.map fun e => e.2.1),
     r.2 + countPairs (inc.map fun e => e.2.2))

lemma sumHubs_spec (eb : List (Edge × ((ℕ × ℕ) × (ℕ × ℕ)))) (xs : List ℕ) :
    sumHubs eb xs =
      ((xs.map fun x => countPairs ((eb.filter fun e => e.1.1 == x || e.1.2 == x).map fun e => e.2.1)).sum,
       (xs.map fun x => countPairs ((eb.filter fun e => e.1.1 == x || e.1.2 == x).map fun e => e.2.2)).sum) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumHubs, ih, List.map_cons, List.sum_cons, Prod.mk.injEq]
    constructor <;> omega

def summaryFrom (eb : List (Edge × ((ℕ × ℕ) × (ℕ × ℕ)))) : ℕ × ℕ × ℕ :=
  let tot := countBuckets (toBuckets (eb.map fun e => e.2.1))
  let h := sumHubs eb (List.range 171)
  (tot, h.1, h.2)

lemma summary_values (t : Bool) {tot sT sF : ℕ} (h : summaryFrom (edgeBoth t) = (tot, sT, sF)) :
    countPairs ((candidates t).map (profile t true)) = tot ∧
    ((List.range 171).map fun x => (fanTrue t x).length).sum = sT ∧
    ((List.range 171).map fun x => (fan t x).length).sum = sF := by
  dsimp only [summaryFrom] at h
  rw [sumHubs_spec] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [← countBuckets_toBuckets, ← edgeBoth_fst]; exact h1
  · refine Eq.trans ?_ h2; apply congrArg List.sum; apply List.map_congr_left
    intro x hx; exact hub_count_true t (List.mem_range.mp hx)
  · refine Eq.trans ?_ h3; apply congrArg List.sum; apply List.map_congr_left
    intro x hx; exact hub_count_false t (List.mem_range.mp hx)

end OF03
