import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Core

/- ElimD -/

namespace F.Elim

abbrev Vec := List (ℕ × ℤ)
def nz (i : ℕ) (c : ℤ) (l : Vec) : Vec := if c = 0 then l else (i,c)::l

def scale (c : ℤ) (v : Vec) : Vec := v.map fun p => (p.1,c*p.2)
def merge (a b : ℤ) : ℕ → Vec → Vec → Vec
  | 0, v, w => scale a v ++ scale b w
  | _+1, [], w => scale b w
  | _+1, v, [] => scale a v
  | n+1, (i,p)::v, (j,q)::w =>
    if i < j then nz i (a*p) (merge a b n v ((j,q)::w))
    else if j < i then nz j (b*q) (merge a b n ((i,p)::v) w)
    else nz i (a*p+b*q) (merge a b n v w)

def coeff (j : ℕ) : Vec → ℤ
  | [] => 0
  | (i,a)::v => if i = j then a + coeff j v else coeff j v

def support : Vec → ℕ
  | [] => 0
  | (i,_)::v => (1 <<< i) ||| support v

structure Entry where
  key : ℕ
  mask : ℕ
  terms : Vec

def cut (p r : Entry) : Entry :=
  if r.mask.testBit p.key then
    let a := coeff p.key p.terms
    let b := coeff p.key r.terms
    let d : ℤ := Nat.gcd a.natAbs b.natAbs
    let v := merge (a / d) (-(b / d)) 180 r.terms p.terms
    ⟨r.key,support v,v⟩
  else r

def promote (p : Entry) (s : ℕ) :=
  if (p.terms.all (fun t => t.1 == p.key || s.testBit t.1)) && coeff p.key p.terms != 0
    then s ||| (2^p.key) else s

def audit : ℕ → List Entry → ℕ
  | 0,_ => 0
  | _+1,[] => 0
  | n+1,p::l => promote p (audit n (l.map (cut p)))

def termsOf (m : ℕ) : Vec :=
  (((List.range 171).filter fun i => m.testBit i).map fun i => (i,1)) ++ [(171,-1)]

def start (b : ℕ → ℕ) (j : ℕ) : Entry :=
  let i := j % 256
  if i < 181 then
    let m := b i
    ⟨j / 256,m ||| (2^171),termsOf m⟩
  else ⟨0,0,[]⟩

def rankCode (b : ℕ → ℕ) (plan : List ℕ) := audit 172 (plan.map (start b))
end F.Elim

/- ElimSound -/

namespace F.Elim

def val (w : ℕ → ℝ) (l : Vec) := (l.map fun p => (p.2 : ℝ) * w p.1).sum

variable (w : ℕ → ℝ)
theorem empty : val w [] = 0 := rfl

theorem cons (i : ℕ) (a : ℤ) (l : Vec) :
    val w ((i,a)::l) = (a : ℝ) * w i + val w l := by
  simp [val]

theorem add (u v : Vec) : val w (u ++ v) = val w u + val w v := by
  simp only [val,List.map_append,List.sum_append]

theorem nz_ok (i : ℕ) (a : ℤ) (l : Vec) :
    val w (nz i a l) = (a : ℝ) * w i + val w l := by
  unfold nz
  split
  · rename_i h
    simp [h]
  · exact cons w i a l

theorem scale_ok (a : ℤ) (l : Vec) : val w (scale a l) = (a : ℝ) * val w l := by
  induction l with
  | nil => simp [scale,empty]
  | cons h l ih =>
    obtain ⟨i,p⟩ := h
    change val w ((i,a*p)::scale a l) = _
    rw [cons,cons,ih,Int.cast_mul]
    ring

theorem merge_ok (a b : ℤ) (n : ℕ) (u v : Vec) :
    val w (merge a b n u v) = (a : ℝ) * val w u + (b : ℝ) * val w v := by
  induction n generalizing u v with
  | zero => rw [merge,add,scale_ok,scale_ok]
  | succ n ih =>
    rcases u with _ | ⟨⟨i,p⟩,u⟩
    · rw [merge,scale_ok,empty,mul_zero,zero_add]
    rcases v with _ | ⟨⟨j,q⟩,v⟩
    · rw [merge,scale_ok,empty,mul_zero,add_zero]
      simp
    rw [merge]
    split
    · rw [nz_ok,ih,cons,cons,Int.cast_mul]
      ring
    · split
      · rw [nz_ok,ih,cons,cons,Int.cast_mul]
        ring
      · rename_i h k
        have e : i = j := by omega
        subst j
        rw [nz_ok,ih,cons,cons,Int.cast_add,Int.cast_mul,Int.cast_mul]
        ring

theorem cut_ok (p r : Entry) (hp : val w p.terms = 0) (hr : val w r.terms = 0) :
    val w (cut p r).terms = 0 := by
  unfold cut
  split
  · dsimp only
    rw [merge_ok,hr,hp,mul_zero,mul_zero,add_zero]
  · exact hr

def Known (s : ℕ) := ∀ i : ℕ, s.testBit i = true → w i = 0

theorem isolate (s j : ℕ) (hs : Known w s) (v : Vec)
    (h : v.all (fun t => t.1 == j || s.testBit t.1) = true) :
    val w v = (coeff j v : ℝ) * w j := by
  induction v with
  | nil => simp [empty,coeff]
  | cons t v ih =>
    obtain ⟨i,p⟩ := t
    simp only [List.all_cons,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    rw [cons,ih h.2,coeff]
    split
    · rename_i e
      subst i
      rw [Int.cast_add,add_mul]
    · rename_i e
      rw [hs i (h.1.resolve_left e),mul_zero,zero_add]

theorem promote_ok (p : Entry) (s : ℕ) (hp : val w p.terms = 0) (hs : Known w s) :
    Known w (promote p s) := by
  unfold promote
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    have hn : coeff p.key p.terms ≠ 0 := by simpa using h.2
    have hz : (coeff p.key p.terms : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [isolate w s p.key hs p.terms h.1] at hp
    intro i hi
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hi
    rcases hi with hi | rfl
    · exact hs i hi
    · exact (mul_eq_zero.mp hp).resolve_left hz
  · exact hs

theorem audit_ok (n : ℕ) (l : List Entry) (h : ∀ p ∈ l, val w p.terms = 0) :
    Known w (audit n l) := by
  induction n generalizing l with
  | zero => simp [audit,Known]
  | succ n ih =>
    cases l with
    | nil => simp [audit,Known]
    | cons p l =>
      have hp := h p (List.mem_cons_self ..)
      rw [audit]
      refine promote_ok w p _ hp (ih _ ?_)
      intro u hu
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      exact cut_ok w p v hp (h v (List.mem_cons_of_mem p hv))
end F.Elim

/- RankRows -/

namespace F.Elim
open Finset

noncomputable def liftVec (w : ℕ → ℝ) (i : ℕ) :=
  if i = 171 then (∑ x ∈ D, w x) / 2 else w i

theorem lift_ok (w : ℕ → ℝ) (i : ℕ) (hi : i ∈ D) : liftVec w i = w i := by
  have h : i < 171 := mem_range.mp hi
  simp [liftVec,h.ne]

theorem source_ok (w : ℕ → ℝ) (m : ℕ) (h : lin (paint m) w = 0) :
    val (liftVec w) (termsOf m) = 0 := by
  have eq : lin (paint m) w = (∑ i ∈ D, w i) - 2 * (∑ i ∈ paint m, w i) := by
    rw [lin,paint,sum_filter,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro i hi
    simp only [mem_filter,hi,true_and]
    split <;> ring
  have lsum : ∑ i ∈ paint m, liftVec w i = ∑ i ∈ paint m, w i :=
    sum_congr rfl fun i hi => lift_ok w i ((mem_filter.mp hi).1)
  have esum := List.sum_toFinset (liftVec w) ((List.nodup_range (n := 171)).filter fun i => m.testBit i)
  rw [List.toFinset_filter,List.toFinset_range] at esum
  change (∑ i ∈ paint m, liftVec w i) = _ at esum
  rw [lsum] at esum
  rw [termsOf,add,cons,empty]
  simp only [val,List.map_map,Function.comp_def,Int.cast_one,one_mul,Int.cast_neg,
    neg_mul,add_zero]
  rw [← esum,show liftVec w 171 = (∑ x ∈ D, w x) / 2 by simp [liftVec]]
  linarith

theorem rank_by_plan (b : ℕ → ℕ) (w : ℕ → ℝ)
    (h : ∀ i ∈ range 181, lin (paint (b i)) w = 0)
    (plan : List ℕ) (checked : rankCode b plan = 2^172 - 1) : ∀ i ∈ D, w i = 0 := by
  have z : Known (liftVec w) (rankCode b plan) := by
    apply audit_ok
    intro p hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    unfold start
    dsimp only
    split
    · rename_i hj
      exact source_ok w _ (h _ (mem_range.mpr hj))
    · exact empty _
  rw [checked] at z
  intro i hi
  rw [← lift_ok w i hi]
  apply z
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact Nat.lt_succ_of_lt (mem_range.mp hi)
end F.Elim

/- UPlan -/

namespace F.Twin
open Finset
def schedule : List ℕ := [43294, 42778, 26395, 42527, 19744, 41764, 18725, 41244, 24605, 40771, 22084, 39999, 16960, 39462, 17703, 39016, 20585, 37681, 13106, 37457, 13906, 37203, 11604, 36925, 17470, 36697, 9818, 35405, 8014, 35165, 15454, 33351, 4424, 32591, 6480, 43534, 42282, 16683, 42162, 41559, 10072, 41057, 23650, 40251, 19260, 39749, 18246, 39201, 15650, 38669, 43816, 12585, 38506, 38197, 37923, 35891, 35639, 34911, 34361, 33902, 33636, 33109, 31297, 23881, 21038, 17968, 15938, 15200, 14410, 13644, 12342, 10605, 10292, 9317, 8559, 29712, 8248, 7226, 6759, 3241, 604, 40547, 30253, 29999, 28011, 21323, 19052, 18534, 16475, 30728, 11188, 2134, 32793, 32023, 31492, 29445, 27655, 27416, 25388, 25606, 25103, 23313, 14102, 11420, 7060, 32429, 28586, 14736, 12144, 11950, 7559, 6293, 5761, 5278, 4735, 3496, 1411, 921, 5518, 30635, 14973, 5005, 2690, 2424, 21640, 12917, 4214, 13474, 10875, 22692, 2954, 7852, 9635, 25970, 19606, 1537, 20120, 28851, 24475, 6031, 27268, 16254, 3749, 20345, 1943, 22385, 8863, 422, 1157, 24198, 147, 9084, 21906, 17274, 36370, 36105, 22944, 34563, 31881, 31115, 4001, 43029, 28948, 23042, 29194, 34067, 26123, 26739, 28288, 24844, 26880, 20881]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem ready : Elim.rankCode main schedule = 2^172 - 1 := by decide +kernel

theorem baseRank (d : ℕ → ℝ) (h : ∀ i ∈ board, lin (row main i) d = 0) :
    ∀ x ∈ D, d x = 0 := Elim.rank_by_plan main d h schedule ready
end F.Twin
