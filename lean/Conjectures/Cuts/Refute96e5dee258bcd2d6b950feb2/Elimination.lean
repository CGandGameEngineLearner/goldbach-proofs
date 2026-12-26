import Mathlib
import Conjectures.Cuts.Refute96e5dee258bcd2d6b950feb2.Space

/- ElimSound -/

namespace Reed.Elim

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
end Reed.Elim

/- RankRows -/

namespace Reed.Elim
open Finset

noncomputable def liftVec (w : ℕ → ℝ) (i : ℕ) :=
  if i = 171 then (∑ x ∈ D, w x) / 2 else w i

theorem lift_ok (w : ℕ → ℝ) (i : ℕ) (hi : i ∈ D) : liftVec w i = w i := by
  have h : i < 171 := mem_range.mp hi
  simp [liftVec,h.ne]

theorem source_ok (w : ℕ → ℝ) (m : ℕ) (h : lin (cells m) w = 0) :
    val (liftVec w) (termsOf m) = 0 := by
  have eq : lin (cells m) w = (∑ i ∈ D, w i) - 2 * (∑ i ∈ cells m, w i) := by
    rw [lin,cells,sum_filter,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro i hi
    simp only [mem_filter,hi,true_and]
    split <;> ring
  have lsum : ∑ i ∈ cells m, liftVec w i = ∑ i ∈ cells m, w i :=
    sum_congr rfl fun i hi => lift_ok w i (small m hi)
  have esum := List.sum_toFinset (liftVec w) ((List.nodup_range (n := 171)).filter fun i => m.testBit i)
  rw [List.toFinset_filter,List.toFinset_range] at esum
  change (∑ i ∈ cells m, liftVec w i) = _ at esum
  rw [lsum] at esum
  rw [termsOf,add,cons,empty]
  simp only [val,List.map_map,Function.comp_def,Int.cast_one,one_mul,Int.cast_neg,
    neg_mul,add_zero]
  rw [← esum,show liftVec w 171 = (∑ x ∈ D, w x) / 2 by simp [liftVec]]
  linarith

theorem rank_by_plan (b : ℕ) (w : ℕ → ℝ)
    (h : ∀ i ∈ I, lin (cells (code b i)) w = 0)
    (plan : List ℕ) (checked : rankCode b plan = 2^172 - 1) : eqD w 0 := by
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
end Reed.Elim

/- Plan0 -/

namespace Reed.Elim
def plan0 : List ℕ := [38241, 37986, 37215, 37728, 34887, 35400, 34365, 35902, 31063, 31576, 30293, 30806, 29775, 27728, 29005, 29518, 28235, 28748, 27465, 27978, 25939, 26196, 25169, 25682, 20037, 20294, 19267, 19780, 18497, 18754, 17727, 18240, 16999, 17512, 16229, 16742, 15459, 15972, 14681, 14938, 13405, 13918, 12635, 13148, 11579, 316, 10553, 7226, 9783, 4664, 9269, 10806, 8755, 8244, 7729, 6450, 6703, 5424, 5933, 8494, 5163, 1836, 4900, 3114, 4136, 12073, 3366, 11303, 2082, 2851, 1056, 10017, 798, 7967, 28, 3869, 8997, 31233, 41577, 29184, 40064, 30474, 24229, 38785, 38411, 37018, 36507, 27288, 43631, 43428, 43169, 42861, 42348, 41886, 40820, 40599, 34579, 40307, 39303, 34165, 11013, 33913, 33655, 32430, 15643, 31915, 22438, 20883, 42659, 25367, 42117, 39806, 32893, 32118, 17926, 21874, 14489, 16404, 22951, 7448, 14200, 1287, 26755, 13675, 6280, 24991, 28539, 36235, 41087, 2313, 35722, 23708, 21394, 22545, 33146, 36714, 9474, 4524, 11946, 12930, 19087, 22028, 2692, 41376, 20649, 39574, 26992, 23950, 3718, 23441, 24713, 10253, 19477, 7069, 23202, 1558, 538, 43949, 39052, 32526, 35090, 21512, 33305, 15120, 5776, 12401, 26517, 24323, 37500, 30100, 20996, 17262]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem checked0 : rankCode 0 plan0 = 2^172-1 := by decide +kernel
end Reed.Elim

/- Plan1 -/

namespace Reed.Elim
def plan1 : List ℕ := [38241, 37986, 37215, 37728, 34887, 35400, 34365, 35902, 31063, 31576, 30293, 30806, 29775, 27728, 29005, 29518, 28235, 28748, 27465, 27978, 25939, 26196, 25169, 25682, 20037, 20294, 19267, 19780, 18497, 18754, 17727, 18240, 16999, 17512, 16229, 16742, 15459, 15972, 14681, 14938, 13405, 13918, 12635, 13148, 11579, 316, 10553, 7226, 9783, 4664, 9269, 10806, 8755, 8244, 7729, 6450, 6703, 5424, 5933, 8494, 5163, 1836, 4900, 3114, 4136, 12073, 3366, 11303, 2082, 2851, 1056, 10017, 798, 7967, 28, 3869, 8997, 31233, 41577, 29184, 40064, 30474, 24229, 38785, 38411, 37018, 36507, 27288, 43631, 43428, 43169, 42861, 42348, 41886, 40820, 40599, 34579, 40307, 39303, 34165, 11013, 33913, 33655, 32430, 15643, 31915, 22438, 20883, 42659, 25367, 42117, 39806, 32893, 32118, 17926, 21874, 14489, 16404, 22951, 7448, 14200, 1287, 26755, 13675, 6280, 24991, 28539, 36235, 41087, 2313, 35722, 23708, 21394, 22545, 33146, 36714, 9474, 4524, 11946, 12930, 19087, 22028, 2692, 41376, 20649, 39574, 26992, 23950, 3718, 23441, 24713, 10253, 19477, 7069, 23202, 1558, 538, 43949, 39052, 32526, 35090, 21512, 33305, 15120, 5776, 12401, 26517, 24323, 37500, 30100, 20996, 17262]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem checked1 : rankCode 1 plan1 = 2^172-1 := by decide +kernel
end Reed.Elim

/- Plan2 -/

namespace Reed.Elim
def plan2 : List ℕ := [38241, 37986, 37215, 37728, 34887, 35400, 34365, 35902, 31063, 31576, 30293, 30806, 29775, 27728, 29005, 29518, 28235, 28748, 27465, 27978, 25939, 26196, 25169, 25682, 20037, 20294, 19267, 19780, 18497, 18754, 17727, 18240, 16999, 17512, 16229, 16742, 15459, 15972, 14681, 14938, 13405, 13918, 12635, 13148, 11579, 316, 10553, 7226, 9783, 4664, 9269, 10806, 8755, 8244, 7729, 6450, 6703, 5424, 5933, 8494, 5163, 1836, 4900, 3114, 4136, 12073, 3366, 11303, 2082, 2851, 1056, 10017, 798, 7967, 28, 3869, 8997, 31233, 41577, 29184, 40064, 30474, 24229, 38785, 38411, 37018, 36507, 27288, 43631, 43428, 43169, 42861, 42348, 41886, 40820, 40599, 34579, 40307, 39303, 34165, 11013, 33913, 33655, 32430, 15643, 31915, 22438, 20883, 42659, 25367, 42117, 39806, 32893, 32118, 17926, 21874, 14489, 16404, 22951, 7448, 14200, 1287, 26755, 13675, 6280, 24991, 28539, 36235, 41087, 2313, 35722, 23708, 21394, 22545, 33146, 36714, 9474, 4524, 11946, 12930, 19087, 22028, 2692, 41376, 20649, 39574, 26992, 23950, 3718, 23441, 24713, 10253, 19477, 7069, 23202, 1558, 538, 43949, 39052, 32526, 35090, 21512, 33305, 15120, 5776, 12401, 26517, 24323, 37500, 30100, 20996, 17262]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem checked2 : rankCode 2 plan2 = 2^172-1 := by decide +kernel
end Reed.Elim
