import Mathlib
import Conjectures.TriangleLogSaving.Os03.Core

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

def sumTerms : Vec := ((List.range 171).map fun i => (i,1)) ++ [(171,-2)]

def beginStep (j : ℕ) : Entry :=
  let i := j % 256
  if i ∈ I \ L then
    ⟨j / 256,code i ||| (2^171),termsOf (code i)⟩
  else if i = 175 then ⟨j / 256,2^172-1,sumTerms⟩
  else if i = 176 then ⟨j / 256,2^169,[(169,1)]⟩
  else ⟨j / 256,2^170,[(170,1)]⟩

theorem sumTerms_ok (w : ℕ → ℝ) : val (liftVec w) sumTerms = 0 := by
  have hs := List.sum_toFinset (liftVec w) (List.nodup_range (n := 171))
  rw [List.toFinset_range] at hs
  have ht : ∑ i ∈ D, liftVec w i = ∑ i ∈ D, w i :=
    sum_congr rfl (fun i hi => lift_ok w i hi)
  rw [sumTerms,add,cons,empty]
  simp only [val,List.map_map,Function.comp_def,Int.cast_one,one_mul,Int.cast_neg,
    Int.cast_ofNat,add_zero]
  rw [← hs,show liftVec w 171 = (∑ i ∈ D, w i) / 2 by simp [liftVec]]
  change (∑ i ∈ D, liftVec w i) + _ = 0
  rw [ht]
  ring

def route : List ℕ := [43697, 43440, 30256, 21041, 20767, 20385, 42030, 40550, 37924, 43058, 30003, 42778, 34075, 42528, 29473, 42284, 29229, 41766, 28199, 41562, 24923, 41244, 31517, 41060, 30565, 40774, 22087, 40254, 32063, 40002, 27459, 39752, 26697, 39464, 27689, 39202, 27171, 39020, 20589, 38698, 30763, 38510, 16239, 38200, 29753, 37684, 25141, 37460, 13909, 37206, 20055, 36928, 26177, 36700, 24157, 36464, 19057, 36172, 23885, 35894, 23095, 35642, 28987, 35408, 21841, 17934, 35168, 25953, 34914, 22627, 34638, 21327, 34364, 26941, 19717, 33906, 17267, 33640, 22889, 12304, 33354, 4427, 33112, 19545, 32594, 21587, 31838, 16479, 31256, 31082, 18539, 25606, 25357, 22340, 12552, 15941, 14741, 32793, 10255, 28689, 14102, 3218, 26372, 18695, 17431, 14978, 11161, 9083, 3725, 32427, 11926, 147, 15273, 12148, 10880, 7564, 6275, 5766, 3502, 2959, 926, 12945, 5502, 5272, 5020, 4740, 3958, 2429, 28058, 23688, 14471, 9589, 1687, 15372, 10656, 4234, 7819, 6793, 2057, 6520, 8859, 654, 13456, 9738, 13733, 6036, 17783, 24320, 28580, 9345, 7179, 18300, 1919, 7938, 10151, 1044, 11421, 16799, 23471, 11642, 13189, 2578, 8362, 259, 15779, 6913, 19366, 8610, 1299, 43797, 17068, 24744]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem completeStep : audit 172 (route.map beginStep) = 2^172 - 1 := by decide +kernel

theorem determine (w : ℕ → ℝ) (h : ∀ U ∈ B, lin U w = 0)
    (ha : w 169 = 0) (hb : w 170 = 0) : ∀ i ∈ D, w i = 0 := by
  have z : Known (liftVec w) (audit 172 (route.map beginStep)) := by
    apply audit_ok
    intro t ht
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
    unfold beginStep
    dsimp only
    split
    · rename_i hj
      exact source_ok w _ (h _ (mem_image_of_mem r hj))
    split
    · exact sumTerms_ok w
    split
    · rw [cons,empty,lift_ok w 169 (by decide),ha,mul_zero,add_zero]
    · rw [cons,empty,lift_ok w 170 (by decide),hb,mul_zero,add_zero]
  rw [completeStep] at z
  intro i hi
  rw [← lift_ok w i hi]
  apply z
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact Nat.lt_succ_of_lt (mem_range.mp hi)
end F.Elim
