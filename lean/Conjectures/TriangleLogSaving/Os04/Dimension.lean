import Mathlib
import Conjectures.TriangleLogSaving.Os04.BaseRank
import Conjectures.TriangleLogSaving.Os04.Sector
import Conjectures.TriangleLogSaving.Os04.Witness

/- SLiveLow -/

namespace F.Probe
open Finset
open scoped Classical

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem lin_dot (t a : ℕ) : lin (paint a) (dir t) = (dot t a : ℝ) := by
  have hs : ∑ i ∈ D, signs t a i = dot t a := by
    rw [D,← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
    rfl
  rw [← hs,Int.cast_sum,lin]
  apply sum_congr rfl
  intro i hi
  simp only [signs,dir,paint,mem_filter,hi,true_and]
  split <;> simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem strip {a : ℕ} (t : ℕ) (h : a ≠ 0) (k : a.log2 < 171) :
    lin (paint a) (dir t) = lin (paint (peel a)) (dir t) - 2 * dir t a.log2 := by
  let f : ℕ → ℝ := fun i => if i = a.log2 then 2 * dir t a.log2 else 0
  have s : ∑ i ∈ D, f i = 2 * dir t a.log2 := by
    simp [f,D,k]
  rw [← s,lin,lin,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  simp only [paint,mem_filter,hi,true_and,peel,Nat.testBit_xor,Nat.testBit_two_pow,f]
  by_cases e : i = a.log2
  · subst i
    simp [Nat.testBit_log2 h]
    ring
  · simp [e,Ne.symm e]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem score_ok {t : ℕ} (h : dot t 0 = 0) (n a : ℕ)
    (hc : safe n a) : lin (paint a) (dir t) = (score t n a : ℝ) := by
  induction n generalizing a with
  | zero =>
    simp only [safe,beq_iff_eq] at hc
    subst a
    simp [lin_dot,h,score]
  | succ n ih =>
    by_cases e : a = 0
    · subst a
      simp [lin_dot,h,score]
    simp only [safe,Bool.or_eq_true,beq_iff_eq,e,false_or,
      Bool.and_eq_true,decide_eq_true_eq] at hc
    rw [strip t e hc.1,ih _ hc.2,score,ite_eq_right e]
    simp [dir]

def validates (t : ℕ) : Bool :=
  dot t 0 == 0 && (List.range 175).all (fun i => decide (i ∈ L ∨ dot t (code i) = 0))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem ucheck : validates u := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem vcheck : validates v := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem unpack {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem orth {t : ℕ} (ht : validates t) : ∀ U ∈ B, lin U (dir t) = 0 := by
  intro U hU
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hU
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have hq := of_decide_eq_true (List.all_eq_true.mp (unpack ht).2 i
    (List.mem_range.mpr (mem_range.mp hi)))
  change lin (paint (code i)) (dir t) = 0
  rw [lin_dot,hq.resolve_left hn,Int.cast_zero]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem proj_ok {t i : ℕ} (ht : validates t) (hi : i < 4777) :
    lin (paint (extra i)) (dir t) = (proj t i : ℝ) :=
  score_ok (beq_iff_eq.mp (unpack ht).1) _ _
    (unpack (screen_ok i hi)).1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem coord :
    dir u 169 = 35271 ∧ dir v 169 = 0 ∧ dir u 170 = 0 ∧ dir v 170 = 35271 := by
  have eq : coef u 169 = 35271 ∧ coef v 169 = 0 ∧ coef u 170 = 0 ∧ coef v 170 = 35271 :=
    by decide +kernel
  simp only [dir, eq.1,eq.2.1,eq.2.2.1,eq.2.2.2]
  norm_num

noncomputable def residual (d : ℕ → ℝ) (x : ℕ) : ℝ :=
  35271 * d x - d 169 * dir u x - d 170 * dir v x

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem residual_eq (d : ℕ → ℝ) (U : Finset ℕ) :
    lin U (residual d) = 35271 * lin U d - d 169 * lin U (dir u) - d 170 * lin U (dir v) := by
  unfold lin
  rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  unfold residual
  split <;> ring

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem decompose {d : ℕ → ℝ} (h : ∀ U ∈ B, lin U d = 0) (U : Finset ℕ) :
    35271 * lin U d = d 169 * lin U (dir u) + d 170 * lin U (dir v) := by
  have hz : ∀ x ∈ D, residual d x = 0 := by
    apply Elim.determine
    · intro W hw
      rw [residual_eq,h W hw,orth ucheck W hw,orth vcheck W hw]
      ring
    · simp only [residual,coord.1,coord.2.1]
      ring
    · simp only [residual,coord.2.2.1,coord.2.2.2]
      ring
  have h0 : lin U (residual d) = 0 := by
    apply sum_eq_zero
    intro x hx
    rw [hz x hx]
    simp
  rw [residual_eq] at h0
  linarith

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem alive_iff (i : ℕ) (hi : i < 4777) :
    alive i = true ↔ proj u i ≠ 0 ∨ proj v i ≠ 0 := by
  have h := (unpack (screen_ok i hi)).2
  rw [← beq_iff_eq.mp h,Bool.or_eq_true,bne_iff_ne,bne_iff_ne]

end F.Probe
namespace F
open Finset Probe
open scoped Classical

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem live_axis {C : Finset ℕ} {i : ℕ} (ha : Axis C i) : live C ↔ alive i = true := by
  rw [alive_iff i ha.1]
  constructor
  · rintro ⟨d,hd,hn⟩
    by_contra! he
    have q := decompose hd (paint (extra i))
    rw [proj_ok ucheck ha.1,proj_ok vcheck ha.1,he.1,he.2] at q
    apply hn
    apply (flip_at ha d).mpr
    push_cast at q
    linarith
  · rintro (hu | hv)
    · refine ⟨dir u,orth ucheck,?_⟩
      rw [Ne,flip_at ha,proj_ok ucheck ha.1]
      exact_mod_cast hu
    · refine ⟨dir v,orth vcheck,?_⟩
      rw [Ne,flip_at ha,proj_ok vcheck ha.1]
      exact_mod_cast hv
end F

/- SFullLow -/

namespace F.Probe
open Finset
open scoped Classical

def det (a b : ℕ) : ℤ := dot u a * dot v b - dot u b * dot v a

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem null_pair (a b : ℕ) (ha : dot u a ≠ 0) (hd : det a b = 0) :
    ¬ fullRank (B ∪ {paint a,paint b}) := by
  let d := fun x => (dot v a : ℝ) * dir u x - (dot u a : ℝ) * dir v x
  have h (U : Finset ℕ) : lin U d = (dot v a : ℝ) * lin U (dir u) - (dot u a : ℝ) * lin U (dir v) := by
    unfold lin
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro x _
    unfold d
    split <;> ring
  intro hr
  have he : ∀ U ∈ B ∪ ({paint a, paint b} : Finset (Finset ℕ)), lin U d = 0 := by
    intro U hU
    rw [h]
    rcases mem_union.mp hU with hu | hp
    · rw [orth ucheck _ hu,orth vcheck _ hu]
      ring
    rw [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [lin_dot,lin_dot]; ring
    rw [lin_dot,lin_dot]
    have he : (dot u a : ℝ) * dot v b - dot u b * dot v a = 0 := by
      unfold det at hd
      exact_mod_cast hd
    linear_combination -he
  have hn := hr d he 170 (by decide)
  have nz : (dot u a : ℝ) ≠ 0 := by exact_mod_cast ha
  simp only [d,coord.2.2.1,coord.2.2.2] at hn
  exact nz (by linarith)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem span_pair (a b : ℕ) (hd : det a b ≠ 0) :
    fullRank (B ∪ {paint a,paint b}) := by
  intro d h
  have hB : ∀ U ∈ B, lin U d = 0 := fun U hu => h _ (mem_union_left _ hu)
  have ha := decompose hB (paint a)
  have hb := decompose hB (paint b)
  rw [h _ (by simp),lin_dot,lin_dot] at ha hb
  have hr : (dot u a : ℝ) * dot v b - dot u b * dot v a ≠ 0 := by
    unfold det at hd
    exact_mod_cast hd
  apply Elim.determine d hB
  · apply (mul_eq_zero.mp (show ((dot u a : ℝ) * dot v b - dot u b * dot v a) * d 169 = 0 by
      linear_combination (dot v a : ℝ) * hb - (dot v b : ℝ) * ha)).resolve_left hr
  · apply (mul_eq_zero.mp (show ((dot u a : ℝ) * dot v b - dot u b * dot v a) * d 170 = 0 by
      linear_combination (dot u b : ℝ) * ha - (dot u a : ℝ) * hb)).resolve_left hr

def keep (k : ℕ) : Bool := (0xBBC : ℕ).testBit k

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem sample_det : (List.range 12).all fun k =>
    (dot u (word k 0) != 0) && ((det (word k 0) (word k 1) != 0) == keep k) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem rank_sample (k : ℕ) (hk : k ∈ range 12) :
    fullRank (B ∪ couple k) ↔ keep k = true := by
  have c := List.all_eq_true.mp sample_det k (List.mem_range.mpr (mem_range.mp hk))
  obtain ⟨hu,ht⟩ := unpack c
  have hpair : couple k = {paint (word k 0), paint (word k 1)} := by
    rw [couple,show range 2 = ({0,1} : Finset ℕ) by decide,image_insert,image_singleton]
    rfl
  rw [hpair,← beq_iff_eq.mp ht,bne_iff_ne]
  exact ⟨fun hr h => null_pair _ _ (bne_iff_ne.mp hu) h hr,span_pair _ _⟩

end F.Probe
namespace F
open Finset Probe
open scoped Classical

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem full_count : (book.filter fun A => fullRank (B ∪ A)).card = 8 := by
  have he : (book.filter fun A => fullRank (B ∪ A)) =
      ((range 12).filter fun k => keep k = true).image couple := by
    ext A
    constructor
    · intro ha
      obtain ⟨hw,hr⟩ := mem_filter.mp ha
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hw
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,(rank_sample k hk).mp hr⟩,rfl⟩
    · intro ha
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
      obtain ⟨hk,ht⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_image_of_mem _ hk,(rank_sample k hk).mpr ht⟩
  rw [he]
  decide +kernel
end F
