import Conjectures.TriangleLogSaving.Pb04.SwMix

namespace F.Switch.Dual
open Finset
open F.Run (sig row pool pack fits assoc)

structure Gift where
  v : Line
  mul : ℤ

def link (a : ℕ) (g : Gift) : Bool := (List.range 171).all fun x =>
  (pool.map fun i => if (sig i).testBit x then -g.v.f i else g.v.f i).sum ==
    (if (side a).testBit x then -g.mul else g.mul)

def warranted (a : ℕ) (g : Gift) := norm g.v && link a g
def blend (u v : Line) : Line := ⟨fun i => u.f i + v.f i, u.word + v.word⟩
def update (m : Frame) (g : Gift) : Frame := ⟨blend m.a g.v,m.b,m.c,m.d⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem credit {a : ℕ} {g : Gift} (h : warranted a g = true) (z : ℕ → ℝ)
    (hz : lin (paint (side a)) z = 0) : Ortho z g.v := by
  obtain ⟨hg,hu⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨hg,?_⟩
  suffices h : ∑ i ∈ range 184, (g.v.f i : ℝ) * lin (row i) z =
      (g.mul : ℝ) * lin (paint (side a)) z by rw [h,hz,mul_zero]
  unfold lin
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x hx
  let sign := fun i => if (sig i).testBit x then -g.v.f i else g.v.f i
  have hs := beq_iff_eq.mp (List.all_eq_true.mp hu x (List.mem_range.mpr (mem_range.mp hx)))
  have ht : ∑ i ∈ range 184, sign i = (if (side a).testBit x then -g.mul else g.mul) := by
    rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
    exact hs
  have hcast : ∑ i ∈ range 184, (sign i : ℝ) =
      if (side a).testBit x then -(g.mul : ℝ) else (g.mul : ℝ) := by
    exact_mod_cast ht
  calc
    _ = (∑ i ∈ range 184, (sign i : ℝ)) * z x := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      simp only [sign,row,paint,mem_filter,hx,true_and]
      split <;> simp
    _ = _ := by
      rw [hcast]
      simp only [paint,mem_filter,hx,true_and]
      split <;> simp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem addOrtho {z : ℕ → ℝ} {u v : Line} (hu : Ortho z u) (hv : Ortho z v)
    (hf : fits (blend u v).f = true) : Ortho z (blend u v) := by
  have eq (x : Line) (hx : Ortho z x) : Run.lane x.f = x.word := by
    rw [Run.pk]
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hx.1).2
  refine ⟨Bool.and_eq_true_iff.mpr ⟨hf,beq_iff_eq.mpr ?_⟩,?_⟩
  · rw [← Run.pk]
    change Run.lane (fun i => u.f i + v.f i) = u.word + v.word
    rw [← eq u hu,← eq v hv]
    simp only [Run.lane,add_mul,sum_add_distrib]
  simp only [blend,Int.cast_add,add_mul,sum_add_distrib,hu.2,hv.2,zero_add]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem combine {z : ℕ → ℝ} {m : Frame} {a : ℕ} {g : Gift} (h : Valid z m)
    (hw : warranted a g = true) (hf : fits (blend m.a g.v).f = true)
    (hz : lin (paint (side a)) z = 0) : Valid z (update m g) :=
  ⟨addOrtho h.1 (credit hw z hz) hf,h.2⟩
end F.Switch.Dual
