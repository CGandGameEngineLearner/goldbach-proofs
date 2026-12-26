import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Weights

namespace F.Run
open Finset

def fits (u : ℕ → ℤ) := pool.all fun i => decide ((u i).natAbs < 2^42)
def assoc (u : ℕ → ℤ) := (List.range 171).all fun x =>
  (pool.map fun i => if (sig i).testBit x then -u i else u i).sum == 0

def pack (u : ℕ → ℤ) := (pool.map fun i => u i * (2:ℤ)^(192*i)).sum

theorem pk (u : ℕ → ℤ) : lane u = pack u := by
  rw [lane,← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem data :
    fits a ∧ fits b ∧ fits c ∧ fits d ∧
    pack a = aW ∧ pack b = bW ∧ pack c = cW ∧ pack d = dW ∧
    assoc a ∧ assoc b ∧ assoc c ∧ assoc d := by decide +kernel

def Rel (u : ℕ → ℤ) := ∀ z : ℕ → ℝ, ∑ i ∈ range 184, (u i : ℝ) * lin (row i) z = 0

theorem rel {u : ℕ → ℤ} (h : assoc u) : Rel u := by
  intro z
  unfold lin
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_eq_zero ?_
  intro x hx
  let sign := fun i => if (sig i).testBit x then -u i else u i
  have hs := beq_iff_eq.mp (List.all_eq_true.mp h x (List.mem_range.mpr (mem_range.mp hx)))
  have ht : ∑ i ∈ range 184, sign i = 0 := by
    rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
    exact hs
  have hcast : ∑ i ∈ range 184, (sign i : ℝ) = 0 := by exact_mod_cast ht
  rw [← zero_mul (z x),← hcast,sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [sign,row,paint,mem_filter,hx,true_and]
  split <;> simp

theorem mix_rel (m : Mix) : Rel m.value := by
  intro z
  obtain ⟨_,_,_,_,_,_,_,_,ha,hb,hc,hd⟩ := data
  have single (i : ℕ) : (m.value i : ℝ) * lin (row i) z =
      (m.p : ℝ) * ((a i : ℝ) * lin (row i) z) + (m.q : ℝ) * ((b i : ℝ) * lin (row i) z) +
      (m.r : ℝ) * ((c i : ℝ) * lin (row i) z) + (m.t : ℝ) * ((d i : ℝ) * lin (row i) z) := by
    unfold Mix.value
    push_cast
    ring
  simp_rw [single]
  simp only [sum_add_distrib,← mul_sum,rel ha z,rel hb z,rel hc z,rel hd z,mul_zero,add_zero]

theorem mix_lane (m : Mix) : lane m.value = m.word := by
  obtain ⟨_,_,_,_,ha,hb,hc,hd,_⟩ := data
  rw [Mix.word,← ha,← hb,← hc,← hd,← pk,← pk,← pk,← pk]
  simp only [lane,Mix.value,add_mul,mul_assoc,sum_add_distrib,← mul_sum]

end F.Run
