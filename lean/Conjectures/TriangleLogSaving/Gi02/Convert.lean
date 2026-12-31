import Conjectures.TriangleLogSaving.Gi02.Base

-- Uses our verified DC04 exponential identities through Base.
open Finset Filter Real DR
open scoped Topology Classical
noncomputable section
namespace PhaseWin

private def multAt (S : Finset (ℕ × ℕ)) (y : ℕ) : ℂ :=
  ((S.filter fun t => t.1*t.2 = y).card : ℂ)

private theorem collectAt {x : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ∀ t ∈ S, t.1*t.2 < x) (w : ℕ → ℂ) :
    (∑ y ∈ range (2*x), multAt S y * w y) = ∑ t ∈ S, w (t.1*t.2) := by
  have h : ∀ t ∈ S, t.1*t.2 ∈ range (2*x) := fun t ht =>
    mem_range.mpr (by have := hS t ht; omega)
  simpa only [multAt, sum_const, nsmul_eq_mul] using
    sum_fiberwise_of_maps_to' (g := fun t : ℕ × ℕ => t.1*t.2) h w

private theorem gateAt {x n : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ∀ t ∈ S, t.1*t.2 < x) (hn : n ∈ Ico x (2*x)) (a : ℝ) :
    mass (gate S n) a = e (a*n) *
      ∑ t ∈ S, pr a ((n+2*x-t.1*t.2) % (2*x)) := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp hn
  rw [mass, gate, sum_filter, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have hh := hS t ht
  rw [show n+2*x-t.1*t.2 = n-t.1*t.2+2*x by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega : n-t.1*t.2 < 2*x), pr]
  split
  · rw [← e_add, Nat.cast_sub (by omega)]
    congr 1
    ring
  · rw [mul_zero]

theorem convertMass (x : ℕ) (S T : Finset (ℕ × ℕ)) (c B : ℝ)
    (hS : ∀ t ∈ S, t.1*t.2 < x) (hT : ∀ t ∈ T, t.1*t.2 < x)
    (hb : ∀ a : ℝ, ‖mass S a - (c:ℂ)*mass T a‖ ≤ B) :
    ∃ f : ℕ → ℂ, (∀ a, ‖tr (2*x) f a‖ ≤ B) ∧
    ∀ n ∈ Ico x (2*x), ∀ a : ℝ, ‖mass (gate S n) a - (c:ℂ)*mass (gate T n) a‖ =
      ‖corr (2*x) f (pr a) n‖ := by
  let f := fun y => multAt S y - (c:ℂ)*multAt T y
  have applyF (w : ℕ → ℂ) : (∑ y ∈ range (2*x), f y * w y) =
      (∑ t ∈ S, w (t.1*t.2)) - (c:ℂ)*∑ t ∈ T, w (t.1*t.2) := by
    simp only [f, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, collectAt hS w, collectAt hT w]
  refine ⟨f, fun a => ?_, fun n hn a => ?_⟩
  · rw [tr, applyF (fun y => e (a*y))]
    exact hb a
  · rw [corr, applyF (fun y => pr a ((n+2*x-y) % (2*x))), gateAt hS hn, gateAt hT hn,
      mul_left_comm (c:ℂ), ← mul_sub, norm_mul, norm_e, one_mul]

end PhaseWin
