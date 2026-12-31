import Conjectures.TriangleLogSaving.Gc06.Mist
import Conjectures.TriangleLogSaving.Gr05.Price

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Uses our GR05 Price estimates based on kamyururi's Gu01 and Gf05
-- and the related sieve by zcxiaobao.
namespace TileC
open Finset Filter Real GreenTao

private theorem gate_bound (W y M : ℕ) (hs : gateP W y ⊆ (Crown.Y M).primesLE)
    (g : ℝ) (hg : g * countRate W y ≤ 1) : g ≤ Crown.cash M := by
  let f := fun p : ℕ => (p:ℝ)/(p-1)
  have hf : ∀ p ∈ (Crown.Y M).primesLE, 1 ≤ f p := by
    intro p hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    exact (one_le_div (by linarith : 0 < (p:ℝ)-1)).mpr (by linarith)
  have hn : ∀ p ∈ gateP W y, 0 ≤ f p := fun p hp => zero_le_one.trans (hf p (hs hp))
  have he : countRate W y * (∏ p ∈ gateP W y, f p) = 1 := by
    unfold countRate
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro p hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE (hs hp)).two_le
    have h0 : 0 < (p:ℝ) := by linarith
    have h1 : 0 < (p:ℝ)-1 := by linarith
    unfold f
    field_simp
  have h := mul_le_mul_of_nonneg_right hg (prod_nonneg hn)
  rw [mul_assoc, he, mul_one, one_mul] at h
  exact h.trans (prod_le_prod_of_subset_of_one_le₀ hs hn (fun p hp _ => hf p hp))

theorem bill : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ W R : ℕ,
    (∏ p ∈ gateP W (cutY N), (1+2/(p:ℝ))) ≤ (log N)^3 ∧
    (selbergG (sieveV W R (cutY N)) R * countRate W (cutY N) ≤ 1 →
      selbergG (sieveV W R (cutY N)) R ≤ C * √(log N)) := by
  obtain ⟨a, ha, h⟩ := Crown.price
  refine ⟨max 1 (2/a), le_max_left _ _, ?_⟩
  have ht : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨m, hm⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (1:ℕ),
    ht.eventually (eventually_ge_atTop 16)] with N hmN hn hl
  change 16 ≤ log (N:ℝ) at hl
  obtain ⟨_, hc, hp⟩ := hm (N^4) (hmN.trans (Nat.le_self_pow (by decide) N))
  have he : Crown.level (N^4) = 4 * log N := by
    simp [Crown.level, log_pow]
  have hr : Crown.root (N^4) = 2 * √(log N) := by
    rw [Crown.root, he, sqrt_mul (by norm_num)]
    norm_num
  have hy : cutY N ≤ Crown.Y (N^4) := by
    apply Nat.floor_mono
    apply exp_le_exp.mpr
    rw [← hr]
    apply sqrt_le_sqrt
    apply log_le_log (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) (N^4)]
  intro W R
  have hs : gateP W (cutY N) ⊆ (Crown.Y (N^4)).primesLE := by
    intro p hp'
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp').1
    exact Nat.mem_primesLE.mpr ⟨hle.trans hy,hpr⟩
  constructor
  · refine (hp _ hs).trans ?_
    rw [he]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg (log N))]
  · intro hg
    refine (gate_bound _ _ _ hs _ hg).trans (hc.trans ?_)
    rw [hr, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _)

end TileC
