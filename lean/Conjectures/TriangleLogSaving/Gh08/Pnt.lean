import Conjectures.TriangleLogSaving.Gh08.Defs
import Conjectures.TriangleLogSaving.Gv03.Progress

-- Uses our GV03 progression estimate, based on GRH by Levent Alpöge with Claude.
open Finset Filter Real
open scoped Classical
noncomputable section
namespace AreaH

private theorem thetaErr (δ : ℝ) (hd : 0 < δ) : ∀ᶠ Y : ℝ in atTop,
    ∀ l u : ℕ, l ≤ u → (u : ℝ) ≤ 2*Y+1 →
    |(∑ v ∈ (Ico l u).filter Nat.Prime, Real.log v) - ((u:ℝ)-l)| ≤ δ*Y := by
  obtain ⟨C,hC,H⟩ := CellP.progress
  have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1/2 by norm_num)).bound
    (show 0 < δ/(4*C) by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (max 1024 M)] with Y hY
  obtain ⟨hy,hm⟩ := max_le_iff.mp hY
  intro l u hlu hu
  let n := ⌈2*Y+1⌉₊
  have hn : 2*Y+1 ≤ (n:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ) ≤ 4*Y := by
    have hlt : (n:ℝ) < 2*Y+1+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hn0 : 1024 ≤ n := by exact_mod_cast (show 1024 ≤ (n:ℝ) by linarith)
  have hu' : u ≤ n := by exact_mod_cast hu.trans hn
  have hp := H n 1 1 l u hn0 (by decide) (by omega) (by simp) hlu hu'
  have hn1 : 1 ≤ (n:ℝ) := by linarith
  have ht : CellP.tau n ^ 4 = Real.log n ^ 2 := by
    rw [CellP.tau, show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.log_nonneg hn1)]
  rw [sum_filter]
  simp [Nat.mod_one, CellP.tw, Nat.cast_sub hlu, ht] at hp
  refine hp.trans ?_
  have hlog := hM n (by linarith)
  simp only [Real.norm_eq_abs, Real.rpow_two, ← Real.sqrt_eq_rpow,
    abs_of_nonneg (sq_nonneg (Real.log n)), abs_of_nonneg (Real.sqrt_nonneg _)] at hlog
  calc
    _ ≤ C * (δ/(4*C)*Real.sqrt n) * Real.sqrt n := by gcongr
    _ = δ/4 * (n:ℝ) := by
      rw [mul_assoc C, mul_assoc, Real.mul_self_sqrt (by positivity)]
      field_simp
    _ ≤ δ*Y := by nlinarith

private theorem logWeight (δ : ℝ) (hd : 0 < δ) : ∀ᶠ Y : ℝ in atTop,
    ∀ v : ℕ, Y/4 ≤ v → (v:ℝ) ≤ 2*Y →
    |Real.log Y - Real.log v| ≤ δ * Real.log v := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.log 4 / δ + Real.log 4))]
    with Y hy h v hv hw
  have hy0 : 0 < Y := by linarith
  have hv0 : 0 < (v:ℝ) := by linarith
  have h1 := Real.log_le_log (by positivity : 0 < Y/4) hv
  rw [Real.log_div hy0.ne' (by norm_num)] at h1
  have h2 := Real.log_le_log hv0 (show (v:ℝ) ≤ 4*Y by linarith)
  rw [Real.log_mul (by norm_num) hy0.ne'] at h2
  refine le_trans (b := Real.log 4) (abs_le.mpr ⟨by linarith, by linarith⟩) ?_
  rw [mul_comm, ← div_le_iff₀ hd]
  linarith

theorem pnt (ε : ℝ) (he : 0 < ε) : ∀ᶠ Y : ℝ in atTop,
    ∀ x : ℕ, Y ≤ x → ∀ a b : ℝ, 1/4 ≤ a → a ≤ b → b ≤ 2 →
    |(∑ _v ∈ (pool x).filter (fun (v : ℕ) => a < (v:ℝ)/Y ∧ (v:ℝ)/Y ≤ b), Real.log Y / Y) -
      (b-a)| ≤ ε := by
  let δ := min 1 (ε/8)
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := min_le_left _ _
  have hde : δ ≤ ε/8 := min_le_right _ _
  filter_upwards [thetaErr δ hd, logWeight δ hd, eventually_ge_atTop (1/δ),
    eventually_ge_atTop (1:ℝ)] with Y hθ hw hy hy1
  intro x hx a b ha hab hb
  have hy0 : 0 < Y := by linarith
  let l := ⌊a*Y⌋₊ + 1
  let u := ⌊b*Y⌋₊ + 1
  have hlo : a*Y < (l:ℝ) := by simpa [l] using Nat.lt_floor_add_one (a*Y)
  have huo : b*Y < (u:ℝ) := by simpa [u] using Nat.lt_floor_add_one (b*Y)
  have hl : (l:ℝ) ≤ a*Y+1 := by
    simpa [l] using Nat.floor_le (show 0 ≤ a*Y by nlinarith)
  have hu : (u:ℝ) ≤ b*Y+1 := by
    simpa [u] using Nat.floor_le (show 0 ≤ b*Y by nlinarith)
  have hlu : l ≤ u := Nat.add_le_add_right (Nat.floor_mono (by gcongr)) _
  let S := (Ico l u).filter Nat.Prime
  have hs (v : ℕ) : v ∈ S ↔ v.Prime ∧ a*Y < v ∧ (v:ℝ) ≤ b*Y := by
    simp only [S, mem_filter, mem_Ico, l, u, Nat.succ_le_iff, Nat.lt_succ_iff,
      Nat.floor_lt (by nlinarith : 0 ≤ a*Y), Nat.le_floor_iff (by nlinarith : 0 ≤ b*Y),
      and_comm]
  have eq : (pool x).filter (fun (v : ℕ) => a < (v:ℝ)/Y ∧ (v:ℝ)/Y ≤ b) = S := by
    ext v
    rw [hs, pool, mem_filter, mem_filter, mem_Icc, lt_div_iff₀ hy0, div_le_iff₀ hy0]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨⟨h.1.two_le, by
      exact_mod_cast (show (v:ℝ) ≤ 2*x by nlinarith [h.2.2])⟩, h.1⟩, h.2⟩⟩
  let T := ∑ v ∈ S, Real.log v
  have hT : |T - ((u:ℝ)-l)| ≤ δ*Y := hθ l u hlu (by nlinarith)
  have htop : T ≤ 4*Y := by nlinarith [(abs_le.mp hT).2]
  have herr : |(∑ _v ∈ S, Real.log Y) - T| ≤ δ * T := by
    unfold T
    rw [← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v h => ?_)
    obtain ⟨_, h1, h2⟩ := (hs v).mp h
    exact hw v (by nlinarith) (by nlinarith)
  rw [eq, ← sum_div, div_sub' hy0.ne', abs_div, abs_of_pos hy0, div_le_iff₀ hy0]
  have hδ := (div_le_iff₀ hd).mp hy
  refine (abs_sub_le _ T _).trans ?_
  refine (add_le_add herr (abs_sub_le _ ((u:ℝ)-l) _)).trans ?_
  have hf : |((u:ℝ)-l) - Y*(b-a)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith

end AreaH
