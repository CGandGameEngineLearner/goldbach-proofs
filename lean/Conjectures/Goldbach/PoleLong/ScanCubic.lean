import Conjectures.Goldbach.PoleLong.ScanBlock

/-! An unconditional size bound for the exceptional set. Constants are
kept explicit for checking the exponent, with no attempt at optimisation. -/
noncomputable section
namespace HeckeShadow.Scan
open Finset Partial Filter

theorem cost_expand {N : ℕ} (hn : 1 ≤ N) (D : ℕ) :
    cost N D = (96*(width D:ℝ))^2 *
      (width D + (width D:ℝ)*Real.log N +
        (width D:ℝ)^2*(4*Real.log 2 + 22*Real.log N)) := by
  have hp : 0 < (N:ℝ) := by positivity
  have ht : (threshold D:ℝ) = (96*(width D:ℝ))^2 := by
    unfold threshold width
    push_cast
    ring
  rw [cost,start,Nat.cast_mul,ht,Real.log_mul (by positivity) (by positivity),gap,
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_inv,
    Real.log_mul (by norm_num) (by positivity),Real.log_pow,
    show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
  push_cast
  ring

theorem cost_upper {N : ℕ} (hn : 1 ≤ N) (hl : 1 ≤ Real.log N) (D : ℕ) :
    cost N D ≤ 30*96^2 * (width D:ℝ)^4 * Real.log N := by
  rw [cost_expand hn]
  let k := (width D:ℝ)
  have hk : 1 ≤ k := by unfold k; exact_mod_cast (show 1 ≤ width D by unfold width; omega)
  have hk' : k ≤ k^2 := by nlinarith
  have hh : k^2 ≤ k^2 * Real.log N := le_mul_of_one_le_right (sq_nonneg _) hl
  have hu : k * Real.log N ≤ k^2 * Real.log N :=
    mul_le_mul_of_nonneg_right hk' (by linarith)
  have hb : 4*Real.log 2 + 22*Real.log N ≤ 26*Real.log N := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hm : k + k * Real.log N + k^2 * (4*Real.log 2 + 22*Real.log N) ≤
      30 * k^2 * Real.log N := by
    linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg k),sq_nonneg k]
  refine (mul_le_mul_of_nonneg_left hm (sq_nonneg (96*k))).trans_eq ?_
  unfold k
  ring

theorem width_bound {N : ℕ} (hl : 1 ≤ Real.log N) :
    (width (deg N):ℝ)^8 ≤ 5^8 * Real.log N := by
  let x := Real.log N
  let y := x ^ (1/8:ℝ)
  have hx : 1 ≤ x := hl
  have hy : 1 ≤ y := Real.one_le_rpow hx (by norm_num)
  have h₁ : (width (deg N):ℝ) ≤ 5*y := by
    have hf : (⌊y⌋₊:ℝ) ≤ y := Nat.floor_le (by linarith)
    unfold width deg
    push_cast
    change 2*(2*(⌊y⌋₊:ℝ))+1 ≤ 5*y
    linarith
  refine (pow_le_pow_left₀ (by positivity) h₁ 8).trans_eq ?_
  unfold y
  rw [mul_pow,← Real.rpow_mul_natCast (by linarith : 0 ≤ x)]
  norm_num [x]

def constant : ℝ := (60*30*96^2)^2 * 5^8

theorem log_large {X : ℕ} (hx : 93 ≤ X) : 1 ≤ Real.log ((2*X:ℕ):ℝ) := by
  have hh : (3:ℝ) ≤ ((2*X:ℕ):ℝ) := by exact_mod_cast (show 3 ≤ 2*X by omega)
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hh)

theorem pool_squared {X : ℕ} (hx : 93 ≤ X) :
    ((pool X).card:ℝ)^2 ≤ constant * Real.log (2*X)^3 := by
  let N := 2*X
  have hn : 1 ≤ N := by unfold N; omega
  have hl : 1 ≤ Real.log N := log_large hx
  have ht : ((pool X).card:ℝ) ≤
      60 * (30*96^2*(width (deg N):ℝ)^4 * Real.log N) :=
    (pool_card (by omega : 1 ≤ X)).trans
      (mul_le_mul_of_nonneg_left (cost_upper hn hl _) (by norm_num))
  calc
    _ ≤ (60 * (30*96^2*(width (deg N):ℝ)^4 * Real.log N))^2 :=
      pow_le_pow_left₀ (by positivity) ht _
    _ = (60*30*96^2)^2 * ((width (deg N):ℝ)^8) * (Real.log N)^2 := by ring
    _ ≤ (60*30*96^2)^2 * (5^8 * Real.log N) * (Real.log N)^2 := by
      have := width_bound hl
      gcongr
    _ = _ := by unfold constant N; push_cast; ring

theorem failures_cubic {X : ℕ} (hx : 93 ≤ X) :
    ((failures X).card:ℝ) ≤ constant * Real.log (2*X)^3 := by
  have h : (failures X).card ≤ (pool X).card^2 := failures_in_block _ _
    (fun _ hn => hx.trans (mem_Icc.mp hn).1)
    (fun n hn _ hp => mem_biUnion.mpr ⟨n,hn,hp⟩)
  exact (show ((failures X).card:ℝ) ≤ ((pool X).card:ℝ)^2 by exact_mod_cast h).trans
    (pool_squared hx)

end HeckeShadow.Scan
