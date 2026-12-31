import Conjectures.EdgePublic.TothHiddenClockThreshold.HistCombine
import Conjectures.EdgePublic.TothHiddenClockThreshold.HistJensen
import Conjectures.EdgePublic.TothLocalClockIndependence

namespace History726
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

lemma scale_le {d l : ℕ} (hd : 3 ≤ d) (hZ : 1 ≤ Z_fn (V d l : ℝ)) :
    (Z_fn (V d l : ℝ)) ^ (chi_exp d / 3) ≤ d * (V d l : ℝ) := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hv : 1 ≤ (V d l:ℝ) := by
    exact_mod_cast (show 1 ≤ V d l from Nat.one_le_iff_ne_zero.mpr (by unfold V; positivity))
  have hχ : chi_exp d / 3 ≤ 1 := by
    unfold chi_exp
    rw [div_le_iff₀ (by norm_num), div_le_iff₀ (by positivity)]
    linarith
  calc (Z_fn (V d l : ℝ)) ^ (chi_exp d / 3)
      ≤ Z_fn (V d l : ℝ) := Real.rpow_le_self_of_one_le hZ hχ
    _ ≤ Real.log (Real.exp 1 + V d l) := Z_fn_le_log (by positivity)
    _ ≤ Real.exp 1 + V d l - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ ≤ d * (V d l : ℝ) := by nlinarith only [Real.exp_one_lt_d9, hv, hd']

/-- Transfer the variance estimate on a short final interval to any amount
of observed history. The bias term uses the one-time marginal only. -/
theorem transfer {d : ℕ} (hd : 3 ≤ d) (ap : Approx hd) :
    ∃ b : ℝ, 1 < b ∧ ∀ M : ℝ, b < M → ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧
      ∀ t : ℝ, b ≤ t → t ≤ M → ∀ (l : ℕ) (a : ℝ) (g : (ℕ → ℝ) → ℝ) (m : ℝ),
        0 ≤ a → a ≤ t → bl g → |m| ≤ 1 →
        |avg d l t (fun σ => g (ranks d l σ)) - m| ≤ B * Z_fn (V d l : ℝ) ^ (-chi_exp d) →
        Real.sqrt (err d l a t g m) ≤
         C * ((1 + (d:ℝ) * (V d l:ℝ) * (t-a))⁻¹ +
             Z_fn (V d l:ℝ) ^ (-chi_exp d / 3)) := by
  obtain ⟨b, hb, H⟩ := earlyVar hd ap
  refine ⟨b + 1, by linarith, ?_⟩
  intro M hM B hB
  obtain ⟨K,c,N,hK,hc,hc1,H'⟩ := H M (by linarith)
  obtain ⟨L,hL⟩ := exists_N_Z_fn_ge d hd 1
  let q := fun l => Z_fn (V d l:ℝ) ^ (-chi_exp d / 3)
  have hq : ∀ l, 0 < q l := fun l => Real.rpow_pos_of_pos (Z_fn_pos (Nat.cast_nonneg _)) _
  obtain ⟨C,hC,hlarge,hsmall⟩ :=
    Usha409.clockFinite (max N L) q hq (Real.sqrt K * c⁻¹ + B)
  refine ⟨C,hC,?_⟩
  intro t ht htM l a g m ha hat hg hm hδ
  let x := (d:ℝ) * (V d l:ℝ)
  let w := (1 + x * (t-a))⁻¹
  have hw : 0 ≤ w := inv_nonneg.mpr (add_nonneg zero_le_one
    (mul_nonneg (by dsimp [x]; positivity) (sub_nonneg.mpr hat)))
  change Real.sqrt (err d l a t g m) ≤ C * (w + q l)
  by_cases hl : l < max N L
  · have he : Real.sqrt (err d l a t g m) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [err_small (l := l) hd ha hat g hg m hm]⟩
    nlinarith only [he, hsmall l hl, mul_nonneg hC.le hw]
  have hZ := hL l (by omega)
  let z := Z_fn (V d l:ℝ) ^ (chi_exp d / 3)
  have hz : 1 ≤ z := Real.one_le_rpow hZ (div_nonneg (chi_exp_pos hd).le (by norm_num))
  have hz0 : 0 < z := by linarith
  have hq' : q l = z⁻¹ := by
    dsimp only [q,z]
    rw [neg_div, Real.rpow_neg (Z_fn_pos (Nat.cast_nonneg _)).le]
  obtain ⟨a',haa',hba',hat',hcut,hscale⟩ := shortTime ht hat hc hc1 hz (scale_le hd hZ)
  let v := x * (t-a')
  have hv : 0 ≤ v := mul_nonneg (by dsimp [x]; positivity) (sub_nonneg.mpr hat')
  have hV := H' l a' t (by omega) hba' hat' htM hcut g hg
  have he := err_mono (l := l) hd ha haa' hat' g m
  rw [err_eq hd (ha.trans haa') hat'] at he
  rw [decayCube (Z_fn_pos (Nat.cast_nonneg _))] at hδ
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hlarge (add_nonneg hw (hq l).le))
  rw [hq']
  exact finishRoot (inv_pos.mpr hz0) ((inv_le_one₀ hz0).mpr hz) hw hv hc hK hB hscale hδ hV he

end History726
