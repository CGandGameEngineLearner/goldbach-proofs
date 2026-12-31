import Conjectures.TriangleLogSaving.Gi03.ArcMean
import Conjectures.TriangleLogSaving.Fb11.BlocksAnalytic
import Conjectures.TriangleLogSaving.Fb11.BlocksParam

/- Adapted under Apache-2.0 from goldbach-proofs Fb11/Coef and
   Fb11/Blocks, revision 3ce03507647e. We subtract the complete
   rational sum before using the grid energy estimate. -/
noncomputable section
namespace GIB
open Finset Filter FB11
open scoped Classical
namespace Arc

private lemma small_grid :
    ∀ᶠ X : ℕ in atTop, (H X:ℝ)^3 ≤ (X:ℝ) * (L X)^2 / K X := by
  have h := (isLittleO_log_rpow_rpow_atTop ((40:ℕ):ℝ) (by norm_num : (0:ℝ) < 1)).bound
    (by norm_num : (0:ℝ) < 1/16)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1:ℝ)), coef_K] with X hX hlog hk
  change 1 ≤ Real.log X at hlog
  simp only [Real.rpow_natCast,Real.rpow_one] at hX
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hX
  have hl : 1 ≤ (Real.log X)^10 := one_le_pow₀ hlog
  have hu : (H X:ℝ) ≤ 2 * (Real.log X)^10 := by
    have hi := Nat.ceil_lt_add_one (by positivity : 0 ≤ (Real.log X)^10)
    unfold H
    linarith only [hi,hl]
  have hk' : 0 < (K X:ℝ) := by exact_mod_cast (show 0 < K X by omega)
  have hkH : (K X:ℝ) ≤ H X := by exact_mod_cast Nat.sqrt_le_self (H X)
  rw [le_div_iff₀ hk']
  calc
    _ ≤ (H X:ℝ)^3 * H X := mul_le_mul_of_nonneg_left hkH (by positivity)
    _ = (H X:ℝ)^4 := by ring
    _ ≤ (2 * (Real.log X)^10)^4 := pow_le_pow_left₀ (by positivity) hu _
    _ = 16 * (Real.log X)^40 := by ring
    _ ≤ X := by linarith only [hX]
    _ ≤ (X:ℝ) * (L X)^2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlog)

private lemma full_grid {W : ℝ → ℝ} {B C : ℝ} (hb : 0 < B) (hd : Decay W B)
    {X Y : ℕ} (hY : 1 ≤ Y) (hk : 0 < K X) (hc : LocalBound W X Y C)
    (hsmall : (H X:ℝ)^3 ≤ (X:ℝ) * (L X)^2 / K X)
    (i : ℕ) :
    (∫ t in mesh (H X) i..mesh (H X) (i+1),
      ‖P W Y t - approx W X Y t‖^2) ≤ (4*C+32*B^2) * X * (L X)^2 / K X := by
  let l := mesh (H X) i
  let u := mesh (H X) (i+1)
  let m := (l+u)/2
  have hlen : u - l = 1 / (H X:ℝ) := by
    rw [one_div]
    exact Short.mesh_gap i
  have hlu : l ≤ u := sub_nonneg.mp (hlen.ge.trans' (by positivity))
  have hlm : l ≤ m := by unfold m; linarith only [hlu]
  have hmu : m ≤ u := by unfold m; linarith only [hlu]
  have left := half_grid hb hd hY hk hc hlm (by unfold m; linarith only [hlen])
  have right := half_grid hb hd hY hk hc hmu (by unfold m; linarith only [hlen])
  have c : Continuous (fun t => ‖P W Y t - approx W X Y t‖^2) :=
    ((p_cont W Y).sub (approx_cont W X Y)).norm.pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable l m) (c.intervalIntegrable m u)]
  refine (add_le_add left right).trans ?_
  have hle := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 32 * B^2 by positivity)
  simp only [div_eq_mul_inv] at hle ⊢
  linarith only [hle]

theorem mean (W : ℝ → ℝ) (hW : Regular W) (hg : Grh) :
    ∃ V : ℝ, 0 < V ∧ ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, valid X Y → ∀ i : ℕ,
      (∫ t in mesh (H X) i..mesh (H X) (i+1),
        ‖P W Y t - approx W X Y t‖^2) ≤ V * X * (L X)^2 / K X := by
  obtain ⟨B,hb,hd⟩ := M_decay W hW
  obtain ⟨C,hc,hg'⟩ := local_bound hg W hW
  refine ⟨4*C+32*B^2,by positivity,?_⟩
  filter_upwards [hg',coef_K,small_grid,eventually_ge_atTop (1:ℕ)] with X hv hk hs hx
  intro Y hY i
  exact full_grid hb hd (hx.trans hY.1) (by omega) (hv Y hY) hs i

end Arc

theorem arc_bound : ArcBound := by
  intro W hW hg δ hδ
  obtain ⟨u,_,hu⟩ := T_blocks
  obtain ⟨v,hv,hvar⟩ := Arc.mean W hW hg
  filter_upwards [hvar,block_params δ u v 0 hδ le_rfl] with X hvr hparam
  intro Y hY F hF he c hc
  obtain ⟨hh,_,B,hB,habs⟩ := hparam
  obtain ⟨S,hS,hsum⟩ := hu (H X) hh c hc
  have h0 : mesh (H X) 0 = 0 := by simp [mesh]
  have h1 : mesh (H X) (H X) = 1 := div_self (by exact_mod_cast Nat.ne_of_gt hh)
  have hm (i : ℕ) (_ : i ∈ range (H X)) : mesh (H X) i ≤ mesh (H X) (i+1) := by
    unfold mesh
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i)) (Nat.cast_nonneg _)
  have hv' : 0 ≤ v * X * (L X)^2 / K X := by positivity
  have cp : Continuous (fun t => P W Y t - approx W X Y t) :=
    (Arc.p_cont W Y).sub (Arc.approx_cont W X Y)
  refine (block_add_all (mesh (H X)) h0 h1 hm cp hF
    (Short.cont_T (H X) c) hB hv' S hS hsum he ?_).trans habs
  intro i _
  refine ⟨fun _ => 0,continuous_const,?_,?_⟩
  · simpa only [sub_zero] using hvr Y hY i
  · simp

end GIB
end
