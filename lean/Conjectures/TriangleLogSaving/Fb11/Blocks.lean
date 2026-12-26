import Conjectures.TriangleLogSaving.Fb11.BlocksAnalytic
import Conjectures.TriangleLogSaving.Fb11.BlocksParam
import Conjectures.TriangleLogSaving.Fb11.Short
import Conjectures.TriangleLogSaving.Fb11.Upper
import Conjectures.TriangleLogSaving.Fb11.Variance
import Conjectures.TriangleLogSaving.Fb11.Bridge
import Conjectures.TriangleLogSaving.Fb11.MainArc

noncomputable section
namespace FB11
open Filter Finset
open scoped Classical

private theorem b_cont_p (W : ℝ → ℝ) (Y : ℕ) : Continuous (P W Y) := by
  unfold P e
  fun_prop

private theorem b_cont_m (W : ℝ → ℝ) (Y q : ℕ) (a : ℤ) :
    Continuous (fun t : ℝ => M W Y q (t - (a:ℝ)/q)) := by
  unfold M e
  fun_prop

private theorem b_cont_f (Y : ℕ) (b : ℝ) : Continuous (F Y b) := by
  unfold F e
  fun_prop

private theorem b_cont_t (h : ℕ) (c : ℕ → ℝ) : Continuous (T h c) := by
  unfold T e
  fun_prop

private theorem b_mesh (h i : ℕ) : mesh h i ≤ mesh h (i+1) := by
  unfold mesh
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i)) (Nat.cast_nonneg h)

theorem blocks_bound (hg : Grh) (b : ℝ) (_hb : exponent b)
    (hf : ∀ᶠ Y : ℕ in atTop, ∀ x ∈ box Y, |f Y b x| ≤ 10)
    (hmajor : ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, valid X Y → ∀ q : ℕ,
      1 ≤ q → q ≤ K X → ∀ (a : ℤ) (β : ℝ), |β| ≤ (L X)^40 / X →
      ‖F Y b ((a:ℝ)/(q:ℝ) + β)‖ ≤ X / (L X)^100) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, valid X Y →
      (∑ n ∈ J X Y, |conv Y b n|) ≤ ε * H X * X / L X := by
  obtain ⟨W,hW⟩ := smooth_exists
  obtain ⟨u,_,hu⟩ := T_blocks
  obtain ⟨v,hv,hvar⟩ := block_variance hg W hW
  obtain ⟨r,hr,hmodel⟩ := model_block W (M_decay W hW)
  obtain ⟨Y₀,hf'⟩ := eventually_atTop.mp hf
  intro ε hε
  filter_upwards [eventually_ge_atTop Y₀, hmajor, conv_integral W hW, hvar, hmodel,
    block_params ε u v r hε hr.le] with X hX hmaj hcv hvr hmo hparam
  intro Y hY
  obtain ⟨hh,hl,B,hB,habs⟩ := hparam
  obtain ⟨c,hc,hint⟩ := hcv Y hY b
  obtain ⟨S,hS,hsum⟩ := hu (H X) hh c hc
  have hfe := F_energy X Y hY b (hf' Y (hX.trans hY.1))
  have h0 : mesh (H X) 0 = 0 := by simp [mesh]
  have h1 : mesh (H X) (H X) = 1 := div_self (by exact_mod_cast Nat.ne_of_gt hh)
  have hv' : 0 ≤ v * X * (L X)^2 / K X := by positivity
  refine hint.trans (le_trans (block_add_all (mesh (H X)) h0 h1 (fun i _ => b_mesh _ i)
    (b_cont_p W Y) (b_cont_f Y b) (b_cont_t (H X) c) hB hv' S hS hsum hfe ?_) habs)
  intro i hi
  obtain ⟨q,a,hq,hk,hnear,hres⟩ := hvr Y hY i hi
  exact ⟨_, b_cont_m W Y q a, hres,
    hmo Y hY b q a c i hq hk hi hnear (hmaj Y hY q hq hk a) hfe (T_abs (H X) c hc)⟩

end FB11
end
