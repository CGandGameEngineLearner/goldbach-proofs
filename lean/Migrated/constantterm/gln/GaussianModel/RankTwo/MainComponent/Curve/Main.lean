-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.MainComponent.Curve.MaximumPrinciple
import GaussianModel.RankTwo.MainComponent.Curve.LayerBound
import GaussianModel.RankTwo.MainComponent.Curve.Sharpness
import GaussianModel.RankTwo.MainComponent.Basic.ConstantExponents
import GaussianModel.RankTwo.MainComponent.Local.HilbertFunction
import GaussianModel.Foundations.Slopes.ConvexAnalysis

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology MeasureTheory Scale Run

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} [OppositeSectionBounds 𝓢 𝒰] {N : Fam K P I} {κ : I → ℝ}
  {Y J : I → K.Mod Unit} {m : Level} {a b d k t : ℝ}

namespace Surface.IsFrame
variable (h : 𝓢.IsFrame 𝒰 N.familySample κ a b)
include h

theorem dim_sup_le_gaussShare (y : 𝓢.Has 𝒰 N Y m 0) (j : 𝓢.Has 𝒰 N J 0 k) (p : 0 ≤ k) (m₀ : 0 ≤ m) (d₀ : 0 ≤ d) (top : ∀ Λ, m Λ + d ≤ t) :
    𝓢.dim 𝒰 κ N (Y ⊔ J) (m + d) 0 ≤ (a + t) * ((∫ Λ, ∫ τ in 0..m Λ + d, (τ + b - k)⁺) + d * 𝓢.gaussShare 𝒰 N Y k) := by
  have l := sup_le y.le j.le
  refine (OppositeSectionBounds.dim_le_row (m := m + d) h l (fun Λ => ⟨add_nonneg (m₀ Λ) d₀, top Λ⟩) <|
    rowLen_le_of_cells m (· + d) (fun x => (∫ τ in 0..x + d, (τ + b - k)⁺) + d * 𝓢.gaussShare 𝒰 N Y k) fun Λ R r => ?_).trans_eq ?_
  · have one := (h.flat.lenLe_cell j.le p r {ω | m (𝓢.base ω) = m Λ} le_rfl (τ := m Λ) (m₀ Λ)).mono (le_inf le_rfl ((of_mono j.le).trans lat_le_van)) le_rfl
    obtain ⟨t, -, most, least⟩ := (R.long_cols (m Λ + b)).exists_subset R.fine_cols (add_nonneg (m₀ Λ) h.flat.snd_nonneg)
    have two := h.flat.lenLe_of_points (M := R.of Y) (Z := R.van N (Component.one r) t (m Λ)) y.le m r {ω | m (𝓢.base ω) = m Λ} most <| .of_forall fun j =>
      ⟨withinEach (of_mono y.le) le_rfl j, fun ω (e : _ = _) => by
        rw [Run.van, Grid.van_eq_inf', e]; exact len_finsetInf_le _ _ _ fun _ _ => Grid.within_van _ ((y.le _).trans (N.lat_le_ball _)).within⟩
    replace two := two.add (((h.flat.plain.near_row (T := ⊤) r least).mono (inf_le_inf_right _ (of_mono y.le)) le_rfl).cell _).lenLe
    refine (((two.sup_sup one).mono le_rfl (sup_idem _).le).add (h.flat.lenLe_cell l p r _ (σ := m Λ) (m₀ Λ) (le_add_of_nonneg_right d₀))).weaken ?_
    have mono : Monotone fun x => (x + b - k)⁺ := by simpa only [add_sub_assoc] using monotone_line (b - k)
    rw [y.points, j.gauss, j.gaussShare_sup h.flat.toEven y.le,
      ← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := m Λ) (c := m Λ + d) mono.intervalIntegrable mono.intervalIntegrable]
    linarith
  · rw [integral_add (m.integrable_comp fun x => ∫ τ in 0..x + d, (τ + b - k)⁺) (integrable_const _)]; simp

variable [Unbounded (𝒰 : Filter I)]

end Surface.IsFrame

instance [Unbounded (𝒰 : Filter I)] : Curve 𝓢 𝒰 where
  le_dim _ := Curve.integral_le_dim_sub_dim
  dim_le {b k m} _ m₀ low mean ε e := by
    have p : 0 ≤ k := (integral_nonneg m₀).trans mean
    obtain ⟨d, d₀, rfl⟩ := exists_nonneg_add_of_le mean
    have sum : ∫ Λ, (m + d) Λ = (∫ Λ, m Λ) + d := by simp [integral_add m.integrable]
    have le (Λ) : (∫ Λ, m Λ) + d - b ≤ (m + d) Λ := by change (∫ Λ, m Λ) + d - b ≤ m Λ + d; linarith [low Λ]
    rw [add_sub_cancel_left]
    generalize (∫ Λ, m Λ) + d = k at *
    have m₁ : 0 ≤ m + d := fun Λ => add_nonneg (m₀ Λ) d₀
    obtain ⟨t, t₀, top, -⟩ := Surface.exists_bound (m + d) 0
    filter_upwards [Curve.integral_le_dim_sub_dim (𝓢 := 𝓢) (𝒰 := 𝒰) (b := b) (k := k) m₁ (by simp only [max_eq_left (le _), sum, le_rfl]) _ (half_pos e),
      (tendsto_id.atTop_mul_const (half_pos e)).eventually_ge_atTop (t * ((∫ Λ, ∫ τ in 0..m Λ + d, (τ + b - k)⁺) + d * k))] with a sharp big N κ Y h y
    have n := h.sized
    have j := n.has_largest 0 k
    have l := sup_le y.le j.le
    have free : 𝓢.dim 𝒰 κ N (Y ⊔ n.largest 0 k) (m + d) k ≤ 𝓢.dim 𝒰 κ N (Y ⊔ n.largest 0 k) (m + d) 0 :=
      have j := n.has_largest (m + d) 0
      n.dim_le (.of_le_zero n.toEven j.le j.points.le (sum ▸ (Maximum.gaussShare_le h.flat.toRect j.le m₁).trans j.points.le)) (n.lengthLe_dim l _ _)
    rw [n.dim_add (n.isLargest 0 k) l m₁ le_rfl, n.dim_sup_has y.le j, inf_of_le_right le_sup_right, n.dim_largest m₁ le_rfl] at free
    have := sharp N κ h
    dsimp at this big; simp only [SimpleFunc.add_apply, SimpleFunc.const_apply] at this
    linarith [h.dim_sup_le_gaussShare y j p m₀ d₀ (t := t) top, mul_le_mul_of_nonneg_left (n.gaussShare_le_self (𝒰 := 𝒰) y.le p) (mul_nonneg t₀.le d₀)]

end RankTwoForms.Component
