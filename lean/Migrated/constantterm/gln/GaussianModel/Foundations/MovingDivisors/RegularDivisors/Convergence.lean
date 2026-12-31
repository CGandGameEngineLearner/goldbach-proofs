-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.MovingDivisors.Defs
import GaussianModel.Foundations.Places.Basic

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {I I' : ℕ → L.Sheaf Unit} {J J' : L.Place → ℝ}

theorem Places.ofReal_lenTo (F : L.Sheaf ι) (v) {a : ℝ} (h : 0 ≤ a) : .ofReal (lenTo F v a) = ∫⁻ e, .ofReal a - e ∂law F v := by
  have l : 0 ≤ Nat.card ι * a - lenTo F v a := by nlinarith [lenTo_le F v h, tail_nonneg F v a]
  have e := lintegral_sub (μ := law F v) (f := fun _ => .ofReal a) (g := fun e => min e (.ofReal a)) (by fun_prop)
    (by simp [lintegral_min_law F v h]) (.of_forall fun _ => min_le_right ..)
  rw [lintegral_min_law F v h, lintegral_const, law_univ, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul h, ← ENNReal.ofReal_sub _ l] at e
  simpa [min_comm _ (ENNReal.ofReal a), tsub_min, mul_comm] using e.symm

namespace Sheaf

def waste (J : L.Place → ℝ) (F : L.Sheaf ι) : ℝ := height F - rk (sat F) * (∫ v, J v) + lenMod J F

theorem hid_le_waste_of_integrable (h : Integrable J) (F : L.Sheaf ι) : hid F ≤ waste J F := by
  unfold waste; linarith [add_le_height h F]

def deviation (J : L.Place → ℝ) (F : L.Sheaf ι) : ℝ := ∫ v, ∫ e in {∞}ᶜ, |e.toReal - J v| ∂law F v

def err (J : L.Place → ℝ) (I : L.Sheaf Unit) : ℝ := sheafCorank I + lenMod J I + |height I - ∫ v, J v|

@[simp] theorem err_nonneg (J) (I : L.Sheaf Unit) : 0 ≤ err J I := add_nonneg (add_nonneg (by simp) (by simp)) (by simp)
@[simp] theorem err_move (J g) (I : L.Sheaf Unit) : err J (move g I) = err J I := by simp [err]

theorem err_congr (h : J =ᵐ[volume] J') (I : L.Sheaf Unit) : err J I = err J' I := by
  rw [err, err, lenMod_congr h, integral_congr_ae h]

theorem err_le (h : Integrable J) (h' : Integrable J') (I : L.Sheaf Unit) : err J I ≤ err J' I + 2 * ∫ v, |J v - J' v| := by
  have a := (abs_lenMod_sub_le h h' I).trans (mul_le_of_le_one_left (by positivity) (rk_le_one _))
  have b := abs_integral_le_integral_abs (μ := volume) (f := fun v => J v - J' v)
  rw [integral_sub h h'] at b
  unfold err; grind

theorem tendsTo_iff_err : TendsTo I J ↔ Integrable J ∧ 0 ≤ᵐ[volume] J ∧ Tendsto (fun n => err J (I n)) atTop (𝓝 0) := by
  refine ⟨fun h => ⟨h.1, h.2, by simpa [err] using (h.cork.add h.lenMod).add (h.height.sub_const (∫ v, J v)).abs⟩, fun ⟨i, p, t⟩ => ?_⟩
  refine ⟨i, p, ?_, ?_, tendsto_iff_dist_tendsto_zero.2 ?_⟩ <;> refine squeeze_zero (by simp) (fun n => ?_) t <;>
    simp only [err, Real.dist_eq] <;> linarith [sheafCorank_nonneg (I n), lenMod_nonneg J (I n), abs_nonneg (height (I n) - ∫ v, J v)]

theorem tendsTo_of_height_le (i : Integrable J) (p : 0 ≤ᵐ[volume] J) (c : Tendsto (fun n => sheafCorank (I n)) atTop (𝓝 0))
    (l : Tendsto (fun n => lenMod J (I n)) atTop (𝓝 0)) {u : ℕ → ℝ} (t : Tendsto u atTop (𝓝 (∫ v, J v))) (h : ∀ n, height (I n) ≤ u n) :
    TendsTo I J := by
  refine ⟨i, p, c, l, tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using ((c.const_sub 1).mul_const (∫ v, J v)).sub l) t (fun n => ?_) h⟩
  simp only [sheafCorank_unit]; linarith [add_le_height i (I n), hiddenDegree_nonneg (I n)]

namespace TendsTo
variable (h : TendsTo I J)
include h

protected theorem err : Tendsto (fun n => err J (I n)) atTop (𝓝 0) := (tendsTo_iff_err.1 h).2.2
protected theorem rk : Tendsto (fun n => rk (sat (I n))) atTop (𝓝 1) := by simpa [sheafCorank_unit] using h.cork.const_sub 1

protected theorem waste : Tendsto (fun n => waste J (I n)) atTop (𝓝 0) := by
  simpa [waste] using (h.height.sub (h.rk.mul_const (∫ v, J v))).add h.lenMod

protected theorem hid : Tendsto (fun n => hid (I n)) atTop (𝓝 0) := squeeze_zero (by simp) (fun _ => hid_le_waste_of_integrable h.1 _) h.waste

theorem integral_nonneg : 0 ≤ ∫ v, J v := integral_nonneg_of_ae h.nonneg

theorem comp {f : ℕ → ℕ} (t : Tendsto f atTop atTop) : TendsTo (fun n => I (f n)) J :=
  ⟨h.1, h.2, h.cork.comp t, h.lenMod.comp t, h.height.comp t⟩

protected theorem move (g : ℕ → Equiv.Perm Site) : TendsTo (fun n => move (g n) (I n)) J := by simpa [tendsTo_iff_err] using h

theorem congr (e : J =ᵐ[volume] J') : TendsTo I J' :=
  tendsTo_iff_err.2 ⟨h.1.congr e, h.2.trans_eq e, by simpa only [err_congr e] using h.err⟩

theorem congr_left (e : I =ᶠ[atTop] I') : TendsTo I' J := tendsTo_iff_err.2 ⟨h.1, h.2, h.err.congr' (e.fun_comp (err J))⟩

end TendsTo

end Sheaf
end GaussianFoundations
