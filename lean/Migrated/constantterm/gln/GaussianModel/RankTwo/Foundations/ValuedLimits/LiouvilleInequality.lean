-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.Foundations.ValuedLimits.MeanOverPlaces

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Sheaf Maass.Remote Lin.Sub Filter Topology MeasureTheory
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {V : L.Div} {m : Measure L.Place} {θ ε c : ℝ}
  (f : Mat ι κ) {X Y : L.Sub ι}

def lossAt (V : L.Div) (v : L.Place) (f : Mat ι κ) (X : L.Sub ι) : ℝ := locLen ((sheaf X).map f) v / order V v

@[simp] theorem lossAt_nonneg (V v) (X : L.Sub ι) : 0 ≤ lossAt V v f X := div_nonneg (locLen_nonneg ..) (order_nonneg ..)

@[fun_prop] theorem measurable_lossAt (V) (X : L.Sub ι) : Measurable fun v => lossAt V v f X := (measurable_locLen _).div (measurable_order V)

theorem loss_testAt_le_add (V v θ) (X B : L.Sub ι) : rk (X.map f) - testAt V v θ f X ≤ rk (B.map f) - testAt V v θ f B + dist X B := by
  linarith [testAt_le_add_excess V v θ f B X, excess_map_le₃ f X B, rk_le_rk_add_excess (X.map f) (B.map f), dist_eq_excess_add_excess X B]

private theorem order_mul_lossAt (V v) (X : L.Sub ι) :
    order V v * lossAt V v f X = if order V v = 0 then 0 else locLen ((sheaf X).map f) v := by
  split_ifs with z; exacts [by simp [z], mul_div_cancel₀ _ z]

private theorem integrable_order_mul (V) (X : L.Sub ι) : Integrable fun v => order V v * lossAt V v f X :=
  (integrable_locLen ((sheaf X).map f)).mono ((measurable_order V).mul (measurable_lossAt f V X)).aestronglyMeasurable
    (.of_forall fun v => by rw [order_mul_lossAt]; split_ifs <;> simp)

theorem sum_integral_lossAt_le {J : Type*} {S : Finset J} {V : J → L.Div} {m : J → Measure L.Place} (h : ∀ j ∈ S, PlaceLaw (V j) (m j))
    (d : (S : Set J).Pairwise fun j k => V j ⊓ V k = 0) (x : Bdl X) :
    ∑ j ∈ S, ddeg (V j) * ∫ v, lossAt (V j) v f X ∂m j ≤ ht X - ht (X ⊓ ker f) - ht (X.map f) := by
  rw [Finset.sum_congr rfl fun j s => by rw [(h j s).integral_eq, mul_div_cancel₀ _ (h j s).pos.ne'],
    ← integral_finsetSum _ fun j _ => integrable_order_mul f (V j) X]
  refine (integral_mono_ae (integrable_finsetSum _ fun j _ => integrable_order_mul f (V j) X) (integrable_locLen ((sheaf X).map f)) ?_).trans ?_
  · have : ∀ᵐ v, ∀ j ∈ S, HasOrder v (V j) (order (V j) v) := (eventually_all_finset S).2 fun j s => ae_hasOrder (h j s).nonneg
    refine this.mono fun v o => ?_
    simp only [order_mul_lossAt]
    by_cases! z : ∀ j ∈ S, order (V j) v = 0
    · simp +contextual [z]
    obtain ⟨j, s, z⟩ := z
    refine (Finset.sum_eq_single_of_mem j s fun k t n => ite_eq_left ?_).trans_le (ite_eq_right z).le
    have := (d t s n ▸ (o k t).inf (o j s)).unique (.zero v); grind
  · simpa [integral_locLen, height_map_sheaf f x, x, sub_le_sub_iff_left, -tsub_le_iff_right] using ht_sat_le_hiddenDegree ((sheaf X).map f)

namespace PlaceLaw
variable (h : PlaceLaw V m) (f : Mat ι κ)
include h

theorem integrable_lossAt (X : L.Sub ι) : Integrable (fun v => lossAt V v f X) m := h.integrable (integrable_order_mul f V X)

theorem ae_mul_loss_le (x : Bdl X) : ∀ᵐ v ∂m, ∀ θ, θ * (rk (X.map f) - testAt V v θ f X) ≤ lossAt V v f X := by
  rw [h.ae_iff]
  filter_upwards [ae_ord_eq_order V, ae_rk_mul_le ((sheaf X).map f)] with v e k o θ
  obtain p | p := le_total θ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg p (by simp)).trans (lossAt_nonneg ..)
  have k := k (ord V v * θ)
  rw [← mul_sheafTest (by positivity), ← testAt_eq_sheafTest _ _ _ _ x, show sat ((sheaf X).map f) = X.map f by simp [x]] at k
  rw [lossAt, ← e, le_div_iff₀ o]; linarith

theorem mul_integral_loss_le (x : Bdl X) (θ) : θ * ∫ v, rk (X.map f) - testAt V v θ f X ∂m ≤ ∫ v, lossAt V v f X ∂m := by
  have := h.isProbability
  rw [← integral_const_mul]
  exact integral_mono_ae (((integrable_const _).sub (integrable_testAt ..)).const_mul _) (h.integrable_lossAt f X)
    ((h.ae_mul_loss_le f x).mono fun _ k => k θ)

end PlaceLaw

theorem ae_tendsto_testAt_zero (V) (X : L.Sub ι) : ∀ᵐ v, Tendsto (testAt V v · f X) (𝓝[>] 0) (𝓝 (rk ((val v X).map f))) := by
  filter_upwards [ae_rkAt_zero f X] with v e
  have t : Tendsto (ord V v * ·) (𝓝[>] 0) (𝓝[≥] 0) := tendsto_nhdsWithin_iff.2
    ⟨((continuous_const_mul _).tendsto' _ _ (by simp)).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ p => mul_nonneg (ord_place_nonneg V v) (le_of_lt p)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (e ▸ ((continuousWithinAt_tailOf f X v 0).tendsto.comp t).const_sub _)
    (by simp) (eventually_nhdsWithin_of_forall fun _ p => testAt_le_rkAt V v f X p.le)

theorem sum_integral_loss_le (D : PrimeDivisors L RayPrime) (S : Finset RayPrime) (θ : RayPrime → ℝ) (x : Bdl X) :
    ∑ p ∈ S, θ p * ∫ v, rk (X.map f) - testAt (D.div p) v (θ p) f X ∂placesOver D p ≤ ht X := by
  have := sum_integral_lossAt_le f (S := S) (fun p _ => placeLaw D p) (fun _ _ _ _ => D.div_inf) x
  simp only [D.divisorDegree_div, one_mul] at this
  refine (Finset.sum_le_sum fun p _ => (placeLaw D p).mul_integral_loss_le f x _).trans ?_
  linarith [ht_nonneg (Bdl.map (f := f) x), ht_nonneg (show Bdl (X ⊓ ker f) by in_class)]

end RankTwoForms
