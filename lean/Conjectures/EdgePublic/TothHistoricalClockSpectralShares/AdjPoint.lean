import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.AdjInsert

noncomputable section
namespace HC10.Adj
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology Finset Air495
open scoped Classical ENNReal
variable {d l m : ℕ} {β : ℝ} {q : E d l × ℝ → Fin m}
variable {f g : Air495.Y → ℝ}

lemma insert_estimate (hd : 3 ≤ d) (hb : 0 < β) (hq : Measurable q)
    {u : Fin m → ℝ} {M δ : ℝ} (hM : 0 ≤ M) (hu : ∀ j, 0 ≤ u j ∧ u j ≤ M)
    (hδ : ∀ j, mass (Air495.mark d l β) (vol d l β) q j ≤ δ)
    (bf : ∀ y, |f y| ≤ 1) (w : Z d l) (hw : valid w) :
    let ν := Air495.mark d l β
    let D := vol d l β
    let K := W (fun _ => 1) D (mark ([] : Z d l)) (block q w)
    |W u D (up (cells ν D q) [] (liftF f)) (block q w) -
       rate ν (fun y => u (q y)) (fun z => f (score z)) w| ≤ 2*M*δ + 2*M*δ*K := by
  intro ν D K
  let _ : IsProbabilityMeasure ν := markProb d l hd hb
  have hp : 0 < D := markVolPos d l hd hb
  have hr : Bd (fun y => f (score (y::w))) :=
    ⟨(scoreAny f).comp (consMeas.comp (measurable_id.prodMk measurable_const)),1,fun _ => bf _⟩
  unfold rate W
  rw [←combine ν D q hp hq u hr, ←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (add_le_add (small_sum ν D q hp hq hδ (2*M) (by positivity)) le_rfl)
  unfold K W
  rw [Finset.mul_sum,←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [←mul_sub,abs_mul,abs_of_nonneg (div_nonneg (hu j).1 hp.le)]
  have h₁ := mass_nonneg ν D q hp j
  have h₂ := mark_nn [] j (block q w)
  refine (mul_le_mul (div_le_div_of_nonneg_right (hu j).2 hp.le)
    (insert_cell hd hb q j bf w hw) (abs_nonneg _) (div_nonneg hM hp.le)).trans ?_
  let v := mass ν D q j
  let r := mark [] j (block q w)
  change M/D * (2*v^2 + 2*v*r) ≤ 2*M/D*v^2 + 2*M*δ*(1/D*r)
  have hx := mul_le_mul_of_nonneg_left (show v ≤ δ from hδ j)
    (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hM) hp.le) h₂)
  dsimp only [r] at *
  simp only [div_eq_mul_inv] at hx ⊢
  linarith only [hx]

lemma rate_bd (hd : 3 ≤ d) (hb : 0 < β) (hq : Measurable q)
    {u : Fin m → ℝ} {M : ℝ} (hu : ∀ j, 0 ≤ u j ∧ u j ≤ M)
    (bf : ∀ y, |f y| ≤ 1) :
    Bd (rate (Air495.mark d l β) (fun y => u (q y)) (fun z => f (score z))) := by
  let _ := markProb d l hd hb
  have hm : StronglyMeasurable (fun p : Z d l × (E d l × ℝ) =>
      u (q p.2) * f (score (p.2::p.1))) :=
    (((measurable_of_countable u).comp (hq.comp measurable_snd)).mul
      ((scoreAny f).comp (consMeas.comp (measurable_snd.prodMk measurable_fst)))).stronglyMeasurable
  refine ⟨(hm.integral_prod_right (ν:=Air495.mark d l β)).measurable,M,fun w => ?_⟩
  have h : ∀ᵐ y ∂Air495.mark d l β, ‖u (q y) * f (score (y::w))‖ ≤ M := by
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hu _).1]
    exact (mul_le_of_le_one_right (hu _).1 (bf _)).trans (hu _).2
  simpa [rate] using norm_integral_le_of_norm_le_const h

end HC10.Adj
end
