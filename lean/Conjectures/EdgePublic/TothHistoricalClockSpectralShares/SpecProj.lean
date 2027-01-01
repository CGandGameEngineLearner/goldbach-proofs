import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.Base

/- Product swaps and conditional integrals adapted from
Conjectures.EdgePublic.TothOrderedClockProjectionLaplaceMoments under Apache-2.0. -/
noncomputable section
namespace HC10
open MeasureTheory
variable {m : ℕ} {A : Type} [MeasurableSpace A]

namespace Sp
def mix (S : Finset (Fin m)) (x y : Vec m A) : Vec m A :=
  fun i => if i ∈ S then x i else y i

lemma mix_meas (S : Finset (Fin m)) :
    Measurable (fun z : Vec m A × Vec m A => mix S z.1 z.2) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i ∈ S
  · simp only [mix, ite_eq_left hi]
    exact (measurable_pi_apply i).comp measurable_fst
  · simp only [mix, ite_eq_right hi]
    exact (measurable_pi_apply i).comp measurable_snd

variable (μ : Fin m → Measure A) [∀ j, IsProbabilityMeasure (μ j)]
variable {F G : Vec m A → ℝ} {M N : ℝ}

lemma exchange (S : Finset (Fin m)) (g : Vec m A × Vec m A → ℝ) (hg : Measurable g)
    (c : ℝ) (hc : ∀ z, |g z| ≤ c) :
    (∫ x, ∫ y, g (mix S x y, mix S y x) ∂Measure.pi μ ∂Measure.pi μ) =
    ∫ x, ∫ y, g (x,y) ∂Measure.pi μ ∂Measure.pi μ := by
  let ρ := Measure.pi μ
  let τ := fun z : Vec m A × Vec m A => (mix S z.1 z.2, mix S z.2 z.1)
  have ht : MeasurePreserving τ (ρ.prod ρ) (ρ.prod ρ) := by
    let σ (i : Fin m) : A × A → A × A := if i ∈ S then id else Prod.swap
    have hi (i : Fin m) : MeasurePreserving (σ i) ((μ i).prod (μ i)) ((μ i).prod (μ i)) := by
      unfold σ
      split
      · exact MeasurePreserving.id _
      · exact Measure.measurePreserving_swap
    have he := measurePreserving_arrowProdEquivProdArrow A A (Fin m) μ μ
    have hh := he.comp ((measurePreserving_pi _ _ hi).comp (MeasurePreserving.symm _ he))
    convert hh using 1
    funext z
    apply Prod.ext <;> funext i
    · change (if i ∈ S then z.1 i else z.2 i) = (σ i (z.1 i,z.2 i)).1
      by_cases h : i ∈ S <;> simp [σ,h]
    · change (if i ∈ S then z.2 i else z.1 i) = (σ i (z.1 i,z.2 i)).2
      by_cases h : i ∈ S <;> simp [σ,h]
  have hg1 : Integrable g (ρ.prod ρ) := Integrable.of_bound hg.aestronglyMeasurable c
    (Filter.Eventually.of_forall fun z => by simpa using hc z)
  have hg2 : Integrable (g ∘ τ) (ρ.prod ρ) :=
    Integrable.of_bound (hg.comp ht.measurable).aestronglyMeasurable c
      (Filter.Eventually.of_forall fun z => by simpa using hc (τ z))
  have h := integral_map (μ := ρ.prod ρ) ht.measurable.aemeasurable hg.aestronglyMeasurable
  rw [ht.map_eq] at h
  exact (integral_prod (g ∘ τ) hg2).symm.trans (h.symm.trans (integral_prod g hg1))

lemma mp (S : Finset (Fin m)) (hF : Measurable F) : Measurable (proj μ S F) := by
  have h : StronglyMeasurable (Function.uncurry (fun x y : Vec m A => F (mix S x y))) :=
    (hF.comp (mix_meas S)).stronglyMeasurable
  exact (StronglyMeasurable.integral_prod_right (ν := Measure.pi μ) h).measurable

lemma bp (S : Finset (Fin m)) (hM : ∀ x, |F x| ≤ M) (x : Vec m A) :
    |proj μ S F x| ≤ M := by
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi μ)
    (f := fun y => F (mix S x y)) (C := M)
    (Filter.Eventually.of_forall fun y => by simpa using hM (mix S x y))
  simp only [Real.norm_eq_abs, probReal_univ, mul_one] at h
  exact h

lemma pp (B C : Finset (Fin m)) (hF : Measurable F) (hM : ∀ x, |F x| ≤ M) :
    proj μ B (proj μ C F) = proj μ (B ∩ C) F := by
  funext x
  have h := exchange μ C (fun z => F (mix (B ∩ C) x z.1))
    (hF.comp ((mix_meas _).comp (measurable_const.prodMk measurable_fst))) M
    (fun _ => hM _)
  have e (y z : Vec m A) : mix (B ∩ C) x (mix C y z) = mix C (mix B x y) z := by
    funext i
    by_cases h1 : i ∈ B <;> by_cases h2 : i ∈ C <;> simp [mix,h1,h2]
  simp only [e, integral_const, probReal_univ, one_smul] at h
  exact h

lemma dual (S : Finset (Fin m)) (hF : Measurable F) (hG : Measurable G)
    (hM : ∀ x, |F x| ≤ M) (hN : ∀ x, |G x| ≤ N) :
    (∫ x, F x * proj μ S G x ∂Measure.pi μ) =
    ∫ x, proj μ S F x * G x ∂Measure.pi μ := by
  have h := exchange μ S (fun z => F z.1 * G (mix S z.1 z.2))
    ((hF.comp measurable_fst).mul (hG.comp (mix_meas S))) (M * N)
    (fun z => by
      rw [abs_mul]
      exact mul_le_mul (hM _) (hN _) (abs_nonneg _) ((abs_nonneg _).trans (hM z.1)))
  have e (x y : Vec m A) : mix S (mix S x y) (mix S y x) = x := by
    funext i
    by_cases hi : i ∈ S <;> simp [mix,hi]
  simp only [e, integral_mul_const, integral_const_mul] at h
  exact h.symm

lemma ap (j : Fin m) (hF : Measurable F) :
    av μ j F = proj μ (Finset.univ.erase j) F := by
  funext x
  let g := fun y : A => F (Function.update x j y)
  have hg : Measurable g := by unfold g; fun_prop
  have hh : (∫ y : Vec m A, g (y j) ∂Measure.pi μ) = ∫ y, g y ∂μ j :=
    integral_comp_eval (μ := μ) (i := j) (f := g) hg.aestronglyMeasurable
  refine hh.symm.trans ?_
  apply integral_congr_ae
  filter_upwards with y
  apply congrArg F
  funext i
  by_cases h : i = j
  · simp [h]
  · simp [h]

lemma ap_erase (j : Fin m) (B : Finset (Fin m)) (hF : Measurable F) (hM : ∀ x, |F x| ≤ M) :
    av μ j (proj μ B F) = proj μ (B.erase j) F := by
  rw [ap μ j (mp μ B hF), pp μ _ _ hF hM]
  congr 1
  ext
  simp

end Sp

variable (μ : Fin m → Measure A) [∀ j, IsProbabilityMeasure (μ j)]

theorem av_dual (j : Fin m) {F G : Vec m A → ℝ} (hF : Measurable F) (hG : Measurable G)
    {M N : ℝ} (hM : ∀ x, |F x| ≤ M) (hN : ∀ x, |G x| ≤ N) :
    (∫ x, F x * av μ j G x ∂Measure.pi μ) = ∫ x, av μ j F x * G x ∂Measure.pi μ := by
  rw [Sp.ap μ j hF, Sp.ap μ j hG, Sp.dual μ _ hF hG hM hN]

theorem av_comm (j k : Fin m) {F : Vec m A → ℝ} (hF : Measurable F)
    {M : ℝ} (hM : ∀ x, |F x| ≤ M) :
    av μ j (av μ k F) = av μ k (av μ j F) := by
  rw [Sp.ap μ j hF, Sp.ap μ k hF, Sp.ap_erase μ _ _ hF hM, Sp.ap_erase μ _ _ hF hM,
    Finset.erase_right_comm]

end HC10
end
