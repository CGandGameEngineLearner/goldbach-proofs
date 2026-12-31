import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.IPrefix
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.Testing
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.InsFixed

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel BallDecouplingQ31 WindowCouplingQ31
open MeasureTheory Filter Topology Finset Equiv
open scoped Classical
noncomputable section

variable {d l : ℕ} {W : Type} [MeasurableSpace W] {ρ : Measure W}
  [IsProbabilityMeasure ρ] {β s r δ : ℝ} {L : W → Bells d l}
  {D : E d l → ℝ}

lemma spun_early (hs : 0 ≤ s) (hb : s ≤ β) (hs' : s+r ≤ β) {R : Bells d l}
    (hL : valid β R) (z u : E d l) (B A : Set ℝ) :
    cnt (trim z (spun β s B ∩ Set.Ioc 0 r) (spin β s R)) u (spun β s (A ∩ Set.Iic s)) =
      cnt (early s R) u A := by
  rw [early_cnt,trim_cnt]
  have ht : spun β s (A ∩ Set.Iic s) \ dropSet z (spun β s B ∩ Set.Ioc 0 r) u =
      spun β s (A ∩ Set.Iic s) := by
    by_cases hu : u = z
    · subst u
      ext t
      refine ⟨fun h => h.1,fun ht => ⟨ht,?_⟩⟩
      simp only [dropSet, ↓reduceIte]
      intro hx
      have hn : rot β (β-s) t ≤ s := ht.2.2
      have hc : t ≤ β - s := by linarith [hx.2.2]
      rw [rot,ite_eq_right (not_lt.mpr hc)] at hn
      linarith [hx.2.1]
    · simp [dropSet,hu]
  rw [ht,spun_cnt hs hb hL]

lemma mix_bound (hD : ∀ i, 0 ≤ D i) (hn : ∑ i, D i = 1)
    {F : Perm (X d l) → ℝ} (hf : ∀ σ, |F σ| ≤ 1) (σ : Perm (X d l)) :
    |∑ i, D i * F (σ * step d l i)| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans_eq hn)
  intro i _
  rw [abs_mul,abs_of_nonneg (hD i)]
  exact mul_le_of_le_one_right (hD i) (hf _)

lemma marked_limit (hd : 0 < d) (hβ : 0 < β) {S : W → Perm (X d l)}
    (hS : Law β ρ S) (hL : ∀ w, valid β (L w)) (hm : Readable L)
    (hD : ∀ i, 0 ≤ D i) (hn : ∑ i, D i = 1)
    (g : W → ℝ) (hg : TestBound g) (H : Perm (X d l) → ℝ) (hh : ∀ σ, |H σ| ≤ 1)
    (h : ∀ K, Shift ρ S (fun w => g w * H (disc hd β K (L w))) D δ) :
    Shift ρ S (fun w => g w * H (term (L w))) D δ := by
  let G (K : ℕ) (w : W) := g w * H (disc hd β K (L w))
  have ht (R : Perm (X d l) → ℝ) (hR : ∀ σ, |R σ| ≤ 1) :
      Tendsto (fun K => weigh ρ S (G K) R) atTop
        (𝓝 (weigh ρ S (fun w => g w * H (term (L w))) R)) := by
    refine tendsto_integral_of_dominated_convergence
      (F := fun K w => G K w * R (S w)) (fun _ => (1:ℝ))
      (fun K => ((hg.1.mul (disc_meas hd β K hm H)).mul (hS R).1).aestronglyMeasurable)
      (integrable_const _) (fun K => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
    · unfold G
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        ((mul_le_of_le_one_left (abs_nonneg _) (hg.2 w)).trans (hh _))).trans (hR _)
    · refine tendsto_const_nhds.congr' ?_
      exact (cnt_decode hd hβ (hL w)).mono
        fun _ h => congrArg (fun σ => g w * H σ * R (S w)) h.symm
  intro F hF
  exact le_of_tendsto ((ht F hF).sub (ht _ (mix_bound hD hn hF))).abs
    (Eventually.of_forall fun K => h K F hF)
end
end Hide801
