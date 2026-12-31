import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.ISlots

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory Filter Topology Finset Equiv
open TothCapstone Usha409
open scoped Classical
noncomputable section

variable {d l : ℕ} {W : Type} [MeasurableSpace W]
  {ρ : Measure W} [IsProbabilityMeasure ρ] {β : ℝ}

lemma directLaw (hd : 0 < d) (hβ : 0 < β) {L : W → Bells d l}
    (hL : ∀ w, valid β (L w)) (hm : Readable L) (hl : countLaw β ρ (fun w => cnt (L w)))
    (F : Perm (X d l) → ℝ) :
    Measurable (fun w => F (term (L w))) ∧ (∫ w, F (term (L w)) ∂ρ) = avg d l β F := by
  refine ⟨term_meas hd hβ hL hm F, ?_⟩
  have hdsc (K : ℕ) : (∫ w, F (disc hd β K (L w)) ∂ρ) = TothDust.sliceAvg d l K β F := by
    let C (w : W) (u : E d l) (i : Fin K) := cnt (L w) u (slot β K i)
    let D := (gridBits hd K) ∘ C
    let G (b : Fin (nS d (l+3) K) → Bool) := F (torusPerm d (l+3) K hd b)
    have mc : Measurable C :=
      Measurable.of_eval fun _ => Measurable.of_eval fun _ => hm _ _ measurableSet_Ioc
    have md : Measurable D := (measurable_of_countable _).comp mc
    change (∫ w, G (D w) ∂ρ) = _
    rw [← integral_map md.aemeasurable (measurable_of_countable G).aestronglyMeasurable,
      integral_fintype (Integrable.of_finite), UshaSlice.slice_eq hd]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Measure.real, Measure.map_apply md (measurableSet_singleton _), smul_eq_mul]
    exact congrArg (fun x : ℝ => x * G b) (bitLaw hd hβ hm hl K b)
  have hlim := integral_eventual ρ F (fun w => term (L w)) (fun K w => disc hd β K (L w))
    (fun K => disc_meas hd β K hm F) (fun w => cnt_decode hd hβ (hL w))
  simp_rw [hdsc] at hlim
  exact tendsto_nhds_unique hlim (TothDust.tendsto_sliceEdgePerm_avg hβ F)

lemma rawLaw (hd : 0 < d) (hβ : 0 < β) (N : W → ℕ) (e : W → ℕ → E d l)
    (t : W → ℕ → ℝ) (ht : Sorted β N t)
    (hm : ∀ u A, MeasurableSet A → Measurable (fun w => num N e t w u A))
    (hp : countLaw β ρ (num N e t)) (F : Perm (X d l) → ℝ) :
    Measurable (fun w => F (endp N e w)) ∧ (∫ w, F (endp N e w) ∂ρ) = avg d l β F := by
  have hn : Readable (word N e t) := by
    intro u A hA
    simp only [word_cnt]
    exact hm _ _ hA
  have hl : countLaw β ρ (fun w => cnt (word N e t w)) := by
    convert hp using 1
    funext w u A
    exact word_cnt ..
  simpa only [word_term] using directLaw hd hβ (word_valid e ht) hn hl F

end
end Hide801
