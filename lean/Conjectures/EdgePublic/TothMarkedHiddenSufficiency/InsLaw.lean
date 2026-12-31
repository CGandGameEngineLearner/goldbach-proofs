import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.InsWord

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel BallDecouplingQ31 WindowCouplingQ31
open MeasureTheory Filter Topology Finset Equiv
open scoped Classical
noncomputable section


variable {d l : ℕ} {W : Type} [MeasurableSpace W]
  {ρ : Measure W} [IsProbabilityMeasure ρ] {β : ℝ}
open Usha409

def Readable (L : W → Bells d l) : Prop :=
  ∀ z A, MeasurableSet A → Measurable (fun w => cnt (L w) z A)

def disc (hd : 0 < d) (β : ℝ) (K : ℕ) (L : Bells d l) :=
  decode hd K (fun u i => cnt L u (slot β K i))

lemma disc_meas (hd : 0 < d) (β : ℝ) (K : ℕ) {L : W → Bells d l} (hm : Readable L)
    (F : Perm (X d l) → ℝ) : Measurable (fun w => F (disc hd β K (L w))) := by
  let C (w : W) (u : E d l) (i : Fin K) := cnt (L w) u (slot β K i)
  have mc : Measurable C :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => hm _ _ measurableSet_Ioc
  exact (measurable_of_countable (fun c => F (decode hd K c))).comp mc

lemma term_meas (hd : 0 < d) (hβ : 0 < β) {L : W → Bells d l}
    (hL : ∀ w, valid β (L w)) (hm : Readable L)
    (F : Perm (X d l) → ℝ) : Measurable (fun w => F (term (L w))) := by
  exact measurable_eventual _ (fun K w => F (disc hd β K (L w))) (fun K => disc_meas hd β K hm F)
    (fun w => (cnt_decode hd hβ (hL w)).mono fun _ h => congrArg F h)

lemma term_law (hd : 0 < d) (hβ : 0 < β) {L P : W → Bells d l}
    (hL : ∀ w, valid β (L w)) (hm : Readable L) (hl : countLaw β ρ (fun w => cnt (L w)))
    (hP : ∀ w, valid β (P w)) (hn : Readable P) (hp : countLaw β ρ (fun w => cnt (P w)))
    (F : Perm (X d l) → ℝ) :
    (∫ w, F (term (L w)) ∂ρ) = ∫ w, F (term (P w)) ∂ρ := by
  have ht (R : W → Bells d l) (hr : ∀ w, valid β (R w)) (hu : Readable R) :=
    integral_eventual ρ F (fun w => term (R w)) (fun K w => disc hd β K (R w))
      (fun K => disc_meas hd β K hu F) (fun w => cnt_decode hd hβ (hr w))
  refine tendsto_nhds_unique (ht L hL hm) ((ht P hP hn).congr' ?_)
  refine Eventually.of_forall fun n => ?_
  let K := n+1
  let T (R : W → Bells d l) (w : W) (u : E d l) :=
    tab (fun w => cnt (R w)) β (slot β K) u w
  let G (c : E d l → (Fin K → Bool) → ℕ) := F (decode hd K (fun u i => pick (c u) i))
  have ht' (R : W → Bells d l) (hu : Readable R) : Measurable (T R) :=
    Measurable.of_eval fun _ => tabMeas (fun _ => measurableSet_Ioc) hu _
  have eq : ρ.map (T P) = ρ.map (T L) := by
    apply Measure.ext_of_measureReal_singleton
    intro c
    have H : ∀ i, MeasurableSet (slot β K i) := fun _ => measurableSet_Ioc
    exact (tableLaw H hn hp id Function.injective_id c).trans
      (tableLaw H hm hl id Function.injective_id c).symm
  have ig (R : W → Bells d l) (hr : ∀ w, valid β (R w)) (hu : Readable R) :
      (∫ w, F (disc hd β K (R w)) ∂ρ) = ∫ c, G c ∂(ρ.map (T R)) := by
    rw [integral_map (ht' R hu).aemeasurable (measurable_of_countable G).aestronglyMeasurable]
    apply integral_congr_ae
    refine ae_of_all _ fun w => congrArg F (congrArg (decode hd K) ?_)
    exact funext fun u => funext fun i => (readTab (cnt_sampled hd hr) (slot β K) u w i).symm
  exact (ig P hP hn).trans ((congrArg (fun μ => ∫ c, G c ∂μ) eq).trans (ig L hL hm).symm)

end
end Hide801
