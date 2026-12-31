import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.InsErase

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel BallDecouplingQ31 WindowCouplingQ31
open MeasureTheory Filter Topology Finset Equiv
open scoped Classical
noncomputable section


open Usha409
variable {d l : ℕ} {W : Type} [MeasurableSpace W] {ρ : Measure W}
  [IsProbabilityMeasure ρ] {β : ℝ} {L : W → Bells d l}
  {I : Type} [Fintype I]

omit [IsProbabilityMeasure ρ] in
lemma proj_mass (hm : Readable L) (hl : countLaw β ρ (fun w => cnt (L w)))
    (z : E d l) {C : Set ℝ} (hC : MeasurableSet C) (hC' : C ⊆ Set.Ioc 0 β)
    (u : I → E d l) (A : I → Set ℝ)
    (hA : ∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 β)
    (hdis : ∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j))
    (hsep : ∀ i, u i = z → Disjoint (A i) C)
    (n : ℕ) (k : I → ℕ) :
    ((ρ.restrict {w | cnt (L w) z C = n}).map (fun w i => cnt (L w) (u i) (A i))).real {k} =
      poisMass C n * ∏ i, poisMass (A i) (k i) := by
  let v : Option I → E d l := fun j => Option.elim j z u
  let B : Option I → Set ℝ := fun j => Option.elim j C A
  let m : Option I → ℕ := fun j => Option.elim j n k
  have H := clockAtom hl v B m
    (by rintro (_|i); exact ⟨hC,hC'⟩; exact hA i)
    (by
      rintro (_|i) (_|j) hij hu
      · exact (hij rfl).elim
      · exact (hsep j hu.symm).symm
      · exact hsep i hu
      · exact hdis i j (fun h => hij (congrArg some h)) hu)
  rw [Fintype.prod_option] at H
  have htm : Measurable (fun w i => cnt (L w) (u i) (A i)) :=
    Measurable.of_eval fun i => hm _ _ (hA i).1
  rw [measureReal_def, Measure.map_apply htm (measurableSet_singleton _),
    Measure.restrict_apply (htm (measurableSet_singleton _)), ← measureReal_def]
  refine Eq.trans ?_ H
  apply congrArg ρ.real
  ext w
  simp [funext_iff,v,B,m,and_comm]
  exact ⟨fun h i => by cases i; exact h.1; exact h.2 _, fun h => ⟨h none,fun i => h (some i)⟩⟩

lemma proj_integral (hm : Readable L) (hl : countLaw β ρ (fun w => cnt (L w)))
    (z : E d l) {C : Set ℝ} (hC : MeasurableSet C) (hC' : C ⊆ Set.Ioc 0 β)
    (u : I → E d l) (A : I → Set ℝ)
    (hA : ∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 β)
    (hdis : ∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j))
    (hsep : ∀ i, u i = z → Disjoint (A i) C)
    (G : W → ℝ) (hG : ∀ w v, (∀ i, cnt (L w) (u i) (A i) = cnt (L v) (u i) (A i)) →
      G w = G v) :
    (∫ w in {w | cnt (L w) z C = 1}, G w ∂ρ) =
      volume.real C * ∫ w in {w | cnt (L w) z C = 0}, G w ∂ρ := by
  let T (w : W) (i : I) := cnt (L w) (u i) (A i)
  have htm : Measurable T := Measurable.of_eval fun i => hm _ _ (hA i).1
  let P (n : ℕ) := (ρ.restrict {w | cnt (L w) z C = n}).map T
  let G' := Function.extend T G (fun _ => 0)
  have hf : G.FactorsThrough T := fun w v he => hG w v (congrFun he)
  have pe (n : ℕ) : (∫ w in {w | cnt (L w) z C = n}, G w ∂ρ) = ∫ b, G' b ∂(P n) := by
    unfold P
    rw [integral_map htm.aemeasurable (measurable_of_countable G').aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun w => (hf.extend_apply (fun _ => 0) w).symm)
  have : IsFiniteMeasure (ENNReal.ofReal (volume.real C) • P 0) := by
    constructor
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (P 0) _)
  have ht : P 1 = ENNReal.ofReal (volume.real C) • P 0 := by
    apply Measure.ext_of_measureReal_singleton
    intro k
    have h (n : ℕ) : (P n).real {k} = poisMass C n * ∏ i, poisMass (A i) (k i) :=
      proj_mass hm hl z hC hC' u A hA hdis hsep n k
    rw [h, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal measureReal_nonneg, ← measureReal_def, h]
    simp [poisMass]
    ring
  rw [pe 1,pe 0,ht,integral_smul_measure,ENNReal.toReal_ofReal measureReal_nonneg,smul_eq_mul]

lemma trim_integral (hd : 0 < d) (hL : ∀ w, valid β (L w))
    (hm : Readable L) (hl : countLaw β ρ (fun w => cnt (L w)))
    (z : E d l) {C : Set ℝ} (hC : MeasurableSet C) (hC' : C ⊆ Set.Ioc 0 β)
    (A : I → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) (G : W → ℝ)
    (hG : ∀ w v, (∀ u i, cnt (trim z C (L w)) u (A i) =
      cnt (trim z C (L v)) u (A i)) → G w = G v) :
    (∫ w in {w | cnt (L w) z C = 1}, G w ∂ρ) =
      volume.real C * ∫ w in {w | cnt (L w) z C = 0}, G w ∂ρ := by
  let B (p : E d l × (I → Bool)) := piece β A p.2 \ dropSet z C p.1
  have hB (p) : MeasurableSet (B p) ∧ B p ⊆ Set.Ioc 0 β :=
    ⟨(pieceSpec hA p.2).1.diff (dropSet_meas hC z p.1), fun _ h => h.1.1⟩
  have hdis (p q : E d l × (I → Bool)) (hne : p ≠ q) (he : p.1 = q.1) :
      Disjoint (B p) (B q) :=
    (pieceDisj (A := A) (β := β) (show p.2 ≠ q.2 from fun h => hne (Prod.ext he h))).mono
      Set.sdiff_subset Set.sdiff_subset
  have hsep (p : E d l × (I → Bool)) (he : p.1 = z) : Disjoint (B p) C := by
    exact Set.disjoint_left.mpr fun _ hx ht => hx.2 (by simpa [dropSet,he] using ht)
  refine proj_integral hm hl z hC hC' Prod.fst B hB hdis hsep G ?_
  intro w v hv
  apply hG w v
  intro u i
  have hs := cnt_sampled hd (fun w => trim_valid z C (hL w))
  rw [← readTab hs A u w i,← readTab hs A u v i]
  apply congrArg (fun a => pick a i)
  funext c
  simp only [tab,trim_cnt]
  exact hv (u,c)

end
end Hide801
