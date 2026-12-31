import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.InsErase

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel BallDecouplingQ31 WindowGoodEventQ31
open MeasureTheory Finset Usha409
open scoped Classical
noncomputable section

variable {d l : ℕ} {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    {β r : ℝ} {L : W → Bells d l}
def insEvent (L : W → Bells d l) (z : E d l) (r : ℝ) (C : Set ℝ) (n : ℕ) :=
  {w | quiet z r C (L w) ∧ cnt (L w) z C = n}
lemma ins_meas (hm : Readable L) (z : E d l) (r : ℝ) {C : Set ℝ} (hC : MeasurableSet C) (n : ℕ) :
    MeasurableSet (insEvent L z r C n)
    := by
  have h (u : E d l) : MeasurableSet (dropSet z C u) := by
    unfold dropSet
    split <;> simp [hC]
  have hq : MeasurableSet {w | quiet z r C (L w)} := by
    simp only [quiet,Set.ofPred_forall]
    exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (hm _ _ (measurableSet_Ioc.diff (h u))) measurable_const
  exact hq.inter (measurableSet_eq_fun (hm z C hC) measurable_const)

lemma ins_zero (_hL : ∀ w, valid β (L w)) (_hm : Readable L)
    (hl : Usha409.countLaw β ρ (fun w => cnt (L w))) (hr : 0 < r) (hr' : r ≤ β)
    (z : E d l) {C : Set ℝ} (_hC : MeasurableSet C) (hC' : C ⊆ Set.Ioc 0 r) :
    1 - 4 * (d:ℝ) * r ≤ ρ.real (insEvent L z r C 0)
    := by
  let S := {w | ∀ u : starEdges z, cnt (L w) u.val (Set.Ioc 0 r) = 0}
  have hs : S ⊆ insEvent L z r C 0 := by
    intro w hw
    have hz : z ∈ starEdges z := by simp [starEdges,edgeTouches]
    refine ⟨fun u hu => cnt_zero.mpr (fun p hp hx => ?_),
      cnt_zero.mpr (fun p hp hx => ?_)⟩
    · exact cnt_zero.mp (hw ⟨u,hu⟩) p hp ⟨hx.1,hx.2.1⟩
    exact cnt_zero.mp (hw ⟨z,hz⟩) p hp ⟨hx.1,hC' hx.2⟩
  have h0 := clockAtom hl (fun u : starEdges z => u.val)
    (fun _ => Set.Ioc 0 r) (fun _ => 0)
    (fun _ => ⟨measurableSet_Ioc,Set.Ioc_subset_Ioc le_rfl hr'⟩)
    (fun i j h he => (h (Subtype.ext he)).elim)
  have he : ρ.real S = Real.exp (-((starEdges z).card:ℝ) * r) := by
    simpa [S,poisMass,Real.volume_real_Ioc_of_le hr.le,← Real.exp_nat_mul,neg_mul,mul_neg] using h0
  refine le_trans ?_ (measureReal_mono hs)
  rw [he]
  have hc : ((starEdges z).card:ℝ) ≤ 4 * (d:ℝ) := by exact_mod_cast star_card z
  linarith [mul_le_mul_of_nonneg_right hc hr.le,
    Real.add_one_le_exp (-((starEdges z).card:ℝ) * r)]

private lemma mass_one (C : Set ℝ) : poisMass C 1 ≤ volume.real C := by
  simp only [poisMass,pow_one,Nat.factorial_one,Nat.cast_one,div_one]
  exact mul_le_of_le_one_left measureReal_nonneg
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg))

lemma ins_joint (hl : Usha409.countLaw β ρ (fun w => cnt (L w))) (_hr : 0 < r) (hr' : r ≤ β)
    {z y : E d l} (hne : z ≠ y) {C D : Set ℝ}
    (hC : MeasurableSet C) (hC' : C ⊆ Set.Ioc 0 r) (hD : MeasurableSet D) (hD' : D ⊆ Set.Ioc 0 r) :
    ρ.real (insEvent L z r C 1 ∩ insEvent L y r D 1) ≤ volume.real C * volume.real D
    := by
  let e : Bool → E d l := fun i => if i then z else y
  let A : Bool → Set ℝ := fun i => if i then C else D
  have hA (i) : MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 β := by
    cases i
    · exact ⟨hD,hD'.trans (Set.Ioc_subset_Ioc le_rfl hr')⟩
    exact ⟨hC,hC'.trans (Set.Ioc_subset_Ioc le_rfl hr')⟩
  have hi : Function.Injective e := by
    intro i j
    cases i <;> cases j <;> simp [e,hne,hne.symm]
  have he := clockAtom hl e A (fun _ => 1) hA (fun _ _ h h' => (h (hi h')).elim)
  refine le_trans (measureReal_mono (μ := ρ) ?_) (he.le.trans ?_)
  · intro w hw i
    cases i
    · exact hw.2.2
    exact hw.1.2
  rw [Fintype.prod_bool]
  exact mul_le_mul (mass_one C) (mass_one D) (by unfold poisMass; positivity) measureReal_nonneg

end
end Hide801
