module

public import EHP.RealMultiplicity
public import EHP.ComplexAreaSubstitution
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

theorem plane_injective_open_of_strictFDeriv (f : ℂ → ℂ) (x : ℂ)
    (d : ℂ →L[ℝ] ℂ) (hf : HasStrictFDerivAt f d x) (hd : d.det ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ Set.InjOn f U := by
  let e := d.toContinuousLinearEquivOfDetNeZero hd
  have he : HasStrictFDerivAt f (e : ℂ →L[ℝ] ℂ) x := by simpa [e] using hf
  obtain ⟨U, hsub, hopen, hx⟩ := mem_nhds_iff.mp he.eventually_left_inverse
  refine ⟨U, hopen, hx, ?_⟩
  intro a ha b hb hab
  calc
    a = he.localInverse f e x (f a) := (hsub ha).symm
    _ = he.localInverse f e x (f b) := congrArg _ hab
    _ = b := hsub hb

theorem plane_injective_measurable_partition (f : ℂ → ℂ) (S : Set ℂ)
    (hS : MeasurableSet S)
    (hloc : ∀ x ∈ S, ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ Set.InjOn f U) :
    ∃ T : ℕ → Set ℂ, (∀ i, MeasurableSet (T i)) ∧
      Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      (⋃ i, T i) = S ∧ ∀ i, Set.InjOn f (T i) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, by simp, by simp [Pairwise], by simp, by simp⟩
  let : Nonempty S := hne.to_subtype
  choose U hopen hmem hinj using (fun x : S => hloc x.1 x.2)
  have hcover : S ⊆ ⋃ x : S, U x := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover
    U hopen hcover
  let V : ℕ → Set ℂ := fun i => U (v i)
  refine ⟨fun i => S ∩ disjointed V i, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hS.inter (MeasurableSet.disjointed (fun j => (hopen (v j)).measurableSet) i)
  · exact pairwise_disjoint_mono (disjoint_disjointed V) (fun _ => Set.inter_subset_right)
  · rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_self_of_subset_left hv]
  · intro i
    exact (hinj (v i)).mono (Set.inter_subset_right.trans (disjointed_subset V i))

def planeFiberCount (f : ℂ → ℂ) (S : Set ℂ) (y : ℂ) : ℝ≥0∞ :=
  ({x : ℂ | x ∈ S ∧ f x = y}.encard : ℝ≥0∞)

theorem planeFiberCount_eq_tsum (f : ℂ → ℂ) (S : Set ℂ) (T : ℕ → Set ℂ)
    (hdis : Pairwise (fun i j => Disjoint (T i) (T j)))
    (hcover : (⋃ i, T i) = S) (hinj : ∀ i, Set.InjOn f (T i)) (y : ℂ) :
    planeFiberCount f S y = ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  classical
  let I : Set ℕ := {i | y ∈ f '' T i}
  let F : Set ℂ := {x | x ∈ S ∧ f x = y}
  have hex : ∀ i : I, ∃ x : ℂ, x ∈ T i.1 ∧ f x = y := fun i => i.2
  choose g hmem hvalue using hex
  let e : I → F := fun i => ⟨g i, ⟨hcover ▸ Set.mem_iUnion.mpr ⟨i.1, hmem i⟩, hvalue i⟩⟩
  have hei : Function.Injective e := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have heq : g i = g j := congrArg Subtype.val hij
    exact Set.disjoint_left.mp (hdis hne) (hmem i) (heq ▸ hmem j)
  have hes : Function.Surjective e := by
    intro x
    have hx : x.1 ∈ ⋃ i, T i := hcover.symm ▸ x.2.1
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    let j : I := ⟨i, ⟨x.1, hi, x.2.2⟩⟩
    refine ⟨j, Subtype.ext ?_⟩
    exact hinj i (hmem j) hi ((hvalue j).trans x.2.2.symm)
  calc
    planeFiberCount f S y = (F.encard : ℝ≥0∞) := rfl
    _ = (I.encard : ℝ≥0∞) := by rw [Set.encard_congr (Equiv.ofBijective e ⟨hei, hes⟩)]
    _ = ∑' _ : I, (1 : ℝ≥0∞) := (ENNReal.tsum_set_one I).symm
    _ = ∑' i : ℕ, I.indicator (fun _ => (1 : ℝ≥0∞)) i :=
      tsum_subtype I (fun _ : ℕ => (1 : ℝ≥0∞))
    _ = ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      apply tsum_congr
      intro i
      simp only [Set.indicator, I, Set.mem_ofPred_eq]

theorem plane_area_formula_regular (f : ℂ → ℂ) (d : ℂ → (ℂ →L[ℝ] ℂ))
    (S : Set ℂ) (hS : MeasurableSet S)
    (hf : ∀ x ∈ S, HasStrictFDerivAt f (d x) x)
    (hd : ∀ x ∈ S, (d x).det ≠ 0) :
    (∫⁻ y : ℂ, planeFiberCount f S y) = ∫⁻ x in S, ENNReal.ofReal |(d x).det| := by
  classical
  obtain ⟨T, hTm, hdis, hcover, hinj⟩ := plane_injective_measurable_partition f S hS
    (fun x hx => plane_injective_open_of_strictFDeriv f x (d x) (hf x hx) (hd x hx))
  have hsub (i : ℕ) : T i ⊆ S := by
    rw [← hcover]
    exact Set.subset_iUnion T i
  have hcont (i : ℕ) : ContinuousOn f (T i) :=
    fun x hx => (hf x (hsub i hx)).hasFDerivAt.continuousAt.continuousWithinAt
  have himage (i : ℕ) : MeasurableSet (f '' T i) :=
    (hTm i).image_of_continuousOn_injOn (hcont i) (hinj i)
  have hpiece (i : ℕ) : volume (f '' T i) = ∫⁻ x in T i, ENNReal.ofReal |(d x).det| := by
    simpa only [lintegral_one, Measure.restrict_apply_univ, mul_one] using
      (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hTm i)
        (fun x hx => (hf x (hsub i hx)).hasFDerivAt.hasFDerivWithinAt) (hinj i)
        (fun _ => (1 : ℝ≥0∞)))
  calc
    (∫⁻ y : ℂ, planeFiberCount f S y) =
        ∫⁻ y : ℂ, ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      apply lintegral_congr
      exact planeFiberCount_eq_tsum f S T hdis hcover hinj
    _ = ∑' i, ∫⁻ y : ℂ, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
      lintegral_tsum (fun i => (measurable_const.indicator (himage i)).aemeasurable)
    _ = ∑' i, volume (f '' T i) := by
      apply tsum_congr
      intro i
      simp [lintegral_indicator (himage i)]
    _ = ∑' i, ∫⁻ x in T i, ENNReal.ofReal |(d x).det| := by simp only [hpiece]
    _ = ∫⁻ x in S, ENNReal.ofReal |(d x).det| := by
      rw [← hcover, lintegral_iUnion hTm hdis]

theorem planeFiberCount_measurable_regular (f : ℂ → ℂ) (d : ℂ → (ℂ →L[ℝ] ℂ))
    (S : Set ℂ) (hS : MeasurableSet S)
    (hf : ∀ x ∈ S, HasStrictFDerivAt f (d x) x)
    (hd : ∀ x ∈ S, (d x).det ≠ 0) :
    Measurable (planeFiberCount f S) := by
  classical
  obtain ⟨T, hTm, hdis, hcover, hinj⟩ := plane_injective_measurable_partition f S hS
    (fun x hx => plane_injective_open_of_strictFDeriv f x (d x) (hf x hx) (hd x hx))
  have himage (i : ℕ) : MeasurableSet (f '' T i) := by
    apply (hTm i).image_of_continuousOn_injOn _ (hinj i)
    intro x hx
    have hxS : x ∈ S := hcover ▸ Set.mem_iUnion.mpr ⟨i,hx⟩
    exact (hf x hxS).hasFDerivAt.continuousAt.continuousWithinAt
  have heq : planeFiberCount f S =
      fun y => ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
    funext (planeFiberCount_eq_tsum f S T hdis hcover hinj)
  rw [heq]
  exact Measurable.tsum (fun i => measurable_const.indicator (himage i))

theorem plane_area_formula (f : ℂ → ℂ) (d : ℂ → (ℂ →L[ℝ] ℂ))
    (S : Set ℂ) (hS : MeasurableSet S)
    (hdm : Measurable (fun x => (d x).det))
    (hf : ∀ x ∈ S, HasStrictFDerivAt f (d x) x) :
    (∫⁻ y : ℂ, planeFiberCount f S y) = ∫⁻ x in S, ENNReal.ofReal |(d x).det| := by
  classical
  let C : Set ℂ := {x | x ∈ S ∧ (d x).det = 0}
  let G : Set ℂ := S \ C
  have hCm : MeasurableSet C := hS.inter (hdm (measurableSet_singleton 0))
  have hGm : MeasurableSet G := hS.diff hCm
  have hCnull : volume (f '' C) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (hf x hx.1).hasFDerivAt.hasFDerivWithinAt) (fun x hx => hx.2)
  have hcount : (fun y => planeFiberCount f S y) =ᵐ[volume]
      (fun y => planeFiberCount f G y) := by
    filter_upwards [compl_mem_ae_iff.mpr hCnull] with y hy
    apply congrArg (fun A : Set ℂ => (A.encard : ℝ≥0∞))
    ext x
    constructor
    · rintro ⟨hx,heq⟩
      exact ⟨⟨hx,fun hxC => hy ⟨x,hxC,heq⟩⟩,heq⟩
    · rintro ⟨hx,heq⟩
      exact ⟨hx.1,heq⟩
  have hzero : (∫⁻ x in C, ENNReal.ofReal |(d x).det|) = 0 := by
    apply setLIntegral_eq_zero hCm
    intro x hx
    simp [hx.2]
  rw [lintegral_congr_ae hcount, plane_area_formula_regular f d G hGm
    (fun x hx => hf x hx.1) (fun x hx hdx => hx.2 ⟨hx.1,hdx⟩)]
  have hsplit : G ∪ C = S := Set.sdiff_union_of_subset (fun x hx => hx.1)
  rw [← hsplit, lintegral_union hCm Set.disjoint_sdiff_left, hzero, add_zero]

theorem planeFiberCount_aemeasurable (f : ℂ → ℂ) (d : ℂ → (ℂ →L[ℝ] ℂ))
    (S : Set ℂ) (hS : MeasurableSet S)
    (hdm : Measurable (fun x => (d x).det))
    (hf : ∀ x ∈ S, HasStrictFDerivAt f (d x) x) :
    AEMeasurable (planeFiberCount f S) volume := by
  classical
  let C : Set ℂ := {x | x ∈ S ∧ (d x).det = 0}
  let G : Set ℂ := S \ C
  have hCm : MeasurableSet C := hS.inter (hdm (measurableSet_singleton 0))
  have hnull : volume (f '' C) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (hf x hx.1).hasFDerivAt.hasFDerivWithinAt) (fun x hx => hx.2)
  have hm := planeFiberCount_measurable_regular f d G (hS.diff hCm)
    (fun x hx => hf x hx.1) (fun x hx hdx => hx.2 ⟨hx.1,hdx⟩)
  apply hm.aemeasurable.congr
  filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
  apply congrArg (fun A : Set ℂ => (A.encard : ℝ≥0∞))
  ext x
  constructor
  · rintro ⟨hx,hxy⟩
    exact ⟨hx.1,hxy⟩
  · rintro ⟨hx,hxy⟩
    exact ⟨⟨hx,fun hxC => hy ⟨x,hxC,hxy⟩⟩,hxy⟩

end EHP
