import Lib.General.Geometry.GeometricPoints
import Lib.Shimura.ThetaGroup
import New.Derivatives.Vacuum.CubicalFibreEvaluation

/-!
# The reduced theta action on an integral division fibre

An integral division label defines a point of the geometric special fibre. Evaluation of
the reduced tensor power of the original section at that point is the corresponding power
of its residue coefficient. Lifts of translations on this power act on its actual global
sections.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField New New.Space
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    (σ : K →+* ℂ) (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (p : ℕ) [Fact p.Prime] [PadicPlace p]

local notation "κ[" q "]" => IsLocalRing.ResidueField (embValRing (p := q))
local notation "κ" => IsLocalRing.ResidueField (embValRing (p := p))

/-- The closed point of the valuation ring lies over this point of the coefficient ring. -/
abbrev residueBase := specMap (IsLocalRing.residue (embValRing (p := p))) ≫ integralBase σ p

/-- Base change of the integral abelian scheme at the chosen finite place. -/
abbrev specialFibre := (Over.pullback (residueBase σ p)).obj M.group

/-- The projection of the special fibre to the integral scheme. -/
abbrev fibreMap : (specialFibre σ M p).left ⟶ M.X :=
  pullback.fst M.group.hom (residueBase σ p)

/-- The line on which the reduced theta group acts. -/
abbrev fibrePower (N : ℕ) := (M.line.pull (fibreMap σ M p)).pow N

variable {σ M p} {F : (InfinitePlace E × Unit → ℂ) → ℂ} {S : M.chart → PointFn M.X}
    {D : M.TorsionCharts σ F S} {N : ℕ}

/-- The reduction of the integral division lift as a section of the actual special fibre. -/
def TorsionCharts.DivisionPoint.reduction (t : D.DivisionPoint p N) :
    𝟙_ (Over (Spec (CommRingCat.of κ))) ⟶ specialFibre σ M p := by
  have hx : t.lift ≫ M.group.hom = integralBase σ p := by
    calc t.lift ≫ M.group.hom = t.lift ≫ M.multiple N ≫ M.group.hom := by rw [(N • 𝟙 M.group).w]
      _ = _ := by
        rw [← Category.assoc, t.killed, Category.assoc, (0 : Over.mk (𝟙 _) ⟶ M.group).w]
        exact Category.comp_id _
  exact Over.homMk (pullback.lift (specMap (IsLocalRing.residue embValRing) ≫ t.lift) (𝟙 _)
    (by simp [residueBase, hx])) (by simp [specialFibre])

theorem TorsionCharts.DivisionPoint.reduction_fibreMap (t : D.DivisionPoint p N) :
    t.reduction.left ≫ fibreMap σ M p = specMap (IsLocalRing.residue embValRing) ≫ t.lift := by
  simp [TorsionCharts.DivisionPoint.reduction, fibreMap]

/-- Product of the pulled-back chart sections, extended by zero away from each chart. -/
def productOfPullbacks {k : Type} [CommRing k] {A : Over (Spec (CommRingCat.of k))}
    {X : Scheme} {I : Type} (T : New.LineBundle X I) {N : ℕ} (f : Fin N → (A.left ⟶ X))
    {S : I → PointFn X} (hS : T.IsSection S) :
    (New.LineBundle.pi fun b ↦ T.pull (f b)).H0 k := by
  classical
  let L := New.LineBundle.pi fun b ↦ T.pull (f b)
  let s (i : Fin N → I) (B : CommRingCat) (x : Spec B ⟶ A.left) : B :=
    if LandsIn x (L.opens i) then ∏ a, S (i a) B (x ≫ f a) else 0
  have val {i : Fin N → I} {B : CommRingCat} {x : Spec B ⟶ A.left}
      (hx : LandsIn x (L.opens i)) : s i B x = ∏ a, S (i a) B (x ≫ f a) := ite_eq_left hx
  refine ⟨s, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro i A B φ x hx
    change LandsIn x (L.opens i) at hx
    rw [val hx, val (hx.comp _), map_prod]
    apply Finset.prod_congr rfl
    intro a _
    rw [Category.assoc]
    exact hS.1 (i a) φ (x ≫ f a) ((landsIn_iInf _).mp hx a)
  · intro i j A x hi hj
    change LandsIn x (L.opens i) at hi
    change LandsIn x (L.opens j) at hj
    rw [val hi, val hj]
    simp only [L, New.LineBundle.pi_transition, Finset.prod_apply,
      New.LineBundle.pull_transition, New.PointFn.pull] at *
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ ↦ hS.2 _ _ _ _ ((landsIn_iInf _).mp hi a) ((landsIn_iInf _).mp hj a)
  · intro i A x hx
    exact ite_eq_right hx

/-- Reduce the tensor power of the section on the special fibre, extending each chart
coefficient by zero off its chart as required by the definition of global sections. -/
def reducedPowerSection (hS : M.line.IsSection S) :
    (fibrePower σ M p N).H0 κ :=
  productOfPullbacks M.line (fun _ ↦ fibreMap σ M p) hS

theorem TorsionCharts.DivisionPoint.reducedPowerSection_value (t : D.DivisionPoint p N)
    (hS : M.line.IsSection S) :
    (reducedPowerSection (σ := σ) (p := p) (N := N) hS).val (fun _ ↦ t.chart) (CommRingCat.of κ)
      t.reduction.left = t.value ^ N := by
  classical
  have hland : LandsIn t.reduction.left ((fibrePower σ M p N).opens (fun _ ↦ t.chart)) := by
    apply (landsIn_iInf _).mpr
    intro a
    apply landsIn_preimage.mpr
    rw [t.reduction_fibreMap]
    exact t.lands.comp _
  change LandsIn t.reduction.left (⨅ _ : Fin N, (fibreMap σ M p) ⁻¹ᵁ M.line.opens t.chart) at hland
  have hred := hS.1 t.chart (CommRingCat.ofHom (IsLocalRing.residue embValRing)) t.lift t.lands
  simp [reducedPowerSection, productOfPullbacks, hland, t.reduction_fibreMap, hred, TorsionCharts.DivisionPoint.value]

/-- A nonzero value of the original section on the special fibre gives a nonzero section
of every tensor power. The point can be anywhere on the fibre. -/
theorem reducedPowerSection_ne_zero (hS : M.line.IsSection S)
    {x : Spec (CommRingCat.of κ) ⟶ (specialFibre σ M p).left} {i : M.chart}
    (hi : LandsIn (x ≫ fibreMap σ M p) (M.line.opens i))
    (hval : S i _ (x ≫ fibreMap σ M p) ≠ 0) :
    reducedPowerSection (σ := σ) (p := p) (N := N) hS ≠ 0 := by
  have hland : LandsIn x ((fibrePower σ M p N).opens (fun _ ↦ i)) :=
    (landsIn_iInf _).mpr fun _ ↦ landsIn_preimage.mpr hi
  change LandsIn x (⨅ _ : Fin N, (fibreMap σ M p) ⁻¹ᵁ M.line.opens i) at hland
  intro hzero
  have h := congrArg (fun t : (fibrePower σ M p N).H0 κ ↦ t.val (fun _ ↦ i) _ x) hzero
  exact pow_ne_zero N hval (by simpa [reducedPowerSection, productOfPullbacks, hland] using h)

/-- Evaluation of a reduced global section at the zero section in the indicated chart. -/
def originEvaluation (i : Fin N → M.chart) : (fibrePower σ M p N).H0 κ →ₗ[κ] κ where
  toFun s := s.val i _ (0 : 𝟙_ _ ⟶ specialFibre σ M p).left
  map_add' _ _ := rfl
  map_smul' c s := by
    rw [Variety.H0_smul, (0 : 𝟙_ _ ⟶ specialFibre σ M p).w]
    simp [Over.tensorUnit_hom]

/-- A native Schrödinger action on the space of global sections of the reduced tensor
power. A lift is an isomorphism of the line above translation by the specified division
point. The formula in coordinates describes the whole representation, independently of
the vacuum section or the functional at zero. -/
structure TorsionCharts.ReducedThetaStructure (D : M.TorsionCharts σ F S) (p N : ℕ)
    [Fact p.Prime] [PadicPlace p] where
  positions : Type
  [positionGroup : AddCommGroup positions]
  [finitePositions : Fintype positions]
  modulations : Type
  [modulationGroup : Group modulations]
  character : positions → modulations →* IsLocalRing.ResidueField (embValRing (p := p))
  distinct : Function.Injective character
  coordinates : (fibrePower σ M p N).H0 κ[p] ≃ₗ[κ[p]] (positions → κ[p])
  label : positions → modulations → Unit → E
  period : ∀ a b, (N : E) • label a b ∈ idealLattice E Unit
  translate : positions → modulations → Module.End κ[p] ((fibrePower σ M p N).H0 κ[p])
  lift : ∀ a b, Variety.IsTranslationLift (fibrePower σ M p N)
    (D.divisionPoint p (label a b) (period a b)).reduction (translate a b)
  action : ∀ a b s x, coordinates (translate a b s) x =
    coordinates s (x + a) * character x b

attribute [instance] TorsionCharts.ReducedThetaStructure.positionGroup
  TorsionCharts.ReducedThetaStructure.finitePositions TorsionCharts.ReducedThetaStructure.modulationGroup

/-- Evaluation on the translated origin chart reads any section at the
division point, up to the unit of the translation frame. -/
theorem TorsionCharts.DivisionPoint.eval_translation_section (t : D.DivisionPoint p N)
    {T : Module.End κ ((fibrePower σ M p N).H0 κ)}
    (hT : Variety.IsTranslationLift (fibrePower σ M p N) t.reduction T)
    {i : Fin N → M.chart} (hi : LandsIn (0 : 𝟙_ _ ⟶ specialFibre σ M p).left ((fibrePower σ M p N).opens i)) :
    ∃ u : κˣ, ∀ s : (fibrePower σ M p N).H0 κ,
      originEvaluation i (T s) = (u : κ) * s.val (fun _ ↦ t.chart) (.of κ) t.reduction.left := by
  let o : 𝟙_ _ ⟶ specialFibre σ M p := 0
  have htr : o.left ≫ (New.translation t.reduction).left = t.reduction.left := by
    change (o ≫ New.translation t.reduction).left = _
    simp [o, comp_add]
  have hj : LandsIn (o.left ≫ (New.translation t.reduction).left)
      ((fibrePower σ M p N).opens (fun _ ↦ t.chart)) := by
    rw [htr]
    refine (landsIn_iInf _).mpr fun _ ↦ landsIn_preimage.mpr ?_
    rw [t.reduction_fibreMap]
    exact t.lands.comp _
  obtain ⟨u, hu, heq⟩ := hT
  have hu' := hu.2 (i, fun _ ↦ t.chart) (CommRingCat.of κ) o.left
    (landsIn_inf.mpr ⟨hi, landsIn_preimage.mpr hj⟩)
  refine ⟨hu'.unit, fun s ↦ ?_⟩
  change (T s).val i (CommRingCat.of κ) o.left = _
  rw [heq _ i _ _ _ hi hj, htr, hu'.unit_spec]

/-- On an actual translation lift the evaluation at zero of the translated power is a
unit times the power of the reduced section coefficient at its labelled division point. -/
theorem TorsionCharts.DivisionPoint.eval_translation (t : D.DivisionPoint p N)
    (hS : M.line.IsSection S) {T : Module.End κ ((fibrePower σ M p N).H0 κ)}
    (hT : Variety.IsTranslationLift (fibrePower σ M p N) t.reduction T)
    {i : Fin N → M.chart} (hi : LandsIn (0 : 𝟙_ _ ⟶ specialFibre σ M p).left ((fibrePower σ M p N).opens i)) :
    ∃ u : κˣ, originEvaluation i (T (reducedPowerSection hS)) = (u : κ) * t.value ^ N := by
  obtain ⟨u, hu⟩ := t.eval_translation_section hT hi
  exact ⟨u, (hu _).trans (congrArg ((u : κ) * ·) (t.reducedPowerSection_value hS))⟩

/-- Construct the finite-reading residue action from translation lifts on the actual
special fibre. The nonzero evaluation at the origin can use any section of the power.
The original section only needs a nonzero value somewhere on the special fibre. -/
def TorsionCharts.ReducedThetaStructure.residueAction (A : D.ReducedThetaStructure p N)
    (hS : M.line.IsSection S) (primitive : ∃ (x : Spec (CommRingCat.of κ) ⟶ (specialFibre σ M p).left) (i : M.chart),
      LandsIn (x ≫ fibreMap σ M p) (M.line.opens i) ∧ S i _ (x ≫ fibreMap σ M p) ≠ 0)
    (generated : ∃ i, LandsIn (0 : 𝟙_ _ ⟶ specialFibre σ M p).left ((fibrePower σ M p N).opens i) ∧
      ∃ s : (fibrePower σ M p N).H0 κ, s.val i _ (0 : 𝟙_ _ ⟶ specialFibre σ M p).left ≠ 0) :
    D.ResidueAction p N := by
  classical
  let i := generated.choose
  have hi := generated.choose_spec.1
  let f := (originEvaluation (σ := σ) (M := M) (p := p) i).comp A.coordinates.symm.toLinearMap
  let e (x : A.positions) := f (Pi.single x 1)
  have eval (v : A.positions → κ) : ∑ x, e x * v x = f v := by
    have h : ∑ x : A.positions, v x • (Pi.single x 1 : A.positions → κ) = v := by
      ext y
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    conv_rhs => rw [← h, map_sum]
    simp [e, mul_comm]
  have hs : reducedPowerSection (σ := σ) (M := M) (p := p) (N := N) hS ≠ 0 := by
    obtain ⟨x, j, hj, hx⟩ := primitive
    exact reducedPowerSection_ne_zero hS hj hx
  refine
    { positions := A.positions
      modulations := A.modulations
      character := A.character
      distinct := A.distinct
      sectionVector := A.coordinates (reducedPowerSection hS)
      section_ne := fun h ↦ hs (A.coordinates.injective (h.trans A.coordinates.map_zero.symm))
      atOrigin := e
      atOrigin_ne := ?_
      label := A.label
      period := A.period
      action := ?_ }
  · intro he
    obtain ⟨s, hs⟩ := generated.choose_spec.2
    apply hs
    have h := eval (A.coordinates s)
    simpa [he, f, i, originEvaluation] using h.symm
  · intro a b
    let t := D.divisionPoint p (A.label a b) (A.period a b)
    obtain ⟨u, hu⟩ := t.eval_translation hS (A.lift a b) hi
    refine ⟨u, ?_⟩
    have h := eval (A.coordinates (A.translate a b (reducedPowerSection hS)))
    simp only [A.action, ← mul_assoc, f, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h
    exact h.trans hu

section Generation

open CategoryTheory.CartesianMonoidalCategory New.Variety

variable {k : Type} [Field k] [IsAlgClosed k] {A : Over (Spec (CommRingCat.of k))} [IsAbelianScheme A]
    {I : Type} (L : New.LineBundle A.left I) {s : I → PointFn A.left}

lemma exists_opposite_nonzero (hs : L.IsSection s) {m : ℕ} (hm : m ≠ 0)
    {x : Spec (CommRingCat.of k) ⟶ A.left} {i : I} (hi : LandsIn x (L.opens i)) (hv : s i _ x ≠ 0) :
    ∃ a : 𝟙_ _ ⟶ A, LandsIn a.left (L.opens i) ∧ s i _ a.left ≠ 0 ∧
      LandsIn (-(m • a)).left (L.opens i) ∧ s i _ (-(m • a)).left ≠ 0 := by
  obtain ⟨r, hr⟩ := (hs.1 i).exists_ofSection
  let U := A.left.basicOpen r
  have hU : LandsIn x U := (PointFn.landsIn_basicOpen hi r).mpr (by rwa [hr _ _ hi, isUnit_iff_ne_zero])
  have hU' : (U : Set A.left).Nonempty := ⟨_, landsIn_iff_mem.mp hU⟩
  let g := (m • 𝟙 A) ≫ (-𝟙 A)
  have : IsIso (-𝟙 A) := ⟨-𝟙 A, by simp [AddGrpObj.comp_neg], by simp [AddGrpObj.comp_neg]⟩
  have : Surjective (m • 𝟙 A).left := IsAbelianScheme.nsmul_surjective m hm
  have hsur : Function.Surjective g.left := (show Surjective ((m • 𝟙 A).left ≫ (-𝟙 A).left) by infer_instance).1
  have hne := nonempty_preirreducible_inter U.isOpen (g.left ⁻¹ᵁ U).isOpen hU' (hU'.preimage hsur)
  obtain ⟨a, ha⟩ := exists_point_mem A ((U ⊓ (g.left ⁻¹ᵁ U)).isOpen.isLocallyClosed) hne
  have hal : LandsIn a.left (U ⊓ (g.left ⁻¹ᵁ U)) :=
    landsIn_iff_mem.mpr (by simpa [Subsingleton.elim (IsLocalRing.closedPoint k) (default : Spec (CommRingCat.of k))] using ha)
  have hag : a ≫ g = -(m • a) := by simp [g, comp_nsmul, AddGrpObj.comp_neg]
  have hgood (t : Spec (CommRingCat.of k) ⟶ A.left) (ht : LandsIn t U) :
      LandsIn t (L.opens i) ∧ s i _ t ≠ 0 := by
    have hti := ht.mono (A.left.basicOpen_le r)
    exact ⟨hti, by simpa [hr _ _ hti] using (PointFn.landsIn_basicOpen hti r).mp ht⟩
  obtain ⟨ha₁, ha₂⟩ := landsIn_inf.mp hal
  have ha₂' := landsIn_preimage.mp ha₂
  change LandsIn (a ≫ g).left U at ha₂'
  rw [hag] at ha₂'
  exact ⟨a, (hgood _ ha₁).1, (hgood _ ha₁).2, hgood _ ha₂'⟩

end Generation

section LocalGeneration

open CategoryTheory.CartesianMonoidalCategory New.Variety

variable {R : Type} [CommRing R] [IsLocalRing R] {A : Over (Spec (CommRingCat.of R))} [IsAbelianScheme A]
    {I : Type} (L : New.LineBundle A.left I) {s : I → PointFn A.left}

/-- The negative multiple and the repeated positive translate give the class
of the corresponding tensor power over a local base. -/
lemma balanced_translate_class (hc : L.picClass.ParallelogramLaw)
    (a : 𝟙_ _ ⟶ A) (m : ℕ) :
    L.picClass.atPoint (New.translation (-(m • a))) + m • L.picClass.atPoint (New.translation a) =
      (m + 1) • L.picClass := by
  let c := L.picClass
  change c.ParallelogramLaw at hc
  let t := toUnit A ≫ a
  have ht : c.atPoint t = 0 := atPoint_toUnit_comp_eq_zero a
  have hid : c.atPoint (𝟙 A) = c := by simp [Pic.atPoint]
  have htr (n : ℕ) : New.translation (-(n • a)) = 𝟙 A - n • t := by
    simp [New.translation, t, AddGrpObj.comp_neg, comp_nsmul, sub_eq_add_neg]
  change c.atPoint _ + m • c.atPoint (𝟙 A + t) = (m + 1) • c
  rw [htr]
  induction m using Nat.twoStepInduction with
  | zero => simp [hid]
  | one =>
    simpa [ht, hid, add_comm] using hc (𝟙 A) t
  | more n ih ih' =>
    have step := hc (𝟙 A - (n + 1) • t) t
    have hplus : (𝟙 A - (n + 1) • t) + t = 𝟙 A - n • t := by simp [succ_nsmul, sub_eq_add_neg, add_assoc]
    have hminus : (𝟙 A - (n + 1) • t) - t = 𝟙 A - (n + 2) • t := by rw [← sub_add_eq_sub_sub, ← succ_nsmul]
    simp only [hplus, hminus, atPoint_zero, ht, smul_zero, add_zero] at step
    linear_combination (norm := module) step - ih + 2 • ih'

/-- Balanced integral translates give a generator at any section of the local group. -/
theorem exists_pointUnit_of_opposite (o : 𝟙_ _ ⟶ A) (hc : L.picClass.ParallelogramLaw) (hs : L.IsSection s)
    {m : ℕ} (a : 𝟙_ _ ⟶ A) {i : I} (ha : LandsIn (a + o).left (L.opens i)) (hsa : IsUnit (s i _ (a + o).left))
    (hma : LandsIn (-(m • a) + o).left (L.opens i)) (hsma : IsUnit (s i _ (-(m • a) + o).left)) :
    ∃ j, LandsIn o.left ((L.pow (m + 1)).opens j) ∧
      ∃ t : (L.pow (m + 1)).H0 R, IsUnit (t.val j _ o.left) := by
  classical
  let points : Fin (m + 1) → (𝟙_ _ ⟶ A) := Fin.cons (-(m • a)) (fun _ ↦ a)
  let maps (b : Fin (m + 1)) := (New.translation (points b)).left
  let L' := New.LineBundle.pi fun b ↦ L.pull (maps b)
  have hcls : (L.pow (m + 1)).picClass = L'.picClass.pull (𝟙 A.left) := by
    simpa [L', maps, points, Fin.sum_univ_succ, Pic.atPoint] using (balanced_translate_class L hc a m).symm
  obtain ⟨Φ, u, hu, hΦ⟩ := exists_isSectionLift (𝟙 A) hcls
  let v := productOfPullbacks (A := A) L maps hs
  have htrans (b : Fin (m + 1)) : o.left ≫ maps b = (points b + o).left := by
    change (o ≫ New.translation (points b)).left = _
    simp [New.translation, comp_add, add_comm]
  have hp (b : Fin (m + 1)) : LandsIn (points b + o).left (L.opens i) ∧ IsUnit (s i _ (points b + o).left) := by
    refine Fin.cases ?_ (fun _ ↦ ?_) b
    · simpa [points] using And.intro hma hsma
    · simpa [points] using And.intro ha hsa
  have hl : LandsIn o.left (L'.opens (fun _ ↦ i)) :=
    (landsIn_iInf _).mpr fun b ↦ landsIn_preimage.mpr (htrans b ▸ (hp b).1)
  have hv' : IsUnit (v.val (fun _ ↦ i) (CommRingCat.of R) o.left) := by
    dsimp only [v, productOfPullbacks]
    rw [ite_eq_left hl]
    exact IsUnit.prod_iff.mpr fun b _ ↦ htrans b ▸ (hp b).2
  obtain ⟨j, hj⟩ := (L.pow (m + 1)).exists_landsIn o.left
  refine ⟨j, hj, Φ v, ?_⟩
  have hl' : LandsIn (o.left ≫ 𝟙 A.left) (L'.opens (fun _ ↦ i)) := by simpa using hl
  have hunit := hu.2 (j, fun _ ↦ i) _ o.left (landsIn_inf.mpr ⟨hj, landsIn_preimage.mpr hl'⟩)
  rw [hΦ v j _ _ _ hj hl']
  exact hunit.mul (by simpa using hv')

/-- Opposite integral translates whose section values are units generate the indicated
power at the origin over the local base. -/
theorem exists_originUnit_of_opposite (hc : L.picClass.ParallelogramLaw) (hs : L.IsSection s)
    {m : ℕ} (a : 𝟙_ _ ⟶ A) {i : I} (ha : LandsIn a.left (L.opens i)) (hsa : IsUnit (s i _ a.left))
    (hma : LandsIn (-(m • a)).left (L.opens i)) (hsma : IsUnit (s i _ (-(m • a)).left)) :
    ∃ j, LandsIn (0 : 𝟙_ _ ⟶ A).left ((L.pow (m + 1)).opens j) ∧
      ∃ t : (L.pow (m + 1)).H0 R, IsUnit (t.val j _ (0 : 𝟙_ _ ⟶ A).left) := by
  exact exists_pointUnit_of_opposite L 0 hc hs a (by simpa using ha) (by simpa using hsa)
    (by simpa using hma) (by simpa using hsma)

end LocalGeneration

section Generation

open CategoryTheory.CartesianMonoidalCategory New.Variety

variable {k : Type} [Field k] [IsAlgClosed k] {A : Over (Spec (CommRingCat.of k))} [IsAbelianScheme A]
    {I : Type} (L : New.LineBundle A.left I) {s : I → PointFn A.left}

/-- Opposite translates of a fixed point both meet the nonvanishing locus of an
effective section. The two translating vectors have weighted sum zero. -/
theorem exists_translated_opposite_nonzero (o : 𝟙_ _ ⟶ A) (hs : L.IsSection s)
    {x : Spec (CommRingCat.of k) ⟶ A.left} {i : I} (hi : LandsIn x (L.opens i)) (hv : s i _ x ≠ 0)
    {m : ℕ} (hm : m ≠ 0) :
    ∃ a : 𝟙_ _ ⟶ A, LandsIn (a + o).left (L.opens i) ∧ s i _ (a + o).left ≠ 0 ∧
      LandsIn (-(m • a) + o).left (L.opens i) ∧ s i _ (-(m • a) + o).left ≠ 0 := by
  classical
  let tr := (New.translation o).left
  let back := x ≫ (New.translation (-o)).left
  have cancel : back ≫ tr = x := by
    have inv : New.translation (-o) ≫ New.translation o = 𝟙 A := by
      simp [New.translation, comp_add, AddGrpObj.comp_neg]
    rw [show back ≫ tr = x ≫ (New.translation (-o) ≫ New.translation o).left by
      simp [back, tr, Category.assoc], inv, Over.id_left, Category.comp_id]
  have hi' : LandsIn back ((L.pull tr).opens i) := landsIn_preimage.mpr (cancel ▸ hi)
  have hv' : (PointFn.pull tr (s i)) _ back ≠ 0 := by simpa only [PointFn.pull, cancel] using hv
  obtain ⟨a, ha, hsa, hma, hsma⟩ := exists_opposite_nonzero (L.pull tr) (hs.pull tr) hm hi' hv'

  have translated (b : 𝟙_ _ ⟶ A) : b.left ≫ tr = (b + o).left := by
    change (b ≫ New.translation o).left = _
    simp [New.translation, comp_add]
  exact ⟨a, translated a ▸ landsIn_preimage.mp ha, translated a ▸ hsa,
    translated _ ▸ landsIn_preimage.mp hma, translated _ ▸ hsma⟩

/-- Every tensor power of degree at least two of an effective parallelogram line
is generated at each geometric point of the abelian variety.
The translated product uses one factor at −m·a and m at a. -/
theorem exists_powerSection_ne_zero_at_point (o : 𝟙_ _ ⟶ A) (hc : L.picClass.ParallelogramLaw) (hs : L.IsSection s)
    {x : Spec (CommRingCat.of k) ⟶ A.left} {i : I} (hi : LandsIn x (L.opens i)) (hv : s i _ x ≠ 0)
    {m : ℕ} (hm : m ≠ 0) :
    ∃ j, LandsIn o.left ((L.pow (m + 1)).opens j) ∧
      ∃ t : (L.pow (m + 1)).H0 k, t.val j _ o.left ≠ 0 := by
  obtain ⟨a, ha, hsa, hma, hsma⟩ := exists_translated_opposite_nonzero L o hs hi hv hm
  obtain ⟨j, hj, t, ht⟩ := exists_pointUnit_of_opposite L o hc hs a ha hsa.isUnit hma hsma.isUnit
  exact ⟨j, hj, t, ht.ne_zero⟩

/-- If a section of a line obeying the Picard parallelogram law is nonzero somewhere
on an abelian variety, every tensor power of degree at least two is generated at zero.
The translated product uses one factor at −m·a and m at a. -/
theorem exists_powerSection_ne_zero_at_origin (hc : L.picClass.ParallelogramLaw) (hs : L.IsSection s)
    {x : Spec (CommRingCat.of k) ⟶ A.left} {i : I} (hi : LandsIn x (L.opens i)) (hv : s i _ x ≠ 0)
    {m : ℕ} (hm : m ≠ 0) :
    ∃ j, LandsIn (0 : 𝟙_ _ ⟶ A).left ((L.pow (m + 1)).opens j) ∧
      ∃ t : (L.pow (m + 1)).H0 k, t.val j _ (0 : 𝟙_ _ ⟶ A).left ≠ 0 :=
  exists_powerSection_ne_zero_at_point L 0 hc hs hi hv hm

private theorem exists_nonzero_geometric_value (v : L.H0 k) (hv : v ≠ 0) :
    ∃ (a : 𝟙_ _ ⟶ A) (i : I), LandsIn a.left (L.opens i) ∧ v.val i _ a.left ≠ 0 := by
  by_contra! h
  apply hv
  apply H0_ext
  intro i hreg _ R x hx
  obtain ⟨r, hr⟩ := hreg.exists_ofSection
  suffices hz : r = 0 by rw [← hr _ _ hx, hz, map_zero]; rfl
  by_contra hne
  have hopen : (A.left.basicOpen r : Set A.left).Nonempty := by
    simpa [Set.nonempty_iff_ne_empty] using hne
  obtain ⟨a, ha⟩ := exists_point_mem A (A.left.basicOpen r).isOpen.isLocallyClosed hopen
  have ha' : LandsIn a.left (A.left.basicOpen r) :=
    landsIn_iff_mem.mpr (by simpa [Subsingleton.elim (IsLocalRing.closedPoint k) (default : Spec (CommRingCat.of k))] using ha)
  have hi := ha'.mono (A.left.basicOpen_le r)
  exact ((PointFn.landsIn_basicOpen hi r).mp ha').ne_zero ((hr _ _ hi).trans (h a i hi))

/-- A finite family generates the power on every field-valued point. The
nonvanishing opens obtained at geometric points cover the entire scheme. -/
theorem exists_generators_power_of_parallelogram (par : L.picClass.ParallelogramLaw)
    (s : L.H0 k) (hs : s ≠ 0) {m : ℕ} (hm : m ≠ 0) :
    ∃ (J : Type) (_ : Finite J) (v : J → (Fin (m+1) → I) → PointFn A.left),
      (∀ j, (L.pow (m+1)).IsSection (v j)) ∧
      ∀ i (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ A.left),
        LandsIn t ((L.pow (m+1)).opens i) → ∃ j, v j i _ t ≠ 0 := by
  classical
  let D := L.pow (m+1)
  let Pt := 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A
  obtain ⟨x,i,hx,hv⟩ := exists_nonzero_geometric_value L s hs
  choose j hit sec val using fun y : Pt ↦ exists_powerSection_ne_zero_at_point L y par s.property.1 hx hv hm
  choose r hr using fun y : Pt ↦ ((sec y).property.1.1 (j y)).exists_ofSection
  let U (y : Pt) := A.left.basicOpen (r y)
  have atPoint (y : Pt) : LandsIn y.left (U y) := (PointFn.landsIn_basicOpen (hit y) _).mpr
    (by rw [hr _ _ _ (hit y), isUnit_iff_ne_zero]; exact val y)
  have cover (p : A.left) : p ∈ ⨆ y, U y := by
    by_contra miss
    obtain ⟨a, ha⟩ := exists_point_mem A (⨆ y, U y).isOpen.isClosed_compl.isLocallyClosed ⟨p, miss⟩
    exact ha (TopologicalSpace.Opens.mem_iSup.mpr ⟨a, by
      simpa only [Subsingleton.elim (default : Spec (CommRingCat.of k)) (IsLocalRing.closedPoint k)] using
        landsIn_iff_mem.mp (atPoint a)⟩)
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover (fun y ↦ (U y : Set A.left)) (fun y ↦ (U y).isOpen)
    (fun p _ ↦ Set.mem_iUnion.mpr (TopologicalSpace.Opens.mem_iSup.mp (cover p)))
  have cov : TopologicalSpace.IsOpenCover (fun y : J ↦ U y.val) := top_unique fun p _ ↦ by
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hJ (Set.mem_univ p))
    obtain ⟨hyJ, hpy⟩ := Set.mem_iUnion.mp hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y,hyJ⟩, hpy⟩
  refine ⟨J, inferInstance, fun y ↦ (sec y.val).val, fun y ↦ (sec y.val).property.1, ?_⟩
  intro a K _ t ht
  obtain ⟨y, hy⟩ := exists_landsIn_of_isOpenCover cov t
  have hj := hy.mono (A.left.basicOpen_le (r y.val))
  have nz := ((PointFn.landsIn_basicOpen hj (r y.val)).mp hy).ne_zero
  rw [hr _ _ _ hj, (sec y.val).property.1.2 _ _ _ _ hj ht] at nz
  exact ⟨y, right_ne_zero_of_mul nz⟩

end Generation

/-- The parallelogram law of the physical line is stable under arbitrary base change. -/
theorem parallelogram_baseChange {B B' : Scheme} (b : B' ⟶ B)
    {G : Over B} [IsAbelianScheme G] {I : Type} (L : New.LineBundle G.left I)
    (hL : Pic.ParallelogramLaw (A := G) L.picClass) :
    Pic.ParallelogramLaw (A := (Over.pullback b).obj G)
      (L.pull (pullback.fst G.hom b)).picClass := by
  have h := Variety.isGroupBaseChange_counit (O := ℤ) (A := G) b
  change Pic.ParallelogramLaw (A := (Over.pullback b).obj G)
    (L.pull ((Over.mapPullbackAdj b).counit.app G).left).picClass
  simp [Pic.ParallelogramLaw, ↓h.atPoint_picClass_pull, hL _]

/-- The actual geometric residue field is algebraically closed since the valuation ring
lies in the algebraically closed field of complex numbers. -/
private theorem residueField_isAlgClosed : IsAlgClosed κ :=
  ((New.Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ).of_surjective
    (IsLocalRing.residue_surjective (R := embValRing (p := p)))).isAlgClosed

/-- Nonzero degree-one reduction supplies a nonvanishing point of the original section
and generation of the chosen tensor power at the origin on this fibre. -/
theorem fibre_tests_of_nonzero_reduction
    (hS : M.line.IsSection S) (hc : Pic.ParallelogramLaw (A := M.group) M.line.picClass) (hN : 2 ≤ N)
    (hv : reducedPowerSection (σ := σ) (M := M) (p := p) (N := 1) hS ≠ 0) :
    (∃ (x : Spec (CommRingCat.of κ) ⟶ (specialFibre σ M p).left) (i : M.chart),
      LandsIn (x ≫ fibreMap σ M p) (M.line.opens i) ∧ S i _ (x ≫ fibreMap σ M p) ≠ 0) ∧
    ∃ i, LandsIn (0 : 𝟙_ _ ⟶ specialFibre σ M p).left ((fibrePower σ M p N).opens i) ∧
      ∃ w : (fibrePower σ M p N).H0 κ, w.val i _ (0 : 𝟙_ _ ⟶ specialFibre σ M p).left ≠ 0 := by
  let : IsAlgClosed κ := residueField_isAlgClosed
  obtain ⟨a, j, hj, hval⟩ := exists_nonzero_geometric_value (fibrePower σ M p 1) _ hv
  have hi := (landsIn_iInf _).mp hj (0 : Fin 1)
  have hne : S (j 0) _ (a.left ≫ fibreMap σ M p) ≠ 0 := by
    classical
    change (if LandsIn a.left ((fibrePower σ M p 1).opens j) then
      ∏ b : Fin 1, S (j b) _ (a.left ≫ fibreMap σ M p) else 0) ≠ 0 at hval
    simpa only [ite_eq_left hj, Fin.prod_univ_one] using hval
  refine ⟨⟨a.left, j 0, hi, hne⟩, ?_⟩
  have hpar := parallelogram_baseChange (residueBase σ p) M.line hc
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  exact exists_powerSection_ne_zero_at_origin (A := specialFibre σ M p) (M.line.pull (fibreMap σ M p)) hpar (hS.pull _) hi hne (by omega : m ≠ 0)

/-- A nonzero reduction in degree one suffices for the local residue action at every
division order at least two. The generation test at the origin follows from the original
integral line's parallelogram law, pulled back to the special fibre. -/
def TorsionCharts.ReducedThetaStructure.ofNonzeroReduction (A : D.ReducedThetaStructure p N)
    (hS : M.line.IsSection S) (hc : Pic.ParallelogramLaw (A := M.group) M.line.picClass) (hN : 2 ≤ N)
    (hv : reducedPowerSection (σ := σ) (M := M) (p := p) (N := 1) hS ≠ 0) :
    D.ResidueAction p N := by
  have tests := fibre_tests_of_nonzero_reduction hS hc hN hv
  exact A.residueAction hS tests.1 tests.2

/-- The rational division label reduces to torsion of the same bounded order. -/
theorem TorsionCharts.DivisionPoint.nsmul_reduction (t : D.DivisionPoint p N) :
    N • t.reduction = 0 := by
  let b := residueBase σ p
  let h := Variety.isGroupBaseChange_counit (O := ℤ) (A := M.group) b
  apply h.pointEquiv.injective
  rw [map_nsmul, map_zero]
  have hm : h.pointEquiv t.reduction ≫ (N • 𝟙 M.group) = N • h.pointEquiv t.reduction := by
    rw [comp_nsmul, Category.comp_id]
  rw [← hm]
  apply Over.OverMorphism.ext
  change (t.reduction.left ≫ fibreMap σ M p) ≫ M.multiple N =
    ((0 : (Over.map b).obj (𝟙_ _) ⟶ M.group)).left
  rw [t.reduction_fibreMap, Category.assoc, t.killed]
  change _ = b ≫ M.origin
  simp [b, residueBase]

/-- Translation by a reduced division point lifts to sections of the actual tensor power.
The pairing with that point is killed by its division order. -/
theorem TorsionCharts.DivisionPoint.exists_translationLift (t : D.DivisionPoint p N)
    (hc : Pic.ParallelogramLaw (A := M.group) M.line.picClass) :
    ∃ T : Module.End κ ((fibrePower σ M p N).H0 κ),
      Variety.IsTranslationLift (fibrePower σ M p N) t.reduction T := by
  have h := parallelogram_baseChange (residueBase σ p) M.line hc
  apply (Variety.exists_isTranslationLift_iff (A := specialFibre σ M p)
    (L := fibrePower σ M p N) (z := t.reduction)).2
  simp [fibrePower, h.nsmul_pairing_eq_pairing_nsmul, ← comp_nsmul, t.nsmul_reduction, Pic.pairing.eq_1]

open Module in
/-- Translation operators with distinct commutator characters give a basis of
the endomorphism algebra as soon as their count meets the square of the rank. -/
theorem exists_operatorBasis_of_commutator {k V I J : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] [Fintype I] (T : I → V ≃ₗ[k] V) (U : J → V ≃ₗ[k] V)
    (c : I → J → k) (hc : Function.Injective c)
    (comm : ∀ i j v, T i (U j v) = c i j • U j (T i v))
    (size : finrank k V ^ 2 ≤ Fintype.card I) {v : V} (hv : v ≠ 0) :
    ∃ B : Basis I k (End k V), ∀ i, B i = (T i).toLinearMap := by
  classical
  let conj (j : J) : End k (End k V) :=
    .mulLeftRight k ((U j).symm.toLinearMap, (U j).toLinearMap)
  have heig (i : I) : (T i).toLinearMap ∈ ⨅ j, (conj j).eigenspace (c i j) := by
    simp only [Submodule.mem_iInf, End.mem_eigenspace_iff]
    intro j
    ext x
    change (U j).symm (T i (U j x)) = c i j • T i x
    rw [comm, map_smul, LinearEquiv.symm_apply_apply]
  have hne (i : I) : (T i).toLinearMap ≠ 0 := by
    intro h
    exact hv ((T i).map_eq_zero_iff.mp (LinearMap.congr_fun h v))
  have hind : iSupIndep fun d : J → k ↦ ⨅ j, (conj j).eigenspace (d j) :=
    iSupIndep.iInf _ fun j ↦ (conj j).eigenspaces_iSupIndep
  have hli := (hind.comp hc).linearIndependent _ heig hne
  have hcard := hli.fintype_card_le_finrank
  let : Nontrivial V := ⟨⟨v, 0, hv⟩⟩
  let : Nonempty I := Fintype.card_pos_iff.mp ((pow_pos (finrank_pos (R := k) (M := V)) 2).trans_le size)
  have hspan := hli.span_eq_top_of_card_eq_finrank (hcard.antisymm (by
    simpa [finrank_linearMap, sq] using size))
  exact ⟨.mk hli hspan.ge, Basis.mk_apply hli hspan.ge⟩

open Module in
/-- Some operator of any endomorphism basis carries the specified nonzero
vector to a vector detected by the given functional. -/
theorem exists_detected_of_operatorBasis {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
    (B : Basis I k (End k V)) {v : V} (hv : v ≠ 0) {e : V →ₗ[k] k} {w : V} (hw : e w ≠ 0) :
    ∃ i, e (B i v) ≠ 0 := by
  by_contra! h
  let eval : End k V →ₗ[k] k :=
    { toFun := fun A ↦ e (A v), map_add' := fun _ _ ↦ map_add e _ _,
      map_smul' := fun _ _ ↦ map_smul e _ _ }
  have hker : Submodule.span k (Set.range B) ≤ LinearMap.ker eval :=
    Submodule.span_le.mpr (Set.forall_mem_range.mpr h)
  rw [B.span_eq] at hker
  obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one k hv
  have hzero := hker (show f.smulRight w ∈ (⊤ : Submodule k (End k V)) from trivial)
  exact hw (by simpa [eval, hf, LinearMap.mem_ker] using hzero)

open Module in
/-- Endomorphisms with distinct commutator characters span the full matrix algebra when
there are at least its dimension many of them. Consequently they carry any nonzero
section to one seen by any nonzero evaluation. -/
theorem exists_detected_translate {k V I J : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] [Fintype I] (T : I → V ≃ₗ[k] V) (U : J → V ≃ₗ[k] V)
    (c : I → J → k) (hc : Function.Injective c)
    (comm : ∀ i j v, T i (U j v) = c i j • U j (T i v))
    (size : finrank k V ^ 2 ≤ Fintype.card I) {v : V} (hv : v ≠ 0)
    {e : V →ₗ[k] k} {w : V} (hw : e w ≠ 0) : ∃ i, e (T i v) ≠ 0 := by
  obtain ⟨B, hB⟩ := exists_operatorBasis_of_commutator T U c hc comm size hv
  obtain ⟨i, hi⟩ := exists_detected_of_operatorBasis B hv hw
  rw [hB] at hi
  exact ⟨i, hi⟩

/-- A perfect commutator pairing on the physical division grid detects a unit reading
of the primitive section. Every operator is obtained by lifting its actual reduced
division point. Only an upper bound on the dimension of the section space is needed. -/
theorem TorsionCharts.exists_unit_ratShift_of_commutator (D : M.TorsionCharts σ F S)
    (hS : M.line.IsSection S) (hc : Pic.ParallelogramLaw (A := M.group) M.line.picClass)
    (hN : 2 ≤ N) (hv : reducedPowerSection (σ := σ) (M := M) (p := p) (N := 1) hS ≠ 0)
    [FiniteDimensional κ ((fibrePower σ M p N).H0 κ)] {I : Type} [Fintype I]
    (grid : I → D.DivisionPoint p N) (χ : I → I → κ) (hχ : Function.Injective χ)
    (comm : ∀ i j (T U : Module.End κ ((fibrePower σ M p N).H0 κ)),
      Variety.IsTranslationLift (fibrePower σ M p N) (grid i).reduction T →
      Variety.IsTranslationLift (fibrePower σ M p N) (grid j).reduction U →
      ∀ v, T (U v) = χ i j • U (T v))
    (size : Module.finrank κ ((fibrePower σ M p N).H0 κ) ^ 2 ≤ Fintype.card I) :
    ∃ γ : Unit → E, (N : E) • γ ∈ idealLattice E Unit ∧ ‖ιₚ (ratShift γ F 0)‖ = 1 := by
  choose T hT using fun j ↦ (grid j).exists_translationLift hc
  let U j := LinearEquiv.ofInjectiveEndo (T j) (hT j).injective
  obtain ⟨hprimitive, i, hi, w, hw⟩ := fibre_tests_of_nonzero_reduction (σ := σ) (p := p) hS hc hN hv
  obtain ⟨x, a, ha, hval⟩ := hprimitive
  have hn := reducedPowerSection_ne_zero (N := N) hS ha hval
  obtain ⟨j, hj⟩ := exists_detected_translate U U χ hχ
    (fun i j ↦ comm i j (T i) (T j) (hT i) (hT j)) size hn
    (e := originEvaluation (p := p) (σ := σ) (M := M) i) (w := w) hw
  obtain ⟨u, hu⟩ := (grid j).eval_translation hS (hT j) hi
  have hres : (grid j).value ≠ 0 := by
    intro hz
    apply hj
    change originEvaluation i ((T j) (reducedPowerSection hS)) = 0
    rw [hu, hz, zero_pow (by omega : N ≠ 0), mul_zero]
  exact ⟨(grid j).label, (grid j).period,
    (grid j).norm_ratShift_eq_one_of_value_ne_zero (by omega) hS hres⟩


open scoped Pointwise

/-- The signed Weil phase as a unit-valued element of the physical valuation ring. -/
def integralRatPhase (x y : Unit → E) : embValRing (p := p) := by
  have hf : IsOfFinOrder (ratPhase x y) := by
    simpa only [ratPhase_eq, stdLattice.selfDualAddChar_apply] using isOfFinOrder_ψf _
  exact ⟨ratPhase x y, ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder hf).norm_eq_one.le⟩

/-- The native Weil commutator reduced at the chosen place. -/
def residueRatPhase (x y : Unit → E) : κ :=
  IsLocalRing.residue embValRing (integralRatPhase x y)

/-- The residue Weil character is multiplicative under addition in its first variable. -/
theorem residueRatPhase_add_left (x x' y : Unit → E) :
    residueRatPhase (p := p) (x + x') y = residueRatPhase x y * residueRatPhase x' y := by
  rw [residueRatPhase, residueRatPhase, residueRatPhase, ← map_mul]
  exact congrArg _ (Subtype.ext (ratPhase_add_left x x' y))

/-- The physical phase is a root of unity and its inverse is integral at the reading. -/
theorem residueRatPhase_ne_zero (x y : Unit → E) : residueRatPhase (p := p) x y ≠ 0 := by
  have hu : integralRatPhase (p := p) x y * integralRatPhase (-x) y = 1 := by
    apply Subtype.ext
    change ratPhase x y * ratPhase (-x) y = 1
    rw [← ratPhase_add_left, add_neg_cancel]
    simp [ratPhase_eq]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 (isUnit_iff_exists_inv.2 ⟨_, hu⟩)

/-- Orthogonality on the physical period lattice survives reduction whenever the grid
cardinality is a unit. Distinct rational division classes have distinct residue characters. -/
theorem residueRatPhase_grid_injective {I : Type} [Fintype I] {y : I → Unit → E}
    (hy : IsRepresentativeSystem y ((N : E)⁻¹ • idealLattice E Unit) (idealLattice E Unit))
    (hN : N ≠ 0) (hc : (Fintype.card I : κ) ≠ 0) :
    Function.Injective fun i j ↦ residueRatPhase (p := p) ((N : E) • y i) (y j) := by
  classical
  have hn : (N : E) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hy' i := (mem_inv_smul_idealLattice hn).1 (hy.mem i)
  intro i i' heq
  by_contra hne
  let x := (N : E) • (y i - y i')
  have hx : x ∈ idealLattice E Unit := by simpa only [x, smul_sub] using sub_mem (hy' i) (hy' i')
  have hx' : x ∉ star (N : E) • idealLattice E Unit := by
    rintro ⟨v, hv, he⟩
    apply hne
    apply hy.eq_of_sub_mem
    rw [star_natCast] at he
    exact smul_right_injective _ hn he ▸ hv
  have hsum : ∑ j, integralRatPhase (p := p) x (y j) = 0 := by
    apply Subtype.ext
    simpa [integralRatPhase] using (sum_ratPhase_inv_smul hy hn hx).trans (ite_eq_right hx')
  have h1 (j : I) : residueRatPhase (p := p) x (y j) = 1 := by
    apply mul_right_cancel₀ (residueRatPhase_ne_zero ((N : E) • y i') (y j))
    rw [one_mul, ← residueRatPhase_add_left]
    simpa [x, smul_sub] using congrFun heq j
  have hred := congrArg (IsLocalRing.residue embValRing) hsum
  apply hc
  rw [map_sum, map_zero] at hred
  change ∑ j, residueRatPhase (p := p) x (y j) = 0 at hred
  simpa [h1] using hred

/-- A division degree prime to the residue characteristic stays nonzero in the residue field. -/
theorem natCast_ne_zero_residue (hn : p.Coprime N) : (N : κ) ≠ 0 := by
  have hn' : (N : ℂ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    rintro rfl
    exact (Fact.out : p.Prime).ne_one (by simpa using hn)
  have hinv : (N : ℂ)⁻¹ ∈ embValRing (p := p) := by
    change ‖ιₚ (N : ℂ)⁻¹‖ ≤ 1
    rw [map_inv₀, map_natCast, norm_inv, hn.norm_natCast_eq_one ℂ_[p], inv_one]
  have hu : IsUnit (N : embValRing (p := p)) :=
    isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hn')⟩
  simpa using (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu

/-- For the physical N-division of the period torus, the residue commutator and a
section dimension at most N^g suffice. The grid, its size, the distinct characters and
the section operators are all constructed. -/
theorem TorsionCharts.exists_unit_ratShift_of_weilPairing (D : M.TorsionCharts σ F S)
    (hS : M.line.IsSection S) (hc : Pic.ParallelogramLaw (A := M.group) M.line.picClass)
    (hN : 2 ≤ N) (hp : p.Coprime N)
    (hv : reducedPowerSection (σ := σ) (M := M) (p := p) (N := 1) hS ≠ 0)
    [FiniteDimensional κ ((fibrePower σ M p N).H0 κ)]
    (size : Module.finrank κ ((fibrePower σ M p N).H0 κ) ≤ N ^ Fintype.card (InfinitePlace E × Unit))
    (comm : ∀ (t u : D.DivisionPoint p N) (T U : Module.End κ ((fibrePower σ M p N).H0 κ)),
      Variety.IsTranslationLift (fibrePower σ M p N) t.reduction T →
      Variety.IsTranslationLift (fibrePower σ M p N) u.reduction U →
      ∀ v, T (U v) = residueRatPhase ((N : E) • t.label) u.label • U (T v)) :
    ∃ γ : Unit → E, (N : E) • γ ∈ idealLattice E Unit ∧ ‖ιₚ (ratShift γ F 0)‖ = 1 := by
  have hn : N ≠ 0 := by omega
  have hn' : (N : E) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hint : (↑(N : E) : 𝔸f E) ∈ Ô E := by simp
  have hnorm : (N : E) * star (N : E) = (↑(N ^ 2) : E) := by simp [sq]
  have hpos := pow_ne_zero 2 hn
  obtain ⟨I, _, y, hy⟩ := exists_isRepresentativeSystem_inv_smul (n := Unit) hint hpos hnorm
  obtain ⟨J, _, z, hz⟩ := exists_isRepresentativeSystem_star_smul (n := Unit) hint hpos hnorm
  have card := (card_representatives_idealLattice hy hz hint hpos hnorm).1
  have hc' : (Fintype.card I : κ) ≠ 0 := by
    rw [card, Nat.cast_pow, Nat.cast_pow]
    exact pow_ne_zero _ (pow_ne_zero 2 (natCast_ne_zero_residue hp))
  let grid (i : I) := D.divisionPoint p (y i) ((mem_inv_smul_idealLattice hn').1 (hy.mem i))
  apply D.exists_unit_ratShift_of_commutator hS hc hN hv grid _
    (residueRatPhase_grid_injective hy hn hc')
    (fun i j ↦ comm (grid i) (grid j))
  rw [card, ← pow_mul, Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left size 2

end ERH.VacuumDescent.CubicalFibreModel
