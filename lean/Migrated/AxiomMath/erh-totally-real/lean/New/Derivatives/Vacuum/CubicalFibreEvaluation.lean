import Lib.General.NumberTheory.PadicLimitsValuation
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import New.Derivatives.Vacuum.VacuumDescent

/-!
# Integral readings of a rigidified cubical theta section

The model, line, section and zero rigidification are fixed before choosing a torsion order
or a finite place.  The two Appell–Humbert chart identifications concern the section and
the cubical isomorphism separately.  Properness supplies an integral chart on the torsion
fibre.  There the norm of the reading is exactly the norm of the section coefficient.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Space

namespace ERH.VacuumDescent

/-- The integral cubical frames of a rigidified line on an abelian scheme. The
multiplication maps and the zero section are those of the given group scheme. -/
structure CubicalFibreModel (B : Scheme.{0}) where
  group : Over B
  [abelian : IsAbelianScheme group]
  chart : Type
  line : New.LineBundle group.left chart
  rigidification : chart → PointFn B
  rigidified : (line.pull (0 : Over.mk (𝟙 B) ⟶ group).left).IsFrame rigidification
  frame : ∀ N : ℕ, (Fin (N ^ 2) → chart) × chart → PointFn group.left
  cubical : ∀ N, ((line.pow (N ^ 2)).mul (line.pull (N • 𝟙 group).left).inv).IsFrame (frame N)

attribute [instance] CubicalFibreModel.abelian

namespace CubicalFibreModel

variable {B : Scheme.{0}} (M : CubicalFibreModel B)

/-- The underlying scheme. -/
abbrev X := M.group.left

/-- Multiplication on the abelian scheme. -/
abbrev multiple (N : ℕ) : M.X ⟶ M.X := (N • 𝟙 M.group).left

/-- The integral zero section. -/
abbrev origin : B ⟶ M.X := (0 : Over.mk (𝟙 B) ⟶ M.group).left

/-- On an arbitrary base the zero-section rigidification removes the constant term of the
parallelogram law. Consequently the integral multiplication comparison has a frame in every
degree, including when the base has nontrivial Picard group. -/
theorem exists_cubical_frame {B : Scheme.{0}} (A : Over B) [IsAbelianScheme A] {I : Type}
    (L : New.LineBundle A.left I) {r : I → PointFn B}
    (hr : (L.pull (0 : Over.mk (𝟙 B) ⟶ A).left).IsFrame r)
    (hL : L.picClass.ParallelogramLaw) (N : ℕ) :
    (L.pow (N ^ 2)).IsIsomorphic (L.pull (N • 𝟙 A).left) := by
  have hbase : (L.pull (0 : Over.mk (𝟙 B) ⟶ A).left).picClass = 0 := by
    change _ = (New.LineBundle.one : New.LineBundle B Unit).picClass
    exact New.LineBundle.picClass_eq_iff.mpr
      ⟨r ∘ Prod.fst, hr.comp_of_le _ (fun _ ↦ inf_le_left) (by simp)⟩
  let π : A ⟶ Over.mk (𝟙 B) := Over.homMk A.hom
  have hπ : π ≫ (0 : Over.mk (𝟙 B) ⟶ A) = (0 : A ⟶ A) := by simp
  have hzero : L.picClass.atPoint (0 : A ⟶ A) = 0 := by
    rw [← hπ, Pic.atPoint, Over.comp_left, Pic.pull_comp, Pic.pull_picClass, hbase, map_zero]
  have hid : L.picClass.atPoint (𝟙 A) = L.picClass := by simp [Pic.atPoint]
  have hpow (n : ℕ) : L.picClass.atPoint (n • 𝟙 A) = n ^ 2 • L.picClass := by
    induction n using Nat.twoStepInduction with
    | zero => simp [hzero]
    | one => simpa using hid
    | more n ih ih' =>
      have step : L.picClass.atPoint ((n + 2) • 𝟙 A) + L.picClass.atPoint (n • 𝟙 A) =
          2 • (L.picClass.atPoint ((n + 1) • 𝟙 A) + L.picClass) := by
        simpa [succ_nsmul, hid, hzero] using hL ((n + 1) • 𝟙 A) (𝟙 A)
      linear_combination (norm := module) step - ih + 2 • ih'
  apply New.LineBundle.picClass_eq_iff.mp
  rw [New.LineBundle.picClass_pow]
  exact (hpow N).symm

/-- Construct the integral cubical frames from a rigidified line satisfying the
parallelogram law. The frames are first chosen globally over the coefficient base. -/
def ofParallelogram {B : Scheme.{0}} (A : Over B) [IsAbelianScheme A] {I : Type}
    (L : New.LineBundle A.left I) (r : I → PointFn B)
    (hr : (L.pull (0 : Over.mk (𝟙 B) ⟶ A).left).IsFrame r)
    (hL : L.picClass.ParallelogramLaw) : CubicalFibreModel B where
  group := A
  chart := I
  line := L
  rigidification := r
  rigidified := hr
  frame N := (exists_cubical_frame A L hr hL N).choose
  cubical N := (exists_cubical_frame A L hr hL N).choose_spec

variable {K : Type} [Field K] (σ : K →+* ℂ) (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- The complex point of the coefficient ring for the fixed embedding. -/
abbrev complexBase := specMap (σ.comp (algebraMap (𝓞 K) K))

/-- The same embedding on the coefficient integers factors through every place of ℂ. -/
def integralBase (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    Spec (CommRingCat.of (embValRing (p := p))) ⟶ Spec (CommRingCat.of (𝓞 K)) :=
  specMap ((σ.comp (algebraMap (𝓞 K) K)).codRestrict embValRing.toSubring
    (norm_ringOfIntegers_le (ιₚ.comp σ)))

private lemma generic_integralBase (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    specMap embValRing.subtype ≫ integralBase σ p = complexBase σ :=
  (Spec.map_comp _ _).symm

/-- Appell–Humbert coordinates of the rational lifts of the physical section. The
period law and the cubical comparison are identities on the complex model. The value of
the analytic basis need only be nonzero on its own chart. -/
structure TorsionChartsAt {B : Scheme} (b : Spec (.of ℂ) ⟶ B) (M : CubicalFibreModel B)
    (F : (InfinitePlace E × Unit → ℂ) → ℂ) (S : M.chart → PointFn M.X) where
  point (γ : Unit → E) : Spec (CommRingCat.of ℂ) ⟶ M.X
  period_point : ∀ l ∈ idealLattice E Unit, point l = b ≫ M.origin
  multiple_point : ∀ N γ, point γ ≫ M.multiple N = point ((N : E) • γ)
  basis : (Unit → E) → M.chart → ℂ
  nonzero : ∀ γ i, LandsIn (point γ) (M.line.opens i) → basis γ i ≠ 0
  section_eq : ∀ γ i, LandsIn (point γ) (M.line.opens i) →
    F (realImage γ) = basis γ i * S i _ (point γ)
  period_basis : ∀ l ∈ idealLattice E Unit, ∀ j,
    LandsIn (b) ((M.line.pull M.origin).opens j) →
    basis l j = ahMultiplier l 0 * basis 0 j
  rigidified_basis : ∀ j, LandsIn (b) ((M.line.pull M.origin).opens j) →
    basis 0 j * M.rigidification j _ (b) = 1
  power_basis : ∀ N : ℕ, ∃ c : ℂ, ∀ γ i j, LandsIn (point γ) (M.line.opens i) →
    LandsIn (point ((N : E) • γ)) (M.line.opens j) →
    basis γ i ^ (N ^ 2) * M.frame N (fun _ ↦ i, j) _ (point γ) = c * basis ((N : E) • γ) j

/-- Appell–Humbert coordinates of the rational lifts of the physical section. The
period law and the cubical comparison are identities on the complex model. The value of
the analytic basis need only be nonzero on its own chart. -/
structure TorsionCharts (F : (InfinitePlace E × Unit → ℂ) → ℂ) (S : M.chart → PointFn M.X) where
  point (γ : Unit → E) : Spec (CommRingCat.of ℂ) ⟶ M.X
  period_point : ∀ l ∈ idealLattice E Unit, point l = complexBase σ ≫ M.origin
  multiple_point : ∀ N γ, point γ ≫ M.multiple N = point ((N : E) • γ)
  basis : (Unit → E) → M.chart → ℂ
  nonzero : ∀ γ i, LandsIn (point γ) (M.line.opens i) → basis γ i ≠ 0
  section_eq : ∀ γ i, LandsIn (point γ) (M.line.opens i) →
    F (realImage γ) = basis γ i * S i _ (point γ)
  period_basis : ∀ l ∈ idealLattice E Unit, ∀ j,
    LandsIn (complexBase σ) ((M.line.pull M.origin).opens j) →
    basis l j = ahMultiplier l 0 * basis 0 j
  rigidified_basis : ∀ j, LandsIn (complexBase σ) ((M.line.pull M.origin).opens j) →
    basis 0 j * M.rigidification j _ (complexBase σ) = 1
  power_basis : ∀ N : ℕ, ∃ c : ℂ, ∀ γ i j, LandsIn (point γ) (M.line.opens i) →
    LandsIn (point ((N : E) • γ)) (M.line.opens j) →
    basis γ i ^ (N ^ 2) * M.frame N (fun _ ↦ i, j) _ (point γ) = c * basis ((N : E) • γ) j

variable {σ M} {p N : ℕ} [Fact p.Prime] [PadicPlace p]
    {F : (InfinitePlace E × Unit → ℂ) → ℂ} {γ : Unit → E} {S : M.chart → PointFn M.X}

section SignedCharts

open Filter Topology

local notation "V₁" => InfinitePlace E × Unit → ℂ

/-- Local analytic bases of the integral line along the additive complex uniformising map.
Their automorphy is imposed only for the given signed period lattice. The line may have a
base point, since the bases are local trivialisations independent of its global sections. -/
structure SignedChartsAt {B : Scheme} (b : Spec (.of ℂ) ⟶ B) (M : CubicalFibreModel B)
    (E : Type) [Field E] [CMType E] [WeilData E] where
  expMap : (InfinitePlace E × Unit → ℂ) →+ (Over.mk (b) ⟶ M.group)
  holomorphic : ∀ z, HolomorphicAt (fun w ↦ (expMap w).left) z
  period : ∀ l ∈ idealLattice E Unit, expMap (realImage l) = 0
  basis : (InfinitePlace E × Unit → ℂ) → M.chart → ℂ
  nonzero : ∀ z i, LandsIn (expMap z).left (M.line.opens i) → basis z i ≠ 0
  analytic : ∀ z i, LandsIn (expMap z).left (M.line.opens i) → AnalyticAt ℂ (basis · i) z
  transition : ∀ z i j, LandsIn (expMap z).left (M.line.opens i) →
    LandsIn (expMap z).left (M.line.opens j) →
    basis z i * M.line.transition i j _ (expMap z).left = basis z j
  automorphy : ∀ l ∈ idealLattice E Unit, ∀ z i, LandsIn (expMap z).left (M.line.opens i) →
    basis (z + realImage l) i = ahMultiplier l z * basis z i
  rigidified : ∀ j, LandsIn (b) ((M.line.pull M.origin).opens j) →
    basis 0 j * M.rigidification j _ (b) = 1

/-- Local analytic bases of the integral line along the additive complex uniformising map.
Their automorphy is imposed only for the given signed period lattice. The line may have a
base point, since the bases are local trivialisations independent of its global sections. -/
structure SignedCharts (σ : K →+* ℂ) (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (E : Type) [Field E] [CMType E] [WeilData E] where
  expMap : (InfinitePlace E × Unit → ℂ) →+ (Over.mk (complexBase σ) ⟶ M.group)
  holomorphic : ∀ z, HolomorphicAt (fun w ↦ (expMap w).left) z
  period : ∀ l ∈ idealLattice E Unit, expMap (realImage l) = 0
  basis : (InfinitePlace E × Unit → ℂ) → M.chart → ℂ
  nonzero : ∀ z i, LandsIn (expMap z).left (M.line.opens i) → basis z i ≠ 0
  analytic : ∀ z i, LandsIn (expMap z).left (M.line.opens i) → AnalyticAt ℂ (basis · i) z
  transition : ∀ z i j, LandsIn (expMap z).left (M.line.opens i) →
    LandsIn (expMap z).left (M.line.opens j) →
    basis z i * M.line.transition i j _ (expMap z).left = basis z j
  automorphy : ∀ l ∈ idealLattice E Unit, ∀ z i, LandsIn (expMap z).left (M.line.opens i) →
    basis (z + realImage l) i = ahMultiplier l z * basis z i
  rigidified : ∀ j, LandsIn (complexBase σ) ((M.line.pull M.origin).opens j) →
    basis 0 j * M.rigidification j _ (complexBase σ) = 1

section GeometricCharts
variable {B : Scheme} {b : Spec (.of ℂ) ⟶ B} {M : CubicalFibreModel B}
    (C : SignedChartsAt b M E) {S : M.chart → PointFn M.X}

/-- The complex scheme point represented by a vector on the uniformising cover. -/
abbrev SignedChartsAt.point (z : V₁) := (C.expMap z).left

theorem SignedChartsAt.point_period (l : Unit → E) (hl : l ∈ idealLattice E Unit) (z : V₁) :
    C.point (z + realImage l) = C.point z := by simp [SignedChartsAt.point, C.period l hl]

/-- The signed uniformisation intertwines every group multiplication map. -/
theorem SignedChartsAt.point_multiple (N : ℕ) (z : V₁) :
    C.point z ≫ M.multiple N = C.point (N • z) := by
  change (C.expMap z ≫ (N • 𝟙 M.group)).left = _
  simp only [comp_nsmul, Category.comp_id, SignedChartsAt.point, map_nsmul]

private theorem realImage_nat_smul (N : ℕ) (γ : Unit → E) :
    realImage ((N : E) • γ) = N • realImage γ := by
  rw [← cmDiag_realImage]
  ext x
  simp [nsmul_eq_mul]

/-- The cubical multiplication frame is defined when the point and its multiple land in their chosen charts. -/
theorem SignedChartsAt.frame_lands {N : ℕ} {z : V₁} {i j : M.chart}
    (hi : LandsIn (C.point z) (M.line.opens i)) (hj : LandsIn (C.point (N • z)) (M.line.opens j)) :
    LandsIn (C.point z) (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens
      (fun _ ↦ i, j)) := by
  exact landsIn_inf.mpr ⟨(landsIn_iInf _).2 fun _ ↦ hi,
    landsIn_preimage.mpr (C.point_multiple N z ▸ hj)⟩

/-- The frame of the multiplication comparison pulls back to a constant in the signed
analytic basis. Its local ratios glue, the multiplier power identity makes the result
periodic, and an entire function on the resulting compact complex torus is constant. -/
theorem SignedChartsAt.power_basis (N : ℕ) :
    ∃ c : ℂ, ∀ (z : V₁) i j, LandsIn (C.point z) (M.line.opens i) →
      LandsIn (C.point (N • z)) (M.line.opens j) →
      C.basis z i ^ (N ^ 2) * M.frame N (fun _ ↦ i, j) _ (C.point z) = c * C.basis (N • z) j := by
  choose J hJ using fun z : V₁ ↦ M.line.exists_landsIn (C.point z)
  let f (z : V₁) (i j : M.chart) := C.basis z i ^ (N ^ 2) * M.frame N (fun _ ↦ i, j) _ (C.point z) /
    C.basis (N • z) j
  let G (z : V₁) := f z (J z) (J (N • z))
  have hG (z : V₁) (i j : M.chart) (hi : LandsIn (C.point z) (M.line.opens i))
      (hj : LandsIn (C.point (N • z)) (M.line.opens j)) : G z = f z i j := by
    have hframe := (M.cubical N).1.2 _ _ _ _ (C.frame_lands (hJ z) (hJ (N • z))) (C.frame_lands hi hj)
    have ht := C.transition z (J z) i (hJ z) hi
    have hu := C.transition (N • z) j (J (N • z)) hj (hJ _)
    simp only [New.LineBundle.mul_transition, New.LineBundle.inv_transition, New.LineBundle.pull_transition,
      New.LineBundle.pow, New.LineBundle.pi_transition, Pi.mul_apply, New.PointFn.pull,
      Pi.pow_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin, C.point_multiple] at hframe
    apply (div_eq_div_iff (C.nonzero _ _ (hJ (N • z))) (C.nonzero _ _ hj)).mpr
    rw [hframe, ← ht, ← hu]
    ring
  have hdiff : Differentiable ℂ G := by
    intro z
    let i := J z
    let j := J (N • z)
    have hij := C.frame_lands (hJ z) (hJ (N • z))
    obtain ⟨hnear, ha⟩ := C.holomorphic z ((M.cubical N).1.1 (fun _ ↦ i, j)) hij
    have hmul : AnalyticAt ℂ (fun w : V₁ ↦ N • w) z := by
      simp_rw [← Nat.cast_smul_eq_nsmul ℂ N]
      exact (analyticAt_const (v := (N : ℂ))).smul (analyticAt_id (𝕜 := ℂ) (z := z))
    have hd : DifferentiableAt ℂ (fun w ↦ f w i j) z :=
      ((((C.analytic z i (hJ _)).pow _).mul ha).div
        ((C.analytic _ j (hJ _)).comp hmul) (C.nonzero _ _ (hJ _))).differentiableAt
    apply hd.congr_of_eventuallyEq
    have hnear_i := (C.holomorphic z (New.PointFn.isRegularOn_ofSection 0) (hJ z)).1
    filter_upwards [hnear, hnear_i] with w hw hiw
    obtain ⟨-, hj⟩ := landsIn_inf.mp hw
    exact hG w i j hiw
      (C.point_multiple N w ▸ landsIn_preimage.mp hj)
  have hper (l : Unit → E) (hl : l ∈ idealLattice E Unit) (z : V₁) : G (z + realImage l) = G z := by
    let i := J z
    let j := J (N • z)
    have hl' : (N : E) • l ∈ idealLattice E Unit := by
      simpa only [Nat.cast_smul_eq_nsmul] using (idealLattice E Unit).nsmul_mem hl N
    have hNz : N • (z + realImage l) = N • z + realImage ((N : E) • l) := by
      rw [nsmul_add, realImage_nat_smul]
    have hpower := ahMultiplier_smul_cmDiag_eq_pow (a := (N : E)) (N := N ^ 2) (by simp [pow_two]) l z
    have hdiag : cmDiag (N : E) z = N • z := by ext x; simp [nsmul_eq_mul]
    rw [hdiag] at hpower
    have hi := C.point_period l hl z
    have hj := C.point_period ((N : E) • l) hl' (N • z)
    rw [hG _ i j (hi ▸ hJ z) (by rw [hNz, hj]; exact hJ _), hG _ i j (hJ _) (hJ _)]
    dsimp only [f]
    rw [hNz, hi, C.automorphy l hl _ i (hJ _), C.automorphy _ hl' _ j (hJ _), hpower, mul_pow]
    have hn : ahMultiplier l z ≠ 0 := mul_ne_zero (inv_ne_zero (semichar_ne_zero _))
      (Complex.exp_ne_zero _)
    rw [mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ hn)]
  have hmem : G ∈ RealComplexForm.thetaSpace (L := realLattice E Unit) 1 0 := by
    refine ⟨hdiff, fun l hl z ↦ ?_⟩
    obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.mp hl
    simpa using hper γ hγ z
  have hdata : IsAppellHumbert (L := realLattice E Unit) 0 1 := by simp [isAppellHumbert_iff]
  refine ⟨G 0, fun z i j hi hj ↦ ?_⟩
  have hconst : G z = G 0 := by simpa using hdata.apply_smul_of_nonpos hmem z (by simp) 1
  exact (div_eq_iff (C.nonzero _ _ hj)).mp ((hG _ _ _ hi hj).symm.trans hconst)

/-- The entire representative of a section, obtained by using one chart at each point. -/
def SignedChartsAt.sectionFunction (S : M.chart → PointFn M.X) (z : V₁) : ℂ :=
  let i := (M.line.exists_landsIn (C.point z)).choose
  C.basis z i * S i _ (C.point z)

theorem SignedChartsAt.sectionFunction_eq (hS : M.line.IsSection S) {z : V₁} {i : M.chart}
    (hi : LandsIn (C.point z) (M.line.opens i)) :
    C.sectionFunction S z = C.basis z i * S i _ (C.point z) := by
  let h := M.line.exists_landsIn (C.point z)
  change C.basis z h.choose * S h.choose (CommRingCat.of ℂ) (C.point z) = _
  rw [hS.2 _ _ _ _ h.choose_spec hi, ← mul_assoc, C.transition _ _ _ h.choose_spec hi]

/-- Gluing in signed holomorphic bases gives a theta function for the native Weil lattice. -/
theorem SignedChartsAt.isThetaFunction (hS : M.line.IsSection S) :
    IsThetaFunction (idealLattice E Unit) (C.sectionFunction S) := by
  apply isThetaFunction_iff_ahMultiplier.mpr
  constructor
  · intro z
    obtain ⟨i, hi⟩ := M.line.exists_landsIn (C.point z)
    obtain ⟨hnear, ha⟩ := C.holomorphic z (hS.1 i) hi
    exact (((C.analytic z i hi).mul ha).differentiableAt).congr_of_eventuallyEq
      (hnear.mono fun _ hw ↦ C.sectionFunction_eq hS hw)
  · intro l hl z
    obtain ⟨i, hi⟩ := M.line.exists_landsIn (C.point z)
    have hper := C.point_period l hl z
    rw [C.sectionFunction_eq hS (hper ▸ hi), C.sectionFunction_eq hS hi, hper,
      C.automorphy l hl z i hi, mul_assoc]

theorem SignedChartsAt.point_zero : C.point 0 = b ≫ M.origin := by
  let π : Over.mk (b) ⟶ Over.mk (𝟙 _) := Over.homMk (b)
  have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group) = 0 := by simp
  change (C.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group)).left
  rw [map_zero, h]

/-- Restrict the signed analytic trivialisation to rational division labels. All powers
of the cubical comparison, and the section's values in those charts, follow from the same
trivialisation over the full complex cover. -/
def SignedChartsAt.torsionCharts (hS : M.line.IsSection S) :
    M.TorsionChartsAt b (C.sectionFunction S) S where
  point γ := C.point (realImage γ)
  period_point l hl := by
    rw [← zero_add (realImage l), C.point_period l hl, C.point_zero]
  multiple_point N γ := by rw [realImage_nat_smul, C.point_multiple]
  basis γ i := C.basis (realImage γ) i
  nonzero γ i := C.nonzero _ i
  section_eq _ _ := C.sectionFunction_eq hS
  period_basis l hl j hj := by
    have hi : LandsIn (C.point 0) (M.line.opens j) := C.point_zero ▸ landsIn_preimage.mp hj
    simpa only [zero_add, realImage_zero] using C.automorphy l hl 0 j hi
  rigidified_basis j hj := by simpa only [realImage_zero] using C.rigidified j hj
  power_basis N := by
    obtain ⟨c, hc⟩ := C.power_basis N
    exact ⟨c, fun γ i j hi hj ↦ by
      rw [realImage_nat_smul] at hj ⊢
      exact hc _ i j hi hj⟩

end GeometricCharts

variable (C : SignedCharts σ M E)

/-- The complex scheme point represented by a vector on the uniformising cover. -/
abbrev SignedCharts.point (z : V₁) := (C.expMap z).left

theorem SignedCharts.point_period (l : Unit → E) (hl : l ∈ idealLattice E Unit) (z : V₁) :
    C.point (z + realImage l) = C.point z := by simp [SignedCharts.point, C.period l hl]

/-- The signed uniformisation intertwines every group multiplication map. -/
theorem SignedCharts.point_multiple (N : ℕ) (z : V₁) :
    C.point z ≫ M.multiple N = C.point (N • z) := by
  change (C.expMap z ≫ (N • 𝟙 M.group)).left = _
  simp only [comp_nsmul, Category.comp_id, SignedCharts.point, map_nsmul]

/-- The cubical multiplication frame is defined when the point and its multiple land in their chosen charts. -/
theorem SignedCharts.frame_lands {N : ℕ} {z : V₁} {i j : M.chart}
    (hi : LandsIn (C.point z) (M.line.opens i)) (hj : LandsIn (C.point (N • z)) (M.line.opens j)) :
    LandsIn (C.point z) (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens
      (fun _ ↦ i, j)) := by
  exact landsIn_inf.mpr ⟨(landsIn_iInf _).2 fun _ ↦ hi,
    landsIn_preimage.mpr (C.point_multiple N z ▸ hj)⟩

/-- View an integral chart at its specified complex point. -/
def SignedCharts.atComplexPoint : SignedChartsAt (complexBase σ) M E :=
  ⟨C.expMap, C.holomorphic, C.period, C.basis, C.nonzero, C.analytic, C.transition, C.automorphy, C.rigidified⟩

/-- The frame of the multiplication comparison pulls back to a constant in the signed
analytic basis. Its local ratios glue, the multiplier power identity makes the result
periodic, and an entire function on the resulting compact complex torus is constant. -/
theorem SignedCharts.power_basis (N : ℕ) :
    ∃ c : ℂ, ∀ (z : V₁) i j, LandsIn (C.point z) (M.line.opens i) →
      LandsIn (C.point (N • z)) (M.line.opens j) →
      C.basis z i ^ (N ^ 2) * M.frame N (fun _ ↦ i, j) _ (C.point z) = c * C.basis (N • z) j :=
  C.atComplexPoint.power_basis N

/-- The entire representative of a section, obtained by using one chart at each point. -/
def SignedCharts.sectionFunction (S : M.chart → PointFn M.X) (z : V₁) : ℂ :=
  let i := (M.line.exists_landsIn (C.point z)).choose
  C.basis z i * S i _ (C.point z)

theorem SignedCharts.sectionFunction_eq (hS : M.line.IsSection S) {z : V₁} {i : M.chart}
    (hi : LandsIn (C.point z) (M.line.opens i)) :
    C.sectionFunction S z = C.basis z i * S i _ (C.point z) := by
  let h := M.line.exists_landsIn (C.point z)
  change C.basis z h.choose * S h.choose (CommRingCat.of ℂ) (C.point z) = _
  rw [hS.2 _ _ _ _ h.choose_spec hi, ← mul_assoc, C.transition _ _ _ h.choose_spec hi]

/-- Gluing in signed holomorphic bases gives a theta function for the native Weil lattice. -/
theorem SignedCharts.isThetaFunction (hS : M.line.IsSection S) :
    IsThetaFunction (idealLattice E Unit) (C.sectionFunction S) := by
  apply isThetaFunction_iff_ahMultiplier.mpr
  constructor
  · intro z
    obtain ⟨i, hi⟩ := M.line.exists_landsIn (C.point z)
    obtain ⟨hnear, ha⟩ := C.holomorphic z (hS.1 i) hi
    exact (((C.analytic z i hi).mul ha).differentiableAt).congr_of_eventuallyEq
      (hnear.mono fun _ hw ↦ C.sectionFunction_eq hS hw)
  · intro l hl z
    obtain ⟨i, hi⟩ := M.line.exists_landsIn (C.point z)
    have hper := C.point_period l hl z
    rw [C.sectionFunction_eq hS (hper ▸ hi), C.sectionFunction_eq hS hi, hper,
      C.automorphy l hl z i hi, mul_assoc]

theorem SignedCharts.point_zero : C.point 0 = complexBase σ ≫ M.origin := by
  let π : Over.mk (complexBase σ) ⟶ Over.mk (𝟙 _) := Over.homMk (complexBase σ)
  have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group) = 0 := by simp
  change (C.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group)).left
  rw [map_zero, h]

/-- Restrict the signed analytic trivialisation to rational division labels. All powers
of the cubical comparison, and the section's values in those charts, follow from the same
trivialisation over the full complex cover. -/
def SignedCharts.torsionCharts (hS : M.line.IsSection S) :
    M.TorsionCharts σ (C.sectionFunction S) S where
  point γ := C.point (realImage γ)
  period_point l hl := by
    rw [← zero_add (realImage l), C.point_period l hl, C.point_zero]
  multiple_point N γ := by rw [realImage_nat_smul, C.point_multiple]
  basis γ i := C.basis (realImage γ) i
  nonzero γ i := C.nonzero _ i
  section_eq _ _ := C.sectionFunction_eq hS
  period_basis l hl j hj := by
    have hi : LandsIn (C.point 0) (M.line.opens j) := C.point_zero ▸ landsIn_preimage.mp hj
    simpa only [zero_add, realImage_zero] using C.automorphy l hl 0 j hi
  rigidified_basis j hj := by simpa only [realImage_zero] using C.rigidified j hj
  power_basis N := by
    obtain ⟨c, hc⟩ := C.power_basis N
    exact ⟨c, fun γ i j hi hj ↦ by
      rw [realImage_nat_smul] at hj ⊢
      exact hc _ i j hi hj⟩

end SignedCharts

/-- The rational-division coordinates of an integral model at its complex point. -/
def TorsionCharts.atComplexPoint (D : M.TorsionCharts σ F S) : M.TorsionChartsAt (complexBase σ) F S :=
  ⟨D.point, D.period_point, D.multiple_point, D.basis, D.nonzero, D.section_eq,
    D.period_basis, D.rigidified_basis, D.power_basis⟩

/-- The powered torsion reading is determined by two algebraic frame values,
the value of the section, and the finite semicharacter on the marked lattice. -/
theorem TorsionChartsAt.ratShift_pow_mul_frame {B : Scheme} {b : Spec (.of ℂ) ⟶ B} {M : CubicalFibreModel B}
    {S : M.chart → PointFn M.X} (D : M.TorsionChartsAt b F S)
    (γ : Unit → E) (N : ℕ) (hper : (N : E) • γ ∈ idealLattice E Unit)
    {i j : M.chart} (hi : LandsIn (D.point γ) (M.line.opens i))
    (hj : LandsIn (b) ((M.line.pull M.origin).opens j)) :
    (ratShift γ F 0) ^ (N ^ 2) * M.frame N (fun _ ↦ i, j) _ (D.point γ) *
        (M.rigidification j _ (b)) ^ (N ^ 2) =
      (stdLattice.semichar (finiteImage ((N : E) • γ)))⁻¹ * (S i _ (D.point γ)) ^ (N ^ 2) *
        M.frame N (fun _ ↦ j, j) _ (b ≫ M.origin) := by
  have ho : D.point 0 = b ≫ M.origin := D.period_point 0 (zero_mem _)
  have hj₀ : LandsIn (D.point 0) (M.line.opens j) := ho ▸ landsIn_preimage.mp hj
  have hjγ : LandsIn (D.point ((N : E) • γ)) (M.line.opens j) :=
    D.period_point _ hper ▸ landsIn_preimage.mp hj
  obtain ⟨c, hc⟩ := D.power_basis N
  have hγ := hc γ i j hi hjγ
  rw [D.period_basis _ hper j hj] at hγ
  have h₀ := hc 0 j j hj₀ (by simpa only [smul_zero] using hj₀)
  simp only [smul_zero] at h₀
  have hpower : D.basis γ i ^ (N ^ 2) * M.frame N (fun _ ↦ i, j) _ (D.point γ) =
      ahMultiplier ((N : E) • γ) 0 *
        (D.basis 0 j ^ (N ^ 2) * M.frame N (fun _ ↦ j, j) _ (b ≫ M.origin)) := by
    rw [← ho, h₀, hγ, mul_left_comm]
  have hA : ahMultiplier ((N : E) • γ) 0 ≠ 0 :=
    mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _)
  rw [ratShift_zero_pow_eq_semichar_inv_mul_div_ahMultiplier (a := (N : E)) (N := N ^ 2)
    (by simp [pow_two]), D.section_eq γ i hi, mul_pow]
  have hrpow : D.basis 0 j ^ (N ^ 2) * M.rigidification j _ (b) ^ (N ^ 2) = 1 := by
    rw [← mul_pow, D.rigidified_basis j hj, one_pow]
  field_simp [hA, semichar_ne_zero]
  linear_combination (S i _ (D.point γ)) ^ (N ^ 2) *
    (M.rigidification j _ (b)) ^ (N ^ 2) * hpower +
    ahMultiplier ((N : E) • γ) 0 * (S i _ (D.point γ)) ^ (N ^ 2) *
      M.frame N (fun _ ↦ j, j) _ (b ≫ M.origin) * hrpow

/-- Regular functions at complex points defined over a number field take
algebraic values on the open where the function is regular. -/
private theorem algebraic_regular_value {X : Scheme} {U : X.Opens} {f : PointFn X} (reg : f.IsRegularOn U)
    {x : Spec (.of ℂ) ⟶ X} (hit : LandsIn x U) {T : IntermediateField ℚ ℂ} [NumberField T]
    (y : Spec (.of T) ⟶ X) (point : specMap T.val.toRingHom ≫ y = x) : IsAlgebraic ℚ (f (.of ℂ) x) := by
  subst x
  have hy : LandsIn y U := by
    intro t _
    change y t ∈ U
    rw [← Subsingleton.elim ((specMap T.val.toRingHom) (IsLocalRing.closedPoint ℂ)) t]
    exact hit (show IsLocalRing.closedPoint ℂ ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)
  have eq := reg (CommRingCat.ofHom T.val.toRingHom) y hy
  rw [eq]
  exact ((Algebra.IsIntegral.isIntegral (R := ℚ) (f (.of T) y)).map T.val).isAlgebraic

/-- A rational cubical line reads its section algebraically at every
algebraic division point. The identity at zero is taken on the rigidified
frame and permits the section itself to vanish there. -/
theorem TorsionChartsAt.isAlgebraic_ratShift {K : IntermediateField ℚ ℂ} [NumberField K]
    {M : CubicalFibreModel (Spec (.of K))} {S : M.chart → PointFn M.X}
    (D : M.TorsionChartsAt (specMap K.val.toRingHom) F S) (hs : M.line.IsSection S)
    (γ : Unit → E) {T : IntermediateField ℚ ℂ} [NumberField T]
    (y : Spec (.of T) ⟶ M.X) (point : specMap T.val.toRingHom ≫ y = D.point γ) :
    IsAlgebraic ℚ (ratShift γ F 0) := by
  obtain ⟨N, hn, period⟩ := exists_nat_pos_smul_mem_idealLattice γ
  let b := specMap K.val.toRingHom
  obtain ⟨i, hi⟩ := M.line.exists_landsIn (D.point γ)
  obtain ⟨j, hj⟩ := (M.line.pull M.origin).exists_landsIn b
  have lands (δ : Unit → E) (hδ : (N : E) • δ ∈ idealLattice E Unit)
      (k : M.chart) (hk : LandsIn (D.point δ) (M.line.opens k)) :
      LandsIn (D.point δ) (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens (fun _ ↦ k, j)) := by
    refine landsIn_inf.mpr ⟨(landsIn_iInf _).2 fun _ ↦ hk, landsIn_preimage.mpr ?_⟩
    rw [D.multiple_point, D.period_point _ hδ]
    exact landsIn_preimage.mp hj
  have fi := lands γ period i hi
  have origin : D.point 0 = b ≫ M.origin := D.period_point _ (zero_mem _)
  have fj := lands 0 (by simp) j (origin ▸ landsIn_preimage.mp hj)
  rw [origin] at fj
  have is := algebraic_regular_value (hs.1 i) hi y point
  have iF := algebraic_regular_value ((M.cubical N).1.1 _) fi y point
  have jF := algebraic_regular_value ((M.cubical N).1.1 _) fj (T := K) M.origin rfl
  have jr := algebraic_regular_value (M.rigidified.1.1 j) hj (T := K) (𝟙 _) (Category.comp_id _)
  obtain ⟨t, ht, root⟩ := (stdLattice.isOfFinOrder_semichar (finiteImage ((N : E) • γ))).exists_pow_eq_one
  have phase : IsAlgebraic ℚ (stdLattice.semichar (finiteImage ((N : E) • γ))) :=
    (IsIntegral.of_pow ht (by rw [root]; exact isIntegral_one)).isAlgebraic
  have nF := ((M.cubical N).2 _ _ _ fi).ne_zero
  have nr := (M.rigidified.2 j _ _ hj).ne_zero
  have power := D.ratShift_pow_mul_frame γ N period hi hj
  rw [mul_assoc] at power
  have quotient := (eq_div_iff (mul_ne_zero nF (pow_ne_zero (N ^ 2) nr))).mpr power
  apply IsIntegral.isAlgebraic
  apply IsIntegral.of_pow (pow_pos (Nat.pos_of_ne_zero hn) 2)
  rw [quotient, div_eq_mul_inv]
  exact (((phase.inv.mul (is.pow _)).mul jF).mul (iF.mul (jr.pow _)).inv).isIntegral

/-- Properness of multiplication extends a complex torsion point along the valuation ring.
The second triangle of the valuative lift preserves its integral torsion equation. -/
theorem TorsionCharts.exists_integral_point (D : M.TorsionCharts σ F S)
    (hp : (N : E) • γ ∈ idealLattice E Unit) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ∃ x : Spec (CommRingCat.of embValRing) ⟶ M.X,
      specMap embValRing.subtype ≫ x = D.point γ ∧
      x ≫ M.multiple N = integralBase σ p ≫ M.origin := by
  have : IsProper (M.multiple N ≫ M.group.hom) := by rw [(N • 𝟙 M.group).w]; infer_instance
  have : IsProper (M.multiple N) := IsProper.of_comp _ M.group.hom
  have hv : ValuativeCriterion.Existence (M.multiple N) :=
    (UniversallyClosed.eq_valuativeCriterion.le _ _ _ inferInstance).1
  let sq : ValuativeCommSq (M.multiple N) :=
    { R := embValRing, K := ℂ, i₁ := D.point γ, i₂ := integralBase σ p ≫ M.origin,
      commSq := ⟨by
        change D.point γ ≫ M.multiple N = specMap embValRing.subtype ≫ integralBase σ p ≫ M.origin
        rw [D.multiple_point, D.period_point _ hp, ← Category.assoc, generic_integralBase]⟩ }
  obtain ⟨⟨l⟩⟩ : sq.commSq.HasLift := hv sq
  exact ⟨l.l, l.fac_left, l.fac_right⟩

private theorem norm_unit {z : embValRing (p := p)} (hz : IsUnit z) :
    ‖ιₚ (z : ℂ)‖ = 1 := by
  let f : embValRing →+* valRingCp p :=
    (ιₚ.comp embValRing.subtype).codRestrict (valRingCp p) fun x ↦ x.property
  exact isUnit_integer_iff_norm_eq_one.mp (hz.map f)

/-- The signed basis at the origin of an occupied integral chart has unit norm. -/
theorem TorsionCharts.norm_basis_zero (D : M.TorsionCharts σ F S) {j : M.chart}
    (hj : LandsIn (integralBase σ p) ((M.line.pull M.origin).opens j)) : ‖ιₚ (D.basis 0 j)‖ = 1 := by
  have hjc : LandsIn (complexBase σ) ((M.line.pull M.origin).opens j) :=
    generic_integralBase σ p ▸ hj.comp _
  have hr := M.rigidified.1.1 j (CommRingCat.ofHom (embValRing (p := p)).subtype) (integralBase σ p) hj
  change M.rigidification j _ (specMap embValRing.subtype ≫ integralBase σ p) =
    ((M.rigidification j _ (integralBase σ p) : embValRing) : ℂ) at hr
  rw [generic_integralBase] at hr
  have h := congrArg (fun z : ℂ ↦ ‖ιₚ z‖) (D.rigidified_basis j hjc)
  simpa only [hr, map_mul, norm_mul, norm_unit (M.rigidified.2 j _ _ hj), mul_one, map_one, norm_one] using h

private theorem TorsionCharts.norm_frame (D : M.TorsionCharts σ F S)
    {x : Spec (CommRingCat.of embValRing) ⟶ M.X} (hx : specMap embValRing.subtype ≫ x = D.point γ)
    (hzero : x ≫ M.multiple N = integralBase σ p ≫ M.origin) {i j : M.chart}
    (hi : LandsIn x (M.line.opens i)) (hj : LandsIn (integralBase σ p) ((M.line.pull M.origin).opens j)) :
    ‖ιₚ (M.frame N (fun _ ↦ i, j) _ (D.point γ))‖ = 1 := by
  let ij : (Fin (N ^ 2) → M.chart) × M.chart := (fun _ ↦ i, j)
  have hij : LandsIn x (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens ij) := by
    change LandsIn x ((⨅ _ : Fin (N ^ 2), M.line.opens i) ⊓ (M.multiple N) ⁻¹ᵁ M.line.opens j)
    refine landsIn_inf.mpr ⟨(landsIn_iInf x).2 fun _ ↦ hi, landsIn_preimage.mpr ?_⟩
    rw [hzero]
    exact landsIn_preimage.mp hj
  have hf := (M.cubical N).1.1 ij (CommRingCat.ofHom (embValRing (p := p)).subtype) x hij
  change M.frame N ij _ (specMap embValRing.subtype ≫ x) = ((M.frame N ij _ x : embValRing) : ℂ) at hf
  rw [hx] at hf
  change ‖ιₚ (M.frame N ij _ (D.point γ))‖ = 1
  rw [hf]
  exact norm_unit ((M.cubical N).2 ij _ x hij)

/-- The complex constant comparing any integral cubical frame with the analytic power
map is a unit at each place. Evaluating at the integral origin detects its norm. -/
theorem TorsionCharts.norm_comparison_constant (D : M.TorsionCharts σ F S) (N : ℕ) {c : ℂ}
    (hc : ∀ γ i j, LandsIn (D.point γ) (M.line.opens i) → LandsIn (D.point ((N : E) • γ)) (M.line.opens j) →
      D.basis γ i ^ (N ^ 2) * M.frame N (fun _ ↦ i, j) _ (D.point γ) = c * D.basis ((N : E) • γ) j)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] : ‖ιₚ c‖ = 1 := by
  obtain ⟨i, hi⟩ := (M.line.pull M.origin).exists_landsIn (integralBase σ p)
  let x := integralBase σ p ≫ M.origin
  have hx : specMap embValRing.subtype ≫ x = D.point 0 := by
    rw [D.period_point _ (zero_mem _), ← generic_integralBase σ p, Category.assoc]
  have h0 : M.origin ≫ M.multiple N = M.origin := by
    change ((0 : Over.mk (𝟙 _) ⟶ M.group) ≫ (N • 𝟙 M.group)).left = _
    simp [comp_nsmul]
  have hzero : x ≫ M.multiple N = integralBase σ p ≫ M.origin := by simp [x, h0]
  have hi' : LandsIn (D.point 0) (M.line.opens i) := hx ▸ (landsIn_preimage.mp hi).comp _
  have hmul : LandsIn (D.point ((N : E) • 0)) (M.line.opens i) := by simpa using hi'
  have h := congrArg (fun z : ℂ ↦ ‖ιₚ z‖) (hc 0 i i hi' hmul)
  simpa only [smul_zero, map_mul, norm_mul, map_pow, norm_pow, D.norm_basis_zero hi,
    D.norm_frame hx hzero (landsIn_preimage.mp hi) hi, one_pow, mul_one] using h.symm

/-- Exact norm of the finite reading in any chart containing the integral torsion point. -/
theorem TorsionCharts.norm_ratShift_eq (D : M.TorsionCharts σ F S) (hS : M.line.IsSection S)
    (hN : N ≠ 0) (hp : (N : E) • γ ∈ idealLattice E Unit)
    {x : Spec (CommRingCat.of embValRing) ⟶ M.X} (hx : specMap embValRing.subtype ≫ x = D.point γ)
    (hzero : x ≫ M.multiple N = integralBase σ p ≫ M.origin)
    {i : M.chart} (hi : LandsIn x (M.line.opens i)) :
    ‖ιₚ (ratShift γ F 0)‖ = ‖ιₚ ((S i _ x : embValRing) : ℂ)‖ := by
  obtain ⟨j, hj⟩ := (M.line.pull M.origin).exists_landsIn (integralBase σ p)
  have hit : LandsIn (D.point γ) (M.line.opens i) := hx ▸ hi.comp _
  have hjc : LandsIn (complexBase σ) ((M.line.pull M.origin).opens j) :=
    generic_integralBase σ p ▸ hj.comp _
  have hjp : LandsIn (D.point ((N : E) • γ)) (M.line.opens j) := by
    rw [D.period_point _ hp]
    exact landsIn_preimage.mp hjc
  obtain ⟨c, hc⟩ := D.power_basis N
  have hn := congrArg (fun z : ℂ ↦ ‖ιₚ z‖) (hc γ i j hit hjp)
  have hAH : ‖ιₚ (ahMultiplier ((N : E) • γ) 0)‖ = ‖ιₚ (D.basis γ i)‖ ^ (N ^ 2) := by
    simpa only [D.period_basis _ hp j hjc, map_mul, norm_mul, map_pow, norm_pow,
      D.norm_comparison_constant N hc p, D.norm_basis_zero hj, D.norm_frame hx hzero hi hj,
      mul_one, one_mul] using hn.symm
  have hs := hS.1 i (CommRingCat.ofHom (embValRing (p := p)).subtype) x hi
  change S i _ (specMap embValRing.subtype ≫ x) = ((S i _ x : embValRing) : ℂ) at hs
  rw [hx] at hs
  have hphase : ‖ιₚ (stdLattice.semichar (finiteImage ((N : E) • γ)))‖ = 1 := ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder
    (stdLattice.isOfFinOrder_semichar (finiteImage ((N : E) • γ)))).norm_eq_one
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (pow_ne_zero 2 hN)).mp
  rw [← norm_pow, ← map_pow, ratShift_zero_pow_eq_semichar_inv_mul_div_ahMultiplier
    (a := (N : E)) (N := N ^ 2) (by simp [pow_two]), map_mul, norm_mul, map_inv₀,
    norm_inv, hphase, inv_one, one_mul, map_div₀, norm_div, hAH, map_pow, norm_pow,
    D.section_eq γ i hit, hs, map_mul, norm_mul, mul_pow,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr ((map_ne_zero ιₚ).mpr (D.nonzero γ i hit))))]

/-- All rational torsion readings are algebraic integers, including at primes dividing the
torsion order. The same complex section and cubical comparison work at every embedding. -/
theorem TorsionCharts.isIntegral_ratShift (D : M.TorsionCharts σ F S) (hS : M.line.IsSection S)
    (γ : Unit → E) : IsIntegral ℤ (ratShift γ F 0) := by
  obtain ⟨d, hd, hδ⟩ := exists_nat_pos_smul_mem_idealLattice γ
  apply New.isIntegral_of_forall_padicPlace_norm_le_one
  intro q hq v
  obtain ⟨x, hx, hzero⟩ := D.exists_integral_point hδ q
  obtain ⟨i, hi⟩ := M.line.exists_landsIn x
  rw [D.norm_ratShift_eq hS hd hδ hx hzero hi]
  exact (S i _ x).property

/-- An integral lift of a rational division label, with a chart at its reduction.
It contains no condition on the value of the vacuum section. -/
structure TorsionCharts.DivisionPoint (D : M.TorsionCharts σ F S) (p d : ℕ)
    [Fact p.Prime] [PadicPlace p] where
  label : Unit → E
  period : (d : E) • label ∈ idealLattice E Unit
  lift : Spec (CommRingCat.of embValRing) ⟶ M.X
  generic : specMap embValRing.subtype ≫ lift = D.point label
  killed : lift ≫ M.multiple d = integralBase σ p ≫ M.origin
  chart : M.chart
  lands : LandsIn lift (M.line.opens chart)

/-- Every rational division label has an integral lift and an integral chart at every
place. A basis at the lift is chosen independently of the value of the section. -/
def TorsionCharts.divisionPoint (D : M.TorsionCharts σ F S) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (δ : Unit → E) {d : ℕ} (hδ : (d : E) • δ ∈ idealLattice E Unit) : D.DivisionPoint p d :=
  let h := D.exists_integral_point hδ p
  let hi := M.line.exists_landsIn h.choose
  ⟨δ, hδ, h.choose, h.choose_spec.1, h.choose_spec.2, hi.choose, hi.choose_spec⟩

/-- The coefficient of the given section in the residue field at a division point. -/
def TorsionCharts.DivisionPoint.value {D : M.TorsionCharts σ F S} (P : D.DivisionPoint p N) :
    IsLocalRing.ResidueField (embValRing (p := p)) :=
  IsLocalRing.residue embValRing (S P.chart _ P.lift)

/-- A nonzero residue coefficient at a physical division point gives a unit rational
reading of the same section, even at a place dividing the division order. -/
theorem TorsionCharts.DivisionPoint.norm_ratShift_eq_one_of_value_ne_zero {D : M.TorsionCharts σ F S}
    (t : D.DivisionPoint p N) (hN : N ≠ 0) (hS : M.line.IsSection S) (h : t.value ≠ 0) :
    ‖ιₚ (ratShift t.label F 0)‖ = 1 := by
  rw [D.norm_ratShift_eq hS hN t.period t.generic t.killed t.lands]
  exact norm_unit ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp h)

/-- In Schrödinger coordinates over a field, translates of a nonzero vector are
detected by any nonzero linear functional. Distinct modulation characters are enough,
so the same calculation applies on the prime-to-characteristic grid in a special fibre. -/
theorem exists_nonzero_theta_translate {k H G : Type*} [Field k] [AddCommGroup H] [Fintype H]
    [Group G] (χ : H → G →* k) (hχ : Function.Injective χ) {s e : H → k}
    (hs : s ≠ 0) (he : e ≠ 0) :
    ∃ (a : H) (b : G), ∑ x, (e x * s (x + a)) * χ x b ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := Function.ne_iff.mp he
  obtain ⟨j, hj⟩ : ∃ j, s j ≠ 0 := Function.ne_iff.mp hs
  by_contra! h
  let c (x : H) := e x * s (x + (j - i))
  have hzero : ∑ x, c x • (⇑(χ x) : G → k) = 0 := by
    funext b
    simpa [c, Finset.sum_apply] using h (j - i) b
  have hlin := (linearIndependent_monoidHom G k).comp χ hχ
  have := Fintype.linearIndependent_iff.mp hlin c hzero i
  exact mul_ne_zero hi hj (by simpa [c] using this)

/-- Schrödinger coordinates on the prime-to-residue-characteristic division grid of the
reduced power of the section. In applications the order is three at two and two at odd
primes. The matrix coefficients are identified with section evaluations in fibre bases. -/
structure TorsionCharts.ResidueAction (D : M.TorsionCharts σ F S) (p order : ℕ)
    [Fact p.Prime] [PadicPlace p] where
  positions : Type
  [positionGroup : AddCommGroup positions]
  [finitePositions : Fintype positions]
  modulations : Type
  [modulationGroup : Group modulations]
  character : positions → modulations →* IsLocalRing.ResidueField (embValRing (p := p))
  distinct : Function.Injective character
  sectionVector : positions → IsLocalRing.ResidueField (embValRing (p := p))
  section_ne : sectionVector ≠ 0
  atOrigin : positions → IsLocalRing.ResidueField (embValRing (p := p))
  atOrigin_ne : atOrigin ≠ 0
  label : positions → modulations → Unit → E
  period : ∀ a b, (order : E) • label a b ∈ idealLattice E Unit
  action : ∀ a b, ∃ u : (IsLocalRing.ResidueField (embValRing (p := p)))ˣ,
    ∑ x, (atOrigin x * sectionVector (x + a)) * character x b =
      u.val * (D.divisionPoint p (label a b) (period a b)).value ^ order

attribute [instance] TorsionCharts.ResidueAction.positionGroup TorsionCharts.ResidueAction.finitePositions
  TorsionCharts.ResidueAction.modulationGroup

/-- A rational unit reading on the supplied division grid. -/
theorem TorsionCharts.ResidueAction.exists_unit_ratShift {D : M.TorsionCharts σ F S}
    (A : D.ResidueAction p N) (hN : N ≠ 0) (hS : M.line.IsSection S) :
    ∃ δ : Unit → E, (N : E) • δ ∈ idealLattice E Unit ∧ ‖ιₚ (ratShift δ F 0)‖ = 1 := by
  obtain ⟨a, b, hn⟩ := exists_nonzero_theta_translate A.character A.distinct A.section_ne A.atOrigin_ne
  obtain ⟨u, hu⟩ := A.action a b
  let t := D.divisionPoint p (A.label a b) (A.period a b)
  have hres : t.value ≠ 0 := by
    intro h
    apply hn
    rw [hu]
    change u.val * t.value ^ N = 0
    rw [h, zero_pow hN, mul_zero]
  exact ⟨t.label, t.period, t.norm_ratShift_eq_one_of_value_ne_zero hN hS hres⟩

/-- The exact finite integrality field of the stage theta model, on its chosen scalar.
The nonzero scalar clause of the stage contract is available independently of this bound. -/
theorem torsion_readings {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (a : ℂ) {F : (P.Φ s × Unit → ℂ) → ℂ}
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (D : M.TorsionCharts (E := P.E s) σ F S)
    (hF : F = a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) :
    ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s),
      ‖ιₚ (ratShift γ (a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ 1 := by
  intro p _ _ γ
  rw [← hF]
  exact norm_le_one_of_isIntegral ιₚ (D.isIntegral_ratShift hS γ)

/-- The exact rational unit-reading witness of the owner's primitive vacuum constructor.
Use three-division in residue characteristic two and two-division everywhere else. -/
theorem unit_reading {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (a : ℂ) {F : (P.Φ s × Unit → ℂ) → ℂ}
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (D : M.TorsionCharts (E := P.E s) σ F S)
    (hF : F = a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem)
    (actions : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], Nonempty (D.ResidueAction p (if p = 2 then 3 else 2))) :
    ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ∃ γ : Unit → P.E s,
      ‖ιₚ (ratShift γ (a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ = 1 := by
  intro p _ _
  obtain ⟨A⟩ := actions p
  have hpos : (if p = 2 then 3 else 2 : ℕ) ≠ 0 := by split <;> decide
  obtain ⟨γ, -, hγ⟩ := A.exists_unit_ratShift hpos hS
  exact ⟨γ, hF ▸ hγ⟩

end CubicalFibreModel
end ERH.VacuumDescent
