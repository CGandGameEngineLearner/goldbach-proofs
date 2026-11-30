import Lib.Weil.Construction.ThetaDictionary
import Lib.Shimura.Uniformisation.LieChartDerivative
import Lib.Shimura.AbelianScheme.MarkedTangentCoordinates

/-!
# Fock coordinate of the quotient-dual tangent

The complex derivative of an integral Lie chart identifies the tangent of the
uniformisation with the chart columns. On the rank-one Weil space, the CM
action is diagonal in the coordinates of `realImage`. Distinct infinite places
already differ on an algebraic integer. Hence the inverse derivative of any
marked tangent is supported on its marked coordinate.
-/

noncomputable section

namespace New

open CategoryTheory AlgebraicGeometry NumberField Matrix CommRingCat Over

variable {E : Type} [Field E] [CMType E]

/-- Complex-linear CM multiplication in the coordinates of the rank-one Weil
theta function. -/
def fockCMAction (a : 𝓞 E) :
    (InfinitePlace E × Unit → ℂ) →L[ℂ] (InfinitePlace E × Unit → ℂ) :=
  ContinuousLinearMap.pi fun t ↦ Φ t.1 a.val • ContinuousLinearMap.proj t

@[simp] theorem fockCMAction_apply (a : 𝓞 E) (v : InfinitePlace E × Unit → ℂ)
    (t : InfinitePlace E × Unit) : fockCMAction a v t = Φ t.1 a.val * v t := rfl

/-- On rational vectors this is the CM action on the literal real image in
the Weil dictionary, including its idele scale. -/
theorem fockCMAction_realImage [WeilData E] (a : 𝓞 E) (γ : Unit → E) :
    fockCMAction a (realImage γ) = realImage (a.val • γ) := by
  ext t
  exact (realImage_smul_apply γ a.val t).symm

/-- The rational labels of the native Weil theta function are dense in its
complex uniformising space. This includes the scale idele in every place. -/
theorem denseRange_realImage {n : Type} [Fintype n] [WeilData E] :
    DenseRange (realImage (E := E) (n := n)) := by
  classical
  have hunit : IsUnit (realImage fun _ : n ↦ (1 : E)) := by
    simp [Pi.isUnit_iff, realImage_apply, scaleIdele_fst_ne_zero]
  let Q : Variety.RealVectors E n ≃L[ℝ] (InfinitePlace E × n → ℂ) :=
    ((LinearEquiv.curry ℝ ℂ n (InfinitePlace E)).symm ≪≫ₗ
      LinearEquiv.funCongrLeft ℝ ℂ (Equiv.prodComm (InfinitePlace E) n) ≪≫ₗ
      hunit.unit.mulLeftLinearEquiv ℝ _).toContinuousLinearEquiv
  have heq : realImage (E := E) (n := n) = Q ∘ Variety.toRealVectors := by
    funext γ i
    simp [Q, realImage_apply, div_eq_inv_mul, Function.uncurry, Variety.toRealVectors]
  rw [heq]
  exact Q.surjective.denseRange.comp Variety.denseRange_toRealVectors Q.continuous

open CategoryTheory AlgebraicGeometry MonoidalCategory in
/-- The CM action on rational labels of the torus determines its lift on
every Fock tangent direction. The proof lifts the endomorphism through the
uniformisation and uses the closed period lattice to extend the equality
from the dense rational labels. -/
theorem Uniformisation.fockCMAction_of_rational_readings [WeilData E]
    {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [ModuleObj (𝓞 E) A]
    (u : Uniformisation A (InfinitePlace E × Unit → ℂ))
    (h : ∀ (a : 𝓞 E) (γ : Unit → E),
      u.expMap (realImage (a.val • γ)) = a • u.expMap (realImage γ)) (a : 𝓞 E)
    (Y : InfinitePlace E × Unit → ℂ) :
    u.expMap (fockCMAction a Y) = a • u.expMap Y := by
  obtain ⟨F, hF⟩ := u.universal ((IsAddMonHom.addMonoidHom (a • 𝟙 A) _).comp u.expMap)
    (by simpa only [atGeneric_eq] using! (u.immersive 0).1.comp_hom _)
  have hF' (W) : u.expMap (F W) = a • u.expMap W := by simpa using hF W
  let : DiscreteTopology u.lattice.toAddSubgroup := (inferInstance : DiscreteTopology u.lattice)
  have hclosed : IsClosed {W | (fockCMAction a - F) W ∈ u.lattice} :=
    u.lattice.toAddSubgroup.isClosed_of_discreteTopology.preimage (fockCMAction a - F).continuous
  have hmem : (fockCMAction a - F) Y ∈ u.lattice := isClosed_property
    (denseRange_realImage (E := E) (n := Unit)) hclosed (fun γ ↦ (u.eq_zero_iff _).mpr (by
      rw [sub_apply, map_sub, fockCMAction_realImage, h, hF', sub_self])) Y
  have hz := (u.eq_zero_iff _).mp hmem
  simpa only [sub_apply, map_sub, sub_eq_zero, hF'] using hz

private theorem exists_integer_separating_places {w τ : InfinitePlace E} (hw : w ≠ τ) :
    ∃ a : 𝓞 E, Φ w a.val ≠ Φ τ a.val := by
  by_contra! heq
  have h : Φ w = Φ τ := IsFractionRing.ringHom_ext (A := 𝓞 E) heq
  exact hw (by simpa only [mk_Φ] using congrArg InfinitePlace.mk h)

/-- All CM eigen-equations force support in the marked Fock coordinate. -/
theorem fockCMAction_eigen_iff (τ : InfinitePlace E) (Y : InfinitePlace E × Unit → ℂ) :
    (∀ a : 𝓞 E, fockCMAction a Y = Φ τ a.val • Y) ↔
      Y = Pi.single (τ, ()) (Y (τ, ())) := by
  classical
  constructor
  · intro h
    ext ⟨w, ⟨⟩⟩
    by_cases hw : w = τ
    · simp [hw]
    · obtain ⟨a, ha⟩ := exists_integer_separating_places hw
      have eqn := congrFun (h a) (w, ())
      change Φ w a.val * Y (w, ()) = Φ τ a.val * Y (w, ()) at eqn
      have : Y (w, ()) = 0 := (mul_eq_zero.mp (by simpa [sub_mul] using sub_eq_zero.mpr eqn :
        (Φ w a.val - Φ τ a.val) * Y (w, ()) = 0)).resolve_left (sub_ne_zero.mpr ha)
      simp [this, hw]
  · intro h a
    conv_lhs => rw [h]
    conv_rhs => rw [h]
    ext ⟨w, ⟨⟩⟩
    by_cases hw : w = τ
    · simp [hw]
    · simp [hw]

/-- In a CM-equivariant chart derivative the marked eigenspace is generated
by the derivative of the corresponding Fock coordinate direction. -/
private theorem fock_chart_eigenline {d : ℕ}
    (D : (InfinitePlace E × Unit → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
    (m : 𝓞 E → Matrix (Fin d) (Fin d) ℂ)
    (hD : ∀ a Y, D (fockCMAction a Y) = m a *ᵥ D Y)
    (τ : InfinitePlace E) (u : Fin d → ℂ) :
    (∀ a : 𝓞 E, m a *ᵥ u = Φ τ a.val • u) ↔
      ∃ q : ℂ, u = q • D (Pi.single (τ, ()) 1) := by
  classical
  have hsingle (q : ℂ) : Pi.single (τ, ()) q = q • Pi.single (τ, ()) (1 : ℂ) := by
    simpa only [smul_eq_mul, mul_one] using Pi.single_smul' (τ, ()) q (1 : ℂ)
  constructor
  · intro h
    have he (a : 𝓞 E) : fockCMAction a (D.symm u) = Φ τ a.val • D.symm u := by
      apply D.injective
      simpa only [hD, D.apply_symm_apply, map_smul] using h a
    have hy := (fockCMAction_eigen_iff τ (D.symm u)).mp he
    refine ⟨D.symm u (τ, ()), ?_⟩
    rw [hsingle (D.symm u (τ, ()))] at hy
    simpa only [D.apply_symm_apply, map_smul] using congrArg D hy
  · rintro ⟨q, rfl⟩ a
    have he := (fockCMAction_eigen_iff τ (Pi.single (τ, ()) (1 : ℂ))).mpr (by simp)
    rw [mulVec_smul, ← hD, he, map_smul, smul_comm]

open PointFn in
/-- A smooth integral model with the rank-one CM uniformisation has one chart
and one actual chart derivative for all integral markings. Each primitive
quotient-dual column is the derivative of its unique nonzero marked Fock
direction. The eigenspace dimension and the Fock support are proved from the
CM action on the uniformisation. -/
theorem Uniformisation.exists_primitive_marked_fock_chart
    {S : Scheme} {A : Over S} [AddObj A] [ModuleObj (𝓞 E) A]
    {B : CommRingCat} [IsDomain B] [ValuationRing B] (K : Type) [Field K]
    [Algebra B K] [IsFractionRing B K] [Algebra K ℂ]
    (s : Spec B ⟶ S) {t : Spec (CommRingCat.of ℂ) ⟶ S}
    (ht : Spec.map (ofHom ((algebraMap K ℂ).comp (algebraMap B K))) ≫ s = t)
    {A₀ : Over (Spec (CommRingCat.of ℂ))} [AddObj A₀] [ModuleObj (𝓞 E) A₀]
    (u : Uniformisation A₀ (InfinitePlace E × Unit → ℂ))
    (hF : ∀ (a : 𝓞 E) Y, u.expMap (fockCMAction a Y) = a • u.expMap Y)
    {p : (Over.map t).obj A₀ ⟶ A} (hbc : IsGroupBaseChange (R := 𝓞 E) t p)
    {d : ℕ} (hd : Module.finrank ℂ (InfinitePlace E × Unit → ℂ) = d)
    (hsmooth : SmoothOfRelativeDimension d A.hom) :
    ∃ (U : A.left.Opens) (z : Fin d → Γ(A.left, U))
      (m : 𝓞 E → Matrix (Fin d) (Fin d) B)
      (D : (InfinitePlace E × Unit → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)),
      IsLieChart A s U z m ∧
      (∀ Y i, D Y i = fderiv ℂ (fun w ↦ ofSection (z i) _ (atGeneric u.expMap w ≫ p.left)) 0 Y) ∧
      ∀ (τ : InfinitePlace E) (χ : 𝓞 E →+* B),
        (∀ a, algebraMap K ℂ (algebraMap B K (χ a)) = Φ τ a.val) →
        ∃ (j : Fin d) (v : Fin d → B) (q : ℂ), v j = 1 ∧ q ≠ 0 ∧
          D (Pi.single (τ, ()) q) = (algebraMap K ℂ).comp (algebraMap B K) ∘ v ∧
          Module.Dual.eval B _ v ∈ (MarkedCotangent.quotientMap (chartCotangentAction m) χ).dualMap.range ∧
          ∀ w : Fin d → B, (∀ a, m a *ᵥ w = χ a • w) ↔ w = w j • v := by
  classical
  let g := (algebraMap K ℂ).comp (algebraMap B K)
  obtain ⟨U, z, m, hchart⟩ := exists_isLieChart (O := 𝓞 E) hsmooth s
  have H : IsLieChart A s U z m := by simpa using hchart (φ := 𝟙 B) (by simp : Spec.map (𝟙 B) ≫ s = s)
  obtain ⟨D, hder, hD⟩ := u.exists_lieChartDerivative hF (hchart ht) hbc hd
  refine ⟨U, z, m, D, H, hder, fun τ χ hχ ↦ ?_⟩
  let Z := D (Pi.single (τ, ()) 1)
  have hZ : Z ≠ 0 := by
    intro hz
    have h := (map_eq_zero_iff D D.injective).mp hz
    simpa using congrFun h (τ, ())
  have hline (Y : Fin d → ℂ) :
      (∀ a, (m a).map g *ᵥ Y = algebraMap K ℂ (algebraMap B K (χ a)) • Y) ↔
        ∃ q : ℂ, Y = q • Z := by
    simpa only [hχ] using fock_chart_eigenline D (fun a ↦ (m a).map g) hD τ Y
  obtain ⟨j, v, hj, hq, he⟩ := exists_valuation_column_of_geometric_line m χ Z hZ hline
  have hv := (he v).mpr (by simp [hj])
  obtain ⟨q, h⟩ := (hline (g ∘ v)).mp (fun a ↦ by
    funext i
    rw [← g.map_mulVec, hv]
    exact map_mul _ _ _)
  refine ⟨j, v, q, hj, ?_, ?_, hq, he⟩
  · intro hz
    simpa [hz, hj] using congrFun h j
  · rw [show Pi.single (τ, ()) q = q • Pi.single (τ, ()) (1 : ℂ) by
          simpa only [smul_eq_mul, mul_one] using Pi.single_smul' (τ, ()) q (1 : ℂ), map_smul]
    exact h.symm

end New
