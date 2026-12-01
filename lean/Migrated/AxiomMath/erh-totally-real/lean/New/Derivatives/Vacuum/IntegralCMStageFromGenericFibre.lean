import Lib.Shimura.AbelianScheme.GenericOverlap
import New.Derivatives.Vacuum.IntegralCMStage

/-! # The marked integral theta stage from a common arithmetic generic fibre -/

noncomputable section
open AlgebraicGeometry CategoryTheory New New.Space NumberField
namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- The generic identifications of the local models determine the comparison
maps used in the integral stage. The marked complex uniformisation is over
the same number-field group, with the same action and exponential. -/
theorem exists_integralCMStage_of_common_generic_fibre
    {K : IntermediateField ℚ ℂ} [NumberField K] {P : Parameters k} {s : ℕ}
    (U₀ : (Spec (CommRingCat.of (𝓞 K))).Opens)
    (hU₀ : (U₀ : Set (Spec (CommRingCat.of (𝓞 K)))).Nonempty) (A₀ : Over (U₀ : Scheme.{0})) [IsAbelianScheme A₀] [ModuleObj (𝓞 (P.E s)) A₀]
    (U : {x : Spec (CommRingCat.of (𝓞 K)) // x ∉ U₀} → (Spec (CommRingCat.of (𝓞 K))).Opens)
    (mem : ∀ w, w.1 ∈ U w) (A : ∀ w, Over (U w : Scheme.{0}))
    [∀ w, IsAbelianScheme (A w)] [∀ w, ModuleObj (𝓞 (P.E s)) (A w)]
    (X : Over (Spec (.of K))) [AddObj X] [ModuleObj (𝓞 (P.E s)) X]
    {p₀ : (Over.map (genericInclOfNonempty (K := K) U₀ hU₀)).obj X ⟶ A₀}
    (hp₀ : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p₀)
    (p : ∀ w, (Over.map (genericInclOfNonempty (K := K) (U w) ⟨w.1, mem w⟩)).obj X ⟶ A w)
    (hp : ∀ w, IsGroupBaseChange (R := 𝓞 (P.E s)) _ (p w))
    {Q : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 (P.E s)) Q]
    (π : (Over.map (specMap K.val.toRingHom)).obj Q ⟶ X)
    (hQ : IsGroupBaseChange (R := 𝓞 (P.E s)) _ π)
    (u : Uniformisation Q (P.Φ s × Unit → ℂ)) (lat : u.lattice = realLattice (P.E s) Unit)
    (cm : ∀ (a : 𝓞 (P.E s)) z, u.expMap (cmActionFock (P.E s) Unit a z) = a • u.expMap z)
    {J₀ : Type} [Finite J₀] {N : LineBundle Q.left J₀} (emb : N.IsProjEmbedding Q.hom)
    (par : N.picClass.ParallelogramLaw) (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    ∃ (I : Type) (_ : Fintype I) (L : LineBundle Q.left I),
      HasPolarizedProjectivePower (E := P.E s) L (atGeneric (O := ℂ) u.expMap) 2 ∧
      (L.pull (-𝟙 Q).left).IsIsomorphic L ∧
      ∃ (B : Over (Spec (CommRingCat.of (𝓞 K)))) (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 (P.E s)) B)
        (e : Q ≅ (Over.pullback (complexBase K.val.toRingHom)).obj B), IsLinear (R := 𝓞 (P.E s)) e.hom ∧
        ∀ {J : Type} (R : LineBundle B.left J), R.picClass.CubeLaw →
          (∃ x : ComplexPoint ((Over.pullback (complexBase K.val.toRingHom)).obj B),
            (L.pull e.inv.left).picClass =
              ((R.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app B).left).pull (translation x).left).picClass) →
          ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧ coeff ≤ F ∧
            ∀ (T : IntermediateField ℚ ℂ) [NumberField T], F ≤ T → ∃ G : IntegralCMStage P s T,
              G.HasHalfReadings ∧ ∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj G.principal.group ≅ Q,
                ∀ z, G.uniformisation.expMap z ≫ i.hom = u.expMap z := by
  classical
  choose W ne loc ini ψ lin using fun w ↦
    ModelDescent.exists_linear_overlap_of_generic_fibre (A w) A₀ (genericInclOfNonempty_comp _ _)
      (genericInclOfNonempty_comp _ _) (hp w) hp₀
  obtain ⟨π₀, hQ₀, _⟩ := ModelDescent.compose_linear_base_changes rfl hQ hp₀
  exact exists_integralCMStage_of_goodOpens U₀ hU₀ A₀ U mem A W ne loc ini ψ lin
    π₀ hQ₀ u lat cm emb par coeff

end ERH.VacuumDescent.CubicalFibreModel
