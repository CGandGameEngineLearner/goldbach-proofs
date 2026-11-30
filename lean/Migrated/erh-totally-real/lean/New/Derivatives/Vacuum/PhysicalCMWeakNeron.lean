import Lib.Shimura.WeakNeron.ProjectiveCharts.WeakModel
import New.Derivatives.Vacuum.PhysicalCMProjectiveDescent
import New.Derivatives.Vacuum.PhysicalCMStrictLocal

/-! # Weak Néron models of the marked half-ideal at every finite place -/

noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory New New.Variety NumberField IsLocalRing
namespace ERH.CMReduction

/-- The projective number-field descent has actual completed good models
on a cofinite open. At every finite place, the same group over the inertia
field has a finite family of smooth separated models with irreducible
special fibres satisfying weak Néron lifting, and the full torsion counts
for infinitely many levels prime to the residue characteristic. -/
theorem exists_cmVariety_weakNeron {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (s : ℕ) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (X : Over (Spec (.of K)))
      (_ : IsAbelianScheme X) (_ : ModuleObj (𝓞 (P.E s)) X)
      (p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X),
      IsGroupBaseChange (R := 𝓞 (P.E s)) _ p ∧
      ∃ (W : (Spec (.of (𝓞 K))).Opens) (_ : Algebra K Ω),
        (W : Set (Spec (.of (𝓞 K))))ᶜ.Finite ∧
        (∀ v : FinPlace K, (⟨v.asIdeal,v.isPrime⟩ : PrimeSpectrum (𝓞 K)) ∈ W →
          ModelDescent.HasCompleteGoodModelAt X v) ∧
        ∀ (v : FinPlace K) (A : ClosurePlace), IsPlaceOver A v →
          ∃ T : IntermediateField K Ω, FiniteDimensional K T ∧
            let F := (IntermediateField.fixedField (inertiaGroup Gal(Ω/T) A)).restrictScalars K
            let V := A.comap F.val.toRingHom
            let Y := (Over.pullback (specMap (algebraMap K F))).obj X
            IsDiscreteValuationRing V ∧ HenselianLocalRing V ∧ IsAlgClosed (ResidueField V) ∧
            IsFractionRing V F ∧
            {m : ℕ | (m : ResidueField V) ≠ 0 ∧ Nat.card {x : 𝟙_ _ ⟶ Y // m • x = 0} =
              m ^ (2 * Fintype.card (InfinitePlace (P.E s)))}.Infinite ∧
            ∃ (n : ℕ) (M : Fin n → WeakNeron.Model V Y),
              (∀ i, (M i).Irr) ∧ WeakNeron.HasWeakNeronLifting M := by
  obtain ⟨K,_,X,_,_,p,hp,dim,ι,_,L,emb⟩ := exists_projective_cmVariety_numberField P s
  obtain ⟨_,W,_,ne,B,_,_,q,hq⟩ := ModelDescent.exists_good_principal_open X
  let _ := (IsAlgClosed.lift : K →ₐ[ℚ] Ω).toRingHom.toAlgebra
  have : IsAlgClosure K Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  refine ⟨K,inferInstance,X,inferInstance,inferInstance,p,hp,W,inferInstance,
    (DedekindSpec.finite_compl_and_closed_of_isOpen_nonempty W ne).1,
    ModelDescent.hasCompleteGoodModelAt_of_mem_open X B hq,fun v A hv ↦ ?_⟩
  have unit : A.valuation ((v.q+1 : ℕ) : Ω) = 1 := by
    rw [Nat.cast_add_one,A.valuation.map_add_eq_of_lt_right (by simpa using hv.valuation_q_lt_one),map_one]
  obtain ⟨T,fin,dvr,hen,ac,frac,counts⟩ := physicalDivision_strictLocal_counts P s hp dim hv
    (show 1 < v.q+1 by have := v.one_lt_q; omega) unit
  let F := (IntermediateField.fixedField (inertiaGroup Gal(Ω/T) A)).restrictScalars K
  let V := A.comap F.val.toRingHom
  let f := specMap (algebraMap K F)
  let Y := (Over.pullback f).obj X
  have e := emb.of_isPullback (IsPullback.of_hasPullback X.hom f)
  exact ⟨T,fin,dvr,hen,ac,frac,counts,WeakNeron.exists_weakNeron V F inferInstance Y
    (inferInstanceAs (Smooth (CategoryTheory.Limits.pullback.snd X.hom f))) e⟩

end ERH.CMReduction
