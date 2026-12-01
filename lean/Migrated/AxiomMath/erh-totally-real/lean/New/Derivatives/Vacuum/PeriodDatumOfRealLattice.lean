import New.Derivatives.Vacuum.RealLatticeCovolume
import Lib.CM.Colmez.UniformisationPeriodDatum

/-!
# The period datum of a model uniformised with the period lattice of the Weil dictionary

Let `A` be a commutative group scheme over `Spec 𝓞 K` with a chart `z` at the origin of its
generic fibre indexed by `InfinitePlace E × Unit`, `E` a CM field with Weil data, and let the
complex fibre of `A` at an embedding `σ` have a uniformisation (`New.Uniformisation`) by
`ℂ^(Φ × Unit)` whose period lattice is `realLattice E Unit` — the shape of the hypotheses `u`,
`lat` of the endpoint. Then `(P, 1)` is a period datum of `(A, z)` at `σ` for an invertible
matrix `P` (`exists_isPeriodDatum_one_of_realLattice`): the scalar of the Faltings metric is
`κ = 1`, because the period lattice has covolume `π ^ g` (`covolume_realLattice`).
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField MeasureTheory

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {O : Type} [Ring O] [ModuleObj O A] {σ : K →+* ℂ}
  {A' : Over (Spec (of ℂ))} [AddObj A'] [ModuleObj O A']
  {p : (Over.map (complexBase σ)).obj A' ⟶ A}
  {E : Type} [Field E] [CMType E] [WeilData E] [DecidableEq (InfinitePlace E × Unit)]
  {V : A.left.Opens} {z : InfinitePlace E × Unit → Γ(A.left, V)}
  {m : O → Matrix (InfinitePlace E × Unit) (InfinitePlace E × Unit) (of K)}

/-- **A period datum with `κ = 1`** from a uniformisation of the complex fibre whose period
lattice is the lattice of the Weil dictionary. -/
theorem exists_isPeriodDatum_one_of_realLattice (hz : IsLieChart A (genericBase K) V z m)
    (hp : IsGroupBaseChange (complexBase σ) p)
    (u : Uniformisation A' (InfinitePlace E × Unit → ℂ))
    (hlat : u.lattice = realLattice E Unit) :
    ∃ P : Matrix (InfinitePlace E × Unit) (InfinitePlace E × Unit) ℂ,
      P.det ≠ 0 ∧ IsPeriodDatum A z σ P 1 := by
  let e : (InfinitePlace E × Unit → ℂ) →+ (Over.mk (complexBase σ) ⟶ A) :=
    (fibrePointEquiv hp).toAddMonoidHom.comp u.expMap
  have h_left (v : InfinitePlace E × Unit → ℂ) :
      (e v).left = atGeneric u.expMap v ≫ p.left := by
    change (fibrePointEquiv hp (u.expMap v)).left = _
    rw [fibrePointEquiv_left]
    rfl
  have h_fun : (fun v ↦ (e v).left) = fun v ↦ atGeneric u.expMap v ≫ p.left := funext h_left
  have h_ker (w : InfinitePlace E × Unit → ℂ) : e w = 0 ↔ w ∈ u.lattice := by
    change fibrePointEquiv hp (u.expMap w) = 0 ↔ _
    rw [map_eq_zero_iff _ (fibrePointEquiv hp).injective, u.eq_zero_iff]
  have h_hol (w : InfinitePlace E × Unit → ℂ) : HolomorphicAt (fun v ↦ (e v).left) w := by
    rw [h_fun]
    exact (u.holomorphicAt w).comp_hom p.left
  have h_imm : IsHolomorphicImmersionAt (fun v ↦ (e v).left) 0 := by
    rw [h_fun]
    exact u.isHolomorphicImmersionAt_of_isPullback hp.isPullback 0
  have h_univ {W : Type} [FinComplexSpace W] (γ : W →+ (Over.mk (complexBase σ) ⟶ A))
      (hγ : HolomorphicAt (fun v ↦ (γ v).left) 0) :
      ∃ F : W →L[ℂ] (InfinitePlace E × Unit → ℂ), ∀ v, e (F v) = γ v := by
    let γ' : W →+ ComplexPoint A' := (fibrePointEquiv hp).symm.toAddMonoidHom.comp γ
    have hγ'_left (v : W) : (γ' v).left ≫ p.left = (γ v).left := by
      rw [← fibrePointEquiv_left hp]
      exact congrArg CommaMorphism.left ((fibrePointEquiv hp).apply_symm_apply (γ v))
    have hγ'_hol : HolomorphicAt (atGeneric γ') 0 := by
      refine HasGermAt.of_complexFibre hp.isPullback (φ := fun v ↦ (γ' v).left)
        (fun v ↦ ?_) ?_
      · simp
      · rw [show (fun v ↦ (γ' v).left ≫ p.left) = fun v ↦ (γ v).left from funext hγ'_left]
        exact hγ
    obtain ⟨F, hF⟩ := u.universal γ' hγ'_hol
    refine ⟨F, fun v ↦ ?_⟩
    change fibrePointEquiv hp (u.expMap (F v)) = γ v
    rw [hF v]
    exact (fibrePointEquiv hp).apply_symm_apply (γ v)
  -- a fundamental domain of the period lattice; its volume is `π ^ g`
  obtain ⟨D, hD, -⟩ := exists_fundamentalDomain u.lattice
  have hD_vol : volume D = ENNReal.ofReal (Real.pi ^ Fintype.card (InfinitePlace E)) := by
    have hD' : IsAddFundamentalDomain (realLattice E Unit).toAddSubgroup D volume := by
      rw [← hlat]
      exact hD
    exact covolume_realLattice hD'
  have h_card : Fintype.card (InfinitePlace E × Unit) = Fintype.card (InfinitePlace E) := by
    rw [Fintype.card_prod, Fintype.card_unit, mul_one]
  have hκ : (1 : ℝ) ^ Fintype.card (InfinitePlace E × Unit) =
      Real.pi ^ Fintype.card (InfinitePlace E × Unit) / (volume D).toReal := by
    rw [hD_vol, ENNReal.toReal_ofReal (pow_pos Real.pi_pos _).le, h_card, one_pow,
      div_self (pow_pos Real.pi_pos _).ne']
  -- the inverse of the derivative of the chart along the family
  let J := LinearEquiv.ofInjectiveEndo (chartDeriv z σ e)
    (chartDeriv_injective (O := O) hz σ e h_imm)
  have hJ (w : InfinitePlace E × Unit → ℂ) : chartDeriv z σ e (J.symm w) = w :=
    J.apply_symm_apply w
  refine ⟨LinearMap.toMatrix' (J.symm : (InfinitePlace E × Unit → ℂ) →ₗ[ℂ]
        (InfinitePlace E × Unit → ℂ)), ?_,
    e, u.lattice, D, h_ker, (fibrePointEquiv hp).surjective.comp u.surjective, h_hol, hD, hκ,
    fun w i ↦ ?_, inferInstance, h_univ⟩
  · have h_mul : LinearMap.toMatrix' (J.symm : (InfinitePlace E × Unit → ℂ) →ₗ[ℂ]
        (InfinitePlace E × Unit → ℂ)) *
        LinearMap.toMatrix' (J : (InfinitePlace E × Unit → ℂ) →ₗ[ℂ]
        (InfinitePlace E × Unit → ℂ)) = 1 := by
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
    exact Matrix.det_ne_zero_of_right_inverse h_mul
  · rw [LinearMap.toMatrix'_mulVec, ← chartDeriv_apply]
    exact congrFun (hJ w) i

end New.Arakelov
