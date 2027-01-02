-- Adapted from community proof Conjectures.LanglandsBridges.V4WeilTraceDegreeUntwisting.GlobalNormCenterBase.
-- Source revision da4c652d57551e422ac6a4b3a34e0672214c5ec9, original SHA256 85c6249bad0e20429398e2fc0f56f6447d81b35d2959212157834cb776cfb80f.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.Degree
import Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity.Finite
import Conjectures.LanglandsBridges.V4TorusAdelicMatrixDescent
import Conjectures.LanglandsBridges.V4TorusDualLatticeCocycle
import Conjectures.LanglandsBridges.V4GeometricWeilDegreeGraph
import Conjectures.LanglandsBridges.V4LocalTwistedSatakeInjectivity
import Conjectures.LanglandsBridges.V4LocalSphericalCharacterRealization

/-!
Global norm homomorphism, degree proportionality, and central Weil cocycle
construction for `V4WeilTraceDegreeUntwisting`.

Given the four modular inputs (Picard finiteness / degree proportionality on
global function fields, centrality of cocharacters in `Z_X` over `G` and `L`,
and local extraction / central-coroot decomposition), this module constructs
the exact splitting field `L₀`, the adelic norm homomorphism `Norm_e`, the
Galois-invariant central element `Z₀ ∈ Z(L)^Γ`, and the central Weil cocycle
`η g := Z₀ ^ (degW g)` satisfying all five cocycle and local twisted-conjugacy
properties needed by the trace untwisting pipeline.
-/

namespace V4WTDU
namespace GlobalNormCenter
noncomputable section

open Filter Topology
open scoped BigOperators Classical

/-! ### Section 1: Exact splitting field `L₀` and global function field structure -/

section SplittingField

/-- From `IsOpen (σ.ker : Set Γ)`, construct a finite Galois extension `L₀ / F`
inside `AlgebraicClosure F` whose fixing subgroup is *exactly* `σ.ker`. -/
lemma exists_exact_splitting_field (p n : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [CharP F p]
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (ho : IsOpen (σ.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))) :
    ∃ L₀ : IntermediateField F (AlgebraicClosure F),
      FiniteDimensional F L₀ ∧ IsGalois F L₀ ∧
      ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        g ∈ L₀.fixingSubgroup ↔ σ g = 1 := by
  obtain ⟨N₀, hN₀_fd, hN₀_gal, hN₀_ker⟩ := TcV.finite_ker p σ ho
  let D₀ : Subgroup (N₀ ≃ₐ[F] N₀) := σ.ker.map (AlgEquiv.restrictNormalHom N₀)
  have : D₀.Normal := Subgroup.Normal.map (inferInstance : σ.ker.Normal)
    (AlgEquiv.restrictNormalHom N₀) (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F))
  let L₀ : IntermediateField F (AlgebraicClosure F) :=
    (IntermediateField.fixedField σ.ker) ⊓ N₀
  have hL₀_eq : L₀ = IntermediateField.lift (IntermediateField.fixedField D₀) :=
    InfiniteGalois.restrict_fixedField σ.ker N₀
  have hL₀_fd : FiniteDimensional F L₀ := by
    rw [hL₀_eq]
    exact Module.Finite.equiv
      (IntermediateField.liftAlgEquiv (IntermediateField.fixedField D₀)).toLinearEquiv
  have hL₀_gal : IsGalois F L₀ := by
    rw [hL₀_eq]
    exact IsGalois.of_algEquiv
      (IntermediateField.liftAlgEquiv (IntermediateField.fixedField D₀))
  refine ⟨L₀, hL₀_fd, hL₀_gal, fun g => ⟨?_, ?_⟩⟩
  · intro hg
    have hg' : g.restrictNormal N₀ ∈ (IntermediateField.fixedField D₀).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have hxL : (x : AlgebraicClosure F) ∈ L₀ := by
        rw [hL₀_eq]
        exact (IntermediateField.liftAlgEquiv (IntermediateField.fixedField D₀) ⟨x, hx⟩).property
      have hgx : g (x : AlgebraicClosure F) = x :=
        (IntermediateField.mem_fixingSubgroup_iff L₀ g).mp hg _ hxL
      apply Subtype.ext
      exact (AlgEquiv.restrictNormal_apply N₀ g x).trans hgx
    rw [IntermediateField.fixingSubgroup_fixedField D₀] at hg'
    obtain ⟨h, hh_ker, hh_eq⟩ := hg'
    have hfix : ∀ y : N₀, (h⁻¹ * g) y.val = y.val := by
      intro y
      have h1 : (h⁻¹ * g).restrictNormal N₀ = 1 := by
        change (AlgEquiv.restrictNormalHom N₀) (h⁻¹ * g) = 1
        rw [map_mul, map_inv, hh_eq]
        change (g.restrictNormal N₀)⁻¹ * g.restrictNormal N₀ = 1
        exact inv_mul_cancel _
      have h2 := congrArg (fun f : N₀ ≃ₐ[F] N₀ => (f y).val) h1
      simpa only [AlgEquiv.restrictNormal_apply, AlgEquiv.one_apply] using h2
    have hσ_mul : σ (h⁻¹ * g) = 1 := hN₀_ker (h⁻¹ * g) hfix
    rw [map_mul, map_inv, show σ h = 1 from hh_ker, inv_one, one_mul] at hσ_mul
    exact hσ_mul
  · intro hσ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact (IntermediateField.mem_fixedField_iff σ.ker x).mp hx.1 g hσ

/-- For any finite extension `L₀` of a function field `F` over `ZMod p`, the algebraic
closure `k₀` of `ZMod p` in `L₀` is finite and makes `L₀` a global function field over `k₀`. -/
lemma mk_global_function_field (p : ℕ) [hp : Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (L₀ : Type) [Field L₀] [Algebra F L₀] [FiniteDimensional F L₀] :
    ∃ (k₀ : Type) (_ : Field k₀) (_ : Algebra k₀ L₀) (_ : Algebra (RatFunc k₀) L₀)
      (_ : LB4Liuxiv.IsGlobalFunctionField k₀ L₀) (d₀ : ℕ),
      0 < d₀ ∧ Nat.card k₀ = p ^ d₀ := by
  let : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  let : Algebra (RatFunc (ZMod p)) L₀ :=
    ((algebraMap F L₀).comp (algebraMap (RatFunc (ZMod p)) F)).toAlgebra
  have : IsScalarTower (RatFunc (ZMod p)) F L₀ :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FunctionField (ZMod p) L₀ := Module.Finite.trans F L₀
  let : Algebra (ZMod p) L₀ :=
    ((algebraMap (RatFunc (ZMod p)) L₀).comp (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
  have : IsScalarTower (ZMod p) (RatFunc (ZMod p)) L₀ :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : CharP L₀ p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) L₀) p hp.out.ne_zero
  let K : IntermediateField (ZMod p) L₀ := algebraicClosure (ZMod p) L₀
  let y : L₀ := algebraMap (RatFunc (ZMod p)) L₀ RatFunc.X
  have hy : Transcendental (ZMod p) y :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc (ZMod p)) L₀).injective).mpr
      RatFunc.transcendental_X
  have hyK : Transcendental K y := hy.algebraicClosure
  have hK_fd : FiniteDimensional (ZMod p) K := by
    let b := Module.Basis.ofVectorSpace (ZMod p) K
    have hli : LinearIndependent (RatFunc (ZMod p)) (fun i => (b i : L₀)) := by
      rw [linearIndependent_iff']
      intro s f hf j hj
      let D : Polynomial (ZMod p) := ∏ i ∈ s, (f i).denom
      have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => RatFunc.denom_ne_zero (f i)
      have hnum (i : _) (hi : i ∈ s) :
          ∃ q : Polynomial (ZMod p),
            algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) q =
              f i * algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) D := by
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (f i).denom) hi
        change D = (f i).denom * c at hc
        refine ⟨(f i).num * c, ?_⟩
        have hd0 : (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) (f i).denom ≠ 0 :=
          (map_ne_zero_iff _ (RatFunc.algebraMap_injective (ZMod p))).mpr (RatFunc.denom_ne_zero _)
        rw [map_mul, hc, map_mul, ← mul_assoc]
        congr 1
        have hnd := RatFunc.num_div_denom (f i)
        calc (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) (f i).num
            = ((algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) (f i).num /
                (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) (f i).denom) *
                (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) (f i).denom :=
              (div_mul_cancel₀ _ hd0).symm
          _ = f i * (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) (f i).denom := by
              rw [hnd]
      choose q hq using fun i : s => hnum i.val i.property
      let q' : _ → Polynomial (ZMod p) := fun i => if hi : i ∈ s then q ⟨i, hi⟩ else 0
      have hq' (i : _) (hi : i ∈ s) :
          algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (q' i) =
            f i * algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) D := by
        simp only [q', dite_eq_left hi]; exact hq ⟨i, hi⟩
      have haeval (r : Polynomial (ZMod p)) :
          algebraMap (RatFunc (ZMod p)) L₀ (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) r) =
            Polynomial.aeval y r := by
        induction r using Polynomial.induction_on' with
        | add r₁ r₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | monomial n a =>
          simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
          congr 1
          · rw [RatFunc.algebraMap_C, Polynomial.aeval_C]
            exact (IsScalarTower.algebraMap_apply (ZMod p) (RatFunc (ZMod p)) L₀ a).symm
          · rw [RatFunc.algebraMap_X, Polynomial.aeval_X]
      have hrel : ∑ i ∈ s, Polynomial.aeval y (q' i) * (b i : L₀) = 0 := by
        have h1 : (∑ i ∈ s, f i • (b i : L₀)) *
            algebraMap (RatFunc (ZMod p)) L₀ (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) D) = 0 := by
          rw [hf, zero_mul]
        rw [Finset.sum_mul] at h1
        refine Eq.trans ?_ h1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Algebra.smul_def, mul_right_comm, ← map_mul, ← hq' i hi, haeval]
      let N := s.sup (fun i => (q' i).natDegree + 1)
      let P : Polynomial K :=
        ∑ d ∈ Finset.range N, Polynomial.monomial d (∑ i ∈ s, (q' i).coeff d • b i)
      have hP_eval : Polynomial.aeval y P = 0 := by
        unfold P
        rw [map_sum]
        have hswap :
            ∑ d ∈ Finset.range N, Polynomial.aeval y (Polynomial.monomial d (∑ i ∈ s, (q' i).coeff d • b i)) =
              ∑ i ∈ s, Polynomial.aeval y (q' i) * (b i : L₀) := by
          trans ∑ d ∈ Finset.range N, ∑ i ∈ s,
              ((algebraMap (ZMod p) L₀ ((q' i).coeff d)) * (b i : L₀)) * y ^ d
          · refine Finset.sum_congr rfl fun d _ => ?_
            rw [Polynomial.aeval_monomial, show (algebraMap K L₀) (∑ i ∈ s, (q' i).coeff d • b i) =
              ∑ i ∈ s, algebraMap (ZMod p) L₀ ((q' i).coeff d) * (b i : L₀) by
                rw [map_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Algebra.smul_def]
                rfl,
              Finset.sum_mul]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hdeg : (q' i).natDegree < N :=
              Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_sup (f := fun i => (q' i).natDegree + 1) hi)
            rw [Polynomial.aeval_eq_sum_range' hdeg, Finset.sum_mul]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Algebra.smul_def]
            ring
        rw [hswap, hrel]
      have hP_zero : P = 0 := transcendental_iff_injective.mp hyK (hP_eval.trans (map_zero _).symm)
      have hqj_zero : q' j = 0 := by
        ext d
        by_cases hd : d < N
        · have hc : P.coeff d = 0 := by rw [hP_zero, Polynomial.coeff_zero]
          have hPd : P.coeff d = ∑ i ∈ s, (q' i).coeff d • b i := by
            unfold P
            change (Polynomial.lcoeff K d) _ = _
            rw [map_sum, Finset.sum_eq_single d]
            · simp
            · intro d' _ hne; simp [hne]
            · intro hnot; exact (hnot (Finset.mem_range.mpr hd)).elim
          rw [hPd] at hc
          exact linearIndependent_iff'.mp b.linearIndependent s (fun i => (q' i).coeff d) hc j hj
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have hdeg : (q' j).natDegree < N :=
            Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_sup (f := fun i => (q' i).natDegree + 1) hj)
          omega
      have hfj : f j * algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) D = 0 := by
        rw [← hq' j hj, hqj_zero, map_zero]
      exact (mul_eq_zero.mp hfj).resolve_right
        ((map_ne_zero_iff _ (RatFunc.algebraMap_injective (ZMod p))).mpr hD_ne)
    have := hli.finite
    exact b.finiteDimensional_of_finite
  have hK_fin : Finite K := Module.finite_of_finite (ZMod p)
  let E := IntermediateField.adjoin K ({y} : Set L₀)
  let D := IntermediateField.adjoin (ZMod p) ({y} : Set L₀)
  have : FiniteDimensional D L₀ := FunctionField.finiteDimensional_of_adjoin_transcendental hy
  have hE_fd : FiniteDimensional E L₀ := by
    have ht' : D ≤ E.restrictScalars (ZMod p) :=
      IntermediateField.adjoin_le_iff.mpr fun _ h => IntermediateField.subset_adjoin _ _ h
    let : Algebra D E := ((IntermediateField.inclusion ht').toRingHom : D →+* E).toAlgebra
    have : IsScalarTower D E L₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact Module.Finite.of_restrictScalars_finite D _ _
  let bE := Module.Basis.ofVectorSpace E L₀
  have hbE_fin : Finite (Module.Basis.ofVectorSpaceIndex E L₀) := bE.linearIndependent.finite
  let e : RatFunc K ≃ₐ[K] E := RatFunc.algEquivOfTranscendental y hyK
  let : Algebra (RatFunc K) L₀ := (E.val.comp e.toAlgHom).toRingHom.toAlgebra
  have htower : IsScalarTower K (RatFunc K) L₀ := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    exact (congrArg Subtype.val (e.commutes a)).symm
  have hff : FunctionField K L₀ := by
    have hs (a : E) (z : L₀) : e.symm a • z = a • z := by
      rw [Algebra.smul_def, Algebra.smul_def]
      change (e (e.symm a)).val * z = a.val * z
      rw [e.apply_symm_apply]
    exact (bE.mapCoeffs e.symm.toRingEquiv hs).finiteDimensional_of_finite
  have hglobal : LB4Liuxiv.IsGlobalFunctionField K L₀ := by
    refine ⟨hK_fin, htower, hff, fun z hz => ?_⟩
    apply IntermediateField.mem_bot.mp
    rw [← algebraicClosure.algebraicClosure_eq_bot (ZMod p) L₀]
    exact mem_algebraicClosure_iff.mpr hz
  let d₀ := Module.finrank (ZMod p) K
  have hd₀_pos : 0 < d₀ := Module.finrank_pos
  have hcard : Nat.card K = p ^ d₀ := (FiniteField.pow_finrank_eq_natCard p K).symm
  exact ⟨K, inferInstance, inferInstance, inferInstance, hglobal, d₀, hd₀_pos, hcard⟩

end SplittingField

/-! ### Section 2: Places of `L₀`, local embeddings, and unramified decomposition groups -/

section LocalPlaces

abbrev PlaceF (F : Type) [Field F] := {v : ValuationSubring F // IsDiscreteValuationRing v}
abbrev BF (F : Type) [Field F] := AlgebraicClosure F
abbrev GalF' (F : Type) [Field F] := BF F ≃ₐ[F] BF F
abbrev Ev {F : Type} [Field F] (V : ValuationSubring (BF F)) := V.valuation.Completion
abbrev Ov {F : Type} [Field F] (V : ValuationSubring (BF F)) :=
  (Valued.v (R := Ev V)).valuationSubring

def incV {F : Type} [Field F] (V : ValuationSubring (BF F)) (x : BF F) : Ev V :=
  (↑(WithVal.toVal V.valuation x) : Ev V)

/-- The place of `L₀` obtained by pulling back `V` along `L₀ → B` and `γ : L₀ ≃ₐ[F] L₀`. -/
def placeAbove {F : Type} [Field F]
    {L₀ : IntermediateField F (BF F)}
    {k₀ : Type} [Field k₀] [Algebra k₀ L₀] [Algebra (RatFunc k₀) L₀]
    (h₀ : LB4Liuxiv.IsGlobalFunctionField k₀ L₀)
    (v : PlaceF F) (V : ValuationSubring (BF F))
    (hV : V.comap (algebraMap F (BF F)) = v.val)
    (γ : L₀ ≃ₐ[F] L₀) : LB4Liuxiv.GlobalFunctionFieldPlace k₀ L₀ where
  valSubring := V.comap (L₀.val.toRingHom.comp γ.toRingHom)
  ne_top := by
    intro htop
    have : IsDiscreteValuationRing v.val := v.property
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.val
    have hπ0 : (π : F) ≠ 0 := fun e => hπ.ne_zero (Subtype.ext e)
    have hinv_not : (π : F)⁻¹ ∉ v.val := by
      intro hm
      apply hπ.not_isUnit
      exact isUnit_of_dvd_one ⟨⟨(π : F)⁻¹, hm⟩, Subtype.ext (mul_inv_cancel₀ hπ0).symm⟩
    have hmem : algebraMap F L₀ (π : F)⁻¹ ∈ V.comap (L₀.val.toRingHom.comp γ.toRingHom) := by
      rw [htop]; trivial
    change (γ (algebraMap F L₀ (π : F)⁻¹) : BF F) ∈ V at hmem
    rw [γ.commutes] at hmem
    have hmem' : (π : F)⁻¹ ∈ V.comap (algebraMap F (BF F)) := hmem
    rw [hV] at hmem'
    exact hinv_not hmem'
  isTrivialOn := by
    have : Finite k₀ := h₀.1
    infer_instance

lemma placeAbove_comap {F : Type} [Field F]
    {L₀ : IntermediateField F (BF F)}
    {k₀ : Type} [Field k₀] [Algebra k₀ L₀] [Algebra (RatFunc k₀) L₀]
    (h₀ : LB4Liuxiv.IsGlobalFunctionField k₀ L₀)
    (v : PlaceF F) (V : ValuationSubring (BF F))
    (hV : V.comap (algebraMap F (BF F)) = v.val) (γ : L₀ ≃ₐ[F] L₀) :
    (placeAbove h₀ v V hV γ).valSubring.comap (algebraMap F L₀) = v.val := by
  ext x
  change (γ (algebraMap F L₀ x) : BF F) ∈ V ↔ x ∈ v.val
  rw [γ.commutes, ← hV]
  rfl

lemma placeAbove_eq_one_iff (p : ℕ) [hp : Fact p.Prime]
    {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    {L₀ : IntermediateField F (BF F)} [FiniteDimensional F L₀] [IsGalois F L₀]
    {k₀ : Type} [Field k₀] [Algebra k₀ L₀] [Algebra (RatFunc k₀) L₀]
    (h₀ : LB4Liuxiv.IsGlobalFunctionField k₀ L₀)
    (v : PlaceF F) (V : ValuationSubring (BF F))
    (hV : V.comap (algebraMap F (BF F)) = v.val) (γ : L₀ ≃ₐ[F] L₀) :
    placeAbove h₀ v V hV γ = placeAbove h₀ v V hV 1 ↔ γ ∈ TorD.dGal L₀ V := by
  have : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  have : Finite (IsLocalRing.ResidueField v.val) := LB4.residue_finite F (ZMod p) v
  constructor
  · intro heq
    by_contra hnot
    obtain ⟨y, hy⟩ := TorD.selectL p (L := L₀) (v := v) (V := V) hV
    have hy1 : V.valuation ((y : BF F) - 1) < 1 := by
      have h1 := (hy 1).1 (TorD.dGal L₀ V).one_mem
      simpa using h1
    have hy_val : V.valuation (y : BF F) = 1 := by
      have hsub : (y : BF F) = ((y : BF F) - 1) + 1 := by ring
      rw [hsub, V.valuation.map_add_eq_of_lt_right (by simpa using hy1), map_one]
    have hy_ne : y ≠ 0 := by
      intro h0
      rw [h0] at hy_val
      change V.valuation 0 = 1 at hy_val
      rw [map_zero] at hy_val
      exact zero_ne_one hy_val
    have hinv_mem : y⁻¹ ∈ (placeAbove h₀ v V hV 1).valSubring := by
      change (y⁻¹ : BF F) ∈ V
      rw [← V.valuation_le_one_iff, map_inv₀, hy_val, inv_one]
    rw [← heq] at hinv_mem
    change (γ y⁻¹ : BF F) ∈ V at hinv_mem
    rw [map_inv₀] at hinv_mem
    have hlt := (hy γ).2 hnot
    have hinv_le : V.valuation ((γ y : BF F)⁻¹) ≤ 1 := (V.valuation_le_one_iff _).mpr hinv_mem
    rw [map_inv₀] at hinv_le
    by_cases hgy0 : (γ y : BF F) = 0
    · exact hy_ne (γ.injective (Subtype.ext (by simpa using hgy0)))
    · have hpos : 0 < V.valuation (γ y : BF F) := by
        simp [pos_iff_ne_zero, hgy0]
      rw [inv_le_one₀ hpos] at hinv_le
      exact not_lt_of_ge hinv_le hlt
  · rintro ⟨g, hg, rfl⟩
    apply LB4Liuxiv.GlobalFunctionFieldPlace.ext_valSubring
    ext x
    change (g.restrictNormal L₀ x : BF F) ∈ V ↔ (x : BF F) ∈ V
    rw [AlgEquiv.restrictNormal_apply]
    let gD : V.decompositionSubgroup F := ⟨g, hg⟩
    constructor
    · intro hx
      have hmem := (gD⁻¹ • (⟨g x.val, hx⟩ : V)).property
      change g.symm (g x.val) ∈ V at hmem
      rwa [AlgEquiv.symm_apply_apply] at hmem
    · intro hx
      exact (gD • (⟨x.val, hx⟩ : V)).property

/-- Continuous local field embedding `(placeAbove h₀ v V hV γ).localField →+* Ev V`
extending `x : L₀ ↦ incV V (γ x)`. -/
lemma exists_localEmbed {F : Type} [Field F]
    {L₀ : IntermediateField F (BF F)}
    {k₀ : Type} [Field k₀] [Algebra k₀ L₀] [Algebra (RatFunc k₀) L₀]
    (h₀ : LB4Liuxiv.IsGlobalFunctionField k₀ L₀)
    (v : PlaceF F) (V : ValuationSubring (BF F))
    (hV : V.comap (algebraMap F (BF F)) = v.val) (γ : L₀ ≃ₐ[F] L₀) :
    ∃ ι : (placeAbove h₀ v V hV γ).localField →+* Ev V,
      Continuous ι ∧
      (∀ x : L₀, ι (algebraMap L₀ (placeAbove h₀ v V hV γ).localField x) = incV V (γ x : BF F)) ∧
      (∀ z ∈ (placeAbove h₀ v V hV γ).localIntegers, ι z ∈ Ov V) := by
  let w := placeAbove h₀ v V hV γ
  let jW := WithVal.equiv w.valSubring.valuation
  let f : WithVal w.valSubring.valuation →+* Ev V :=
    (LB4.inc V).comp (L₀.val.toRingHom.comp (γ.toRingHom.comp jW.toRingHom))
  have hf_apply (x : WithVal w.valSubring.valuation) : f x = incV V (γ (jW x) : BF F) := rfl
  have : IsDiscreteValuationRing w.valSubring := LB4Liuxiv.isDiscreteValuationRing w h₀
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible w.valSubring
  have hπ0 : (π : L₀) ≠ 0 := fun e => hπ.ne_zero (Subtype.ext e)
  have hπ_lt : V.valuation (γ (π : L₀) : BF F) < 1 := by
    have hlt : w.valSubring.valuation (π : L₀) < 1 :=
      (w.valSubring.valuation_lt_one_iff π).mp hπ.not_isUnit
    have hinv_not : (π : L₀)⁻¹ ∉ w.valSubring := by
      intro hm
      have hle : w.valSubring.valuation (π : L₀)⁻¹ ≤ 1 := (w.valSubring.valuation_le_one_iff _).mpr hm
      rw [map_inv₀, inv_le_one₀ (by simp [pos_iff_ne_zero, hπ0])] at hle
      exact not_lt_of_ge hle hlt
    have hinv_not' : (γ (π : L₀) : BF F)⁻¹ ∉ V := by
      intro hm
      apply hinv_not
      change (γ (π : L₀)⁻¹ : BF F) ∈ V
      rw [map_inv₀]; exact hm
    exact V.mem_nonunits_iff.mp (V.mem_nonunits_iff_or.mpr (Or.inr hinv_not'))
  have htend : Tendsto (fun k : ℕ => incV V (γ (π : L₀) : BF F) ^ k) atTop (𝓝 0) :=
    TorD.decay (v := v) (V := V) hV hπ_lt
  have cf : Continuous f := by
    apply continuous_of_continuousAt_zero
    rw [ContinuousAt, map_zero]
    rw [(Valued.hasBasis_nhds_zero _ _).tendsto_right_iff] at htend ⊢
    intro g_val _
    obtain ⟨m, hm⟩ := (htend g_val trivial).exists
    let a : L₀ := (π : L₀) ^ m
    have ha0 : a ≠ 0 := pow_ne_zero m hπ0
    have he : ∀ᶠ x : WithVal w.valSubring.valuation in 𝓝 0,
        x / jW.symm a ∈ Valued.v.valuationSubring := by
      have ct : Continuous (fun x : WithVal w.valSubring.valuation => x / jW.symm a) :=
        continuous_id.div_const _
      apply (ct.tendsto 0).eventually
      apply (Valued.isOpen_valuationSubring _).eventually_mem
      simp only [zero_div]
      exact zero_mem _
    filter_upwards [he] with x hx
    have hmem : jW x / a ∈ w.valSubring := by
      have h' : w.valSubring.valuation (jW (x / jW.symm a)) ≤ 1 := hx
      rw [map_div₀, RingEquiv.apply_symm_apply, w.valSubring.valuation_le_one_iff] at h'
      exact h'
    have hmemV : (γ (jW x / a) : BF F) ∈ V := hmem
    have hle1 : Valued.v (incV V (γ (jW x / a) : BF F)) ≤ 1 := by
      change Valued.v (LB4.inc V _) ≤ 1
      rw [LB4.val_inc, V.valuation_le_one_iff]
      exact hmemV
    have hmul : f x = incV V (γ (π : L₀) : BF F) ^ m * incV V (γ (jW x / a) : BF F) := by
      rw [hf_apply]
      change LB4.inc V (γ (jW x) : BF F) =
        LB4.inc V (γ (π : L₀) : BF F) ^ m * LB4.inc V (γ (jW x / a) : BF F)
      rw [← map_pow, ← map_mul]
      congr 1
      change (γ (jW x) : BF F) = (γ (π : L₀) : BF F) ^ m * (γ (jW x / a) : BF F)
      rw [← IntermediateField.coe_pow, ← map_pow, ← IntermediateField.coe_mul, ← map_mul,
        mul_div_cancel₀ _ ha0]
    have hle_v : Valued.v (f x) ≤ Valued.v (incV V (γ (π : L₀) : BF F) ^ m) := by
      rw [hmul, map_mul]
      exact mul_le_of_le_one_right zero_le hle1
    have hle_r : Valued.v.restrict (f x) ≤ Valued.v.restrict (incV V (γ (π : L₀) : BF F) ^ m) := by
      rw [Valuation.restrict_le_iff]
      exact hle_v
    exact lt_of_le_of_lt hle_r hm
  let ι : w.localField →+* Ev V := UniformSpace.Completion.extensionHom f cf
  have hι_cont : Continuous ι := UniformSpace.Completion.continuous_extension
  have hι_alg : ∀ x : L₀, ι (algebraMap L₀ w.localField x) = incV V (γ x : BF F) := fun x =>
    UniformSpace.Completion.extensionHom_coe f cf (jW.symm x)
  refine ⟨ι, hι_cont, hι_alg, ?_⟩
  intro z hz
  have hz_cl : z ∈ closure (algebraMap L₀ w.localField '' (w.valSubring : Set L₀)) := by
    rw [mem_closure_iff]
    intro U hU hzU
    obtain ⟨_, ⟨hxU, hxO⟩, x, rfl⟩ :=
      mem_closure_iff.mp (w.algebraMap_denseRange z) (U ∩ (w.localIntegers : Set w.localField))
        (hU.inter w.localIntegers_open) ⟨hzU, hz⟩
    exact ⟨algebraMap L₀ w.localField x, hxU, x, (w.mem_localIntegers_iff x).mp hxO, rfl⟩
  have hmem_cl : ι z ∈ closure (Ov V : Set (Ev V)) := by
    refine map_mem_closure hι_cont hz_cl ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [hι_alg x]
    change Valued.v (LB4.inc V (γ x : BF F)) ≤ 1
    rw [LB4.val_inc, V.valuation_le_one_iff]
    exact hx
  rwa [(Valued.isClosed_valuationSubring (Ev V)).closure_eq] at hmem_cl

/-- An `L₀`-algebra isomorphism `AlgebraicClosure L₀ ≃ₐ[L₀] AlgebraicClosure F`. -/
def algClosureEquiv {F : Type} [Field F] (L₀ : IntermediateField F (BF F)) :
    AlgebraicClosure L₀ ≃ₐ[L₀] BF F := by
  have : Algebra.IsAlgebraic L₀ (BF F) :=
    ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := F) x).tower_top L₀⟩
  have : IsAlgClosure L₀ (BF F) := ⟨inferInstance, this⟩
  exact IsAlgClosure.equiv L₀ (AlgebraicClosure L₀) (BF F)

set_option maxHeartbeats 1600000 in
/-- Unramified decomposition group properties at a place `v` where `inertia(V/F)` fixes `L₀`:
1. A uniformizer `π_v` of `v.val` stays a uniformizer of `w₀ = placeAbove v 1` (`ordAt = 1`).
2. `dGal L₀ V` is cyclic generated by any Frobenius lift `g`.
3. `Nat.card (ResidueField w₀) = Nat.card (ResidueField v) ^ Nat.card (dGal L₀ V)`. -/
lemma unramified_decomp_info (p : ℕ) [hp : Fact p.Prime]
    {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    {L₀ : IntermediateField F (BF F)} [FiniteDimensional F L₀] [IsGalois F L₀]
    {k₀ : Type} [Field k₀] [Algebra k₀ L₀] [Algebra (RatFunc k₀) L₀]
    (h₀ : LB4Liuxiv.IsGlobalFunctionField k₀ L₀)
    (v : PlaceF F) (V : ValuationSubring (BF F))
    (hV : V.comap (algebraMap F (BF F)) = v.val)
    (hinert : ∀ u ∈ V.inertiaSubgroup F, u.val ∈ L₀.fixingSubgroup)
    (g : V.decompositionSubgroup F)
    (hg : ∀ x : V, V.valuation ((g⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.val)) < 1) :
    let w₀ := placeAbove h₀ v V hV 1
    (∃ (π : v.val) (hπ : π.val ≠ 0),
      let t_v : Ev V := incV V (algebraMap F (BF F) π.val)
      let base := closure (Set.range fun x : F => incV V (algebraMap F (BF F) x))
      (t_v ∈ base ∧ t_v ≠ 0 ∧ ∀ x ∈ base,
        (x ∈ Ov V ∧ (x = 0 ∨ x⁻¹ ∉ Ov V)) ↔ ∃ y ∈ base, y ∈ Ov V ∧ x = t_v * y) ∧
      LB4Liuxiv.FunctionFieldIdeleDivisor.ordAt h₀ w₀
        (Units.map (algebraMap L₀ w₀.localField).toMonoidHom
          (Units.map (algebraMap F L₀).toMonoidHom (Units.mk0 π.val hπ))) = 1) ∧
    (∀ γ ∈ TorD.dGal L₀ V, ∃ k : ℤ, γ = (g.val.restrictNormal L₀) ^ k) ∧
    Nat.card (IsLocalRing.ResidueField w₀.valSubring) =
      Nat.card (IsLocalRing.ResidueField v.val) ^ Nat.card (TorD.dGal L₀ V) := by
  have : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  have : CharP L₀ p :=
    CharP.of_ringHom_of_ne_zero (algebraMap F L₀) p hp.out.ne_zero
  have : CharP (BF F) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap F (BF F)) p hp.out.ne_zero
  have : Finite (IsLocalRing.ResidueField v.val) := LB4.residue_finite F (ZMod p) v
  let w₀ := placeAbove h₀ v V hV 1
  have hw₀_dvr : IsDiscreteValuationRing w₀.valSubring := LB4Liuxiv.isDiscreteValuationRing w₀ h₀
  have hv_dvr : IsDiscreteValuationRing v.val := v.property
  -- Part 1: uniformizer `π` of `v.val` satisfies `unif t_v` and `ordAt h₀ w₀ π = 1`.
  have hpart1 : ∃ (π : v.val) (hπ : π.val ≠ 0),
      let t_v : Ev V := incV V (algebraMap F (BF F) π.val)
      let base := closure (Set.range fun x : F => incV V (algebraMap F (BF F) x))
      (t_v ∈ base ∧ t_v ≠ 0 ∧ ∀ x ∈ base,
        (x ∈ Ov V ∧ (x = 0 ∨ x⁻¹ ∉ Ov V)) ↔ ∃ y ∈ base, y ∈ Ov V ∧ x = t_v * y) ∧
      LB4Liuxiv.FunctionFieldIdeleDivisor.ordAt h₀ w₀
        (Units.map (algebraMap L₀ w₀.localField).toMonoidHom
          (Units.map (algebraMap F L₀).toMonoidHom (Units.mk0 π.val hπ))) = 1 := by
    obtain ⟨π, hπ_irr⟩ := IsDiscreteValuationRing.exists_irreducible v.val
    have hπ0 : π.val ≠ 0 := fun e => hπ_irr.ne_zero (Subtype.ext e)
    let t_v : Ev V := incV V (algebraMap F (BF F) π.val)
    have ht_mem : t_v ∈ LB4.base V := subset_closure (Set.mem_range_self π.val)
    have ht_ne : t_v ≠ 0 := (map_ne_zero (LB4.incl V)).mpr hπ0
    have ht_lt : Valued.v t_v < 1 :=
      (LB4.lt_incl hV π.val).mpr ((v.val.valuation_lt_one_iff π).mp hπ_irr.not_isUnit)
    have ht_unif_lb4 : ∀ y ∈ LB4.base V, Valued.v y < 1 ↔
        ∃ b ∈ LB4.base V, Valued.v b ≤ 1 ∧ y = t_v * b := by
      intro y hy
      constructor
      · intro hlt
        obtain ⟨x, hx⟩ := LB4.val_representative (LB4.incl V) y hy
        have hs := (LB4.lt_incl hV x).mp (hx.trans_lt hlt)
        let b : v.val := ⟨x, (v.val.valuation_le_one_iff _).mp hs.le⟩
        have hb : b ∈ IsLocalRing.maximalIdeal v.val := (v.val.valuation_lt_one_iff b).mpr hs
        rw [hπ_irr.maximalIdeal_eq, Ideal.mem_span_singleton] at hb
        obtain ⟨c, hc⟩ := hb
        have hy' : Valued.v y = Valued.v t_v * Valued.v (LB4.incl V c.val) := by
          rw [← hx, show x = π.val * c.val from congrArg Subtype.val hc, map_mul, map_mul]
          rfl
        refine ⟨y / t_v, (LB4.base V).div_mem hy ht_mem, ?_, (mul_div_cancel₀ _ ht_ne).symm⟩
        rw [map_div₀, div_le_iff₀ (lt_of_le_of_ne zero_le ((map_ne_zero (Valued.v (R := Ev V))).mpr ht_ne).symm),
          one_mul, hy']
        exact mul_le_of_le_one_right zero_le ((LB4.le_incl hV _).mpr c.property)
      · rintro ⟨b, _, hb, rfl⟩
        rw [map_mul]
        exact (mul_le_of_le_one_right zero_le hb).trans_lt ht_lt
    have hlt_iff (x : Ev V) : (x ∈ Ov V ∧ (x = 0 ∨ x⁻¹ ∉ Ov V)) ↔ Valued.v x < 1 := by
      change (Valued.v x ≤ 1 ∧ (x = 0 ∨ ¬ Valued.v x⁻¹ ≤ 1)) ↔ Valued.v x < 1
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hpos : 0 < Valued.v x := by simp [pos_iff_ne_zero, hx0]
        rw [map_inv₀, inv_le_one₀ hpos]
        constructor
        · rintro ⟨_, h | h⟩
          · exact (hx0 h).elim
          · exact lt_of_not_ge h
        · intro hlt
          exact ⟨hlt.le, Or.inr (not_le_of_gt hlt)⟩
    have ht_unif : t_v ∈ closure (Set.range fun x : F => incV V (algebraMap F (BF F) x)) ∧
        t_v ≠ 0 ∧ ∀ x ∈ closure (Set.range fun x : F => incV V (algebraMap F (BF F) x)),
        (x ∈ Ov V ∧ (x = 0 ∨ x⁻¹ ∉ Ov V)) ↔
          ∃ y ∈ closure (Set.range fun x : F => incV V (algebraMap F (BF F) x)), y ∈ Ov V ∧ x = t_v * y := by
      refine ⟨ht_mem, ht_ne, fun x hx => ?_⟩
      rw [hlt_iff x]
      exact ht_unif_lb4 x hx
    let π_u : w₀.localFieldˣ :=
      Units.map (algebraMap L₀ w₀.localField).toMonoidHom
        (Units.map (algebraMap F L₀).toMonoidHom (Units.mk0 π.val hπ0))
    have hord_eq : LB4Liuxiv.FunctionFieldIdeleDivisor.ordAt h₀ w₀ π_u = 1 := by
      let n := LB4Liuxiv.FunctionFieldIdeleDivisor.ordAt h₀ w₀ π_u
      have hn_pos : 0 < n := by
        rw [LB4Liuxiv.FunctionFieldIdeleDivisor.ordAt_pos_iff]
        change Valued.v (algebraMap L₀ w₀.localField (algebraMap F L₀ π.val)) < 1
        rw [w₀.valuation_algebraMap]
        have hlt_V : V.valuation (algebraMap F (BF F) π.val) < 1 := by
          simpa [t_v, incV, LB4.val_inc] using ht_lt
        have hinv_not : (algebraMap F L₀ π.val)⁻¹ ∉ w₀.valSubring := by
          intro hm
          change ((algebraMap F L₀ π.val) : BF F)⁻¹ ∈ V at hm
          have hle : V.valuation (algebraMap F (BF F) π.val)⁻¹ ≤ 1 :=
            (V.valuation_le_one_iff _).mpr hm
          rw [map_inv₀, inv_le_one₀ (by simp [pos_iff_ne_zero, hπ0])] at hle
          exact not_lt_of_ge hle hlt_V
        exact w₀.valSubring.mem_nonunits_iff.mp
          (w₀.valSubring.mem_nonunits_iff_or.mpr (Or.inr hinv_not))
      have : (LB4Liuxiv.FunctionFieldIdeleDivisor.valuationAt w₀).IsRankOneDiscrete :=
        w₀.localValuation_discrete h₀
      obtain ⟨q_L, hq_gen⟩ := w₀.valSubring.valuation_surjective
        (Valuation.IsRankOneDiscrete.generator (LB4Liuxiv.FunctionFieldIdeleDivisor.valuationAt w₀)).val
      have hq0 : q_L ≠ 0 := by
        intro e
        rw [e, map_zero] at hq_gen
        exact Valuation.IsRankOneDiscrete.generator_ne_zero _ hq_gen.symm
      let q_u : w₀.localFieldˣ := Units.map (algebraMap L₀ w₀.localField).toMonoidHom (Units.mk0 q_L hq0)
      have hq_ord : LB4Liuxiv.FunctionFieldIdeleDivisor.ordAt h₀ w₀ q_u = 1 := by
        rw [LB4Liuxiv.FunctionFieldIdeleDivisor.ordAt_eq_one_iff, Valuation.IsUniformizer.iff]
        change Valued.v (algebraMap L₀ w₀.localField q_L) = _
        rw [w₀.valuation_algebraMap, hq_gen]
      have hquot_ord : LB4Liuxiv.FunctionFieldIdeleDivisor.ordAt h₀ w₀ (π_u / q_u ^ n) = 0 := by
        rw [div_eq_mul_inv, LB4Liuxiv.FunctionFieldIdeleDivisor.ordAt_mul,
          show LB4Liuxiv.FunctionFieldIdeleDivisor.ordAt h₀ w₀ (q_u ^ n)⁻¹ =
            -LB4Liuxiv.FunctionFieldIdeleDivisor.ordAt h₀ w₀ (q_u ^ n) by
              exact LB4Liuxiv.DiscreteValuationOrder.ord_inv _ _,
          LB4Liuxiv.FunctionFieldIdeleDivisor.ordAt_zpow, hq_ord, mul_one]
        exact sub_self n
      have hquot_unit : π_u / q_u ^ n ∈ LB4Liuxiv.FunctionFieldIdeleTopology.localUnits w₀ :=
        (LB4Liuxiv.FunctionFieldIdeleDivisor.ordAt_eq_zero_iff h₀ w₀ _).mp hquot_ord
      have hval_eq : Valued.v t_v = Valued.v (incV V q_L.val) ^ n := by
        let r_L : L₀ := algebraMap F L₀ π.val / q_L ^ n
        have hr_unit : r_L ∈ w₀.valSubring ∧ r_L⁻¹ ∈ w₀.valSubring := by
          have h1 : algebraMap L₀ w₀.localField r_L = (π_u / q_u ^ n).val := by
            simp only [r_L, π_u, q_u, map_div₀, map_zpow₀, Units.val_div_eq_div_val,
              Units.val_zpow_eq_zpow_val, Units.coe_map, Units.val_mk0]
            rfl
          have h2 : algebraMap L₀ w₀.localField r_L⁻¹ = ((π_u / q_u ^ n)⁻¹).val := by
            simp only [map_inv₀, h1, Units.val_inv_eq_inv_val]
          exact ⟨(w₀.mem_localIntegers_iff r_L).mp (h1 ▸ hquot_unit.1),
            (w₀.mem_localIntegers_iff r_L⁻¹).mp (h2 ▸ hquot_unit.2)⟩
        have hr_V : V.valuation r_L.val = 1 := by
          have hle1 : V.valuation r_L.val ≤ 1 := (V.valuation_le_one_iff _).mpr hr_unit.1
          have hle2 : V.valuation r_L.val⁻¹ ≤ 1 := (V.valuation_le_one_iff _).mpr hr_unit.2
          have hr_ne : r_L.val ≠ 0 := by
            have h1 : r_L.val = algebraMap F (BF F) π.val / q_L.val ^ n := by
              change L₀.val (algebraMap F L₀ π.val / q_L ^ n) = _
              rw [map_div₀, map_zpow₀]; rfl
            rw [h1]
            exact div_ne_zero ((map_ne_zero (algebraMap F (BF F))).mpr hπ0)
              (zpow_ne_zero _ (fun e => hq0 (Subtype.ext e)))
          rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero V.valuation).mpr hr_ne))] at hle2
          exact le_antisymm hle1 hle2
        have heq_B : algebraMap F (BF F) π.val = r_L.val * (q_L.val) ^ n := by
          have h1 : r_L.val = algebraMap F (BF F) π.val / q_L.val ^ n := by
            change L₀.val (algebraMap F L₀ π.val / q_L ^ n) = _
            rw [map_div₀, map_zpow₀]; rfl
          rw [h1, div_mul_cancel₀ _ (zpow_ne_zero _ (fun e => hq0 (Subtype.ext e)))]
        change Valued.v (LB4.inc V (algebraMap F (BF F) π.val)) =
          Valued.v (LB4.inc V q_L.val) ^ n
        rw [heq_B, map_mul, map_mul, LB4.val_inc, hr_V, one_mul, map_zpow₀, map_zpow₀]
      obtain ⟨u, hu, hut⟩ := TorD.chooseParam p (v := v) (V := V) hV ht_mem ht_ne ht_lt
        (fun x hx hlt => (ht_unif_lb4 x hx).mp hlt)
      have hq_memV : q_L.val ∈ V := by
        have hq_lt : w₀.valSubring.valuation q_L < 1 := by
          rw [hq_gen]
          exact_mod_cast Valuation.IsRankOneDiscrete.generator_lt_one
            (LB4Liuxiv.FunctionFieldIdeleDivisor.valuationAt w₀)
        exact (w₀.valSubring.valuation_le_one_iff q_L).mp hq_lt.le
      have hq_unram : ∃ f, u f = incV V q_L.val :=
        TwistJ.inertUnram p (v := v) (V := V) (L := L₀) hV
          (fun s hs y hy => (IntermediateField.mem_fixingSubgroup_iff L₀ s.val).mp (hinert s hs) y hy)
          q_L.property hq_memV u hu
      have hq_ne_ev : incV V q_L.val ≠ 0 :=
        (map_ne_zero (LB4.inc V)).mpr (fun e => hq0 (Subtype.ext e))
      obtain ⟨k, hk⟩ := TorD.powloc hu hq_ne_ev hq_unram
      rw [hut] at hk
      have hpow_eq : Valued.v t_v ^ (1 : ℤ) = Valued.v t_v ^ ((k : ℤ) * n) := by
        conv_lhs => rw [zpow_one, hval_eq, hk, ← zpow_natCast, ← zpow_mul]
      have hpos_t : 0 < Valued.v t_v := by simp [pos_iff_ne_zero, ht_ne]
      have hkn : (1 : ℤ) = (k : ℤ) * n := (zpow_right_inj₀ hpos_t ht_lt.ne).mp hpow_eq
      have hkn_nat : k * n.toNat = 1 := by
        apply Int.ofNat_inj.mp
        rw [Nat.cast_mul, Int.toNat_of_nonneg hn_pos.le, Nat.cast_one]
        exact hkn.symm
      have hn1 : n.toNat = 1 := Nat.eq_one_of_mul_eq_one_left hkn_nat
      omega
    exact ⟨π, hπ0, ht_unif, hord_eq⟩
  -- Part 2 & 3: Injectivity of `resHom : dGal L₀ V →* (κ_w ≃ₐ[κ_v] κ_w)` and Frobenius generation.
  let κ_v := IsLocalRing.ResidueField v.val
  let κ_w := IsLocalRing.ResidueField w₀.valSubring
  let f_ring : v.val →+* w₀.valSubring :=
    ((algebraMap F L₀).comp v.val.subtype).codRestrict w₀.valSubring fun x => by
      change (algebraMap F (BF F) x.val) ∈ V
      rw [← ValuationSubring.mem_comap, hV]; exact x.property
  have hf_local : IsLocalHom f_ring := by
    constructor
    intro x hx
    have hxn : x.val ≠ 0 := fun e => hx.ne_zero (by rw [show x = 0 from Subtype.ext e, map_zero])
    have hu : w₀.valSubring.valuation (algebraMap F L₀ x.val) = 1 :=
      (w₀.valSubring.valuation_eq_one_iff (f_ring x)).mp hx
    have hinv : x.val⁻¹ ∈ v.val := by
      have h1 : (algebraMap F L₀ x.val)⁻¹ ∈ w₀.valSubring := by
        rw [← w₀.valSubring.valuation_le_one_iff, map_inv₀, hu, inv_one]
      have h2 : (algebraMap F (BF F) x.val⁻¹) ∈ V := by
        rw [map_inv₀]; exact h1
      change x.val⁻¹ ∈ V.comap (algebraMap F (BF F)) at h2
      rwa [hV] at h2
    exact isUnit_of_dvd_one ⟨⟨x.val⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hxn).symm⟩
  let ι_res : κ_v →+* κ_w := IsLocalRing.ResidueField.map f_ring
  let : Algebra κ_v κ_w := ι_res.toAlgebra
  have hκw_fin : Finite κ_w := by
    have : Finite w₀.localResidueField := w₀.localResidueField_finite h₀
    exact Finite.of_equiv _ w₀.localResidueEquiv.toEquiv
  have : Fintype κ_v := Fintype.ofFinite κ_v
  have : Fintype κ_w := Fintype.ofFinite κ_w
  have hmem_w₀ (γ : TorD.dGal L₀ V) (x : L₀) : γ.val x ∈ w₀.valSubring ↔ x ∈ w₀.valSubring := by
    have heq : placeAbove h₀ v V hV γ.val = w₀ :=
      (placeAbove_eq_one_iff p h₀ v V hV γ.val).mpr γ.property
    change x ∈ (placeAbove h₀ v V hV γ.val).valSubring ↔ x ∈ w₀.valSubring
    rw [heq]
  let ringAut (γ : TorD.dGal L₀ V) : w₀.valSubring ≃+* w₀.valSubring :=
    { toFun := fun x => ⟨γ.val x.val, (hmem_w₀ γ x.val).mpr x.property⟩
      invFun := fun x => ⟨γ.val.symm x.val, (hmem_w₀ γ (γ.val.symm x.val)).mp (by
        simp [x.property])⟩
      left_inv := fun x => Subtype.ext (γ.val.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (γ.val.apply_symm_apply x.val)
      map_mul' := fun x y => Subtype.ext (map_mul γ.val x.val y.val)
      map_add' := fun x y => Subtype.ext (map_add γ.val x.val y.val) }
  have hlocal_aut (γ : TorD.dGal L₀ V) : IsLocalHom (ringAut γ).toRingHom :=
    ⟨fun x hx => by
      have h := hx.map (ringAut γ).symm.toRingHom
      simpa using h⟩
  let resAlgEquiv (γ : TorD.dGal L₀ V) : κ_w ≃ₐ[κ_v] κ_w :=
    { IsLocalRing.ResidueField.mapEquiv (ringAut γ) with
      commutes' := fun r => by
        obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
        have : IsLocalHom (ringAut γ).toRingHom := hlocal_aut γ
        change IsLocalRing.ResidueField.map (ringAut γ).toRingHom
          (IsLocalRing.residue w₀.valSubring (f_ring x)) =
          IsLocalRing.residue w₀.valSubring (f_ring x)
        rw [IsLocalRing.ResidueField.map_residue]
        congr 1
        apply Subtype.ext
        exact γ.val.commutes x.val }
  let resHom : TorD.dGal L₀ V →* (κ_w ≃ₐ[κ_v] κ_w) :=
    { toFun := resAlgEquiv
      map_one' := by
        ext r
        obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
        change IsLocalRing.residue w₀.valSubring ⟨(1 : L₀ ≃ₐ[F] L₀) x.val, _⟩ = _
        rfl
      map_mul' := fun γ₁ γ₂ => by
        ext r
        obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
        change IsLocalRing.residue w₀.valSubring ⟨(γ₁.val * γ₂.val) x.val, _⟩ =
          IsLocalRing.residue w₀.valSubring ⟨γ₁.val (γ₂.val x.val), _⟩
        rfl }
  -- Prove `resHom` is injective using `LB4.by_compact` + `LB4.simultaneous_all` over `L₀`.
  have hres_inj : Function.Injective resHom := by
    rw [injective_iff_map_eq_one]
    intro γ hγ1
    obtain ⟨s, hs, hs_eq⟩ := γ.property
    let sD : V.decompositionSubgroup F := ⟨s, hs⟩
    have hγ_triv : ∀ x : w₀.valSubring, V.valuation (s x.val.val - x.val.val) < 1 := by
      intro x
      have hr : resHom γ (IsLocalRing.residue w₀.valSubring x) = IsLocalRing.residue w₀.valSubring x := by
        rw [hγ1]; rfl
      change IsLocalRing.residue w₀.valSubring (ringAut γ x) = IsLocalRing.residue w₀.valSubring x at hr
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, w₀.valSubring.valuation_lt_one_iff] at hr
      have hsx : (γ.val x.val : BF F) = s x.val.val := by
        rw [← hs_eq]; exact AlgEquiv.restrictNormal_apply L₀ s x.val
      have hlt_w : w₀.valSubring.valuation (γ.val x.val - x.val) < 1 := hr
      by_cases h0 : (γ.val x.val - x.val : L₀) = 0
      · have h0B : s x.val.val - x.val.val = 0 := by
          rw [← hsx]; exact congrArg Subtype.val h0
        rw [h0B, map_zero]
        exact zero_lt_one
      · have hinv_not : (γ.val x.val - x.val)⁻¹ ∉ w₀.valSubring := by
          intro hm
          have hle := (w₀.valSubring.valuation_le_one_iff _).mpr hm
          rw [map_inv₀, inv_le_one₀ (by simp [pos_iff_ne_zero, h0])] at hle
          exact not_lt_of_ge hle hlt_w
        have hinv_not' : (s x.val.val - x.val.val)⁻¹ ∉ V := by
          intro hm
          apply hinv_not
          change ((γ.val x.val - x.val : L₀) : BF F)⁻¹ ∈ V
          simpa [hsx] using hm
        exact V.mem_nonunits_iff.mp (V.mem_nonunits_iff_or.mpr (Or.inr hinv_not'))
    let e : AlgebraicClosure L₀ ≃ₐ[L₀] BF F := algClosureEquiv L₀
    let A : ValuationSubring (AlgebraicClosure L₀) := V.comap e.toRingHom
    have hA_mem (z : AlgebraicClosure L₀) : z ∈ A ↔ e z ∈ V := Iff.rfl
    have hs_A (z : AlgebraicClosure L₀) : z ∈ A ↔ e.symm (s (e z)) ∈ A := by
      rw [hA_mem, hA_mem, e.apply_symm_apply]
      constructor
      · intro hz; exact (sD • (⟨e z, hz⟩ : V)).property
      · intro hz
        have hm := (sD⁻¹ • (⟨s (e z), hz⟩ : V)).property
        change s.symm (s (e z)) ∈ V at hm
        rwa [AlgEquiv.symm_apply_apply] at hm
    let sA : A →+* A :=
      { toFun := fun x => ⟨e.symm (s (e x.val)), (hs_A x.val).mp x.property⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun x y => Subtype.ext (by simp)
        map_zero' := Subtype.ext (by simp)
        map_add' := fun x y => Subtype.ext (by simp) }
    let φ : A →+* IsLocalRing.ResidueField A := (IsLocalRing.residue A).comp sA
    have hφ_unit : ∀ x : A, IsUnit x → φ x ≠ 0 := by
      intro x hx
      have hu : IsUnit (sA x) := hx.map sA
      exact (IsLocalRing.residue_ne_zero_iff_isUnit (sA x)).mpr hu
    have hφ_fix : ∀ x : A, (∀ τ : AlgebraicClosure L₀ ≃ₐ[L₀] AlgebraicClosure L₀, τ x.val = x.val) →
        φ x = IsLocalRing.residue A x := by
      intro x hx
      have : ExpChar L₀ p := ExpChar.prime hp.out
      obtain ⟨k, y, hy⟩ := LB4.fixed_pow p x.val hx
      have hy_mem : y ∈ w₀.valSubring := by
        change (y : BF F) ∈ V
        have h1 : e (x.val ^ p ^ k) = (y : BF F) := by
          rw [← hy]; exact e.commutes y
        rw [← h1, map_pow]
        exact V.pow_mem x.property _
      have hlt_V := hγ_triv ⟨y, hy_mem⟩
      have hmem_max : (sA x - x) ^ p ^ k ∈ IsLocalRing.maximalIdeal A := by
        rw [A.valuation_lt_one_iff]
        have : CharP (AlgebraicClosure L₀) p :=
          CharP.of_ringHom_of_ne_zero (algebraMap L₀ (AlgebraicClosure L₀)) p hp.out.ne_zero
        have h1 : e (x.val ^ p ^ k) = y.val := by rw [← hy]; exact e.commutes y
        have h2 : x.val ^ p ^ k = e.symm y.val := by rw [← h1, e.symm_apply_apply]
        have hpow_eq : (((sA x - x) ^ p ^ k : A) : AlgebraicClosure L₀) = e.symm (s y.val - y.val) := by
          rw [Subring.coe_pow]
          change ((sA x).val - x.val) ^ p ^ k = _
          rw [sub_pow_char_pow]
          change (e.symm (s (e x.val))) ^ p ^ k - x.val ^ p ^ k = _
          rw [← map_pow, ← map_pow, ← map_pow, h1, h2, ← map_sub]
        rw [hpow_eq]
        by_cases hd0 : s y.val - y.val = 0
        · rw [hd0, map_zero, map_zero]; exact zero_lt_one
        · have hinv_not : (e.symm (s y.val - y.val))⁻¹ ∉ A := by
            intro hm
            rw [hA_mem, map_inv₀, e.apply_symm_apply] at hm
            have hle := (V.valuation_le_one_iff _).mpr hm
            rw [map_inv₀, inv_le_one₀ (by simp [pos_iff_ne_zero, hd0])] at hle
            exact not_lt_of_ge hle hlt_V
          exact A.mem_nonunits_iff.mp (A.mem_nonunits_iff_or.mpr (Or.inr hinv_not))
      have hr0 : IsLocalRing.residue A ((sA x - x) ^ p ^ k) = 0 := by
        rw [IsLocalRing.residue_eq_zero_iff]
        exact hmem_max
      rw [map_pow, map_sub] at hr0
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hr0)
    obtain ⟨τ, hτ⟩ := LB4.by_compact A φ
      (LB4.simultaneous_all A φ hφ_unit hφ_fix (LB4.fraction_all A))
    let h_L : BF F ≃ₐ[L₀] BF F := (e.symm.trans τ).trans e
    let h : BF F ≃ₐ[F] BF F := h_L.restrictScalars F
    have hh_fix : h ∈ L₀.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      exact h_L.commutes ⟨x, hx⟩
    have hh_pres : ∀ x ∈ V, h x ∈ V := by
      intro x hx
      obtain ⟨y, hy_eq, _⟩ := hτ ⟨e.symm x, by rwa [hA_mem, e.apply_symm_apply]⟩
      have h1 : h x = e y.val := by
        change e (τ (e.symm x)) = e y.val
        rw [← hy_eq]
      rw [h1]
      exact y.property
    have hh_dec : h ∈ V.decompositionSubgroup F := TorD.preservesVal hh_pres
    let hD : V.decompositionSubgroup F := ⟨h, hh_dec⟩
    have hhs_inert : hD⁻¹ * sD ∈ V.inertiaSubgroup F := by
      change MulSemiringAction.toRingAut (V.decompositionSubgroup F) (IsLocalRing.ResidueField V)
        (hD⁻¹ * sD) = 1
      rw [map_mul, map_inv, inv_mul_eq_one]
      apply RingEquiv.ext
      intro r
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
      change IsLocalRing.residue V (hD • x) = IsLocalRing.residue V (sD • x)
      obtain ⟨y, hy_eq, hy_res⟩ := hτ ⟨e.symm x.val, by rw [hA_mem, e.apply_symm_apply]; exact x.property⟩
      have h1 : (hD • x).val = e y.val := by
        change e (τ (e.symm x.val)) = e y.val; rw [← hy_eq]
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff]
      have hy_sub : IsLocalRing.residue A (y - sA ⟨e.symm x.val, by rw [hA_mem, e.apply_symm_apply]; exact x.property⟩) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr hy_res
      rw [IsLocalRing.residue_eq_zero_iff, A.valuation_lt_one_iff] at hy_sub
      change V.valuation ((hD • x).val - (sD • x).val) < 1
      have hdiff_eq : (hD • x).val - (sD • x).val = e (y.val - (sA ⟨e.symm x.val, by rw [hA_mem, e.apply_symm_apply]; exact x.property⟩).val) := by
        rw [h1, map_sub]
        congr 1
        change s x.val = e (e.symm (s (e (e.symm x.val))))
        rw [e.apply_symm_apply, e.apply_symm_apply]
      rw [hdiff_eq]
      by_cases hd0 : y.val - (sA ⟨e.symm x.val, by rw [hA_mem, e.apply_symm_apply]; exact x.property⟩).val = 0
      · rw [hd0, map_zero, map_zero]; exact zero_lt_one
      · have hinv_not : (e (y.val - (sA ⟨e.symm x.val, by rw [hA_mem, e.apply_symm_apply]; exact x.property⟩).val))⁻¹ ∉ V := by
          intro hm
          have hmA : (y.val - (sA ⟨e.symm x.val, by rw [hA_mem, e.apply_symm_apply]; exact x.property⟩).val)⁻¹ ∈ A := by
            rw [hA_mem, map_inv₀]; exact hm
          have hle := (A.valuation_le_one_iff _).mpr hmA
          rw [map_inv₀, inv_le_one₀ (by simp [pos_iff_ne_zero, hd0])] at hle
          exact not_lt_of_ge hle hy_sub
        exact V.mem_nonunits_iff.mp (V.mem_nonunits_iff_or.mpr (Or.inr hinv_not))
    have hs_fix : s ∈ L₀.fixingSubgroup := by
      have hmul : h * (hD⁻¹ * sD).val = s := by
        change h * (h⁻¹ * s) = s; rw [mul_inv_cancel_left]
      rw [← hmul]
      exact L₀.fixingSubgroup.mul_mem hh_fix (hinert _ hhs_inert)
    apply Subtype.ext
    rw [← hs_eq]
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    rw [AlgEquiv.restrictNormalHom_apply]
    exact (IntermediateField.mem_fixingSubgroup_iff L₀ s).mp hs_fix x.val x.property
  -- Now show `resHom` maps `(g⁻¹).restrictNormal L₀` to the `q v`-Frobenius on `κ_w`.
  let gL : TorD.dGal L₀ V := ⟨g.val.restrictNormal L₀, g.val, g.property, rfl⟩
  let φ_frob : κ_w ≃ₐ[κ_v] κ_w := resHom gL⁻¹
  have hφ_pow : ∀ r : κ_w, φ_frob r = r ^ Nat.card κ_v := by
    intro r
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    have h1 : (gL⁻¹).val = (g⁻¹).val.restrictNormal L₀ := by
      change (AlgEquiv.restrictNormalHom L₀ g.val)⁻¹ = AlgEquiv.restrictNormalHom L₀ (g⁻¹).val
      rw [← map_inv]; rfl
    change IsLocalRing.residue w₀.valSubring (ringAut gL⁻¹ x) = (IsLocalRing.residue w₀.valSubring x) ^ Nat.card κ_v
    rw [← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, w₀.valSubring.valuation_lt_one_iff]
    have hlt_V := hg ⟨x.val.val, x.property⟩
    have hval_eq : ((ringAut gL⁻¹ x - x ^ Nat.card κ_v).val : BF F) =
        (g⁻¹).val x.val.val - x.val.val ^ Nat.card κ_v := by
      change (((gL⁻¹).val x.val : L₀) : BF F) - (x.val ^ Nat.card κ_v : BF F) = _
      rw [h1, AlgEquiv.restrictNormal_apply]
    by_cases hd0 : (ringAut gL⁻¹ x - x ^ Nat.card κ_v).val = 0
    · rw [hd0, map_zero]; exact zero_lt_one
    · have hinv_not : ((ringAut gL⁻¹ x - x ^ Nat.card κ_v).val)⁻¹ ∉ w₀.valSubring := by
        intro hm
        change (((ringAut gL⁻¹ x - x ^ Nat.card κ_v).val : L₀) : BF F)⁻¹ ∈ V at hm
        rw [hval_eq] at hm
        have hle := (V.valuation_le_one_iff _).mpr hm
        have hd0B : (g⁻¹).val x.val.val - x.val.val ^ Nat.card κ_v ≠ 0 := by
          rw [← hval_eq]; exact fun e => hd0 (Subtype.ext e)
        have hpos_V : 0 < V.valuation ((g⁻¹).val x.val.val - x.val.val ^ Nat.card κ_v) :=
          zero_lt_iff.mpr ((map_ne_zero V.valuation).mpr hd0B)
        rw [map_inv₀, inv_le_one₀ hpos_V] at hle
        exact not_lt_of_ge hle hlt_V
      exact w₀.valSubring.mem_nonunits_iff.mp
        (w₀.valSubring.mem_nonunits_iff_or.mpr (Or.inr hinv_not))
  have hφ_iter (k : ℕ) (r : κ_w) : (φ_frob ^ k) r = r ^ (Nat.card κ_v ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, hφ_pow, ← pow_mul, ← pow_succ]
  let f := Module.finrank κ_v κ_w
  have hf_pos : 0 < f := Module.finrank_pos
  have hcard_w : Nat.card κ_w = Nat.card κ_v ^ f := Module.natCard_eq_pow_finrank
  have hφ_f : φ_frob ^ f = 1 := by
    apply AlgEquiv.ext
    intro r
    rw [hφ_iter, AlgEquiv.one_apply, ← hcard_w, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card r
  have hord_f : orderOf φ_frob = f := by
    apply Nat.dvd_antisymm
    · exact orderOf_dvd_of_pow_eq_one hφ_f
    · by_contra hnot
      have hle : orderOf φ_frob ≤ f := Nat.le_of_dvd hf_pos (orderOf_dvd_of_pow_eq_one hφ_f)
      have hlt : orderOf φ_frob < f := lt_of_le_of_ne hle (fun h => hnot (h ▸ dvd_refl _))
      have hpos_ord : 0 < orderOf φ_frob := orderOf_pos φ_frob
      have hpow_all : ∀ r : κ_w, r ^ (Nat.card κ_v ^ orderOf φ_frob) = r := by
        intro r
        rw [← hφ_iter, pow_orderOf_eq_one, AlgEquiv.one_apply]
      let P : Polynomial κ_w := Polynomial.X ^ (Nat.card κ_v ^ orderOf φ_frob) - Polynomial.X
      have hq1 : 1 < Nat.card κ_v := Finite.one_lt_card
      have hdeg_gt1 : 1 < Nat.card κ_v ^ orderOf φ_frob := one_lt_pow₀ hq1 hpos_ord.ne'
      have hP_ne : P ≠ 0 := by
        intro h0
        have hc := congrArg (fun p : Polynomial κ_w => p.coeff (Nat.card κ_v ^ orderOf φ_frob)) h0
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
          ↓reduceIte, Polynomial.coeff_zero] at hc
        rw [ite_eq_right hdeg_gt1.ne, sub_zero] at hc
        exact one_ne_zero hc
      have hP_deg : P.natDegree ≤ Nat.card κ_v ^ orderOf φ_frob := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact Polynomial.natDegree_X_pow_le _
        · exact (Polynomial.natDegree_X_le).trans hdeg_gt1.le
      have hsub : (Finset.univ : Finset κ_w).val ⊆ P.roots := by
        intro r _
        rw [Polynomial.mem_roots hP_ne]
        simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, sub_eq_zero]
        exact hpow_all r
      have hcard_le : Fintype.card κ_w ≤ P.roots.card := by
        have hnodup : (Finset.univ : Finset κ_w).val.Nodup := (Finset.univ : Finset κ_w).nodup
        have := Multiset.card_le_card ((Multiset.le_iff_subset hnodup).mpr hsub)
        simpa using this
      have hcard_le' : Nat.card κ_w ≤ Nat.card κ_v ^ orderOf φ_frob := by
        rw [Nat.card_eq_fintype_card]
        exact hcard_le.trans ((Polynomial.card_roots' P).trans hP_deg)
      rw [hcard_w] at hcard_le'
      exact not_lt_of_ge hcard_le' (Nat.pow_lt_pow_right hq1 hlt)
  have hcard_aut_le : Nat.card (κ_w ≃ₐ[κ_v] κ_w) ≤ f := by
    have hcard_hom : Nat.card (κ_w →ₐ[κ_v] κ_w) ≤ f := card_algHom_le_finrank κ_v κ_w κ_w
    have hinj : Function.Injective (fun α : κ_w ≃ₐ[κ_v] κ_w => (α : κ_w →ₐ[κ_v] κ_w)) :=
      fun _ _ h => AlgEquiv.ext fun x => congrArg (fun f : κ_w →ₐ[κ_v] κ_w => f x) h
    have : Finite (κ_w →ₐ[κ_v] κ_w) :=
      Finite.of_injective (fun f : κ_w →ₐ[κ_v] κ_w => (f : κ_w → κ_w)) DFunLike.coe_injective
    exact (Nat.card_le_card_of_injective _ hinj).trans hcard_hom
  have hcard_zpow : Nat.card (Subgroup.zpowers φ_frob) = f := by
    rw [Nat.card_zpowers, hord_f]
  have hzpow_top : Subgroup.zpowers φ_frob = ⊤ := by
    have : Finite (κ_w ≃ₐ[κ_v] κ_w) := Finite.of_injective
      (fun α : κ_w ≃ₐ[κ_v] κ_w => (α : κ_w → κ_w)) DFunLike.coe_injective
    have hle : Nat.card (κ_w ≃ₐ[κ_v] κ_w) ≤ Nat.card (Subgroup.zpowers φ_frob) := by
      rw [hcard_zpow]; exact hcard_aut_le
    have hge : Nat.card (Subgroup.zpowers φ_frob) ≤ Nat.card (κ_w ≃ₐ[κ_v] κ_w) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    exact Subgroup.eq_top_of_card_eq _ (le_antisymm hge hle)
  have hres_surj : Function.Surjective resHom := by
    intro α
    have hmem : α ∈ Subgroup.zpowers φ_frob := by rw [hzpow_top]; trivial
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    refine ⟨(gL⁻¹) ^ k, ?_⟩
    rw [map_zpow]
    exact hk
  have hcard_dGal : Nat.card (TorD.dGal L₀ V) = f := by
    have hbij : Function.Bijective resHom := ⟨hres_inj, hres_surj⟩
    have h1 := Nat.card_congr (Equiv.ofBijective resHom hbij)
    have h2 : Nat.card (κ_w ≃ₐ[κ_v] κ_w) = f := by
      have : Finite (κ_w ≃ₐ[κ_v] κ_w) := Finite.of_injective
        (fun α : κ_w ≃ₐ[κ_v] κ_w => (α : κ_w → κ_w)) DFunLike.coe_injective
      have hge : f ≤ Nat.card (κ_w ≃ₐ[κ_v] κ_w) := by
        rw [← hcard_zpow]
        exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      exact le_antisymm hcard_aut_le hge
    exact h1.trans h2
  refine ⟨hpart1, ?_, ?_⟩
  · intro γ hγ
    have hmem : resHom ⟨γ, hγ⟩ ∈ Subgroup.zpowers φ_frob := by rw [hzpow_top]; trivial
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have heq : resHom ((gL⁻¹) ^ k) = resHom ⟨γ, hγ⟩ := by rw [map_zpow]; exact hk
    have hsub := hres_inj heq
    refine ⟨-k, ?_⟩
    have hval := congrArg Subtype.val hsub
    simpa only [Subgroup.coe_zpow, Subgroup.coe_inv, inv_zpow, zpow_neg] using hval.symm
  · rw [hcard_dGal]
    exact hcard_w

end LocalPlaces

/-! ### Section 3: Algebraic helpers (`eqs` on tori, centrality of products, `R` factorization) -/

section TorusHelpers

/-- Any diagonal torus element `TcV.unitT w t` over any field `R` of characteristic `p`
satisfies the defining equations `S` of `G`. -/
lemma eqs_unitT {p n r : ℕ} [Fact p.Prime] {F : Type} [Field F] [CharP F p]
    {S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ)} {w : Fin n → Fin r → ℤ}
    {G : Subgroup (Matrix (Fin n) (Fin n) (BF F))ˣ}
    (hG_eqs : ∀ g : (Matrix (Fin n) (Fin n) (BF F))ˣ, g ∈ G ↔ TcV.Eqs S g)
    (h_tor_G : ∀ t : Fin r → (BF F)ˣ, ∃ g ∈ G, g.val = TcV.T w t)
    {R : Type} [Field R] [CharP R p] (t : Fin r → Rˣ) :
    TcV.Eqs S (TcV.unitT w t) := by
  let : Algebra (ZMod p) R := ZMod.algebra _ _
  have : CharP (BF F) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap F (BF F)) p (Fact.out : p.Prime).ne_zero
  obtain ⟨A, hA_ft, s, hs⟩ := TcV.lift_t (p := p) t
  rw [← hs, ← TcV.go_unitT]
  apply TcV.Eqs.go
  intro P hP
  apply TcV.separate p (BF F)
  intro φ
  rw [TcV.evgo, map_zero, TcV.go_unitT]
  obtain ⟨g₀, hg₀, hval⟩ := h_tor_G (TcV.uu φ ∘ s)
  have heq : g₀ = TcV.unitT w (TcV.uu φ ∘ s) := Units.ext hval
  rw [← heq]
  exact (hG_eqs g₀).mp hg₀ P hP

lemma unitT_mul {R : Type} [CommRing R] {n r : ℕ} (w : Fin n → Fin r → ℤ)
    (t₁ t₂ : Fin r → Rˣ) :
    TcV.unitT w (t₁ * t₂) = TcV.unitT w t₁ * TcV.unitT w t₂ := by
  apply Units.ext
  ext i j
  simp only [TcV.unitT, Units.val_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs with h
  · simp only [TcV.ev, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib, Units.val_mul]
  · rfl

lemma unitT_one {R : Type} [CommRing R] {n r : ℕ} (w : Fin n → Fin r → ℤ) :
    TcV.unitT w (1 : Fin r → Rˣ) = 1 := by
  apply Units.ext
  ext i j
  simp only [TcV.unitT, TcV.ev, Pi.one_apply, one_zpow, Finset.prod_const_one, Units.val_one,
    Matrix.diagonal_apply, Matrix.one_apply]

lemma unitT_prod_comm {R : Type} [Field R] {n r : ℕ} {w : Fin n → Fin r → ℤ}
    {D : Finset ((Fin r → ℤ) × (Fin r → ℤ))} {M₀ : Matrix (Fin n) (Fin n) R}
    (hcomm : ∀ e : Fin r → ℤ, (∀ d₀ ∈ D, TcV.pair d₀.1 e = 0) →
      ∀ s : Rˣ, TcV.T w (fun j => s ^ e j) * M₀ = M₀ * TcV.T w (fun j => s ^ e j))
    {ι : Type*} (S : Finset ι) (s : ι → Rˣ) (e : ι → Fin r → ℤ)
    (he : ∀ i ∈ S, ∀ d₀ ∈ D, TcV.pair d₀.1 (e i) = 0) :
    TcV.T w (fun j => ∏ i ∈ S, s i ^ e i j) * M₀ =
      M₀ * TcV.T w (fun j => ∏ i ∈ S, s i ^ e i j) := by
  induction S using Finset.induction_on with
  | empty =>
    have h1 : TcV.T w (fun _ : Fin r => (1 : Rˣ)) = 1 := by
      change (TcV.unitT w (1 : Fin r → Rˣ)).val = 1
      rw [unitT_one]; rfl
    simp [h1]
  | @insert a S' ha ih =>
    have hsplit : (fun j => ∏ i ∈ insert a S', s i ^ e i j) =
        (fun j => s a ^ e a j) * (fun j => ∏ i ∈ S', s i ^ e i j) := by
      funext j; simp [Finset.prod_insert ha]
    have hTmul : TcV.T w (fun j => ∏ i ∈ insert a S', s i ^ e i j) =
        TcV.T w (fun j => s a ^ e a j) * TcV.T w (fun j => ∏ i ∈ S', s i ^ e i j) := by
      rw [hsplit]
      exact congrArg Units.val (unitT_mul w _ _)
    rw [hTmul, Matrix.mul_assoc, ih (fun i hi => he i (Finset.mem_insert_of_mem hi)),
      ← Matrix.mul_assoc, hcomm (e a) (he a (Finset.mem_insert_self a S')) (s a),
      Matrix.mul_assoc]

lemma unitT_val_eq_diag_pow {R : Type} [Field R] {n r : ℕ} (w : Fin n → Fin r → ℤ)
    (s : Rˣ) (e : Fin r → ℤ) :
    (TcV.unitT w (fun j => s ^ e j)).val =
      Matrix.diagonal (fun i => s.val ^ TcV.pair (w i) e) := by
  ext i j
  simp only [TcV.unitT, Matrix.diagonal_apply]
  split_ifs with h
  · simp only [TcV.ev, ← zpow_mul, TcV.powers, TcV.pair, Units.val_zpow_eq_zpow_val]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · rfl

lemma factor_R_through_L₀ {F : Type} [Field F] {n r : ℕ}
    {L₀ : IntermediateField F (BF F)} [FiniteDimensional F L₀] [IsGalois F L₀]
    {w : Fin n → Fin r → ℤ} (hw : TcV.Span w)
    {σ : GalF' F →* Equiv.Perm (Fin n)}
    (hL₀_fix : ∀ g : GalF' F, g ∈ L₀.fixingSubgroup ↔ σ g = 1)
    (R : GalF' F →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)))
    (hR : ∀ g i e, TcV.pair (w (σ g i)) (R g e) = TcV.pair (w i) e) :
    ∃ R' : (L₀ ≃ₐ[F] L₀) →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)),
      ∀ g : GalF' F, R' (g.restrictNormal L₀) = R g := by
  apply TorD.actFactor R
  intro g hg
  have hσ : σ g = 1 := (hL₀_fix g).mp (by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx; exact hg ⟨x, hx⟩)
  apply LinearEquiv.ext
  intro e
  apply hw.sep
  intro i
  change TcV.pair (R g e) (w i) = TcV.pair e (w i)
  rw [TcV.pair_comm (R g e), TcV.pair_comm e]
  have h := hR g i e
  rw [hσ, Equiv.Perm.one_apply] at h
  exact h

end TorusHelpers

/-! ### Section 4: Geometric Weil degree wrapper -/

section WeilDegree

/-- Extract `b > 0` and `degW : GalF' F → ℤ` from `V4GeometricWeilDegreeGraph`,
giving additivity on `W`, vanishing on `gm`, positivity and `q v = (p ^ b) ^ (degW g).toNat`
on `fr v`, and inclusions `fr v ⊆ W` and `inertia v ⊆ gm`. -/
lemma weil_degree_data (p : ℕ) [hp : Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F] :
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let q := fun v : P => Nat.card (IsLocalRing.ResidueField v.val)
    let isConst := fun x : B => ∃ d : ℕ, 0 < d ∧ x ^ (p ^ d) = x
    let gm := {g : Γ | ∀ x, isConst x → g x = x}
    let W := {g : Γ | ∃ d : ℕ, (∀ x, isConst x → g x = x ^ (p ^ d)) ∨
      (∀ x, isConst x → (g⁻¹) x = x ^ (p ^ d))}
    ∃ (b : ℕ) (degW : Γ → ℤ),
      0 < b ∧
      (∀ g ∈ W, ∀ a ∈ W, degW (g * a) = degW g + degW a) ∧
      (∀ g ∈ gm, degW g = 0) ∧
      (∀ (v : P) (V : ValuationSubring B), V.comap (algebraMap F B) = v.val →
        ∀ a : V.decompositionSubgroup F,
          (∀ x : V, V.valuation ((a⁻¹).val x.val - x.val ^ q v) < 1) →
          a.val ∈ W ∧ 0 < degW a.val ∧ q v = (p ^ b) ^ (degW a.val).toNat) ∧
      (∀ (_ : P) (V : ValuationSubring B),
        ∀ a ∈ V.inertiaSubgroup F, a.val ∈ gm) := by
  intro B Γ P q isConst gm W
  have hcard_zmod : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  obtain ⟨b, Wsub, hb, _, _, hweil, hgm, _, _, hinj, _, _, _, _, _, hlift, _⟩ :=
    Conjectures.LanglandsBridges.V4GeometricWeilDegreeGraph (ZMod p) F
  let S := separableClosure F B
  let A_gal := S ≃ₐ[F] S
  let res := AlgEquiv.restrictNormalHom (F := F) (K₁ := B) S
  let i_map := (MonoidHom.fst A_gal (Multiplicative ℤ)).comp Wsub.subtype
  let d_map := (MonoidHom.snd A_gal (Multiplicative ℤ)).comp Wsub.subtype
  let D_map := fun w : Wsub => (d_map w).toAdd
  -- Show `W` equals the `weil` set of `V4GeometricWeilDegreeGraph`.
  have hdeg_iff (g : Γ) (m : ℕ) :
      (∀ x : B, (∃ r : ℕ, 0 < r ∧ x ^ ((Nat.card (ZMod p)) ^ r) = x) →
        (g x) ^ ((Nat.card (ZMod p)) ^ m) = x) ↔
      (∀ x : B, isConst x → (g⁻¹) x = x ^ (p ^ m)) := by
    rw [hcard_zmod]
    constructor
    · intro h x hx
      apply g.injective
      change g (g.symm x) = g (x ^ p ^ m)
      rw [g.apply_symm_apply, map_pow]
      exact (h x hx).symm
    · intro h x hx
      have h1 : (g⁻¹) (g x) = (g x) ^ (p ^ m) :=
        h (g x) (by rcases hx with ⟨r, hr, hxr⟩; exact ⟨r, hr, by rw [← map_pow, hxr]⟩)
      change g.symm (g x) = _ at h1
      rw [g.symm_apply_apply] at h1
      exact h1.symm
  have hW_iff (g : Γ) : g ∈ W ↔ ∃ w : Wsub, i_map w = res g := by
    rw [← hweil g]
    constructor
    · rintro ⟨m, hm | hm⟩
      · refine ⟨m, Or.inr ((hdeg_iff g⁻¹ m).mpr ?_)⟩
        simpa only [inv_inv] using hm
      · exact ⟨m, Or.inl ((hdeg_iff g m).mpr hm)⟩
    · rintro ⟨m, hm | hm⟩
      · exact ⟨m, Or.inr ((hdeg_iff g m).mp hm)⟩
      · refine ⟨m, Or.inl ?_⟩
        simpa only [inv_inv] using (hdeg_iff g⁻¹ m).mp hm
  have hgm_iff (g : Γ) : g ∈ gm ↔ ∃ w : Wsub, i_map w = res g ∧ D_map w = 0 := by
    have h1 : g ∈ gm ↔ ∀ x : B, (∃ r : ℕ, 0 < r ∧ x ^ ((Nat.card (ZMod p)) ^ r) = x) → g x = x := by
      rw [hcard_zmod]; rfl
    rw [h1]
    exact hgm g
  let degW : Γ → ℤ := fun g =>
    if hg : g ∈ W then D_map ((hW_iff g).mp hg).choose else 0
  have hdegW_eq (g : Γ) (w : Wsub) (hw : i_map w = res g) : degW g = D_map w := by
    have hg : g ∈ W := (hW_iff g).mpr ⟨w, hw⟩
    simp only [degW, dite_eq_left hg]
    have hw' : i_map ((hW_iff g).mp hg).choose = res g := ((hW_iff g).mp hg).choose_spec
    have heq : ((hW_iff g).mp hg).choose = w := hinj (hw'.trans hw.symm)
    rw [heq]
  refine ⟨b, degW, hb, ?_, ?_, ?_, ?_⟩
  · intro g hg a ha
    obtain ⟨wg, hwg⟩ := (hW_iff g).mp hg
    obtain ⟨wa, hwa⟩ := (hW_iff a).mp ha
    have hga : i_map (wg * wa) = res (g * a) := by rw [map_mul, map_mul, hwg, hwa]
    rw [hdegW_eq _ wg hwg, hdegW_eq _ wa hwa, hdegW_eq _ (wg * wa) hga]
    change (d_map (wg * wa)).toAdd = (d_map wg).toAdd + (d_map wa).toAdd
    rw [map_mul, toAdd_mul]
  · intro g hg
    obtain ⟨w, hw, hd⟩ := (hgm_iff g).mp hg
    rw [hdegW_eq g w hw, hd]
  · intro v V hV a ha
    have hgeom : LB4.Geom v V a.val := (LB4.lift_iff v V a).mp ha
    obtain ⟨w, hw, hpos, hq⟩ := hlift v a.val ⟨V, hV, hgeom⟩
    rw [hcard_zmod] at hq
    have hd_eq : degW a.val = D_map w := hdegW_eq a.val w hw
    refine ⟨(hW_iff a.val).mpr ⟨w, hw⟩, hd_eq ▸ hpos, ?_⟩
    rw [hd_eq]
    exact hq
  · intro v V a ha
    exact LB4.inertia_geometric p V a ha

end WeilDegree

end
end GlobalNormCenter
end V4WTDU
