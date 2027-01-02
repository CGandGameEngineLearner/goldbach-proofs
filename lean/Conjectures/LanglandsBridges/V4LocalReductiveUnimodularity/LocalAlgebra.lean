import Mathlib
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.AdDet
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.TorusAction
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.Picard
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.Center
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterOfHv
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterOfHv2
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterOfHv5
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.OrdComplete
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterPart4

/-!
Local algebra and topology infrastructure for `V4CentralDegreeAdelicReduction`:
1. Full `tw`-invariant `L`-basis of `M_n(B)` via `galois_descent_basis` (yielding `loc v ≃ K^{n^2}`).
2. `Countable P`, `T2Space A`, `LocallyCompactSpace A`, and `SecondCountableTopology A`.
3. `det(Ad(g)) = 1` over `E v` via Hilbert's Nullstellensatz applied to `AdDet.ad_det_eq_one`.
4. `k = 1` vanishing lemma `vanishing_nhd_mem_span_f_add_sq` over a complete valued field.
-/

namespace V4LRU.LocalAlgebra
noncomputable section

open MvPolynomial Filter Topology Liuxiv Liuxiv.FunctionFieldIdeleDivisor Liuxiv.FunctionFieldIdeleDegree Liuxiv.FunctionFieldRiemannRochBounds Liuxiv.FunctionFieldPrincipalDegree Liuxiv.FunctionFieldLocalDegreeBound
open scoped BigOperators Classical RestrictedProduct

/-- Construct a `ZMod p`-basis `b` of `span G`, a finite Galois splitting field `L / F`,
a `tw`-invariant `L`-basis `e` of `span_L b`, AND a full `tw`-invariant `L`-basis `eFull`
of `M_n(B)` (for the untwisted `σ`-action `g, M ↦ (i, j) ↦ g (M (σ g⁻¹ i) (σ g⁻¹ j))`). -/
lemma exists_splitting_full_basis (p n : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
    [CharP F p] [CharP (AlgebraicClosure F) p]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      eval₂ (Int.castRingHom (AlgebraicClosure F)) (ICCDL.cdMat g.val g.inv) q = 0)
    (hσ_open : IsOpen (σ.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)))
    (hσ_G : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) :
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let tw : Γ → Matrix (Fin n) (Fin n) B → Matrix (Fin n) (Fin n) B :=
      fun g x => Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))
    ∃ (m : ℕ) (b : Fin m → Matrix (Fin n) (Fin n) (ZMod p))
      (L : IntermediateField F B) (_ : FiniteDimensional F L) (_ : IsGalois F L)
      (e : Fin m → Matrix (Fin n) (Fin n) B)
      (Cmat : (Matrix (Fin m) (Fin m) L)ˣ)
      (dFull : ℕ) (eFull : Fin dFull → Matrix (Fin n) (Fin n) B),
      LinearIndependent (ZMod p) b ∧
      (∀ (E : Type) [Field E] [CharP E p] (g : (Matrix (Fin n) (Fin n) E)ˣ),
        (∀ q ∈ S, eval₂ (Int.castRingHom E) (ICCDL.cdMat g.val g.inv) q = 0) →
        g.val ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E)) ∧
        g.inv ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E))) ∧
      (∀ g ∈ L.fixingSubgroup, σ g = 1) ∧
      (∀ k i j, e k i j ∈ L) ∧
      (∀ k i j, IsSeparable F (e k i j)) ∧
      (∀ k g, tw g (e k) = e k) ∧
      (∀ k, e k = ∑ l : Fin m, (Cmat.val k l).val • (b l).map (ZMod.castHom (dvd_refl p) B)) ∧
      (∀ k i j, eFull k i j ∈ L) ∧
      (∀ k i j, IsSeparable F (eFull k i j)) ∧
      (∀ k g, tw g (eFull k) = eFull k) ∧
      (∃ hFL : ∀ k i j, eFull k i j ∈ L,
        LinearIndependent L (fun k i j => (⟨eFull k i j, hFL k i j⟩ : L)) ∧
        Submodule.span L (Set.range (fun k i j => (⟨eFull k i j, hFL k i j⟩ : L))) = ⊤) ∧
      dFull = n * n := by
  classical
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  let tw : Γ → Matrix (Fin n) (Fin n) B → Matrix (Fin n) (Fin n) B :=
    fun g x => Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))
  obtain ⟨m, b, K₁, hK₁F, hK₁Fin, hK₁Alg, hK₁Sep, hK₁Norm, hb_li, _, _, hb_span_all, hb_K1⟩ :=
    ICCDL.zmod_span_basis p n hS
  letI : Field K₁ := hK₁F
  letI : Fintype K₁ := hK₁Fin
  letI : Algebra (ZMod p) K₁ := hK₁Alg
  letI : Algebra.IsSeparable (ZMod p) K₁ := hK₁Sep
  letI : Normal (ZMod p) K₁ := hK₁Norm
  let d1 : Γ → G := fun _ => 1
  have hd_loc : IsLocallyConstant d1 := IsLocallyConstant.const 1
  have hsep_tw : ∀ g x, x ∈ G → (∀ i j, IsSeparable F (x.val i j)) →
      ∀ i j, IsSeparable F (((d1 g).val.val *
        (Matrix.of fun a b => g (x.val (σ g⁻¹ a) (σ g⁻¹ b))) * (d1 g).val.inv) i j) := by
    intro g x _ hx i j
    simp only [d1, OneMemClass.coe_one, Units.val_one, Units.inv_eq_val_inv, inv_one,
      Matrix.one_mul, Matrix.mul_one, Matrix.of_apply]
    have hp : (minpoly F (g (x.val (σ g⁻¹ i) (σ g⁻¹ j)))) = minpoly F (x.val (σ g⁻¹ i) (σ g⁻¹ j)) :=
      minpoly.algEquiv_eq g _
    refine (show IsSeparable F (x.val (σ g⁻¹ i) (σ g⁻¹ j)) from hx _ _) |> fun hs => by
      unfold IsSeparable at hs ⊢; rwa [hp]
  have hcoc : ∀ g h, ∀ x ∈ G,
      (d1 (g * h)).val.val * (Matrix.of fun a b => (g * h) (x.val (σ (g * h)⁻¹ a) (σ (g * h)⁻¹ b))) *
        (d1 (g * h)).val.inv =
      (d1 g).val.val * (Matrix.of fun a b => g (((d1 h).val.val *
        (Matrix.of fun u v => h (x.val (σ h⁻¹ u) (σ h⁻¹ v))) *
        (d1 h).val.inv) (σ g⁻¹ a) (σ g⁻¹ b))) * (d1 g).val.inv := by
    intro g h x _
    ext i j
    simp only [d1, OneMemClass.coe_one, Units.val_one, Units.inv_eq_val_inv, inv_one,
      Matrix.one_mul, Matrix.mul_one, Matrix.of_apply, mul_inv_rev, map_mul,
      Equiv.Perm.coe_mul, Function.comp_apply, AlgEquiv.mul_apply]
    rfl
  obtain ⟨L, hLFin, hLGal, hL_fix, e, he_L, he_sep, he_fix, _, Cmat, he_eq⟩ :=
    ICCDL.exists_splitting_and_twisted_basis p n F S G d1 σ hS hσ_open hσ_G hd_loc hsep_tw hcoc
      m b hb_li K₁ hb_K1 (fun E _ _ g hg => (hb_span_all E g hg).1)
  letI : FiniteDimensional F L := hLFin
  letI : IsGalois F L := hLGal
  have hσ_fix : ∀ g ∈ L.fixingSubgroup, σ g = 1 := fun g hg => (hL_fix g hg).1
  let σL : (L ≃ₐ[F] L) →* Equiv.Perm (Fin n) :=
    { toFun := fun gL => σ (AlgEquiv.liftNormal gL B)
      map_one' := by
        apply hσ_fix
        intro x
        exact AlgEquiv.liftNormal_commutes (1 : L ≃ₐ[F] L) B x
      map_mul' := fun g1 g2 => by
        let g12 := AlgEquiv.liftNormal (g1 * g2) B
        let g1' := AlgEquiv.liftNormal g1 B
        let g2' := AlgEquiv.liftNormal g2 B
        have hmem : (g1' * g2')⁻¹ * g12 ∈ L.fixingSubgroup := by
          intro x
          have h1 := AlgEquiv.liftNormal_commutes (g1 * g2) B x
          have h2 := AlgEquiv.liftNormal_commutes g2 B x
          have h3 := AlgEquiv.liftNormal_commutes g1 B (g2 x)
          change (g1' * g2')⁻¹ (g12 (algebraMap L B x)) = algebraMap L B x
          rw [show g12 (algebraMap L B x) = algebraMap L B ((g1 * g2) x) from
            AlgEquiv.liftNormal_commutes (g1 * g2) B x]
          have : (g1' * g2') (algebraMap L B x) = algebraMap L B ((g1 * g2) x) := by
            change g1' (g2' (algebraMap L B x)) = algebraMap L B (g1 (g2 x))
            rw [AlgEquiv.liftNormal_commutes g2 B x, AlgEquiv.liftNormal_commutes g1 B (g2 x)]
          rw [← this]
          exact (g1' * g2').symm_apply_apply (algebraMap L B x)
        have h1 := hσ_fix _ hmem
        rw [map_mul, map_inv, inv_mul_eq_one] at h1
        rw [← h1, map_mul] }
  let ρ : (L ≃ₐ[F] L) →* (Matrix (Fin n) (Fin n) L ≃ₗ[F] Matrix (Fin n) (Fin n) L) :=
    { toFun := fun gL =>
        { toFun := fun M => Matrix.of fun i j => gL (M (σL gL⁻¹ i) (σL gL⁻¹ j))
          invFun := fun M => Matrix.of fun i j => gL⁻¹ (M (σL gL i) (σL gL j))
          left_inv := fun M => by
            ext i j
            have hi : σL gL⁻¹ (σL gL i) = i := by
              change (σL gL⁻¹ * σL gL) i = i; rw [← map_mul, inv_mul_cancel, map_one]; rfl
            have hj : σL gL⁻¹ (σL gL j) = j := by
              change (σL gL⁻¹ * σL gL) j = j; rw [← map_mul, inv_mul_cancel, map_one]; rfl
            show (gL⁻¹ (gL (M (σL gL⁻¹ (σL gL i)) (σL gL⁻¹ (σL gL j))))).val = (M i j).val
            rw [hi, hj]
            exact congrArg Subtype.val (gL.symm_apply_apply (M i j))
          right_inv := fun M => by
            ext i j
            have hi : σL gL (σL gL⁻¹ i) = i := by
              change (σL gL * σL gL⁻¹) i = i; rw [← map_mul, mul_inv_cancel, map_one]; rfl
            have hj : σL gL (σL gL⁻¹ j) = j := by
              change (σL gL * σL gL⁻¹) j = j; rw [← map_mul, mul_inv_cancel, map_one]; rfl
            show (gL (gL⁻¹ (M (σL gL (σL gL⁻¹ i)) (σL gL (σL gL⁻¹ j))))).val = (M i j).val
            rw [hi, hj]
            exact congrArg Subtype.val (gL.apply_symm_apply (M i j))
          map_add' := fun M1 M2 => by
            ext i j
            show (gL (M1 (σL gL⁻¹ i) (σL gL⁻¹ j) + M2 (σL gL⁻¹ i) (σL gL⁻¹ j))).val =
              (gL (M1 (σL gL⁻¹ i) (σL gL⁻¹ j))).val + (gL (M2 (σL gL⁻¹ i) (σL gL⁻¹ j))).val
            exact congrArg Subtype.val (map_add gL _ _)
          map_smul' := fun c M => by
            ext i j
            have hc := gL.commutes c
            have h1 : gL (c • M (σL gL⁻¹ i) (σL gL⁻¹ j)) =
                c • gL (M (σL gL⁻¹ i) (σL gL⁻¹ j)) := by
              rw [Algebra.smul_def, Algebra.smul_def, map_mul, hc]
            exact congrArg Subtype.val h1 }
      map_one' := by
        ext M i j; simp only [Matrix.of_apply, inv_one, map_one]; rfl
      map_mul' := fun g1 g2 => by
        ext M i j
        show ((g1 * g2) (M (σL (g1 * g2)⁻¹ i) (σL (g1 * g2)⁻¹ j))).val =
          (g1 (g2 (M (σL g2⁻¹ (σL g1⁻¹ i)) (σL g2⁻¹ (σL g1⁻¹ j))))).val
        rw [mul_inv_rev, map_mul]; rfl }
  have hsemi : ∀ gL (c : L) (M : Matrix (Fin n) (Fin n) L), ρ gL (c • M) = (gL c) • ρ gL M := by
    intro gL c M; ext i j
    show (gL (c * M (σL gL⁻¹ i) (σL gL⁻¹ j))).val =
      (gL c * gL (M (σL gL⁻¹ i) (σL gL⁻¹ j))).val
    exact congrArg Subtype.val (map_mul gL c _)
  obtain ⟨dFull, eL, heL_fix, heL_li, heL_span, hdFull_eq⟩ := ICCDL.galois_descent_basis ρ hsemi
  let eFull : Fin dFull → Matrix (Fin n) (Fin n) B := fun k i j => (eL k i j).val
  have heFull_L : ∀ k i j, eFull k i j ∈ L := fun k i j => (eL k i j).property
  have heFull_sep : ∀ k i j, IsSeparable F (eFull k i j) := fun k i j =>
    Algebra.IsSeparable.isSeparable F (eL k i j) |> fun hs => by
      have : minpoly F (eL k i j).val = minpoly F (eL k i j) :=
        minpoly.algebraMap_eq L.val.injective (eL k i j)
      unfold IsSeparable at hs ⊢; rwa [this]
  have heFull_fix : ∀ k g, tw g (eFull k) = eFull k := fun k g => by
    ext i j
    let gL : L ≃ₐ[F] L := AlgEquiv.restrictNormal g L
    have hσ_eq : σ g⁻¹ = σL gL⁻¹ := by
      have hmem : (AlgEquiv.liftNormal gL⁻¹ B)⁻¹ * g⁻¹ ∈ L.fixingSubgroup := by
        intro x
        change (AlgEquiv.liftNormal gL⁻¹ B)⁻¹ (g⁻¹ x.val) = x.val
        have hx : g⁻¹ x.val = (gL⁻¹ x).val := by
          have h1 : g (gL⁻¹ x).val = (gL (gL⁻¹ x)).val :=
            (AlgEquiv.restrictNormal_commutes g L (gL⁻¹ x)).symm
          have h2 : g (gL⁻¹ x).val = x.val := h1.trans (congrArg Subtype.val (gL.apply_symm_apply x))
          have h3 : g.symm (g (gL⁻¹ x).val) = g.symm x.val := congrArg g.symm h2
          exact h3.symm.trans (g.symm_apply_apply (gL⁻¹ x).val)
        rw [hx]
        have hlift2 : (AlgEquiv.liftNormal gL⁻¹ B) x.val = (gL⁻¹ x).val :=
          AlgEquiv.liftNormal_commutes gL⁻¹ B x
        rw [← hlift2]; exact (AlgEquiv.liftNormal gL⁻¹ B).symm_apply_apply x.val
      have h1 := hσ_fix _ hmem
      rw [map_mul, map_inv, inv_mul_eq_one] at h1
      exact h1.symm
    have hg_eq : ∀ y : L, g y.val = (gL y).val := fun y =>
      (AlgEquiv.restrictNormal_commutes g L y).symm
    have hfix_k := congrFun (congrFun (heL_fix k gL) i) j
    change gL (eL k (σL gL⁻¹ i) (σL gL⁻¹ j)) = eL k i j at hfix_k
    change g (eL k (σ g⁻¹ i) (σ g⁻¹ j)).val = (eL k i j).val
    rw [hσ_eq, hg_eq]
    exact congrArg Subtype.val hfix_k
  have hfinrank : Module.finrank L (Matrix (Fin n) (Fin n) L) = n * n := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
  refine ⟨m, b, L, hLFin, hLGal, e, Cmat, dFull, eFull, hb_li, hb_span_all, hσ_fix,
    he_L, he_sep, fun k g => ?_, he_eq, heFull_L, heFull_sep, heFull_fix,
    ⟨heFull_L, heL_li, heL_span⟩, hdFull_eq.trans hfinrank⟩
  · have h := he_fix k g
    simpa [tw, d1] using h

/-- Valuation of `inc` equals `V.valuation`. -/
lemma val_inc {F : Type} [Field F] (V : ValuationSubring (AlgebraicClosure F))
    (x : AlgebraicClosure F) :
    Valued.v ((↑(WithVal.toVal V.valuation x) : V.valuation.Completion)) = V.valuation x :=
  Valued.valuedCompletion_apply (WithVal.toVal V.valuation x)

/-- Countability of the set of all DVR places `P` of a global function field over `ZMod p`. -/
theorem countable_places (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F] :
    Countable {v : ValuationSubring F // IsDiscreteValuationRing v} := by
  classical
  letI : Algebra (ZMod p) F :=
    ((algebraMap (RatFunc (ZMod p)) F).comp
      (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
  letI : Algebra (RatFunc (ICCDL.constSubfield p F)) F := (ICCDL.constRatFuncHom p F).toAlgebra
  let hkF := ICCDL.isGlobalFunctionField_constSubfield p F
  let eqv := ICCDL.placeEquiv hkF
  have hcnt : Countable (GlobalFunctionFieldPlace (ICCDL.constSubfield p F) F) := by
    have hunion : (Set.univ : Set (GlobalFunctionFieldPlace (ICCDL.constSubfield p F) F)) =
        ⋃ d : ℕ, {v | v.degree ≤ d} := by
      ext v; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, true_iff]
      exact ⟨v.degree, le_rfl⟩
    have hct : Set.Countable (Set.univ : Set (GlobalFunctionFieldPlace (ICCDL.constSubfield p F) F)) := by
      rw [hunion]
      exact Set.countable_iUnion fun d => (ICCDL.finite_places_degree_le hkF d).countable
    exact Set.countable_univ_iff.mp hct
  exact Countable.of_equiv _ eqv.symm

/-- Countability of `F` for a function field over `ZMod p`. -/
lemma countable_functionField (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F] :
    Countable F := by
  have h1 : Countable (Polynomial (ZMod p)) :=
    Function.Injective.countable (f := fun f : Polynomial (ZMod p) => f.toFinsupp)
      fun _ _ h => Polynomial.toFinsupp_inj.mp h
  have h2 : Countable (RatFunc (ZMod p)) := by
    refine Function.Surjective.countable
      (f := fun pq : Polynomial (ZMod p) × Polynomial (ZMod p) =>
        algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) pq.1 /
        algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) pq.2)
      fun x => ⟨(x.num, x.denom), RatFunc.num_div_denom x⟩
  let b := Module.Basis.ofVectorSpace (RatFunc (ZMod p)) F
  haveI : Finite (Module.Basis.ofVectorSpaceIndex (RatFunc (ZMod p)) F) :=
    Module.Finite.finite_basis b
  haveI : Fintype (Module.Basis.ofVectorSpaceIndex (RatFunc (ZMod p)) F) := Fintype.ofFinite _
  exact Countable.of_equiv (Module.Basis.ofVectorSpaceIndex (RatFunc (ZMod p)) F → RatFunc (ZMod p))
    (b.equivFun.toEquiv.symm.trans (Equiv.refl _))

/-- If `K` has a complete `WithZero (Multiplicative ℤ)` valuation and maps into `E`
via `ι : K →+* E` satisfying `hι_bd` and `harch`, then `ι` is a topological embedding
with closed range. -/
lemma isClosedEmbedding_of_ord_map {K E Γv : Type} [Field K] [Field E]
    [Valued K (WithZero (Multiplicative ℤ))] [CompleteSpace K]
    [LinearOrderedCommGroupWithZero Γv] [Valued E Γv]
    (ι : K →+* E) {γ : Γv} (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1)
    (hι_bd : ∀ x : K, ∀ n : ℤ, Valued.v x ≤ WithZero.exp n → Valued.v (ι x) ≤ γ ^ (-n))
    (hpow_lt : ∀ ε : Γv, 0 < ε → ∃ m : ℕ, γ ^ m < ε)
    (π : Kˣ) (hπ_v : Valued.v π.val = WithZero.exp (-1 : ℤ))
    (hπ_ι : Valued.v (ι π.val) = γ) :
    (∀ x : K, ∀ n : ℤ, Valued.v (ι x) ≤ γ ^ (-n) ↔ Valued.v x ≤ WithZero.exp n) ∧
    IsClosed (Set.range ι) ∧
    Topology.IsInducing ι := by
  have hval_iff : ∀ x : K, ∀ n : ℤ, Valued.v (ι x) ≤ γ ^ (-n) ↔ Valued.v x ≤ WithZero.exp n := by
    intro x n
    constructor
    · intro hle
      by_cases hx : x = 0
      · simp [hx]
      · cases hv : Valued.v x with
        | zero => simp
        | coe g =>
          let k : ℤ := Multiplicative.toAdd g
          have hxv : Valued.v x = WithZero.exp k := hv
          have hxk : Valued.v (π.val ^ k * x) = 1 := by
            rw [map_mul, map_zpow₀, hπ_v, hxv, ← WithZero.exp_zsmul, zsmul_eq_mul, mul_neg_one,
              ← WithZero.exp_add]
            change WithZero.exp (-(k : ℤ) + k) = 1
            rw [neg_add_cancel, WithZero.exp_zero]
          have hinv_le : Valued.v ((π.val ^ k * x)⁻¹) ≤ 1 := by
            rw [map_inv₀, hxk, inv_one]
          have hι_unit : Valued.v (ι (π.val ^ k * x)) = 1 := by
            have h1 : Valued.v (ι (π.val ^ k * x)) ≤ 1 := by
              simpa using hι_bd _ 0 hxk.le
            have h2 : Valued.v (ι ((π.val ^ k * x)⁻¹)) ≤ 1 := by
              simpa using hι_bd _ 0 hinv_le
            rw [map_inv₀] at h2
            refine le_antisymm h1 ?_
            have hne : Valued.v (ι (π.val ^ k * x)) ≠ 0 := by
              rw [ne_eq, Valuation.zero_iff]; exact (map_ne_zero ι).mpr (mul_ne_zero (zpow_ne_zero k π.ne_zero) hx)
            have hmul : Valued.v (ι (π.val ^ k * x)) * Valued.v (ι (π.val ^ k * x))⁻¹ ≤
                Valued.v (ι (π.val ^ k * x)) * 1 := mul_le_mul_right h2 _
            rw [map_inv₀, mul_inv_cancel₀ hne, mul_one] at hmul
            exact hmul
          have hι_x : Valued.v (ι x) = γ ^ (-k) := by
            have h1 : Valued.v (ι (π.val ^ k)) * Valued.v (ι x) = 1 := by
              rw [← map_mul, ← map_mul]; exact hι_unit
            rw [map_zpow₀, map_zpow₀, hπ_ι] at h1
            calc Valued.v (ι x)
                = γ ^ (-k) * (γ ^ k * Valued.v (ι x)) := by
                    rw [← mul_assoc, ← zpow_add₀ hγ_pos.ne', neg_add_cancel, zpow_zero, one_mul]
              _ = γ ^ (-k) * 1 := by rw [h1]
              _ = γ ^ (-k) := mul_one _
          rw [hι_x] at hle
          have hnk : -n ≤ -k := by
            by_contra hlt; push Not at hlt
            have : γ ^ (-n) < γ ^ (-k) := zpow_lt_zpow_right_of_lt_one₀ hγ_pos hγ_lt1 hlt
            exact this.not_ge hle
          have hkn : k ≤ n := by linarith
          exact WithZero.exp_le_exp.mpr hkn
    · exact hι_bd x n
  have hmk_nhds_E : ∀ (n : ℤ), {w : E | Valued.v w < γ ^ n} ∈ 𝓝 (0 : E) := fun n => by
    let δ : (Valued.v (R := E)).ValueGroup₀ˣ :=
      Units.mk0 ((Valued.v (R := E)).restrict (ι (π.val ^ n)))
        ((Valuation.ne_zero_iff _).mpr ((map_ne_zero ι).mpr (zpow_ne_zero n π.ne_zero)))
    have hemb : MonoidWithZeroHom.ValueGroup₀.embedding δ.val = γ ^ n := by
      rw [show δ.val = (Valued.v (R := E)).restrict (ι (π.val ^ n)) from rfl,
        Valuation.embedding_restrict, map_zpow₀, map_zpow₀, hπ_ι]
    refine Filter.mem_of_superset (Valued.mem_nhds_zero.mpr ⟨δ, Set.Subset.rfl⟩) fun w hw => ?_
    exact ((Valuation.restrict_lt_iff_lt_embedding _).mp hw).trans_eq hemb
  have hmk_nhds_K : ∀ (n : ℤ), {x : K | Valued.v x < WithZero.exp n} ∈ 𝓝 (0 : K) := fun n => by
    let δ : (Valued.v (R := K)).ValueGroup₀ˣ :=
      Units.mk0 ((Valued.v (R := K)).restrict (π.val ^ (-n)))
        ((Valuation.ne_zero_iff _).mpr (zpow_ne_zero (-n) π.ne_zero))
    have hemb : MonoidWithZeroHom.ValueGroup₀.embedding δ.val = WithZero.exp n := by
      rw [show δ.val = (Valued.v (R := K)).restrict (π.val ^ (-n)) from rfl,
        Valuation.embedding_restrict, map_zpow₀, hπ_v, ← WithZero.exp_zsmul]
      congr 1; simp [zsmul_eq_mul]
    refine Filter.mem_of_superset (Valued.mem_nhds_zero.mpr ⟨δ, Set.Subset.rfl⟩) fun w hw => ?_
    exact ((Valuation.restrict_lt_iff_lt_embedding _).mp hw).trans_eq hemb
  have hcont : Continuous ι := by
    refine continuous_of_continuousAt_zero ι.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero, Filter.tendsto_def]
    intro U hU
    obtain ⟨g0, hg0⟩ := Valued.mem_nhds_zero.mp hU
    have hg0_pos : 0 < MonoidWithZeroHom.ValueGroup₀.embedding g0.val := by
      simpa using MonoidWithZeroHom.ValueGroup₀.embedding_strictMono (zero_lt_iff.mpr g0.ne_zero)
    obtain ⟨m, hm⟩ := hpow_lt (MonoidWithZeroHom.ValueGroup₀.embedding g0.val) hg0_pos
    refine Filter.mem_of_superset (hmk_nhds_K (-(m : ℤ))) fun x hx =>
      hg0 ((Valuation.restrict_lt_iff_lt_embedding _).mpr ((hι_bd x (-(m : ℤ)) hx.le).trans_lt (by simpa using hm)))
  have hclosed : IsClosed (Set.range ι) := by
    refine isClosed_iff_clusterPt.mpr fun y hy => ?_
    have hball : ∀ m : ℕ, ∃ c : K, Valued.v (ι c - y) < γ ^ (m : ℤ) := fun m => by
      have hV : {z : E | Valued.v (z - y) < γ ^ (m : ℤ)} ∈ 𝓝 y :=
        (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by
          change {w : E | Valued.v w < γ ^ (m : ℤ)} ∈ 𝓝 (y - y)
          rw [sub_self]; exact hmk_nhds_E (m : ℤ))
      obtain ⟨_, h1, c, rfl⟩ := mem_closure_iff_nhds.mp (mem_closure_iff_clusterPt.mpr hy) _ hV
      exact ⟨c, h1⟩
    choose c hc using hball
    have hcauchy : CauchySeq c := by
      rw [CauchySeq, cauchy_iff]
      refine ⟨inferInstance, fun U hU => ?_⟩
      obtain ⟨g0, hg0⟩ := (Valued.hasBasis_uniformity K _).mem_iff.mp hU
      have hg_pos : 0 < MonoidWithZeroHom.ValueGroup₀.embedding g0.val := by
        simpa using MonoidWithZeroHom.ValueGroup₀.embedding_strictMono (zero_lt_iff.mpr g0.ne_zero)
      have hne : MonoidWithZeroHom.ValueGroup₀.embedding g0.val ≠ 0 := hg_pos.ne'
      cases hg : MonoidWithZeroHom.ValueGroup₀.embedding g0.val with
      | zero => exact absurd hg hne
      | coe a =>
        let N : ℕ := (-Multiplicative.toAdd a).toNat + 1
        refine ⟨c '' Set.Ici N, Filter.image_mem_map (Filter.Ici_mem_atTop N), ?_⟩
        intro p hp
        obtain ⟨i, hi, hi_eq⟩ := hp.1
        obtain ⟨j, hj, hj_eq⟩ := hp.2
        have hp_eq : p = (c i, c j) := Prod.ext hi_eq.symm hj_eq.symm
        rw [hp_eq]
        exact hg0.2 (by
          change (Valued.v (R := K)).restrict (c j - c i) < g0.val
          rw [Valuation.restrict_lt_iff_lt_embedding, hg]
          have h1 : Valued.v (ι (c j - c i)) ≤ γ ^ (N : ℤ) := by
            rw [map_sub, show ι (c j) - ι (c i) = (ι (c j) - y) - (ι (c i) - y) by ring]
            refine (Valued.v.map_sub _ _).trans (max_le ?_ ?_)
            · exact (hc j).le.trans (zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by exact_mod_cast hj))
            · exact (hc i).le.trans (zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by exact_mod_cast hi))
          have h2 : Valued.v (c j - c i) ≤ WithZero.exp (-(N : ℤ)) :=
            (hval_iff (c j - c i) (-(N : ℤ))).mp (by simpa using h1)
          exact h2.trans_lt (WithZero.exp_lt_exp.mpr (by
            change -(N : ℤ) < Multiplicative.toAdd a; dsimp [N]; omega)))
    obtain ⟨c₀, hc₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨c₀, ?_⟩
    by_contra hne
    have hpos : 0 < Valued.v (ι c₀ - y) :=
      zero_lt_iff.mpr (by rw [ne_eq, Valuation.zero_iff]; exact sub_ne_zero.mpr hne)
    obtain ⟨m, hm⟩ := hpow_lt _ hpos
    have hV : {z : E | Valued.v (z - ι c₀) < γ ^ (m : ℤ)} ∈ 𝓝 (ι c₀) :=
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by
        change {w : E | Valued.v w < γ ^ (m : ℤ)} ∈ 𝓝 (ι c₀ - ι c₀)
        rw [sub_self]; exact hmk_nhds_E (m : ℤ))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hcont.continuousAt.tendsto.comp hc₀).eventually hV)
    let k : ℕ := max N m
    have h1 : Valued.v (ι (c k) - ι c₀) < γ ^ (m : ℤ) := hN k (le_max_left _ _)
    have h2 : Valued.v (ι (c k) - y) < γ ^ (m : ℤ) :=
      (hc k).trans_le (zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by exact_mod_cast le_max_right N m))
    have hlt : Valued.v (ι c₀ - y) < γ ^ (m : ℤ) := by
      rw [show ι c₀ - y = (ι (c k) - y) - (ι (c k) - ι c₀) by ring]
      exact (Valued.v.map_sub _ _).trans_lt (max_lt h2 h1)
    have hlt' : Valued.v (ι c₀ - y) < γ ^ m := by rwa [zpow_natCast] at hlt
    exact hlt'.not_ge hm.le
  have hind : Topology.IsInducing ι := by
    refine ⟨le_antisymm (continuous_iff_le_induced.mp hcont) ?_⟩
    rw [le_iff_nhds]
    intro x
    rw [nhds_induced]
    intro U hU
    have hU0 : (fun y => y + x) ⁻¹' U ∈ 𝓝 (0 : K) :=
      (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using hU)
    obtain ⟨g0, hg0⟩ := Valued.mem_nhds_zero.mp hU0
    have hge : ∃ n : ℤ, ∀ w : K, Valued.v w ≤ WithZero.exp n → w ∈ (fun y => y + x) ⁻¹' U := by
      have hg_pos : 0 < MonoidWithZeroHom.ValueGroup₀.embedding g0.val := by
        simpa using MonoidWithZeroHom.ValueGroup₀.embedding_strictMono (zero_lt_iff.mpr g0.ne_zero)
      have hne : MonoidWithZeroHom.ValueGroup₀.embedding g0.val ≠ 0 := hg_pos.ne'
      cases hg : MonoidWithZeroHom.ValueGroup₀.embedding g0.val with
      | zero => exact absurd hg hne
      | coe a =>
        refine ⟨Multiplicative.toAdd a - 1, fun w hw => hg0 ((Valuation.restrict_lt_iff_lt_embedding _).mpr ?_)⟩
        rw [hg]
        exact hw.trans_lt (WithZero.exp_lt_exp.mpr (by change Multiplicative.toAdd a - 1 < Multiplicative.toAdd a; omega))
    obtain ⟨n, hn⟩ := hge
    let V : Set E := {z | Valued.v (z - ι x) < γ ^ (-n)}
    have hV : V ∈ 𝓝 (ι x) :=
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by
        change {w : E | Valued.v w < γ ^ (-n)} ∈ 𝓝 (ι x - ι x)
        rw [sub_self]; exact hmk_nhds_E (-n))
    refine Filter.mem_of_superset (Filter.mem_comap.mpr ⟨V, hV, Set.Subset.rfl⟩) ?_
    intro y hy
    change Valued.v (ι y - ι x) < γ ^ (-n) at hy
    have hd : Valued.v (ι (y - x)) ≤ γ ^ (-n) := by rw [map_sub]; exact hy.le
    have hmem := hn (y - x) ((hval_iff (y - x) n).mp hd)
    simpa using hmem
  exact ⟨hval_iff, hclosed, hind⟩

/-- Every element of a Galois intermediate field `L / F` is separable over `F`. -/
private lemma isSeparable_of_mem_intermediate {F : Type} [Field F]
    (L : IntermediateField F (AlgebraicClosure F)) [hsep : Algebra.IsSeparable F L]
    {x : AlgebraicClosure F} (hx : x ∈ L) : IsSeparable F x := by
  have hs : IsSeparable F (⟨x, hx⟩ : L) := hsep.isSeparable' ⟨x, hx⟩
  have hm : minpoly F x = minpoly F (⟨x, hx⟩ : L) :=
    minpoly.algHom_eq L.val L.val.injective ⟨x, hx⟩
  change (minpoly F x).Separable
  rw [hm]; exact hs

/-- If `y0` is separable over `F` and fixed by `L.fixingSubgroup`, then `y0 ∈ L`. -/
private lemma mem_of_fixed_by_fixingSubgroup {F : Type} [Field F]
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (y0 : AlgebraicClosure F) (hysep : IsSeparable F y0)
    (hfix : ∀ g ∈ L.fixingSubgroup, g y0 = y0) : y0 ∈ L := by
  let B := AlgebraicClosure F
  haveI : Algebra.IsSeparable F L := IsGalois.to_isSeparable
  let K0 : IntermediateField F B := L ⊔ IntermediateField.adjoin F {y0}
  have hy_int : IsIntegral F y0 := (Algebra.IsAlgebraic.isAlgebraic y0).isIntegral
  haveI : FiniteDimensional F (IntermediateField.adjoin F {y0}) :=
    IntermediateField.adjoin.finiteDimensional hy_int
  haveI : FiniteDimensional F K0 := IntermediateField.finiteDimensional_sup L _
  let E : IntermediateField F B := IntermediateField.normalClosure F K0 B
  haveI : FiniteDimensional F E := inferInstance
  haveI : Normal F E := inferInstance
  have hK0_sep : K0 ≤ separableClosure F B :=
    sup_le (fun a ha => isSeparable_of_mem_intermediate L ha)
      (IntermediateField.adjoin_simple_le_iff.mpr hysep)
  have hE_sep : E ≤ separableClosure F B := by
    have hdef : E = ⨆ f : K0 →ₐ[F] B, f.fieldRange := rfl
    rw [hdef]
    refine iSup_le fun f => ?_
    rintro _ ⟨x, rfl⟩
    change IsSeparable F (f x)
    have hs : IsSeparable F x.val := hK0_sep x.property
    have hm1 : minpoly F x.val = minpoly F x := minpoly.algHom_eq K0.val K0.val.injective x
    have hm2 : minpoly F (f x) = minpoly F x := minpoly.algHom_eq f f.injective x
    unfold IsSeparable at hs ⊢
    rwa [hm2, ← hm1]
  haveI : Algebra.IsSeparable F E := ⟨fun x => by
    have hs : IsSeparable F x.val := hE_sep x.property
    have hm : minpoly F x.val = minpoly F x := minpoly.algHom_eq E.val E.val.injective x
    unfold IsSeparable at hs ⊢
    rwa [← hm]⟩
  haveI : IsGalois F E := ⟨⟩
  have hLE : L ≤ E := le_sup_left.trans (IntermediateField.le_normalClosure K0)
  have hyE : y0 ∈ E := IntermediateField.le_normalClosure K0
    (le_sup_right (a := L) (IntermediateField.subset_adjoin F {y0} (Set.mem_singleton _)))
  let LE : IntermediateField F E := L.comap E.val
  have hmem : (⟨y0, hyE⟩ : E) ∈ IntermediateField.fixedField LE.fixingSubgroup := by
    intro ⟨gE, hgE⟩
    let g : B ≃ₐ[F] B := AlgEquiv.liftNormal gE B
    have hgL : g ∈ L.fixingSubgroup := by
      intro x
      have hxE : x.val ∈ E := hLE x.property
      have h1 : g x.val = (gE ⟨x.val, hxE⟩).val :=
        AlgEquiv.liftNormal_commutes gE B ⟨x.val, hxE⟩
      change g x.val = x.val
      rw [h1]
      exact congrArg Subtype.val (hgE ⟨⟨x.val, hxE⟩, x.property⟩)
    apply Subtype.ext
    have h1 : g y0 = (gE ⟨y0, hyE⟩).val :=
      AlgEquiv.liftNormal_commutes gE B ⟨y0, hyE⟩
    exact h1.symm.trans (hfix g hgL)
  rw [IsGalois.fixedField_fixingSubgroup] at hmem
  exact hmem

/-- Every `K`-linear combination of `eFullEv` lies in the closure `lc`. -/
private lemma span_K_sub_lc {n dFull : ℕ}
    {F : Type} [Field F]
    {K Ev : Type} [Field K] [Field Ev]
    [Valued K (WithZero (Multiplicative ℤ))]
    {Γv : Type} [LinearOrderedCommGroupWithZero Γv] [Valued Ev Γv]
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (inc : AlgebraicClosure F →+* Ev) (ι : K →+* Ev) (eF : F →+* K)
    (hι_eF : ∀ x : F, ι (eF x) = inc (algebraMap F (AlgebraicClosure F) x))
    {γ : Γv} (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1)
    (hι_bd : ∀ x : K, ∀ m : ℤ, Valued.v x ≤ WithZero.exp m → Valued.v (ι x) ≤ γ ^ (-m))
    (hpow_lt : ∀ ε : Γv, 0 < ε → ∃ m : ℕ, γ ^ m < ε)
    (harch : ∀ y : Ev, y ≠ 0 → ∃ m : ℕ, γ ^ m < Valued.v y ∧ Valued.v y < γ ^ (-(m : ℤ)))
    (hdense : ∀ x : K, ∀ m : ℤ, ∃ a : F, Valued.v (x - eF a) ≤ WithZero.exp m)
    (eFull : Fin dFull → Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (heFull_L : ∀ k i j, eFull k i j ∈ L)
    (heFull_fix : ∀ k (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F),
      (Matrix.of fun i j => g (eFull k (σ g⁻¹ i) (σ g⁻¹ j))) = eFull k)
    (c : Fin dFull → K) :
    (∑ k : Fin dFull, ι (c k) • (eFull k).map inc) ∈
      closure {a : Matrix (Fin n) (Fin n) Ev |
        ∃ y : Matrix (Fin n) (Fin n) (AlgebraicClosure F),
          ((∀ i j, IsSeparable F (y i j)) ∧
            ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
              ∀ i j, y (σ g i) (σ g j) = g (y i j)) ∧
          ∀ i j, a i j = inc (y i j)} := by
  classical
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  let eFullEv : Fin dFull → Matrix (Fin n) (Fin n) Ev := fun k => (eFull k).map inc
  let M0 : Matrix (Fin n) (Fin n) Ev := ∑ k, ι (c k) • eFullEv k
  change M0 ∈ _
  rw [mem_closure_iff_nhds]
  intro U hU
  have hCe_ex : ∃ Ce : ℕ, ∀ k i j, Valued.v (eFullEv k i j) ≤ γ ^ (-(Ce : ℤ)) := by
    have h1 : ∀ x : Ev, ∃ N : ℕ, Valued.v x ≤ γ ^ (-(N : ℤ)) := fun x => by
      by_cases hx : x = 0
      · exact ⟨0, by simp [hx]⟩
      · obtain ⟨N, _, hN⟩ := harch x hx; exact ⟨N, hN.le⟩
    choose Nfn hNfn using fun t : Fin dFull × Fin n × Fin n => h1 (eFullEv t.1 t.2.1 t.2.2)
    refine ⟨Finset.univ.sup Nfn, fun k i j => (hNfn (k, i, j)).trans ?_⟩
    exact zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by
      have := Finset.le_sup (f := Nfn) (Finset.mem_univ (k, i, j)); omega)
  obtain ⟨Ce, hCe⟩ := hCe_ex
  have hentry : ∃ ε : Γv, 0 < ε ∧
      {N : Matrix (Fin n) (Fin n) Ev | ∀ i j, Valued.v (N i j - M0 i j) < ε} ⊆ U := by
    have hU' : U ∈ Filter.pi fun i => 𝓝 (M0 i) := by
      have hpi : 𝓝 M0 = Filter.pi fun i => 𝓝 (M0 i) := nhds_pi
      rwa [← hpi]
    obtain ⟨si, _, ti, hti, hsub_i⟩ := Filter.mem_pi.mp hU'
    have hcol : ∀ i : Fin n, ∃ εi : Γv, 0 < εi ∧
        (i ∈ si → {r : Fin n → Ev | ∀ j, Valued.v (r j - M0 i j) < εi} ⊆ ti i) := fun i => by
      by_cases hi : i ∈ si
      · have ht := hti i; rw [nhds_pi] at ht
        obtain ⟨sj, _, tj, htj, hsub_j⟩ := Filter.mem_pi.mp ht
        have heps : ∀ j : Fin n, ∃ εj : Γv, 0 < εj ∧
            (j ∈ sj → {z : Ev | Valued.v (z - M0 i j) < εj} ⊆ tj j) := fun j => by
          by_cases hj : j ∈ sj
          · have h0 : (fun w : Ev => w + M0 i j) ⁻¹' tj j ∈ 𝓝 (0 : Ev) :=
              (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (by
                change tj j ∈ 𝓝 (0 + M0 i j); rw [zero_add]; exact htj j)
            obtain ⟨g0, hg0⟩ := Valued.mem_nhds_zero.mp h0
            exact ⟨MonoidWithZeroHom.ValueGroup₀.embedding g0.val,
              by simpa using MonoidWithZeroHom.ValueGroup₀.embedding_strictMono (zero_lt_iff.mpr g0.ne_zero),
              fun _ z hz => by
                have := hg0 ((Valuation.restrict_lt_iff_lt_embedding _).mpr hz); simpa using this⟩
          · exact ⟨1, one_pos, fun h => absurd h hj⟩
        choose εj hεj_pos hεj_sub using heps
        by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
        · obtain ⟨j0, _, hj0_min⟩ := Finset.exists_min_image Finset.univ εj hne
          exact ⟨εj j0, hεj_pos j0, fun _ r hr => hsub_j fun j hj =>
            hεj_sub j hj ((hr j).trans_le (hj0_min j (Finset.mem_univ j)))⟩
        · exact ⟨1, one_pos, fun _ r _ => hsub_j fun j _ => absurd ⟨j, Finset.mem_univ j⟩ hne⟩
      · exact ⟨1, one_pos, fun h => absurd h hi⟩
    choose εi hεi_pos hεi_sub using hcol
    by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
    · obtain ⟨i0, _, hi0_min⟩ := Finset.exists_min_image Finset.univ εi hne
      exact ⟨εi i0, hεi_pos i0, fun N hN => hsub_i fun i hi =>
        hεi_sub i hi fun j => (hN i j).trans_le (hi0_min i (Finset.mem_univ i))⟩
    · exact ⟨1, one_pos, fun N _ => hsub_i fun i _ => absurd ⟨i, Finset.mem_univ i⟩ hne⟩
  obtain ⟨ε, hε, hε_sub⟩ := hentry
  obtain ⟨m0, hm0⟩ := hpow_lt ε hε
  choose af haf using fun k : Fin dFull => hdense (c k) (-((m0 + Ce + 1 : ℕ) : ℤ))
  let y : Matrix (Fin n) (Fin n) B := ∑ k : Fin dFull, algebraMap F B (af k) • eFull k
  have hy_close : ∀ i j, Valued.v ((y.map inc) i j - M0 i j) < ε := fun i j => by
    have hdiff : (y.map inc) i j - M0 i j =
        ∑ k : Fin dFull, ι (eF (af k) - c k) * eFullEv k i j := by
      change inc (y i j) - (∑ k : Fin dFull, ι (c k) • eFullEv k) i j = _
      have h1 : inc (y i j) = ∑ k : Fin dFull, ι (eF (af k)) * eFullEv k i j := by
        dsimp [y]; rw [Matrix.sum_apply, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        change inc (algebraMap F B (af k) * eFull k i j) = ι (eF (af k)) * inc (eFull k i j)
        rw [map_mul, hι_eF]
      have h2 : (∑ k : Fin dFull, ι (c k) • eFullEv k) i j = ∑ k : Fin dFull, ι (c k) * eFullEv k i j := by
        rw [Matrix.sum_apply]; exact Finset.sum_congr rfl fun k _ => rfl
      rw [h1, h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [map_sub, sub_mul]
    rw [hdiff]
    have hsum_le : ∀ (T : Finset (Fin dFull)) (fn : Fin dFull → Ev),
        (∀ k ∈ T, Valued.v (fn k) < ε) → Valued.v (∑ k ∈ T, fn k) < ε := fun T fn hfn => by
      induction T using Finset.induction_on with
      | empty => simpa using hε
      | insert k T hk ih =>
        rw [Finset.sum_insert hk]
        exact (Valued.v.map_add _ _).trans_lt (max_lt (hfn k (Finset.mem_insert_self k T))
          (ih fun l hl => hfn l (Finset.mem_insert_of_mem hl)))
    refine hsum_le _ _ fun k _ => ?_
    rw [map_mul]
    have hbd1 : Valued.v (ι (eF (af k) - c k)) ≤ γ ^ ((m0 + Ce + 1 : ℕ) : ℤ) := by
      have := hι_bd (eF (af k) - c k) (-((m0 + Ce + 1 : ℕ) : ℤ)) (by
        rw [show eF (af k) - c k = -(c k - eF (af k)) by ring, Valued.v.map_neg]
        exact haf k)
      simpa using this
    calc Valued.v (ι (eF (af k) - c k)) * Valued.v (eFullEv k i j)
        ≤ γ ^ ((m0 + Ce + 1 : ℕ) : ℤ) * γ ^ (-(Ce : ℤ)) := mul_le_mul' hbd1 (hCe k i j)
      _ = γ ^ ((m0 + 1 : ℕ) : ℤ) := by rw [← zpow_add₀ hγ_pos.ne']; congr 1; omega
      _ ≤ γ ^ m0 := by
          rw [zpow_natCast]
          exact pow_le_pow_right_of_le_one' hγ_lt1.le (Nat.le_succ m0)
      _ < ε := hm0
  have hy_sep : ∀ i j, IsSeparable F (y i j) := fun i j => by
    haveI : Algebra.IsSeparable F L := IsGalois.to_isSeparable
    have hm : y i j ∈ L := by
      have hmem_fn : ∀ (T : Finset (Fin dFull)), (∑ k ∈ T, algebraMap F B (af k) * eFull k i j) ∈ L := fun T => by
        induction T using Finset.induction_on with
        | empty => simpa using L.zero_mem
        | insert k T hk ih =>
          rw [Finset.sum_insert hk]
          exact L.add_mem (L.mul_mem (L.algebraMap_mem (af k)) (heFull_L k i j)) ih
      have hyij : y i j = ∑ k : Fin dFull, algebraMap F B (af k) * eFull k i j := by
        dsimp [y]; rw [Matrix.sum_apply]; exact Finset.sum_congr rfl fun _ _ => rfl
      rw [hyij]; exact hmem_fn Finset.univ
    exact isSeparable_of_mem_intermediate L hm
  have hy_fix : ∀ g : Γ, ∀ i j, y (σ g i) (σ g j) = g (y i j) := fun g i j => by
    have hmat_fix : (Matrix.of fun a b => g (y (σ g⁻¹ a) (σ g⁻¹ b))) = y := by
      ext a b
      change g (y (σ g⁻¹ a) (σ g⁻¹ b)) = y a b
      have hlhs : y (σ g⁻¹ a) (σ g⁻¹ b) =
          ∑ k : Fin dFull, algebraMap F B (af k) * eFull k (σ g⁻¹ a) (σ g⁻¹ b) := by
        dsimp [y]; rw [Matrix.sum_apply]; exact Finset.sum_congr rfl fun _ _ => rfl
      have hrhs : y a b =
          ∑ k : Fin dFull, algebraMap F B (af k) * eFull k a b := by
        dsimp [y]; rw [Matrix.sum_apply]; exact Finset.sum_congr rfl fun _ _ => rfl
      rw [hlhs, hrhs, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, g.commutes]
      have hk := congrFun (congrFun (heFull_fix k g) a) b
      change g (eFull k (σ g⁻¹ a) (σ g⁻¹ b)) = eFull k a b at hk
      rw [hk]
    have hval := congrFun (congrFun hmat_fix (σ g i)) (σ g j)
    have hi : σ g⁻¹ (σ g i) = i := by
      change (σ g⁻¹ * σ g) i = i; rw [← map_mul, inv_mul_cancel, map_one]; rfl
    have hj : σ g⁻¹ (σ g j) = j := by
      change (σ g⁻¹ * σ g) j = j; rw [← map_mul, inv_mul_cancel, map_one]; rfl
    change g (y (σ g⁻¹ (σ g i)) (σ g⁻¹ (σ g j))) = y (σ g i) (σ g j) at hval
    rw [hi, hj] at hval
    exact hval.symm
  exact ⟨y.map inc, hε_sub hy_close, ⟨y, ⟨hy_sep, hy_fix⟩, fun _ _ => rfl⟩⟩

/-- Characterization of `loc v` via the full `tw`-invariant `L`-basis `eFull`:
`M ∈ loc v ↔ ∃ c : Fin dFull → K, M = ∑ k, ι (c k) • eFullEv k`. -/
lemma loc_eq_K_span {p n dFull : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F]
    {K Ev : Type} [Field K] [Field Ev]
    [Valued K (WithZero (Multiplicative ℤ))] [CompleteSpace K]
    {Γv : Type} [LinearOrderedCommGroupWithZero Γv] [Valued Ev Γv]
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hσ_fix : ∀ g ∈ L.fixingSubgroup, σ g = 1)
    (inc : AlgebraicClosure F →+* Ev) (ι : K →+* Ev) (eF : F →+* K)
    (hι_eF : ∀ x : F, ι (eF x) = inc (algebraMap F (AlgebraicClosure F) x))
    {γ : Γv} (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1)
    (hι_bd : ∀ x : K, ∀ m : ℤ, Valued.v x ≤ WithZero.exp m → Valued.v (ι x) ≤ γ ^ (-m))
    (hpow_lt : ∀ ε : Γv, 0 < ε → ∃ m : ℕ, γ ^ m < ε)
    (harch : ∀ y : Ev, y ≠ 0 → ∃ m : ℕ, γ ^ m < Valued.v y ∧ Valued.v y < γ ^ (-(m : ℤ)))
    (π : Kˣ) (hπ_v : Valued.v π.val = WithZero.exp (-1 : ℤ))
    (hπ_ι : Valued.v (ι π.val) = γ)
    (hdense : ∀ x : K, ∀ m : ℤ, ∃ a : F, Valued.v (x - eF a) ≤ WithZero.exp m)
    (eFull : Fin dFull → Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (heFull_L : ∀ k i j, eFull k i j ∈ L)
    (heFull_sep : ∀ k i j, IsSeparable F (eFull k i j))
    (heFull_fix : ∀ k (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F),
      (Matrix.of fun i j => g (eFull k (σ g⁻¹ i) (σ g⁻¹ j))) = eFull k)
    (heFull_li : LinearIndependent L (fun k i j => (⟨eFull k i j, heFull_L k i j⟩ : L)))
    (heFull_span : Submodule.span L (Set.range (fun k i j => (⟨eFull k i j, heFull_L k i j⟩ : L))) = ⊤) :
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let eFullEv : Fin dFull → Matrix (Fin n) (Fin n) Ev := fun k => (eFull k).map inc
    let lc : Set (Matrix (Fin n) (Fin n) Ev) :=
      closure {a | ∃ y : Matrix (Fin n) (Fin n) B,
        ((∀ i j, IsSeparable F (y i j)) ∧ ∀ g : Γ, ∀ i j, y (σ g i) (σ g j) = g (y i j)) ∧
        ∀ i j, a i j = inc (y i j)}
    ∃ (coeffEv : Fin dFull → Matrix (Fin n) (Fin n) Ev),
      (∀ k l, ∑ i : Fin n, ∑ j : Fin n, coeffEv k i j * eFullEv l i j = if l = k then 1 else 0) ∧
      (∀ M : Matrix (Fin n) (Fin n) Ev,
        M ∈ lc ↔ ∃ c : Fin dFull → K, M = ∑ k : Fin dFull, ι (c k) • eFullEv k) ∧
      (∀ (c : Fin dFull → K) (k : Fin dFull),
        ∑ i : Fin n, ∑ j : Fin n, coeffEv k i j * (∑ l, ι (c l) • eFullEv l) i j = ι (c k)) ∧
      (∀ M : Matrix (Fin n) (Fin n) Ev, M ∈ lc →
        ∀ k, ∃ ck : K, ∑ i : Fin n, ∑ j : Fin n, coeffEv k i j * M i j = ι ck) := by
  classical
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  let eFullL : Fin dFull → Matrix (Fin n) (Fin n) L := fun k i j => ⟨eFull k i j, heFull_L k i j⟩
  let eFullEv : Fin dFull → Matrix (Fin n) (Fin n) Ev := fun k => (eFull k).map inc
  let lc : Set (Matrix (Fin n) (Fin n) Ev) :=
    closure {a | ∃ y : Matrix (Fin n) (Fin n) B,
      ((∀ i j, IsSeparable F (y i j)) ∧ ∀ g : Γ, ∀ i j, y (σ g i) (σ g j) = g (y i j)) ∧
      ∀ i j, a i j = inc (y i j)}
  -- Build dual basis coeffL over L
  let bL : Module.Basis (Fin dFull) L (Matrix (Fin n) (Fin n) L) :=
    Module.Basis.mk heFull_li (le_of_eq heFull_span.symm)
  let coeffL : Fin dFull → Matrix (Fin n) (Fin n) L := fun k i j =>
    bL.coord k (Matrix.single i j (1 : L))
  let coeffEv : Fin dFull → Matrix (Fin n) (Fin n) Ev := fun k i j =>
    inc (coeffL k i j).val
  have hdual_L : ∀ k l, ∑ i : Fin n, ∑ j : Fin n, coeffL k i j * eFullL l i j = if l = k then 1 else 0 := by
    intro k l
    have hM : eFullL l = ∑ i : Fin n, ∑ j : Fin n, eFullL l i j • Matrix.single i j (1 : L) := by
      ext i j
      rw [Matrix.sum_apply, Finset.sum_eq_single i]
      · rw [Matrix.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [hj']
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro i' _ hi'
        rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun j' _ => by simp [hi']
      · intro h; exact absurd (Finset.mem_univ i) h
    have h1 : bL.coord k (eFullL l) = if l = k then 1 else 0 := by
      have hb : bL l = eFullL l := Module.Basis.mk_apply heFull_li _ l
      rw [← hb, Module.Basis.coord_apply, bL.repr_self, Finsupp.single_apply]
    conv_rhs => rw [← h1, hM, map_sum]
    simp_rw [map_sum, map_smul, smul_eq_mul, mul_comm (eFullL l _ _)]
    rfl
  have hdual_Ev : ∀ k l, ∑ i : Fin n, ∑ j : Fin n, coeffEv k i j * eFullEv l i j = if l = k then 1 else 0 := by
    intro k l
    have := congrArg (fun x : L => inc x.val) (hdual_L k l)
    simpa [coeffEv, eFullEv, eFullL, map_sum, map_mul, apply_ite] using this
  have hcoord_sum : ∀ (c : Fin dFull → K) (k : Fin dFull),
      ∑ i : Fin n, ∑ j : Fin n, coeffEv k i j * (∑ l, ι (c l) • eFullEv l) i j = ι (c k) := by
    intro c k
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin dFull, coeffEv k i j * (ι (c l) * eFullEv l i j)
        = ∑ i : Fin n, ∑ l : Fin dFull, ∑ j : Fin n, coeffEv k i j * (ι (c l) * eFullEv l i j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ l : Fin dFull, ∑ i : Fin n, ∑ j : Fin n, coeffEv k i j * (ι (c l) * eFullEv l i j) :=
          Finset.sum_comm
      _ = ∑ l : Fin dFull, ι (c l) * (∑ i : Fin n, ∑ j : Fin n, coeffEv k i j * eFullEv l i j) :=
          Finset.sum_congr rfl fun _ _ => by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ι (c k) := by simp_rw [hdual_Ev k]; simp
  have hreconstruct_Ev : ∀ M : Matrix (Fin n) (Fin n) Ev,
      M = ∑ k : Fin dFull, (∑ i : Fin n, ∑ j : Fin n, coeffEv k i j * M i j) • eFullEv k := by
    intro M
    have hE_eq : ∀ a b : Fin n, Matrix.single a b (1 : Ev) =
        ∑ k : Fin dFull, coeffEv k a b • eFullEv k := fun a b => by
      have h1 : Matrix.single a b (1 : L) = ∑ k : Fin dFull, coeffL k a b • eFullL k := by
        have hrepr := (bL.linearCombination_repr (Matrix.single a b (1 : L))).symm
        rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hrepr
        exact hrepr.trans (Finset.sum_congr rfl fun k _ => by
          have hb : bL k = eFullL k := Module.Basis.mk_apply heFull_li _ k
          rw [hb]; rfl)
      ext i j
      have h2 := congrArg (fun x : L => inc x.val) (congrFun (congrFun h1 i) j)
      change inc ((Matrix.single a b (1 : L) i j).val) =
        inc ((∑ k : Fin dFull, coeffL k a b • eFullL k) i j).val at h2
      rw [Matrix.sum_apply] at h2
      have hlhs : inc ((Matrix.single a b (1 : L) i j).val) = Matrix.single a b (1 : Ev) i j := by
        by_cases h : a = i ∧ b = j <;> simp [h]
      rw [hlhs] at h2
      rw [h2, Matrix.sum_apply]
      have hsum_val : (∑ k : Fin dFull, coeffL k a b • eFullL k i j).val =
          ∑ k : Fin dFull, (coeffL k a b).val * (eFullL k i j).val := by
        change L.val (∑ k, coeffL k a b * eFullL k i j) = _
        simp [map_sum, map_mul]
      change inc (∑ k : Fin dFull, coeffL k a b • eFullL k i j).val = _
      rw [hsum_val, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul]; rfl
    have hM : M = ∑ a : Fin n, ∑ b : Fin n, M a b • Matrix.single a b (1 : Ev) := by
      ext i j
      rw [Matrix.sum_apply, Finset.sum_eq_single i]
      · rw [Matrix.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [hj']
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro i' _ hi'
        rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun j' _ => by simp [hi']
      · intro h; exact absurd (Finset.mem_univ i) h
    conv_lhs => rw [hM]
    simp_rw [hE_eq, Finset.smul_sum, smul_smul]
    calc ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin dFull, (M a b * coeffEv k a b) • eFullEv k
        = ∑ a : Fin n, ∑ k : Fin dFull, ∑ b : Fin n, (M a b * coeffEv k a b) • eFullEv k :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k : Fin dFull, ∑ a : Fin n, ∑ b : Fin n, (M a b * coeffEv k a b) • eFullEv k :=
          Finset.sum_comm
      _ = ∑ k : Fin dFull, (∑ a : Fin n, ∑ b : Fin n, coeffEv k a b * M a b) • eFullEv k :=
          Finset.sum_congr rfl fun k _ => by
            simp_rw [Finset.sum_smul, mul_comm (M _ _)]
  -- Show any desc matrix y ∈ M_n(B) lies in span_F eFull
  have hdesc_span : ∀ y : Matrix (Fin n) (Fin n) B,
      ((∀ i j, IsSeparable F (y i j)) ∧ ∀ g : Γ, ∀ i j, y (σ g i) (σ g j) = g (y i j)) →
      ∃ a : Fin dFull → F, y = ∑ k : Fin dFull, algebraMap F B (a k) • eFull k := by
    rintro y ⟨hysep, hfix⟩
    have hyL : ∀ i j, y i j ∈ L := fun i j =>
      mem_of_fixed_by_fixingSubgroup L (y i j) (hysep i j) fun g hg => by
        have h := hfix g i j
        rw [hσ_fix g hg] at h
        exact h.symm
    let yL : Matrix (Fin n) (Fin n) L := fun i j => ⟨y i j, hyL i j⟩
    let cL : Fin dFull → L := fun k => bL.repr yL k
    have hy_eq : yL = ∑ k : Fin dFull, cL k • eFullL k := by
      have hrepr := (bL.linearCombination_repr yL).symm
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hrepr
      exact hrepr.trans (Finset.sum_congr rfl fun k _ => by
        have hb : bL k = eFullL k := Module.Basis.mk_apply heFull_li _ k
        rw [hb])
    have hcF : ∀ k : Fin dFull, ∃ a : F, algebraMap F L a = cL k := fun k => by
      have hmem : cL k ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[F] L)) := by
        intro ⟨gL, _⟩
        let g : Γ := AlgEquiv.liftNormal gL B
        have hg_y : (Matrix.of fun i j => g (y (σ g⁻¹ i) (σ g⁻¹ j))) = y := by
          ext i j
          have h := hfix g (σ g⁻¹ i) (σ g⁻¹ j)
          have hi : σ g (σ g⁻¹ i) = i := by
            change (σ g * σ g⁻¹) i = i; rw [← map_mul, mul_inv_cancel, map_one]; rfl
          have hj : σ g (σ g⁻¹ j) = j := by
            change (σ g * σ g⁻¹) j = j; rw [← map_mul, mul_inv_cancel, map_one]; rfl
          rw [hi, hj] at h; exact h.symm
        have hsum : y = ∑ l : Fin dFull, g (cL l).val • eFull l := by
          calc y = Matrix.of fun i j => g (y (σ g⁻¹ i) (σ g⁻¹ j)) := hg_y.symm
            _ = ∑ l : Fin dFull, g (cL l).val • (Matrix.of fun i j => g (eFull l (σ g⁻¹ i) (σ g⁻¹ j))) := by
                ext i j
                have h := congrArg (fun M : Matrix (Fin n) (Fin n) L => g (M (σ g⁻¹ i) (σ g⁻¹ j)).val) hy_eq
                change g (yL (σ g⁻¹ i) (σ g⁻¹ j)).val = _
                rw [show (yL (σ g⁻¹ i) (σ g⁻¹ j)).val = (∑ l, cL l • eFullL l (σ g⁻¹ i) (σ g⁻¹ j)).val from
                  congrArg Subtype.val (by simpa [Matrix.sum_apply] using congrFun (congrFun hy_eq (σ g⁻¹ i)) (σ g⁻¹ j))]
                have hval_sum : (∑ l : Fin dFull, cL l • eFullL l (σ g⁻¹ i) (σ g⁻¹ j)).val =
                    ∑ l : Fin dFull, (cL l).val * (eFullL l (σ g⁻¹ i) (σ g⁻¹ j)).val := by
                  change L.val (∑ l, cL l * eFullL l (σ g⁻¹ i) (σ g⁻¹ j)) = _
                  simp [map_sum, map_mul]
                rw [hval_sum, map_sum, Matrix.sum_apply]
                exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; rfl
            _ = ∑ l : Fin dFull, g (cL l).val • eFull l :=
                Finset.sum_congr rfl fun l _ => by rw [heFull_fix l g]
        have h1 : ∀ l, cL l = gL (cL l) := fun l => by
          have : ∑ r : Fin dFull, (cL r - gL (cL r)) • eFullL r = 0 := by
            ext i j
            have hb := congrFun (congrFun hsum i) j
            have hge : ∀ r, (gL (cL r)).val = g (cL r).val := fun r =>
              (AlgEquiv.liftNormal_commutes gL B (cL r)).symm
            have hL1 : ∑ r, cL r * eFullL r i j = yL i j := by
              have := congrFun (congrFun hy_eq i) j; simpa [Matrix.sum_apply] using this.symm
            have hL2 : ∑ r, gL (cL r) * eFullL r i j = yL i j := by
              apply Subtype.ext
              have hval_sum : (∑ r : Fin dFull, gL (cL r) * eFullL r i j).val =
                  ∑ r : Fin dFull, (gL (cL r)).val * (eFullL r i j).val := by
                change L.val (∑ r, gL (cL r) * eFullL r i j) = _
                simp [map_sum, map_mul]
              rw [hval_sum]
              simpa [Matrix.sum_apply, hge] using hb.symm
            have h0 : (∑ r, (cL r - gL (cL r)) • eFullL r) i j = (0 : L) := by
              simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
                Finset.sum_sub_distrib, hL1, hL2, sub_self]
            exact congrArg Subtype.val h0
          exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp heFull_li _ this l)
        exact (h1 k).symm
      rw [IsGalois.fixedField_top] at hmem
      exact hmem
    choose a ha using hcF
    refine ⟨a, ?_⟩
    ext i j
    have hval := congrArg Subtype.val (congrFun (congrFun hy_eq i) j)
    rw [Matrix.sum_apply] at hval
    have hval_sum : (∑ k : Fin dFull, (cL k • eFullL k) i j).val =
        ∑ k : Fin dFull, (cL k).val * (eFullL k i j).val := by
      change L.val (∑ k, cL k * eFullL k i j) = _
      simp [map_sum, map_mul]
    rw [hval_sum] at hval
    rw [Matrix.sum_apply]
    exact hval.trans (Finset.sum_congr rfl fun k _ => by rw [← ha k]; rfl)
  -- Use closedness of range ι
  obtain ⟨_, hclosed_ι, _⟩ := isClosedEmbedding_of_ord_map ι hγ_pos hγ_lt1 hι_bd hpow_lt π hπ_v hπ_ι
  let S_K : Set (Matrix (Fin n) (Fin n) Ev) :=
    {M | ∃ c : Fin dFull → K, M = ∑ k : Fin dFull, ι (c k) • eFullEv k}
  have hS_K_closed : IsClosed S_K := by
    have heq : S_K = ⋂ k : Fin dFull,
        (fun M : Matrix (Fin n) (Fin n) Ev => ∑ i : Fin n, ∑ j : Fin n, coeffEv k i j * M i j) ⁻¹'
          Set.range ι := by
      ext M; constructor
      · rintro ⟨c, rfl⟩
        simp only [Set.mem_iInter, Set.mem_preimage]
        intro k; rw [hcoord_sum c k]; exact ⟨c k, rfl⟩
      · intro hM
        simp only [Set.mem_iInter, Set.mem_preimage] at hM
        choose c hc using hM
        refine ⟨c, ?_⟩
        conv_lhs => rw [hreconstruct_Ev M]
        exact Finset.sum_congr rfl fun k _ => by rw [hc k]
    rw [heq]
    have hcont_sum : ∀ (T : Finset (Fin n)) (fn : Fin n → Matrix (Fin n) (Fin n) Ev → Ev),
        (∀ x ∈ T, Continuous (fn x)) → Continuous (fun z => ∑ x ∈ T, fn x z) := fun T fn hfn => by
      induction T using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a T ha ih =>
        have hstep := (hfn a (Finset.mem_insert_self a T)).add (ih fun x hx => hfn x (Finset.mem_insert_of_mem hx))
        exact hstep.congr fun z => (Finset.sum_insert ha (f := fun x => fn x z)).symm
    exact isClosed_iInter fun k => hclosed_ι.preimage
      (hcont_sum Finset.univ
        (fun i M => ∑ j : Fin n, coeffEv k i j * M i j) fun i _ =>
        hcont_sum Finset.univ
          (fun j M => coeffEv k i j * M i j) fun j _ =>
          continuous_const.mul ((continuous_apply j).comp (continuous_apply i)))
  have hlc_sub : lc ⊆ S_K := closure_minimal (by
    rintro a ⟨y, hdesc, hay⟩
    obtain ⟨af, hy_eq⟩ := hdesc_span y hdesc
    refine ⟨fun k => eF (af k), ?_⟩
    ext i j; rw [hay i j, hy_eq]
    rw [Matrix.sum_apply, Matrix.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change inc (algebraMap F B (af k) * eFull k i j) = ι (eF (af k)) * inc (eFull k i j)
    rw [map_mul, hι_eF]
    ) hS_K_closed
  have hS_K_sub : S_K ⊆ lc := by
    rintro M ⟨c, rfl⟩
    exact span_K_sub_lc L σ inc ι eF hι_eF hγ_pos hγ_lt1 hι_bd hpow_lt harch hdense eFull
      heFull_L heFull_fix c
  refine ⟨coeffEv, hdual_Ev, fun M => ⟨fun h => hlc_sub h, fun h => hS_K_sub h⟩, hcoord_sum,
    fun M hM k => ?_⟩
  obtain ⟨c, rfl⟩ := hlc_sub hM
  exact ⟨c k, hcoord_sum c k⟩

end
end V4LRU.LocalAlgebra
