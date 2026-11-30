import New.Derivatives.Divisibility.CartierUnmarkedTorsion
import New.Derivatives.Vacuum.MarkedGenericFibre
import Lib.Shimura.HeckeTower.Model
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.CM.Colmez.FaltingsHeightReindex
import Lib.CM.UnitTangentSpecialization

/-! # The unmarked ideal-torsion on the closed fibre of the marked CM torus -/

noncomputable section

open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical MonoidalCategory

namespace ERH.CMCartierParameters

/-- Local helper: every pointed étale chart yields integral tangent-action matrices compatibly with
base change (same proof as `exists_isLieChart`, without modifying `TangentCoordinates.lean`). -/
private lemma exists_lieMatrices_of_isEtaleChart {S : Scheme.{0}} {O : Type} [Ring O]
    {A : Over S} [AddObj A] [ModuleObj O A] {B : CommRingCat} [IsLocalRing B]
    {V : A.left.Opens} {g : ℕ} {z : Fin g → Γ(A.left, V)}
    (hz : IsEtaleChart A.hom V z) (s : Spec B ⟶ S)
    (hzero : LandsIn (0 : Over.mk s ⟶ A).left V) :
    ∃ m : O → Matrix (Fin g) (Fin g) B,
      ∀ {C : CommRingCat} {t : Spec C ⟶ S} {φ : B ⟶ C}, Spec.map φ ≫ s = t →
      IsLieChart A t V z fun a : O ↦ (m a).map φ := by
  open TrivSqZeroExt Spec Matrix AddMonObj in
  have h_in {C : CommRingCat} {φ : B ⟶ C} : LandsIn (0 : Over.mk (map φ ≫ s) ⟶ A).left V :=
    hzero.comp _
  have h_univ_point (c : Fin g → Fin g ⊕ Fin g) :
      ∃ Y : Over.mk (map (ofHom (inlHom B (Fin g ⊕ Fin g → B))) ≫ s) ⟶ A,
        IsInfinitesimal (ofHom (fstHom B B (Fin g ⊕ Fin g → B)).toRingHom) Y ∧
          tangentCoords z Y = inr ∘ (Pi.single · 1) ∘ c :=
    (hz.existsUnique_tangentCoords_eq h_in isSqZeroExt_fstHom _ (by simp)).exists
  choose Y hY hY_coords using h_univ_point
  let b (c : O) : Fin g → Fin g ⊕ Fin g → B := snd ∘ tangentCoords z (c • (Y .inl + Y .inr))
  have h_coords_smul_add (c : O) {C C' : CommRingCat} {φ : B ⟶ C} {ψ : C ⟶ C'} [hψ : IsSqZeroExt ψ]
      {y y' : Over.mk (map φ ≫ s) ⟶ A} (hy : IsInfinitesimal ψ y) (hy' : IsInfinitesimal ψ y') :
      tangentCoords z (c • (y + y')) =
        fun k ↦ φ ∘ b c k ⬝ᵥ (tangentCoords z y ⊕ᵥ tangentCoords z y') := by
    let L : Fin g ⊕ Fin g → C := tangentCoords z y ⊕ᵥ tangentCoords z y'
    have h_univ : IsInfinitesimal (ofHom (fstHom B B _).toRingHom) (c • (Y .inl + Y .inr)) :=
      IsInfinitesimal.smul (by rw [IsInfinitesimal, comp_add, hY, hY, _root_.add_zero]) c
    have h_ker (v : Fin g ⊕ Fin g → C) : ψ (v ⬝ᵥ L) = 0 := by
      simp [L, dotProduct, IsEtaleChart.map_tangentCoords_eq_zero (z := z) h_in hy,
        IsEtaleChart.map_tangentCoords_eq_zero (z := z) h_in hy']
    algebraize [φ.hom]
    have h_mul_eq_zero (v v' : Fin g ⊕ Fin g → B) :
        Fintype.linearCombination B L v * Fintype.linearCombination B L v' = 0 :=
      hψ.mul_eq_zero (h_ker (φ ∘ v)) (h_ker (φ ∘ v'))
    let q : Over.mk (map φ ≫ s) ⟶ Over.mk (map (ofHom (inlHom B (Fin g ⊕ Fin g → B))) ≫ s) :=
      (Over.map s).map
        (specOver.map (liftEquivOfComm ⟨Fintype.linearCombination B L, h_mul_eq_zero⟩))
    have h_pull (c : Fin g → Fin g ⊕ Fin g) {x : Over.mk (map φ ≫ s) ⟶ A} (hx : IsInfinitesimal ψ x)
        (hL : tangentCoords z x = L ∘ c) : q ≫ Y c = x := by
      refine (hz.existsUnique_tangentCoords_eq h_in hψ (tangentCoords z x)
          (IsEtaleChart.map_tangentCoords_eq_zero (z := z) h_in hx)).unique
        ⟨(hY c).precomp q rfl (φ ≫ ψ) ?_, ?_⟩ ⟨hx, rfl⟩
      · exact hom_ext (RingHom.ext fun _ ↦ (map_add _ _ _).trans (add_eq_left.2 (h_ker _)))
      · simp [IsEtaleChart.tangentCoords_comp (z := z) h_in (hY c) q rfl, hY_coords, hL, funext_iff]
    have h_fst : ∀ k : Fin g, (tangentCoords z (c • Y .inl + c • Y .inr) k).fst = 0 := by
      simpa using IsEtaleChart.map_tangentCoords_eq_zero (z := z) h_in h_univ
    simpa [b, h_pull .inl hy rfl, h_pull .inr hy' rfl, lift, h_fst, funext_iff, comp_add] using!
      IsEtaleChart.tangentCoords_comp (z := z) h_in h_univ q rfl
  refine ⟨toCols₁ ∘ b, fun {C t φ} ht ↦ IsLieChart.of_isEtaleChart hz ?_ ?_ ?_⟩
  · intro C₁ φ₁ t₁ ht₁
    obtain rfl : map (φ ≫ φ₁) ≫ s = t₁ := by rw [map_comp_assoc, ht, ht₁]
    exact h_in
  · intro C₁ φ₁ t₁ ht₁ D ψ _ y hy a
    obtain rfl : map (φ ≫ φ₁) ≫ s = t₁ := by rw [map_comp_assoc, ht, ht₁]
    simpa [dotProduct] using! h_coords_smul_add a hy (comp_zero _)
  · intro C₁ φ₁ t₁ ht₁ D ψ _ y x hy hx
    obtain rfl : map (φ ≫ φ₁) ≫ s = t₁ := by rw [map_comp_assoc, ht, ht₁]
    have h_split : tangentCoords z ((1 : O) • (y + x)) =
        tangentCoords z ((1 : O) • (y + 0)) + tangentCoords z ((1 : O) • (0 + x)) := by
      simp only [h_coords_smul_add 1 hy hx, h_coords_smul_add 1 hy (comp_zero _),
        h_coords_smul_add 1 (comp_zero _) hx]
      simp [funext_iff, dotProduct]
    simpa using h_split

/-- Local helper: derivative intertwiner between a complex uniformisation and a Lie chart
(same proof as `Uniformisation.hasSignature_iff`, without modifying `HolomorphicFamilies.lean`). -/
private lemma exists_lieChart_intertwiner_local {S : Scheme.{0}} {V : Type} [FinComplexSpace V]
    {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] (u : Uniformisation A V)
    {O : Type} {d : ℕ} [Ring O] [ModuleObj O A]
    {F : O → V →L[ℂ] V} (hF : ∀ (a : O) (w : V), u.expMap (F a w) = a • u.expMap w) {𝒜 : Over S}
    [AddObj 𝒜] [ModuleObj O 𝒜] {s : Spec (CommRingCat.of ℂ) ⟶ S} {U : 𝒜.left.Opens}
    {z : Fin d → Γ(𝒜.left, U)} {m : O → Matrix (Fin d) (Fin d) ℂ}
    {p : (Over.map s).obj A ⟶ 𝒜} (h_lieChart : IsLieChart (ι := Fin d) 𝒜 s U z m)
    (h_bc : IsGroupBaseChange (R := O) s p) (hd : Module.finrank ℂ V = d) :
    ∃ D : V ≃ₗ[ℂ] Fin d → ℂ, ∀ a v, D (F a v) = Matrix.mulVec (m a) (D v) := by
  open TrivSqZeroExt Matrix Over AddMonObj PointFn in
  obtain ⟨h_hol₀, -⟩ := u.immersive 0
  obtain ⟨h_etale, h_chart⟩ := h_lieChart
  have h_jets : ∀ v : V, ∃ τ : Spec (CommRingCat.of (TrivSqZeroExt ℂ ℂ)) ⟶ A.left,
      IsJet (M := ℂ) (atGeneric u.expMap) 0 (.applyₗ v) τ :=
    fun v ↦ h_hol₀.exists_isJet (M := ℂ) (.applyₗ v)
  choose τ₀ jet using h_jets
  have τ₀_over (v : V) : τ₀ v ≫ A.hom = (specOver ℂ (TrivSqZeroExt ℂ ℂ)).hom := by
    simpa using (jet v).comp_base_eq fun w ↦ (u.expMap w).w
  let τ (v : V) : specOver ℂ (TrivSqZeroExt ℂ ℂ) ⟶ A := homMk (τ₀ v) (τ₀_over v)
  have zero_p : (AddMonObj.zero (X := A)).left ≫ p.left = s ≫ (AddMonObj.zero (X := 𝒜)).left := by
    have h_comp_zero := h_bc.pullSection_comp 0
    rw [map_zero] at h_comp_zero
    simpa [Hom.zero_def] using h_comp_zero
  have zero_mem : LandsIn (s ≫ (AddMonObj.zero (X := 𝒜)).left) U := by
    simpa [Hom.zero_def] using (h_chart (Spec.map_id _ =≫ s)).left
  have h_infinitesimal (v : V) :
      IsInfinitesimal (ofHom (fstHom ℂ ℂ ℂ).toRingHom) (h_bc.pointEquiv (τ v)) := by
    refine OverMorphism.ext (((jet v).fst_comp =≫ _).trans ?_)
    simp [zero_p, Hom.zero_def, ← Spec.map_comp_assoc, ← ofHom_comp]
  let D₀ : V →ₗ[ℂ] Fin d → ℂ := LinearMap.pi fun j ↦
    (fderiv ℂ (fun w ↦ PointFn.ofSection (z j) _ (atGeneric u.expMap w ≫ p.left)) 0).toLinearMap
  have dv_eq (v : V) : tangentCoords z (h_bc.pointEquiv (τ v)) = inr ∘ D₀ v := by
    simp [isRegularOn_ofSection _ _, tangentCoords, τ, zero_p, D₀, (jet v).comp_hom _ U,
      IsGroupBaseChange.pointEquiv, zero_mem, funext_iff, Hom.zero_def, algebraMap_eq_inl]
  have D₀_inj : Function.Injective D₀ := by
    obtain ⟨-, h_imm_p⟩ := u.isHolomorphicImmersionAt_of_isPullback h_bc.isPullback 0
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ h_imm_p v ?_
    have h_coords_zero : tangentCoords z (h_bc.pointEquiv (τ v)) = 0 := by simp [dv_eq, hv]
    have τ_zero : h_bc.pointEquiv (τ v) = 0 :=
      h_etale.eq_zero_of_tangentCoords_eq_zero (h_chart rfl).left (h_infinitesimal v) h_coords_zero
    have const : τ₀ v ≫ p.left =
        specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ atGeneric u.expMap 0 ≫ p.left := by
      refine (congrArg CommaMorphism.left τ_zero).trans ?_
      simp [zero_p, Hom.zero_def]
    have h_jet_p : IsJet (M := ℂ) (atGeneric u.expMap · ≫ p.left) 0 (.applyₗ v) (τ₀ v ≫ p.left) :=
      (jet v).comp_hom p.left
    rwa [const] at h_jet_p
  let D : V ≃ₗ[ℂ] Fin d → ℂ := D₀.linearEquivOfInjective D₀_inj (by simpa using hd)
  have τ_F (a : O) (v : V) : τ (F a v) = a • τ v := by
    have h_jet_F :
        IsJet (M := ℂ) (atGeneric u.expMap) (F a 0) (.applyₗ (F a v)) (τ₀ (F a v)) := by
      simpa using jet (F a v)
    have chain : IsJet (fun w ↦ atGeneric u.expMap (F a w)) 0 (.applyₗ v) (τ₀ (F a v)) :=
      (isJet_comp_iff (F a).hasFDerivAt (u.immersive (F a 0)).1).mpr h_jet_F
    refine OverMorphism.ext (chain.unique ?_)
    simpa [hF, ← comp_left] using (jet v).comp_hom (τ := (τ v).left) (a • 𝟙 A).left
  have D_F (a : O) (v : V) : D (F a v) = m a *ᵥ D v := by
    obtain ⟨h_act, -⟩ := (h_chart rfl).right (h_infinitesimal v)
    have hD_apply (w : V) : D w = D₀ w := rfl
    simpa [dv_eq, mulVec_eq_sum, snd_sum, ← map_smul, ← τ_F, funext_iff, hD_apply,
      algebraMap_eq_inl] using congrArg (fun c ↦ snd ∘ c) (h_act a)
  exact ⟨D, D_F⟩

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- The rational labels of the chosen exponential identify its torsion subgroup
with the finite adelic labels, including the half-ideal in the period lattice. -/
private theorem exists_adelic_injection {G : Type} [AddCommGroup G] [Module (𝓞 E) G]
    (e : (InfinitePlace E × Unit → ℂ) →+ G)
    (ker : ∀ z, e z = 0 ↔ z ∈ realLattice E Unit)
    (cm : ∀ (a : 𝓞 E) z, e (fun i ↦ Φ i.1 (a : E) * z i) = a • e z) :
    ∃ f : AdelicTorsion E Unit →ₗ[𝓞 E] G, Function.Injective f := by
  let label : (Unit → E) →ₗ[𝓞 E] AdelicTorsion E Unit :=
    torsionClass.comp (finiteImage.restrictScalars (𝓞 E))
  let point : (Unit → E) →ₗ[𝓞 E] G := {
    __ := e.comp realImageHom
    map_smul' a γ := by
      change e (realImage ((a : E) • γ)) = a • e (realImage γ)
      rw [← cm]
      exact congrArg e (funext (realImage_smul_apply γ _)) }
  have surj : Function.Surjective label := fun t ↦
    denseRange_finiteImage.exists_mem_open (isOpen_preimage_torsionClass {t}) (Quot.exists_rep t)
  have same : label.ker = point.ker := by
    ext γ
    change torsionClass (finiteImage γ) = 0 ↔ e (realImage γ) = 0
    rw [ker, mem_realLattice, torsionClass_eq_zero]
    exact ⟨fun h ↦ ⟨γ, h, rfl⟩, fun ⟨δ, hδ, he⟩ ↦ injective_realImageHom he ▸ hδ⟩
  let eqv := (label.quotKerEquivOfSurjective surj).symm ≪≫ₗ
    (Submodule.quotEquivOfEq _ _ same) ≪≫ₗ point.quotKerEquivRange
  exact ⟨point.range.subtype.comp eqv.toLinearMap, Subtype.val_injective.comp eqv.injective⟩

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]
local notation "𝒪p" => embValRing (p := p)
local notation "𝓡" => 𝓞 E
local notation "I" => InfinitePlace E

omit [WeilData E] in
/-- The norm of the determinant of the CM tangent action is one when the
multiplier is one modulo all marked primes. -/
theorem isUnit_tangent_of_congruence
    {A : Over (Spec (of 𝒪p))} [IsAbelianScheme A] [ModuleObj 𝓡 A]
    {A' : Over (Spec (of ℂ))} [AddObj A'] [ModuleObj 𝓡 A']
    {j : (Over.map (specMap (algebraMap 𝒪p ℂ))).obj A' ⟶ A}
    (H : IsGroupBaseChange (R := 𝓡) _ j) (u : Uniformisation A' (I × Unit → ℂ))
    (cm : ∀ (a : 𝓡) z, u.expMap (fun i ↦ Φ i.1 (a : E) * z i) = a • u.expMap z)
    {V : A.left.Opens} {z : Fin (Fintype.card I) → Γ(A.left,V)}
    {m : 𝓡 → Matrix (Fin (Fintype.card I)) (Fin (Fintype.card I)) 𝒪p}
    (hc : IsLieChart A (specMap (algebraMap 𝒪p ℂ)) V z (fun a ↦ (m a).map (algebraMap 𝒪p ℂ)))
    {a : 𝓡} (ha : ∀ i : I, a - 1 ∈ (placeOfEmb (ιₚ.comp (Φ i))).asIdeal) : IsUnit (m a) := by
  let F (r : 𝓡) := (Matrix.diagonal fun i : I × Unit ↦ Φ i.1 (r : E)).mulVecLin
  have hF (r : 𝓡) (z : I × Unit → ℂ) : u.expMap ((F r).toContinuousLinearMap z) = r • u.expMap z := by
    rw [← cm]
    exact congrArg u.expMap (funext (Matrix.mulVec_diagonal _ z))
  obtain ⟨C, hC⟩ := exists_lieChart_intertwiner_local u hF hc H (by simp)
  let B := (m a).map (algebraMap 𝒪p ℂ)
  have conj : C.toLinearMap.comp ((F a).comp C.symm.toLinearMap) = B.mulVecLin := by
    apply LinearMap.ext
    intro v
    change C (F a (C.symm v)) = _
    simpa using hC a (C.symm v)
  have det : ((m a).det : ℂ) = ∏ i : I, Φ i (a : E) := by
    change algebraMap 𝒪p ℂ (m a).det = _
    rw [RingHom.map_det]
    change B.det = _
    rw [← LinearMap.det_toLin', Matrix.toLin'_apply', ← conj, LinearMap.det_conj]
    change LinearMap.det (Matrix.diagonal fun i : I × Unit ↦ Φ i.1 (a : E)).mulVecLin = _
    rw [← Matrix.toLin'_apply', LinearMap.det_toLin', Matrix.det_diagonal]
    exact Fintype.prod_equiv (Equiv.prodPUnit _) _ _ fun _ ↦ rfl
  have unit (i : I) : ‖ιₚ (Φ i (a : E))‖ = 1 := by
    apply (norm_ringOfIntegers_le (ιₚ.comp (Φ i)) a).eq_of_not_lt
    intro h
    have hmem := (mem_placeOfEmb (ιₚ.comp (Φ i)) a).mpr h
    have h1 := (placeOfEmb (ιₚ.comp (Φ i))).asIdeal.sub_mem hmem (ha i)
    exact (placeOfEmb (ιₚ.comp (Φ i))).isPrime.one_notMem (by simp at h1)
  apply (m a).isUnit_iff_isUnit_det.mpr
  by_contra hn
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, Valuation.mem_maximalIdeal_iff] at hn
  change ‖ιₚ ((m a).det : ℂ)‖ < 1 at hn
  simp [det, map_prod, norm_prod, unit] at hn

/-- Specialize the unmarked ideal-torsion on the given uniformisation. The
point count is the norm of the product of the unmarked prime factors, in
every unramified residue degree. -/
theorem unmarked_torsion_points
    (hu : ∀ w : FinPlace E, (p : 𝓡) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    {A : Over (Spec (of 𝒪p))} [IsAbelianScheme A] [ModuleObj 𝓡 A]
    {A' : Over (Spec (of ℂ))} [AddObj A'] [ModuleObj 𝓡 A']
    {j : (Over.map (ValuativeArc.genericPt (O := 𝒪p))).obj A' ⟶ A}
    (H : IsGroupBaseChange (R := 𝓡) _ j) (u : Uniformisation A' (I × Unit → ℂ))
    (lat : u.lattice = realLattice E Unit)
    (cm : ∀ (a : 𝓡) z, u.expMap (fun i ↦ Φ i.1 (a : E) * z i) = a • u.expMap z)
    {V : A.left.Opens} {z : I → Γ(A.left,V)} (hz : IsEtaleChart A.hom V z)
    (hzero : LandsIn (0 : 𝟙_ (Over (Spec (of 𝒪p))) ⟶ A).left V)
    {k : Type} [Field k] (b : 𝒪p →+* k) :
    let B := (Over.pullback (specMap b)).obj A
    Nonempty (Fin (p ^ (Module.finrank ℚ E - markedOrbitHeight E p)) ↪
      {x : specOver k k ⟶ B // x ≫ (p • 𝟙 B) = 0}) := by
  let B := (Over.pullback (specMap b)).obj A
  let hB := Variety.isGroupBaseChange_counit (O := 𝓡) (specMap b) (A := A)
  let J := unmarkedIdeal E p
  obtain ⟨hN, hp, a, ha, hcong⟩ := unmarkedIdeal_data E p hu
  have ne : J ≠ ⊥ := fun h ↦ (Nat.cast_ne_zero.mpr (Fact.out (p := p.Prime)).ne_zero : (p : 𝓡) ≠ 0)
    (by simpa only [show unmarkedIdeal E p = ⊥ from h, Submodule.mem_bot] using hp)
  let U := uniformisationOfComplexFibre H u
  obtain ⟨f, hf⟩ := exists_adelic_injection U.expMap (fun z ↦ by
    rw [← U.eq_zero_iff]
    change z ∈ u.lattice ↔ _
    rw [lat])
    (uniformisationOfComplexFibre_smul H u _ cm)
  let T := Submodule.torsionBySet 𝓡 (AdelicTorsion E Unit) J
  have card : Nat.card T = p ^ (Module.finrank ℚ E - markedOrbitHeight E p) := by
    change Nat.card (Submodule.torsionBySet 𝓡 (AdelicTorsion E Unit) J) = _
    rw [card_torsionBySet_adelicTorsion ne, Fintype.card_unique, pow_one]
    exact hN
  let lab := (Nat.equivFinOfCardPos (α := T) (card ▸ pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero)).trans
    (finCongr card)
  let into : T ↪ Submodule.torsionBySet 𝓡 (𝟙_ (Over (Spec (of 𝒪p))) ⟶ A) J := {
    toFun x := ⟨f x, (Submodule.mem_torsionBySet_iff _ _).mpr fun r ↦ by
      rw [← map_smul, (Submodule.mem_torsionBySet_iff _ _).mp x.property r, map_zero]⟩
    inj' := fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h)) }
  let z' := z ∘ (Fintype.equivFin I).symm
  obtain ⟨m, hm⟩ := exists_lieMatrices_of_isEtaleChart (O := 𝓡) (hz.reindex (Fintype.equivFin I).symm) (𝟙 _) hzero
  have lie : IsLieChart A (𝟙 _) V z' m := by simpa using hm (φ := 𝟙 _) (by simp)
  have hu' : IsUnit (m a) := by
    apply isUnit_tangent_of_congruence (j := j) H u cm (hm (φ := ofHom (algebraMap 𝒪p ℂ)) (Category.comp_id _))
    exact fun v ↦ hcong ((cmFieldWord_markEquiv E p).symm v)
  let red := CMGoodReduction.idealTorsionSpecialization lie ha hu' hp b hB
  let τ : specOver k k ≅ 𝟙_ (Over (Spec (of k))) := Over.isoMk (Iso.refl _) (by simp [specOver])
  let trans : {x : 𝟙_ (Over (Spec (of k))) ⟶ B // x ≫ (p • 𝟙 B) = 0} ↪
      {x : specOver k k ⟶ B // x ≫ (p • 𝟙 B) = 0} :=
    ⟨fun x ↦ ⟨τ.hom ≫ x.val, by rw [Category.assoc, x.property, comp_zero]⟩,
      fun x y h ↦ Subtype.ext ((cancel_epi τ.hom).mp (congrArg Subtype.val h))⟩
  exact ⟨lab.symm.toEmbedding.trans (into.trans (red.trans trans))⟩

end ERH.CMCartierParameters
