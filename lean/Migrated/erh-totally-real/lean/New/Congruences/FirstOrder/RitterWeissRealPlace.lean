import New.Congruences.FirstOrder.RitterWeissArithmetic

/-!
# The ray-class injection for one real place

The exceptional set consists of the places above one real place of the base.
Other infinite places supply additive smoothing terms. The finite modulus
consists of the primes above the auxiliary prime. Identifying this cone with
the module in DKSW (66) also requires the local terms at finite ramified
primes outside the exceptional set and the modulus.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open GroundTheory.Global.AdeleBaseChange NumberField
open scoped NumberField.AdeleRing TensorProduct

variable {F K : Type} [Field F] [Field K] [NumberField K] [Algebra F K]

/-- All places above the real place below the chosen completion. -/
def archFiber (F : Type) [Field F] [Algebra F K] (w : InfinitePlace K) : Finset (InfinitePlace K) := by
  classical
  exact Finset.univ.filter fun v ↦ v.comap (algebraMap F K) = w.comap (algebraMap F K)

private theorem archFiber_mem (w v : InfinitePlace K) :
    v ∈ archFiber F w ↔ v.comap (algebraMap F K) = w.comap (algebraMap F K) := by
  classical
  simp [archFiber]

theorem archFiber_stable (w : InfinitePlace K) (g : K ≃ₐ[F] K) (v : InfinitePlace K)
    (hv : v ∈ archFiber F w) : g • v ∈ archFiber F w :=
  (archFiber_mem w _).mpr ((GroundTheory.Global.InfinitePlace.comap_smul_algebraMap g v).trans ((archFiber_mem w v).mp hv))

variable [NumberField F]

section MoveInfinite

open LinearMap
open scoped DiscreteCoefficients Classical
variable [IsGalois F K] [IsTotallyComplex K]
variable (B : Finset (FinPlace K)) (T : Set (FinPlace K)) (A : Finset (InfinitePlace K))
    (hB : ∀ (g : K ≃ₐ[F] K) v, v ∈ B → g • v ∈ B)
    (hT : ∀ (g : K ≃ₐ[F] K) v, v ∈ T → g • v ∈ T)
    (hA : ∀ (g : K ≃ₐ[F] K) v, v ∈ A → g • v ∈ A)
    (v : InfinitePlace K)
local notation "G" => K ≃ₐ[F] K
local notation "fiber" => archFiber F v

omit [NumberField F] [IsGalois F K] [IsTotallyComplex K] in
include hA in
theorem archFiber_union_stable (g : G) (x : InfinitePlace K) (hx : x ∈ A ∪ fiber) :
    g • x ∈ A ∪ fiber :=
  (Finset.mem_union.mp hx).elim (fun ha ↦ Finset.mem_union_left _ (hA g x ha))
    (fun hv ↦ Finset.mem_union_right _ (archFiber_stable v g x hv))

omit [NumberField F] in
/-- The residual coefficient at one unmarked real orbit has the same image
as the exponential residual on the complement plus the induced units at that orbit. -/
theorem residual_range_move_arch (hd : Disjoint A fiber) :
    let D := fun _ : Unit ↦ MulAction.stabilizer G (Sum.inr v : RWPlace K)
    let emb := fun _ : Unit ↦ placeIntertwiner (F := F) (Sum.inr v)
    range (localizedResidualCoefficient B A T hB hA hT (fun x _ ↦ IsTotallyComplex.isComplex x)) =
      range (localizedResidualCoefficient B (A ∪ fiber) T hB (archFiber_union_stable A hA v)
        hT (fun x _ ↦ IsTotallyComplex.isComplex x)) ⊔ range (inducedCoefficient D emb ()) := by
  let ρ := galoisClassRep F K
  let e := classSubmoduleOrderIso ρ
  let W := residualUnits B (rayIdeleSubgroup K B T)
  let m (x : InfinitePlace K) := (IdeleClassGroup.ofCompletion (𝓞 K) K x).range
  have orbit : (⨆ g : G, e (m (g • v))) = ⨆ w : fiber, e (m w.val) := by
    apply le_antisymm
    · apply iSup_le
      intro g
      exact le_iSup_of_le (⟨g • v, archFiber_stable v g v ((archFiber_mem v v).mpr rfl)⟩ : fiber) le_rfl
    · apply iSup_le
      intro w
      obtain ⟨g,hg⟩ := InfinitePlace.exists_smul_eq_of_comap_eq (k := F) ((archFiber_mem v w.val).mp w.property).symm
      exact le_iSup_of_le g (by rw [hg])
  apply Submodule.restrictScalars_injective ℤ _ _
  rw [Submodule.restrictScalars_sup, localizedResidualCoefficient, localizedResidualCoefficient,
    residualCoefficient_range, residualCoefficient_range, inducedCoefficient_intRange]
  have hg (g : G) := galois_local_range (F := F) (K := K) g
    (show g • (Sum.inr v : RWPlace K) = Sum.inr (g • v) from rfl)
  change e (residualClasses W A) = e (residualClasses W (A ∪ fiber)) ⊔ _
  have h := congrArg e (residualClasses_union W A fiber hd)
  rw [e.map_sup, e.map_iSup] at h
  rw [← orbit] at h
  exact h.trans (congrArg (_ ⊔ ·) (iSup_congr fun g ↦ (hg g).symm))

end MoveInfinite

/-- Finite smoothing places above the auxiliary prime of the base. -/
abbrev finiteSmoothing (K : Type) [Field K] [Algebra F K] (q : FinPlace F) : Set (FinPlace K) :=
  {w | w.asIdeal.LiesOver q.asIdeal}

omit [NumberField K] [NumberField F] in
theorem finiteSmoothing_stable (q : FinPlace F) (g : K ≃ₐ[F] K) (w : FinPlace K)
    (hw : w ∈ finiteSmoothing K q) : g • w ∈ finiteSmoothing K q :=
  (g • (⟨w, hw⟩ : GroundTheory.Global.SemiLocal.PlacesOver K q)).property

section CM

variable [IsCMField K] [IsTotallyReal F]

/-- CM conjugation acts over every totally real subfield of the CM field. -/
def cmConjugation (F K : Type) [Field F] [IsTotallyReal F] [Field K] [NumberField K] [IsCMField K]
    [Algebra F K] : K ≃ₐ[F] K where
  toRingEquiv := (IsCMField.complexConj K).toRingEquiv
  commutes' x := by
    let := IsTotallyReal.ofRingEquiv (algebraMap F K).rangeRestrictFieldEquiv
    exact (IsCMField.complexConj_eq_self_iff K _).mpr
      (IsTotallyReal.le_maximalRealSubfield (algebraMap F K).fieldRange ⟨x, rfl⟩)

omit [NumberField F] in
theorem cmConjugation_sq : cmConjugation F K * cmConjugation F K = 1 :=
  AlgEquiv.ext fun x ↦ IsCMField.complexConj_apply_apply K x

omit [NumberField F] in
theorem cmConjugation_fixes (w : InfinitePlace K) : cmConjugation F K • w = w := by
  have hi : (cmConjugation F K)⁻¹ • w = w := by
    rw [← comap_eq_inv_smul]
    exact Subtype.ext (DFunLike.ext _ _ fun x ↦ IsCMField.infinitePlace_complexConj K w x)
  simpa using congrArg (cmConjugation F K • ·) hi.symm

end CM

variable (w : InfinitePlace K) (q : FinPlace F)

/-- Decomposition group of the chosen place above the distinguished real place. -/
abbrev archDecomposition (F : Type) [Field F] [Algebra F K] (w : InfinitePlace K) :=
  MulAction.stabilizer (K ≃ₐ[F] K) (Sum.inr w : RWPlace K)

/-- The primes of the modulus carry the principal-unit condition; all other finite primes carry the unit condition. -/
abbrev rayUnits := rayIdeleSubgroup K ∅ (finiteSmoothing K q)

omit [NumberField K] [NumberField F] in
private theorem empty_stable (g : K ≃ₐ[F] K) (v : FinPlace K) (h : v ∈ (∅ : Finset (FinPlace K))) :
    g • v ∈ (∅ : Finset (FinPlace K)) := False.elim (Finset.notMem_empty v h)

omit [NumberField F] in
private theorem rayResidual_stable (g : K ≃ₐ[F] K) (x : (𝔸f K)ˣ) (hx : x ∈ residualUnits ∅ (rayUnits (K := K) q)) :
    finiteTransport g x ∈ residualUnits ∅ (rayUnits (K := K) q) := by
  have e : finiteRayConditions (∅ : Finset (FinPlace K)) (finiteSmoothing K q) = rayUnits (K := K) q :=
    by simpa only [Finset.coe_empty, rayUnits] using finiteRayConditions_eq (∅ : Finset (FinPlace K)) (finiteSmoothing K q)
  rw [← e] at hx ⊢
  exact finiteTransport_mem_residual ∅ (finiteSmoothing K q) empty_stable (finiteSmoothing_stable q) g hx

/-- The one orbit entering the ray-class comparison after finite localization is removed. -/
def archOrbit (_ : Unit) (g : K ≃ₐ[F] K) : (∅ : Finset (FinPlace K)) ⊕ archFiber F w :=
  .inr ⟨g • w, archFiber_stable w g w ((archFiber_mem w w).mpr rfl)⟩

omit [NumberField F] in
theorem archOrbit_cover [IsGalois F K] (i : (∅ : Finset (FinPlace K)) ⊕ archFiber F w) :
    ∃ j g, archOrbit w j g = i := by
  rcases i with v | v
  · exact False.elim (Finset.notMem_empty v.val v.property)
  · obtain ⟨g, hg⟩ := InfinitePlace.exists_smul_eq_of_comap_eq (k := F) ((archFiber_mem w v.val).mp v.property).symm
    exact ⟨(), g, congrArg Sum.inr (Subtype.ext hg)⟩

omit [NumberField F] in
theorem archOrbit_range (j : Unit) (g : K ≃ₐ[F] K) :
    let ρ := galoisClassRep F K
    LinearMap.range ((ρ.asModuleEquiv.symm.toLinearMap ∘ₗ ρ g) ∘ₗ (placeIntertwiner (F := F) (.inr w)).toLinearMap) =
      classSubmodule ρ (exceptionalImage ∅ (archFiber F w) (archOrbit w j g)) :=
  galois_local_range g (show g • (Sum.inr w : RWPlace K) = Sum.inr (g • w) from rfl)

-- Finite group cohomology uses discrete coefficient modules.
local instance : Fintype (archDecomposition F w) := Fintype.ofFinite _
open scoped DiscreteCoefficients

variable [IsTotallyComplex K]

private abbrev infiniteSmooth (v : InfinitePlace K) (_ : v ∉ archFiber F w) := IsTotallyComplex.isComplex v

/-- The residual homomorphism at the modulus and the complementary infinite places. -/
abbrev rayResidualCoefficient :=
  residualCoefficient (galoisClassRep F K) (residualUnits ∅ (rayUnits (K := K) q)) (archFiber F w)
    (infiniteSmooth w) (residualRep _ _ (rayResidual_stable q) (archFiber_stable w))
    (residualClass_equivariant _ _ (rayResidual_stable q) (archFiber_stable w) (infiniteSmooth w))

variable [IsGalois F K]

/-- DKSW Proposition 4.7 for the distinguished real place in Theorem 2.4.
The local and global cocycles and their class compatibility are the arithmetic
fundamental-class input. All place coordinates, residual equivariance, and
the fixed decomposition group are computed. -/
theorem exists_real_place_ray_minus_injection (c : K ≃ₐ[F] K) (hcsq : c * c = 1) (hcw : c • w = w)
    (z : New.Z2 (galoisClassRep F K))
    (p : New.Z2 (localRep (F := F) (Sum.inr w)))
    (h : CompatibleClasses p z (subgroupIncl (archDecomposition F w)) (placeIntertwiner (.inr w))) :
    let V := rayUnits (K := K) q
    let ρ := galoisClassRep F K
    let S := fun _ : Unit ↦ archDecomposition F w
    let ps := fun _ : Unit ↦ p
    let emb := fun _ : Unit ↦ placeIntertwiner (F := F) (.inr w)
    let compat := fun _ : Unit ↦ h
    let u := rayResidualCoefficient w q
    let N := AssembledModule z S ps emb compat u
    ∃ f : (ℤ_[2] ⊗[ℤ] (Additive ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ V)) ⧸ rayNorm ρ V c)) →ₗ[ℤ_[2]]
        (ℤ_[2] ⊗[ℤ] (N ⧸ normImage c N)),
      Function.Injective f ∧ ∀ (n : ℤ_[2]) (x : ρ.asModule), f (n ⊗ₜ[ℤ]
        Submodule.Quotient.mk ((finiteRayProjection K V).toAdditive (ρ.asModuleEquiv x))) =
        n ⊗ₜ[ℤ] Submodule.Quotient.mk (rayClassInjection z S ps emb compat u (Submodule.Quotient.mk x)) := by
  apply exists_dyadic_idelic_minus_injection (K := K) (ρ := galoisClassRep F K) (fun _ : Unit ↦ archDecomposition F w)
    (fun _ ↦ placeIntertwiner (.inr w)) ∅ (archFiber F w) (rayUnits (K := K) q)
    (fun v hv ↦ False.elim (Finset.notMem_empty v hv)) (archOrbit w) (archOrbit_cover w) (archOrbit_range w)
    z (fun _ ↦ p) (fun _ ↦ h) (infiniteSmooth w) _ (residualClass_equivariant _ _ _ _ _)
    c hcsq (j₀ := ())
  exact congrArg Sum.inr hcw

end New.OddPart.RitterWeiss.Tate
