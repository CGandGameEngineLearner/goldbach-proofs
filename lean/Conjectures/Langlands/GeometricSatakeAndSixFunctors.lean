import Conjectures.Langlands.GeometricSatakeAndSixFunctors.GeoCorr.Release
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.SatakeIC.Release
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.Release

/-!
# Langlands Geometric Satake, Stratified Six-Functors & Equivariant Traces Toolkit (Lineage D1)

Partial toolkit contributed by Chihaya Anon.
Re-exports three verified sub-libraries (GeoCorr, SatakeIC, StratifiedSixFunctors)
and certifies three pure-Mathlib theorems.
-/

theorem Conjectures.Langlands.GeometricSatakeAndSixFunctors :
    (∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] (ρ : P → ℕ), StrictMono ρ → ∀ (k : IncidenceAlgebra (Polynomial ℤ) P), (∀ x, k x x = 1) → (∀ x y, x ≤ y → (k x y).natDegree ≤ ρ y - ρ x) → (∀ x y, x ≤ y → Finset.sum (Finset.Icc x y) (fun z => Polynomial.reflect (ρ z - ρ x) (k x z) * k z y) = if x = y then 1 else 0) → (∃! f : IncidenceAlgebra (Polynomial ℤ) P, (∀ x, f x x = 1) ∧ (∀ x y, x < y → 2 * (f x y).natDegree < ρ y - ρ x) ∧ (∀ x y, x ≤ y → Polynomial.reflect (ρ y - ρ x) (f x y) = (k * f) x y)) ∧ (∃! g : IncidenceAlgebra (Polynomial ℤ) P, (∀ x, g x x = 1) ∧ (∀ x y, x < y → 2 * (g x y).natDegree < ρ y - ρ x) ∧ (∀ x y, x ≤ y → Polynomial.reflect (ρ y - ρ x) (g x y) = (g * k) x y))) ∧ (∀ (K P W : Type) [Field K] [CharZero K] [Group P] [Fintype P] [AddCommGroup W] [Module K W] [FiniteDimensional K W] (ρ : Representation K P W) (F : Module.End K W), (∀ g : P, Commute (ρ g) F) → ∃ F_inv : Module.End K ρ.invariants, (∀ x : ρ.invariants, (F_inv x : W) = F x.1) ∧ LinearMap.trace K ρ.invariants F_inv = (Fintype.card P : K)⁻¹ * Finset.sum Finset.univ (fun g : P => LinearMap.trace K W (ρ g * F))) ∧ (∀ (K : Type) [Field K] (A B C : ℤ → Type) [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)] [∀ i, Module K (A i)] [∀ i, Module K (B i)] [∀ i, Module K (C i)] [∀ i, FiniteDimensional K (A i)] [∀ i, FiniteDimensional K (B i)] [∀ i, FiniteDimensional K (C i)] (u : ∀ i, A i →ₗ[K] B i) (p : ∀ i, B i →ₗ[K] C i) (a : ∀ i, Module.End K (A i)) (b : ∀ i, Module.End K (B i)) (c : ∀ i, Module.End K (C i)) (D S T U : Finset ℤ) (r : ℕ), (∀ i, Function.Injective (u i) ∧ LinearMap.range (u i) = LinearMap.ker (p i) ∧ Function.Surjective (p i)) → (∀ i, (b i).comp (u i) = (u i).comp (a i) ∧ (p i).comp (b i) = (c i).comp (p i)) → (∀ i ∉ D, Subsingleton (B i)) → D ⊆ S → D ⊆ T → D ⊆ U → (Finset.sum T (fun i => (-1 : K) ^ i.natAbs * LinearMap.trace K (B i) (b i ^ r))) = (Finset.sum S (fun i => (-1 : K) ^ i.natAbs * LinearMap.trace K (A i) (a i ^ r))) + (Finset.sum U (fun i => (-1 : K) ^ i.natAbs * LinearMap.trace K (C i) (c i ^ r)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P _ _ _ _ ρ hρ k hk1 hkb hkinv
    let w : LFInfra.SatakeIC.Grading P := ⟨ρ, hρ⟩
    have hker : LFInfra.SatakeIC.Kernel w k := by
      refine ⟨hk1, hkb, ?_⟩
      refine IncidenceAlgebra.ext fun x y hxy => ?_
      rw [LFInfra.SatakeIC.convolution, IncidenceAlgebra.one_apply]
      simpa [LFInfra.SatakeIC.bar_apply, w, LFInfra.SatakeIC.Grading.rank] using hkinv x y hxy
    constructor
    · obtain ⟨f, hf, hfu⟩ := LFInfra.SatakeIC.right_existsUnique hker
      refine ⟨f, ⟨hf.1.diag, hf.1.lt, fun x y hxy => ?_⟩, ?_⟩
      · have h := congrArg (fun t : LFInfra.SatakeIC.Table P => t x y) hf.2
        simpa [LFInfra.SatakeIC.bar_apply, w, LFInfra.SatakeIC.Grading.rank] using h
      · rintro g ⟨hg1, hglt, hgbar⟩
        refine hfu g ⟨⟨hg1, hglt⟩, ?_⟩
        refine IncidenceAlgebra.ext fun x y hxy => ?_
        simpa [LFInfra.SatakeIC.bar_apply, w, LFInfra.SatakeIC.Grading.rank] using hgbar x y hxy
    · obtain ⟨f, hf, hfu⟩ := LFInfra.SatakeIC.left_existsUnique hker
      refine ⟨f, ⟨hf.1.diag, hf.1.lt, fun x y hxy => ?_⟩, ?_⟩
      · have h := congrArg (fun t : LFInfra.SatakeIC.Table P => t x y) hf.2
        simpa [LFInfra.SatakeIC.bar_apply, w, LFInfra.SatakeIC.Grading.rank] using h
      · rintro g ⟨hg1, hglt, hgbar⟩
        refine hfu g ⟨⟨hg1, hglt⟩, ?_⟩
        refine IncidenceAlgebra.ext fun x y hxy => ?_
        simpa [LFInfra.SatakeIC.bar_apply, w, LFInfra.SatakeIC.Grading.rank] using hgbar x y hxy
  · intro K P W _ _ _ _ _ _ _ ρ F hcomm
    refine ⟨LFInfra.GeoCorr.onFixed ρ F hcomm, fun x => rfl, ?_⟩
    exact LFInfra.GeoCorr.trace_onFixed ρ F hcomm
  · exact LFInfra.StratifiedSixFunctors.gradedSesTraceTruncationAdditivity
