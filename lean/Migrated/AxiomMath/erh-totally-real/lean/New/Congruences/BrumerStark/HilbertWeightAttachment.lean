import New.Congruences.BrumerStark.HilbertFrobeniusInterpolation
import New.Congruences.BrumerStark.OrdinaryHilbertAttachment
import Mathlib.RingTheory.Ideal.Height

/-! # Height-one specializations and the global clauses of the Hilbert attachment

Distinct height-one kernels in a Noetherian weight domain separate points. An
invariant line in a plane forces the trace of every group commutator to be two.
These are the specialization and irreducibility tests for the global construction.
-/

open New Matrix NumberField Polynomial Module

namespace ERH.DKRibet

/-- Infinitely many distinct height-one kernels detect equality in the weight ring.
A nonzero element lies only in the finitely many minimal primes of its principal ideal. -/
theorem weight_points_separate_of_infinite_height_one {R K ι : Type}
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [Field K]
    (point : ι → R →+* K) (height : ∀ i, (RingHom.ker (point i)).height = 1)
    (distinct : (Set.range fun i ↦ RingHom.ker (point i)).Infinite) :
    Function.Injective fun t : R ↦ fun i ↦ point i t := by
  intro a b hab
  by_contra hne
  have hpos := Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hne))
  apply distinct
  apply (Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {a-b})).subset
  rintro _ ⟨i, rfl⟩
  have : (RingHom.ker (point i)).IsPrime := RingHom.ker_isPrime (point i)
  have : (RingHom.ker (point i)).FiniteHeight := by simp [Ideal.finiteHeight_iff, height]
  apply Ideal.mem_minimalPrimes_of_height_le ?_ (by rwa [height])
  rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact congrFun hab i

/-- A rank-two representation with a commutator of trace different from two has no
proper nonzero invariant subspace. This criterion uses the trace at the target weight. -/
theorem irreducible_of_commutator_trace_ne_two {K G : Type} [Field K] [Group G]
    (ρ : G →* GL (Fin 2) K) {g h : G} (htrace : (ρ (g*h*g⁻¹*h⁻¹)).val.trace ≠ 2)
    (V : Submodule K (Fin 2 → K)) (hV : ∀ g x, x ∈ V → (ρ g).val *ᵥ x ∈ V) :
    V = ⊥ ∨ V = ⊤ := by
  classical
  by_contra! hproper
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hproper.1
  let y : V := ⟨x,hx⟩
  have hy : y ≠ 0 := fun H ↦ hne (congrArg Subtype.val H)
  have dim : finrank K V = 1 := by
    have h₁ : 0 < finrank K V := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨y, hy⟩
    have h₂ := Submodule.finrank_lt hproper.2
    simp only [Module.finrank_pi, Fintype.card_fin] at h₂
    omega
  let rep : Representation K G (Fin 2 → K) :=
    Matrix.toLinAlgEquiv'.toRingHom.toMonoidHom.comp ((Units.coeHom _).comp ρ)
  let S := rep.subrepresentation V (fun g x hx ↦ hV g x hx)
  have comm : S g * S h = S h * S g := by
    obtain ⟨a, ha, _⟩ := (S g).existsUnique_eq_smul_id_of_finrank_eq_one dim
    obtain ⟨b, hb, _⟩ := (S h).existsUnique_eq_smul_id_of_finrank_eq_one dim
    rw [ha, hb]
    ext z
    simp [smul_smul, mul_comm]
  let q := g*h*g⁻¹*h⁻¹
  have hq : S q = 1 := by
    simp only [q, map_mul]
    rw [comm, mul_assoc (S h), ← map_mul, mul_inv_cancel, map_one, mul_one, ← map_mul]
    simp
  have he : (ρ q).val *ᵥ x = x := congrArg Subtype.val (LinearMap.congr_fun hq y)
  have root : (ρ q).val.charpoly.IsRoot 1 := by
    rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨by simpa using he, hne⟩)
  have hd : (ρ q).val.det = 1 := by
    have H : GeneralLinearGroup.det (ρ q) = 1 := by simp [q, mul_assoc]
    exact congrArg Units.val H
  apply htrace
  have H := root
  simp [Polynomial.IsRoot.def, Matrix.charpoly_fin_two, hd] at H
  linear_combination -H

/-- An irreducible plane representation moves the first coordinate line. -/
theorem not_upper_of_irreducible {G K : Type} [Group G] [Field K]
    (ρ : G →* GL (Fin 2) K) (hirr : ∀ V : Submodule K (Fin 2 → K),
      (∀ g x, x ∈ V → (ρ g).val *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤) :
    ¬∀ g, (ρ g).val 1 0 = 0 := by
  intro upper
  let V : Submodule K (Fin 2 → K) := (LinearMap.proj 1).ker
  have H := hirr V fun g x hx ↦ by
    change x 1 = 0 at hx
    change ((ρ g).val *ᵥ x) 1 = 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, upper, hx]
  rcases H with h | h
  · have e : (![1,0] : Fin 2 → K) ∈ V := by change (0 : K) = 0; rfl
    rw [h, Submodule.mem_bot] at e
    exact one_ne_zero (congrFun e 0)
  · have e : (![0,1] : Fin 2 → K) ∈ V := h.symm ▸ Submodule.mem_top
    exact one_ne_zero (show (1 : K) = 0 from e)

/-- The global clauses of the representation used in Dasgupta–Kakde (112), at a new
ordinary weight. The characteristic-zero commutator test is phrased in the Hecke
coefficient ring. At each good place only the unramified height-one weights are used.
The ordinary quotient over the decomposition groups at p is a separate local step. -/
theorem exists_global_hilbert_representation_at_weight
    {F R ι : Type} [Field F] [NumberField F] [Algebra F Ω]
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [TopologicalSpace R] [CompactSpace R]
    (p weight : ℕ) [Fact p.Prime] (bad : Finset (FinPlace F))
    (ψ : Gal(Ω/F) →* (PadicAlgCl p)ˣ) (hψ : Continuous ψ)
    (point : ι → R →+* PadicAlgCl p) (hpoint : ∀ i, Continuous (point i))
    (height : ∀ i, (RingHom.ker (point i)).height = 1)
    (distinct : (Set.range fun i ↦ RingHom.ker (point i)).Infinite)
    (r : ι → Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p)) (hr : ∀ i, Continuous (r i))
    (c : Gal(Ω/F)) (hc : c*c = 1) (hodd : ∀ i, (r i c).val.det = -1)
    (badAt : ι → Finset (FinPlace F)) (a b : FinPlace F → R)
    (hgood : ∀ i v, v ∉ badAt i → ∀ A : ValuationSubring Ω, IsPlaceOver A v →
      (∀ h ∈ inertiaGroup Gal(Ω/F) A, r i h = 1) ∧
      ∀ g : Gal(Ω/F), IsFrob A v.q g →
        (r i g).val.charpoly = X^2 - C (point i (a v)) * X + C (point i (b v)))
    (outside : ∀ v ∉ bad, ¬ p ∣ v.q →
      (Set.range fun i : {i // v ∉ badAt i} ↦ RingHom.ker (point i.1)).Infinite)
    (w : R →+* PadicAlgCl p) (hw : Continuous w)
    (hdet : ∀ v ∉ bad, ¬ p ∣ v.q → ∀ A : ValuationSubring Ω, IsPlaceOver A v →
      ∀ g : Gal(Ω/F), IsFrob A v.q g →
        w (b v) = ((ψ * (cyclotomicCharIn (Γ := Gal(Ω/F)) (PadicAlgCl p) Ω p) ^ (weight - 1)) g : PadicAlgCl p))
    (g h : Gal(Ω/F)) (t : R) (ht : ∀ i, point i t = (r i (g*h*g⁻¹*h⁻¹)).val.trace)
    (hcuspidal : w t ≠ 2) :
    ∃ ρ : Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p), Continuous ρ ∧
      (∃ E : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] E ∧
        ∀ s i j, (ρ s).val i j ∈ E) ∧
      HasWilesWeightChart (fun i ↦ liftWeightPoint (point i)) r (liftWeightPoint w) ρ ∧
      (∀ V : Submodule (PadicAlgCl p) (Fin 2 → PadicAlgCl p),
        (∀ s x, x ∈ V → (ρ s).val *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤) ∧
      (∀ s, (ρ s).val.det = ((ψ * (cyclotomicCharIn (Γ := Gal(Ω/F)) (PadicAlgCl p) Ω p) ^ (weight - 1)) s :
        PadicAlgCl p)) ∧
      ∀ v ∉ bad, ¬ p ∣ v.q → ∀ A : ValuationSubring Ω, IsPlaceOver A v →
        (∀ s ∈ inertiaGroup Gal(Ω/F) A, ρ s = 1) ∧
        ∀ s : Gal(Ω/F), IsFrob A v.q s → (ρ s).val.trace = w (a v) := by
  obtain ⟨ρ, hρ, E, readTrace, chart, frob⟩ := exists_rep_at_weight_of_frobenius_polynomials point
    hpoint (weight_points_separate_of_infinite_height_one point height distinct)
    r hr c hc hodd badAt a b hgood w hw
  have good v hv hp := frob v (weight_points_separate_of_infinite_height_one
    (fun i : {i // v ∉ badAt i} ↦ point i.1) (fun i ↦ height i.1) (outside v hv hp))
  let χ := ψ * (cyclotomicCharIn (Γ := Gal(Ω/F)) (PadicAlgCl p) Ω p) ^ (weight-1)
  have hχ : Continuous χ := by
    change Continuous fun s ↦ ψ s * cyclotomicCharIn (PadicAlgCl p) Ω p s ^ (weight-1)
    let _ : ThePrime p := ⟨⟩
    have hcyc : Continuous (cyclotomicCharIn (Γ := Gal(Ω/F)) (PadicAlgCl p) Ω p) :=
      (continuous_algebraMap ℤ_[p] (PadicAlgCl p)).units_map.comp (continuous_cyclotomicChar p)
    exact hψ.mul (hcyc.pow _)
  obtain ⟨det, trace⟩ := determinant_and_trace_of_good_charpoly (χ := χ) hρ hχ
    (a := fun v ↦ w (a v)) fun v hv hp A hA s hs ↦
      ((good v hv hp A hA).2 s hs).trans (by rw [hdet v hv hp A hA s hs])
  have hirr := irreducible_of_commutator_trace_ne_two ρ (g := g) (h := h)
    (show (ρ (g*h*g⁻¹*h⁻¹)).val.trace ≠ 2 by rwa [readTrace _ t ht])
  exact ⟨ρ, hρ, E, chart.resolve_left (not_upper_of_irreducible ρ hirr), hirr, det,
    fun v hv hp A hA ↦ ⟨(good v hv hp A hA).1, trace v hv hp A hA⟩⟩

end ERH.DKRibet
