import Lib.CM.Colmez.CMLiftInvariance

/-!
# Theorem 2.2 in charts from lifts, for charts over any ring of operators

`hodgeMarkedHeight_eq_of_cm_lifts_gen` is `hodgeMarkedHeight_eq_of_cm_lifts`
(`HodgeDualLiftInvariance.lean`) with the charts `IsLieChart … m` taken for an action of an
arbitrary ring `O` on the group objects (`m : O → Matrix ι ι K`) instead of the ring of integers
of the CM field. The statements and proofs are otherwise the same, generated from that file by
replacing the ring; the action is not used in the proofs (the complex multiplications enter
through the lifted transports). With `O = ℤ` it combines with the dual period pairs of
`New/Derivatives/Vacuum/DualPeriodPair.lean`, which are stated for the canonical `ℤ`-structures.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Module FractionalIdeal
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {E : Type} [Field E] [NumberField E]
  {A B A' B' : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B] [AddObj A'] [AddObj B']
  {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B] [ModuleObj O A'] [ModuleObj O B']
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VB : B.left.Opens} {zB : ι → Γ(B.left, VB)}
  {VA' : A'.left.Opens} {zA' : ι → Γ(A'.left, VA')}
  {VB' : B'.left.Opens} {zB' : ι → Γ(B'.left, VB')}
  {mA mB mA' mB' : O → Matrix ι ι (of K)}

omit [NumberField E] in
/-- One side of the local factorisation, from lifts: for `β`, `N β⁻¹`, `α` realised by transports
with diagonal lifts and `N α = δ β`, the tangent entry `c i` of `α` satisfies `N * c i = τ δ * U`
with `U`, `W` integers of `K`, `U W = N`. -/
lemma exists_int_factorisation_of_lifts_gen
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzB : IsLieChart B (genericBase K) VB zB mB)
    (τ : E →+* K) (i : ι)
    (hprimA : ∀ x : K, (Pi.single i x : ι → K) ∈ lieLattice A zA ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    (hprimB : ∀ x : K, (Pi.single i x : ι → K) ∈ lieLattice B zB ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    {σ₀ : K →+* ℂ} {eA : (ι → ℂ) →+ (Over.mk (complexBase σ₀) ⟶ A)}
    {eB : (ι → ℂ) →+ (Over.mk (complexBase σ₀) ⟶ B)}
    {tA tB : ι → ℂ}
    (hperA : IsDiagonalPeriodFamily A zA σ₀ eA tA) (hperB : IsDiagonalPeriodFamily B zB σ₀ eB tB)
    (htA : ∀ j, tA j ≠ 0) (htB : ∀ j, tB j ≠ 0)
    {φ : ι → E → ℂ} (hφ : ∀ j, ∀ x y : E, φ j (x * y) = φ j x * φ j y)
    (hφτ : ∀ x : E, φ i x = σ₀ (τ x)) (hφN : ∀ n : ℕ, φ i (n : E) = n)
    {α β : E} (hβ0 : β ≠ 0) {N : ℕ} {δ : 𝓞 E} (hrel : (N : E) * α = δ * β)
    (hTβ : HasDiagonalLiftedTransport zA zB σ₀ eA eB fun j ↦ φ j β)
    (hTt : HasDiagonalLiftedTransport zB zA σ₀ eB eA fun j ↦ φ j ((N : E) * β⁻¹))
    {c : ι → K} (hcα : tB i * σ₀ (c i) = φ i α * tA i) :
    ∃ U W : 𝓞 K, U * W = ((N : ℤ) : 𝓞 K) ∧ (((N : ℤ) : K)) * c i = τ (δ : E) * U := by
  obtain ⟨Θβ, Tβ, u, Fβ, hΘβ, hu, hFβ, hFβi⟩ := hTβ
  obtain ⟨Θt, Tt, v, Ft, hΘt, hv, hFt, hFti⟩ := hTt
  have h1A : (Pi.single i 1 : ι → K) ∈ lieLattice A zA := (hprimA 1).2 ⟨1, map_one _⟩
  have h1B : (Pi.single i 1 : ι → K) ∈ lieLattice B zB := (hprimB 1).2 ⟨1, map_one _⟩
  have hu' : tB i * σ₀ (u i) = φ i β * tA i :=
    tangent_entry_of_family_lift (O := O) hΘβ hzB hperA hperB htB Fβ hFβ hu i (hFβi i)
  have hv' : tA i * σ₀ (v i) = φ i ((N : E) * β⁻¹) * tB i :=
    tangent_entry_of_family_lift (O := O) hΘt hzA hperB hperA htA Ft hFt hv i (hFti i)
  have huv : u i * v i = ((N : ℤ) : K) := by
    refine tangent_entries_mul_eq_of_lifts σ₀ i (htA i) (htB i) (N : ℤ) hu' hv' ?_
    rw [← hφ, mul_assoc, inv_mul_cancel₀ hβ0, mul_one, hφN]
    simp
  have hnc : (((N : ℤ) : K)) * c i = τ (δ : E) * u i := by
    refine tangent_entry_smul_eq_of_lifts σ₀ i (htB i) (N : ℤ) (τ (δ : E)) hcα hu' ?_
    have h := congrArg (φ i) hrel
    rw [hφ, hφ, hφN, hφτ (δ : E)] at h
    simpa using h
  obtain ⟨U, hU⟩ := single_mem_range_of_transport hΘβ hu i h1A fun x hx ↦ (hprimB x).1 hx
  obtain ⟨W, hW⟩ := single_mem_range_of_transport hΘt hv i h1B fun x hx ↦ (hprimA x).1 hx
  refine ⟨U, W, ?_, ?_⟩
  · apply RingOfIntegers.coe_injective
    push_cast
    change algebraMap (𝓞 K) K U * algebraMap (𝓞 K) K W = _
    rw [hU, hW, huv]
    simp
  · rw [hnc]
    congr 1
    exact hU.symm

/-- **Theorem 2.2 of Yuan–Zhang from the lifts of the multiplications.** -/
theorem hodgeMarkedHeight_eq_of_cm_lifts_gen
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzB : IsLieChart B (genericBase K) VB zB mB)
    (hzA' : IsLieChart A' (genericBase K) VA' zA' mA')
    (hzB' : IsLieChart B' (genericBase K) VB' zB' mB')
    (τ τ' : E →+* K) (i : ι)
    (hprimA : ∀ x : K, (Pi.single i x : ι → K) ∈ lieLattice A zA ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    (hprimB : ∀ x : K, (Pi.single i x : ι → K) ∈ lieLattice B zB ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    (hprimA' : ∀ x : K, (Pi.single i x : ι → K) ∈ lieLattice A' zA' ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    (hprimB' : ∀ x : K, (Pi.single i x : ι → K) ∈ lieLattice B' zB' ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    -- diagonal period data at every embedding (the values), and at `σ₀` (the data)
    (tA tA' tB tB' : (K →+* ℂ) → ι → ℂ)
    (htA : ∀ σ j, tA σ j ≠ 0) (htA' : ∀ σ j, tA' σ j ≠ 0) (htB : ∀ σ j, tB σ j ≠ 0)
    (htB' : ∀ σ j, tB' σ j ≠ 0)
    {σ₀ : K →+* ℂ} {eA : (ι → ℂ) →+ (Over.mk (complexBase σ₀) ⟶ A)}
    {eB : (ι → ℂ) →+ (Over.mk (complexBase σ₀) ⟶ B)}
    {eA' : (ι → ℂ) →+ (Over.mk (complexBase σ₀) ⟶ A')}
    {eB' : (ι → ℂ) →+ (Over.mk (complexBase σ₀) ⟶ B')}
    (hperA : IsDiagonalPeriodFamily A zA σ₀ eA (tA σ₀))
    (hperB : IsDiagonalPeriodFamily B zB σ₀ eB (tB σ₀))
    (hperA' : IsDiagonalPeriodFamily A' zA' σ₀ eA' (tA' σ₀))
    (hperB' : IsDiagonalPeriodFamily B' zB' σ₀ eB' (tB' σ₀))
    -- the lifts: multiplicative characters of `E` on each line, `τ`, `τ'` on the `i`-th
    {φ φ' : ι → E → ℂ} (hφ : ∀ j, ∀ x y : E, φ j (x * y) = φ j x * φ j y)
    (hφ' : ∀ j, ∀ x y : E, φ' j (x * y) = φ' j x * φ' j y)
    (hφτ : ∀ x : E, φ i x = σ₀ (τ x)) (hφτ' : ∀ x : E, φ' i x = σ₀ (τ' x))
    -- the ideals and the multiplications, on both sides
    (I J : FractionalIdeal (𝓞 E)⁰ E) (hI : I ≠ 0) (hJ : J ≠ 0)
    (hAB : ∀ γ : E, γ ≠ 0 → spanSingleton (𝓞 E)⁰ γ * I ≤ J →
      HasDiagonalLiftedTransport zA zB σ₀ eA eB fun j ↦ φ j γ)
    (hBA : ∀ γ : E, γ ≠ 0 → spanSingleton (𝓞 E)⁰ γ * J ≤ I →
      HasDiagonalLiftedTransport zB zA σ₀ eB eA fun j ↦ φ j γ)
    (hB'A' : ∀ γ : E, γ ≠ 0 → spanSingleton (𝓞 E)⁰ γ * I ≤ J →
      HasDiagonalLiftedTransport zB' zA' σ₀ eB' eA' fun j ↦ φ' j γ)
    (hA'B' : ∀ γ : E, γ ≠ 0 → spanSingleton (𝓞 E)⁰ γ * J ≤ I →
      HasDiagonalLiftedTransport zA' zB' σ₀ eA' eB' fun j ↦ φ' j γ)
    -- the isogeny `α`: tangent entries of its two transports
    {α : E} (hα : α ≠ 0) (hαIJ : spanSingleton (𝓞 E)⁰ α * I ≤ J) {c c' : ι → K}
    (hcα : tB σ₀ i * σ₀ (c i) = φ i α * tA σ₀ i)
    (hcα' : tA' σ₀ i * σ₀ (c' i) = φ' i α * tB' σ₀ i)
    (harch : ∀ σ : K →+* ℂ,
      ‖tB σ i‖ * ‖tB' σ i‖ * ‖σ (c i)‖ = ‖tA σ i‖ * ‖tA' σ i‖ * ‖σ (c' i)‖) :
    hodgeMarkedHeight K tB tB' i = hodgeMarkedHeight K tA tA' i := by
  have hφα : φ i α ≠ 0 := by
    rw [hφτ]
    exact (map_ne_zero σ₀).2 ((map_ne_zero τ).2 hα)
  have hφα' : φ' i α ≠ 0 := by
    rw [hφτ']
    exact (map_ne_zero σ₀).2 ((map_ne_zero τ').2 hα)
  have hci : c i ≠ 0 := by
    rintro h0
    rw [h0, map_zero, mul_zero] at hcα
    exact mul_ne_zero hφα (htA σ₀ i) hcα.symm
  have hci' : c' i ≠ 0 := by
    rintro h0
    rw [h0, map_zero, mul_zero] at hcα'
    exact mul_ne_zero hφα' (htB' σ₀ i) hcα'.symm
  have hφN (n : ℕ) : φ i (n : E) = n := by rw [hφτ]; simp
  have hφN' (n : ℕ) : φ' i (n : E) = n := by rw [hφτ']; simp
  -- the finite places
  have hfin : |Algebra.norm ℚ (c i)| = |Algebra.norm ℚ (c' i)| := by
    refine abs_norm_eq_of_local_factorisations τ τ' hci hci' fun p hp ↦ ?_
    obtain ⟨β, N, δ, hβ0, hN0, hpN, hδ0, hβIJ, hβtJI, hrel, -⟩ :=
      exists_primeToP_elements I J hI hJ hα hαIJ hp
    have hNE : (N : E) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    have hβt0 : (N : E) * β⁻¹ ≠ 0 := mul_ne_zero hNE (inv_ne_zero hβ0)
    obtain ⟨U, W, hUW, hnc⟩ := exists_int_factorisation_of_lifts_gen hzA hzB τ i hprimA hprimB
      hperA hperB (htA σ₀) (htB σ₀) hφ hφτ hφN hβ0 hrel (hAB β hβ0 hβIJ) (hBA _ hβt0 hβtJI) hcα
    obtain ⟨U', W', hUW', hnc'⟩ := exists_int_factorisation_of_lifts_gen hzB' hzA' τ' i hprimB'
      hprimA' hperB' hperA' (htB' σ₀) (htA' σ₀) hφ' hφτ' hφN' hβ0 hrel (hB'A' β hβ0 hβIJ)
      (hA'B' _ hβt0 hβtJI) hcα'
    have hpNz : ¬(p : ℤ) ∣ (N : ℤ) := fun h ↦ hpN (Int.natCast_dvd_natCast.mp h)
    exact ⟨(δ : E), N, N, N, N, U, W, U', W', by exact_mod_cast hδ0, hpNz, hpNz, hpNz, hpNz,
      hUW, hUW', hnc, hnc'⟩
  have h1 := hodgeMarkedHeight_sub_eq_log_norm_of_dual_homs tA tA' tB tB' c c' i
    (fun σ ↦ htA σ i) (fun σ ↦ htA' σ i) (fun σ ↦ htB σ i) (fun σ ↦ htB' σ i) hci hci' harch
  have h3 : |(Algebra.norm ℚ (c' i) : ℝ)| = |(Algebra.norm ℚ (c i) : ℝ)| := by
    rw [← Rat.cast_abs, ← Rat.cast_abs, hfin]
  rw [h3, sub_self, zero_div] at h1
  exact sub_eq_zero.mp h1

end New.Arakelov
