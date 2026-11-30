import Lib.General.Algebra.IntegralPowerSeries
import Lib.General.Algebra.LevelModulus
import Lib.General.Algebra.SeriesCongruences
import Lib.Weil.Construction.FourierInversion

/-!
# Finite-jet module criterion for the physical theta dictionary

Formalisation of GoldbachResearch PR `#1426` (roadmap §10.12),
`physical-jet-module-criterion.md` (§§1–5) and `level-prime-jet-image-proof.md` (§§1, 5–7):

1. **Exact local finite-jet criterion (`physical-jet-module-criterion.md` §1, eqs. (1)–(3)):**
   for truncated jet space `JetSpace X d K = {α : X →₀ ℕ // α.degree ≤ d} → K`, Hermitian frame
   lattice `jetFrameLattice d f T = B(A_d)` (`B(h) = f(z) h(T(z)) mod (z)^{d+1}`), and finite
   `K`-linear functional list `C`, a finite jet-image inclusion `𝔞 • (c • M) ≤ N ≤ c • M` implies
   the exact fractional-ideal sandwich `𝔞 • (c • I_C(M)) ≤ I_C(N) ≤ c • I_C(M)` over any
   commutative ring `R`, and over `valRingCp p ⊆ ℂ_[p]` transfers any formal witness `m ∈ M` to an
   actual generator `u_j` with exact cokernel loss `‖a‖` (zero loss when `a = 1`).
2. **Integral-comparison certificates (`physical-jet-module-criterion.md` §2 &
   `level-prime-jet-image-proof.md` §5):** matrix representation `U` in the basis `B(T^β)` gives
   `N ≤ c • M`; the adjugate identity (`Matrix.mul_adjugate`) gives `δ • (c • M) ≤ N` for every
   maximal minor `δ` (hence `minorIdeal U • (c • M) ≤ N`); over any local ring, invertible
   residue-field reduction of a maximal minor yields exact saturation `N = c • M` (Nakayama); and
   flat base change along `φ : R →+* valRingCp p` carries finite-DVR certificates directly to
   `valRingCp p` without invoking DVR Smith theory on `valRingCp p`.
3. **Harmless frame and parameter changes & two essential limits (`physical-jet-module-criterion.md`
   §3):** multiplying `f` by an integral unit `w(T)` (`B(w A_d) = B(A_d)`) and composing `T` with
   an integral formal automorphism `ψ` fixing `0` preserve `jetFrameLattice d f T`, whereas
   single-section coefficients are not unit-invariant (`1` vs `1 + T`) and non-integral Gaussian
   regaugings `exp(p⁻¹ X²)` do not preserve `R[z]/(z)³`.
4. **Sharp adversarial example (`physical-jet-module-criterion.md` §4):** `{1, p^a X}` spans
   `JetSpace Unit 1 ℂ_[p]` over `ℂ_[p]` and is integral, yet has exact cokernel loss `p^a` on the
   degree-1 functional.
5. **Multi-cell products, off-`M` unit scaling, norm-similitude limit `M_M = M_1`, and global
   section dimension obstruction (`level-prime-jet-image-proof.md` §§1, 5–7):** exact `(c / d_β)^t`
   tensor scaling, marginal-`l` invariance under off-`M` unit rescaling, coefficientwise limit
   `f(a_j z) / f(z)^{N_j} → f(z)` proving `f(z) ∈ (valRingCp p)[[T]]ˣ` and `M_M = M_1` at `p ∣ M`,
   and the residue-dimension obstruction `D + 1 > p'`.
6. **All-prime physical Weil / Fourier jet-image inclusion:** for every CM field `E`, copy type `ι`,
   per-place scale `s_τ`, prime `p` (including `p ∣ M`), and `p`-integral periodic Heisenberg vector
   `F`, `ιₚ(M^(f·#ι) · vacElem (finVec y)) · jetTrunc d ((V.jetSeriesPi s_τ F).map ιₚ)` lies in
   the `valRingCp p`-span of the actual `modDatum` indicator jets (routing live through
   `BoundAttained.lean`).

Removed unreferenced standalone helpers (named superseders): `norm_sandwich_of_jetInclusion`
(superseded by `exists_norm_le_of_smul_mem_span`), `minorIdeal` /
`minorIdeal_smul_le_span_of_matrix_repr` (superseded by `det_smul_le_span_of_matrix_repr`),
`eq_smul_of_residue_det_ne_zero` (superseded by
`LevelPrimeJetImage.exists_unit_minor_and_span_eq_smul_of_residue_span_top`),
`baseChange_det_smul_le_span` (superseded by `LevelPrimeJetImage.levelPrime_smallJet_exact_general`),
`jetFrameLattice_comp_equiv` (superseded by
`LevelPrimeJetImage.jetFrameLattice_eq_integralJetSpace_of_truncUnit`),
`prod_cells_mem_span_of_mem_span` (superseded by
`LevelPrimeJetImage.jetTrunc_prod_cells_mem_span_of_jetTrunc_mem_span`), and
`norm_coeff_rescale_marginal_eq` (superseded by
`PhysicalThetaTransport.coeff_unitRescale_eq_profileProd_mul`).
-/

noncomputable section

namespace New

namespace JetModuleCriterion

open Finset Finsupp MvPowerSeries IsUltrametricDist

/-! ## §1. Truncated jet space, frame lattice, and exact local criterion (eqs. (1)–(3)) -/

section LocalCriterion

/-- Multi-indices of total degree at most `d`. -/
abbrev JetIdx (X : Type*) (d : ℕ) : Type _ := {α : X →₀ ℕ // α.degree ≤ d}

noncomputable instance instFintypeJetIdx {X : Type*} [Fintype X] (d : ℕ) :
    Fintype (JetIdx X d) :=
  (Finsupp.finite_of_degree_le d).fintype

/-- The finite-dimensional `d`-jet space `K[z]/(z)^{d+1}` represented by coordinates on
`{α : X →₀ ℕ // α.degree ≤ d}`. -/
abbrev JetSpace (X : Type*) (d : ℕ) (K : Type*) : Type _ := JetIdx X d → K

/-- The `K`-linear truncation map `MvPowerSeries X K →ₗ[K] JetSpace X d K` reading coefficients of
total degree `≤ d`. -/
def jetTrunc {X K : Type*} [CommRing K] (d : ℕ) :
    MvPowerSeries X K →ₗ[K] JetSpace X d K :=
  LinearMap.pi fun α : JetIdx X d ↦ MvPowerSeries.coeff α.1

@[simp]
lemma jetTrunc_apply {X K : Type*} [CommRing K] (d : ℕ) (F : MvPowerSeries X K)
    (α : JetIdx X d) : jetTrunc d F α = MvPowerSeries.coeff α.1 F := rfl

/-- The `d`-jet of a product `f * g` depends only on the coefficients of `g` of degree `≤ d`. -/
lemma jetTrunc_mul_eq_of_coeff_eq {X K : Type*} [CommRing K] (d : ℕ) (f g₁ g₂ : MvPowerSeries X K)
    (h : ∀ α : X →₀ ℕ, α.degree ≤ d → MvPowerSeries.coeff α g₁ = MvPowerSeries.coeff α g₂) :
    jetTrunc d (f * g₁) = jetTrunc d (f * g₂) := by
  classical
  ext ⟨α, hα⟩
  simp only [jetTrunc_apply, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun xy hxy ↦ ?_
  have hsum : xy.1.degree + xy.2.degree = α.degree := by
    have h1 := congrArg Finsupp.degree (HasAntidiagonal.mem_antidiagonal.1 hxy)
    simpa [map_add] using h1
  rw [h xy.2 (by omega)]

/-- A product of `k` series with zero constant term vanishes in all degrees `< k`. -/
lemma coeff_pow_eq_zero_of_degree_lt {X K : Type*} [CommRing K] {s : MvPowerSeries X K}
    (hs0 : MvPowerSeries.constantCoeff s = 0) :
    ∀ {k : ℕ} {α : X →₀ ℕ}, α.degree < k → MvPowerSeries.coeff α (s ^ k) = 0 := by
  classical
  intro k
  induction k with
  | zero => intro α hα; omega
  | succ k ih =>
    intro α hα
    rw [pow_succ, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun xy hxy ↦ ?_
    have hsum : xy.1.degree + xy.2.degree = α.degree := by
      have h1 := congrArg Finsupp.degree (HasAntidiagonal.mem_antidiagonal.1 hxy)
      simpa [map_add] using h1
    by_cases h2 : xy.2 = 0
    · rw [h2, MvPowerSeries.coeff_zero_eq_constantCoeff, hs0, mul_zero]
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 h2
      have h2pos : 1 ≤ xy.2.degree := by
        have hle : xy.2 i ≤ xy.2.degree := by
          rw [Finsupp.degree_apply]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.2 hi)
        have hi' : 0 < xy.2 i := Nat.pos_of_ne_zero hi
        omega
      rw [ih (by omega), zero_mul]

/-- A monomial `T ^ β` in series with zero constant term vanishes in all degrees `< β.degree`. -/
lemma coeff_monomial_prod_eq_zero_of_degree_lt {X K : Type*} [CommRing K]
    {T : X → MvPowerSeries X K} (hT0 : ∀ i, MvPowerSeries.constantCoeff (T i) = 0)
    (β : X →₀ ℕ) :
    ∀ {α : X →₀ ℕ}, α.degree < β.degree →
      MvPowerSeries.coeff α (β.prod fun i k ↦ (T i) ^ k) = 0 := by
  classical
  induction β using Finsupp.induction with
  | zero => intro α hα; simp at hα
  | single_add i k β hi hk ih =>
    intro α hα
    have hprod : ((Finsupp.single i k + β).prod fun x n ↦ (T x) ^ n) =
        (T i) ^ k * (β.prod fun x n ↦ (T x) ^ n) := by
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      simp [Finsupp.prod_single_index]
    have hdeg : (Finsupp.single i k + β).degree = k + β.degree := by simp [map_add]
    rw [hprod, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun xy hxy ↦ ?_
    have hsum : xy.1.degree + xy.2.degree = α.degree := by
      have h1 := congrArg Finsupp.degree (HasAntidiagonal.mem_antidiagonal.1 hxy)
      simpa [map_add] using h1
    by_cases h1 : xy.1.degree < k
    · rw [coeff_pow_eq_zero_of_degree_lt (hT0 i) h1, zero_mul]
    · rw [ih (by omega), mul_zero]

/-- The Hermitian frame-and-coordinate map `B(h) = f(z) · h(T(z)) mod (z)^{d+1}`
(`physical-jet-module-criterion.md` §1) as an `R`-linear map `MvPowerSeries X R →ₗ[R] JetSpace X d K`. -/
def jetFrameMap {X R K : Type*} [Finite X] [CommRing R] [CommRing K] [Algebra R K] (d : ℕ)
    (f : MvPowerSeries X K) {T : X → MvPowerSeries X K}
    (hT0 : ∀ i, MvPowerSeries.constantCoeff (T i) = 0) :
    MvPowerSeries X R →ₗ[R] JetSpace X d K where
  toFun h := jetTrunc d (f * (MvPowerSeries.map (algebraMap R K) h).subst T)
  map_add' h₁ h₂ := by
    have hT : MvPowerSeries.HasSubst T := MvPowerSeries.hasSubst_of_constantCoeff_zero hT0
    rw [map_add, MvPowerSeries.subst_add hT, mul_add, map_add]
  map_smul' r h := by
    have hT : MvPowerSeries.HasSubst T := MvPowerSeries.hasSubst_of_constantCoeff_zero hT0
    change jetTrunc d (f * (MvPowerSeries.map (algebraMap R K) (r • h)).subst T) =
      r • jetTrunc d (f * (MvPowerSeries.map (algebraMap R K) h).subst T)
    have hC : (MvPowerSeries.C (algebraMap R K r)).subst T = MvPowerSeries.C (algebraMap R K r) := by
      simp
    rw [MvPowerSeries.smul_eq_C_mul, (MvPowerSeries.map (algebraMap R K)).map_mul,
      MvPowerSeries.map_C, MvPowerSeries.subst_mul hT, hC, mul_left_comm,
      ← MvPowerSeries.smul_eq_C_mul, map_smul, algebraMap_smul]

/-- The geometric `R`-lattice `M = B(A_d) ⊆ JetSpace X d K` (`physical-jet-module-criterion.md` §1),
defined as the image of `jetFrameMap d f T`. -/
def jetFrameLattice {X R K : Type*} [Finite X] [CommRing R] [CommRing K] [Algebra R K] (d : ℕ)
    (f : MvPowerSeries X K) {T : X → MvPowerSeries X K}
    (hT0 : ∀ i, MvPowerSeries.constantCoeff (T i) = 0) :
    Submodule R (JetSpace X d K) :=
  LinearMap.range (jetFrameMap (R := R) d f hT0)

/-- The `d`-jet of `h(T)` equals the `d`-jet of the finite polynomial truncation
`∑_{|β| ≤ d} coeff β h · T^β`. -/
lemma coeff_subst_eq_sum_jetIdx {X K : Type*} [Fintype X] [CommRing K] (d : ℕ)
    {T : X → MvPowerSeries X K} (hT0 : ∀ i, MvPowerSeries.constantCoeff (T i) = 0)
    (h : MvPowerSeries X K) {α : X →₀ ℕ} (hα : α.degree ≤ d) :
    MvPowerSeries.coeff α (h.subst T) =
      ∑ β : JetIdx X d, MvPowerSeries.coeff β.1 h *
        MvPowerSeries.coeff α (β.1.prod fun i k ↦ (T i) ^ k) := by
  classical
  have hT : MvPowerSeries.HasSubst T := MvPowerSeries.hasSubst_of_constantCoeff_zero hT0
  rw [MvPowerSeries.coeff_subst hT]
  rw [finsum_eq_sum_of_support_subset _ (s := (Finsupp.finite_of_degree_le d).toFinset)]
  · refine Finset.sum_bij (fun β hβ ↦ ⟨β, (Finsupp.finite_of_degree_le d).mem_toFinset.1 hβ⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ congrArg Subtype.val heq)
      (fun β _ ↦ ⟨β.1, (Finsupp.finite_of_degree_le d).mem_toFinset.2 β.2, rfl⟩)
      (fun _ _ ↦ smul_eq_mul _ _)
  · intro β hβ
    rw [Function.mem_support] at hβ
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    change β.degree ≤ d
    by_contra hgt
    exact hβ (by
      rw [smul_eq_mul, coeff_monomial_prod_eq_zero_of_degree_lt hT0 β (by omega), mul_zero])

/-- The monomial basis `B(T^β) = jetTrunc d (f * T^β)` (`|β| ≤ d`) of `jetFrameLattice d f T`. -/
def jetFrameBasis {X K : Type*} [CommRing K] (d : ℕ) (f : MvPowerSeries X K)
    (T : X → MvPowerSeries X K) (β : JetIdx X d) : JetSpace X d K :=
  jetTrunc d (f * β.1.prod fun i k ↦ (T i) ^ k)

/-- Expansion of a framed finite jet in its monomial coordinates. -/
lemma jetFrameMap_eq_sum_basis {X R K : Type*} [Fintype X] [CommRing R] [CommRing K]
    [Algebra R K] (d : ℕ) (f : MvPowerSeries X K) {T : X → MvPowerSeries X K}
    (hT0 : ∀ i, MvPowerSeries.constantCoeff (T i) = 0) (h : MvPowerSeries X R) :
    jetFrameMap (R := R) d f hT0 h =
      ∑ β : JetIdx X d, MvPowerSeries.coeff β.1 h • jetFrameBasis d f T β := by
  classical
  have h_poly :
      jetTrunc d (f * (MvPowerSeries.map (algebraMap R K) h).subst T) =
        jetTrunc d (f * ∑ β : JetIdx X d,
          algebraMap R K (MvPowerSeries.coeff β.1 h) • (β.1.prod fun i k ↦ (T i) ^ k)) := by
    refine jetTrunc_mul_eq_of_coeff_eq d f _ _ fun α hα ↦ ?_
    rw [coeff_subst_eq_sum_jetIdx d hT0 _ hα, map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [MvPowerSeries.coeff_map, map_smul, smul_eq_mul]
  change jetTrunc d (f * (MvPowerSeries.map (algebraMap R K) h).subst T) = _
  rw [h_poly, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [mul_smul_comm, map_smul, algebraMap_smul]
  rfl

/-- `jetFrameLattice d f T` is finitely generated over `R` by the monomial jets `B(T^β)` for
`|β| ≤ d` (`physical-jet-module-criterion.md` §§1–2). -/
lemma jetFrameLattice_eq_span_basis {X R K : Type*} [Fintype X] [CommRing R] [CommRing K]
    [Algebra R K] (d : ℕ) (f : MvPowerSeries X K) {T : X → MvPowerSeries X K}
    (hT0 : ∀ i, MvPowerSeries.constantCoeff (T i) = 0) :
    jetFrameLattice (R := R) d f hT0 = Submodule.span R (Set.range (jetFrameBasis d f T)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨h, rfl⟩
    rw [jetFrameMap_eq_sum_basis]
    exact Submodule.sum_mem _ fun β _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨β, rfl⟩
    refine ⟨MvPowerSeries.monomial β.1 1, ?_⟩
    change jetTrunc d (f * (MvPowerSeries.map (algebraMap R K) (MvPowerSeries.monomial β.1 1)).subst T) =
      jetTrunc d (f * β.1.prod fun i k ↦ (T i) ^ k)
    congr 2
    rw [MvPowerSeries.map_monomial, map_one, ← MvPolynomial.coe_monomial,
      MvPowerSeries.subst_coe, MvPolynomial.aeval_monomial, map_one, one_mul]

/-- The fractional `R`-ideal `I_C(V)` (`physical-jet-module-criterion.md` §1) generated by all
entries `C_i(v)` (`i : I`, `v ∈ V`) of a family `C` of `K`-linear functionals on `V`. -/
def coeffIdeal {R K V I : Type*} [CommRing R] [CommRing K] [Algebra R K] [AddCommGroup V]
    [Module K V] [Module R V] [IsScalarTower R K V]
    (C : I → (V →ₗ[K] K)) (W : Submodule R V) : Submodule R K :=
  ⨆ i : I, Submodule.map ((C i).restrictScalars R) W

private lemma mem_coeffIdeal_of_mem {R K V I : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
    {C : I → (V →ₗ[K] K)} {W : Submodule R V} {v : V} (hv : v ∈ W) (i : I) :
    C i v ∈ coeffIdeal C W :=
  Submodule.mem_iSup_of_mem i ⟨v, hv, rfl⟩

/-- Upper half of eq. (2) (`physical-jet-module-criterion.md` §1): if `N ≤ c • M`, then
`I_C(N) ≤ c • I_C(M)` over any commutative ring `R`. -/
private lemma coeffIdeal_le_smul_of_le {R K V I : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
    (C : I → (V →ₗ[K] K)) {M N : Submodule R V} {c : K}
    (hNM : N ≤ Submodule.map (LinearMap.lsmul K V c |>.restrictScalars R) M) :
    coeffIdeal C N ≤ Submodule.map (LinearMap.lsmul K K c |>.restrictScalars R) (coeffIdeal C M) := by
  refine iSup_le fun i ↦ ?_
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨m, hm, rfl⟩ := hNM hv
  refine ⟨C i m, mem_coeffIdeal_of_mem hm i, ?_⟩
  simp

/-- Lower half of eq. (2) (`physical-jet-module-criterion.md` §1): if `𝔞 • (c • M) ≤ N` for an
ideal `𝔞 : Ideal R`, then `𝔞 • (c • I_C(M)) ≤ I_C(N)` over any commutative ring `R`. -/
private lemma ideal_smul_coeffIdeal_le_of_le {R K V I : Type*} [CommRing R] [CommRing K]
    [Algebra R K] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
    (C : I → (V →ₗ[K] K)) {M N : Submodule R V} {c : K} {𝔞 : Ideal R}
    (hMN : 𝔞 • Submodule.map (LinearMap.lsmul K V c |>.restrictScalars R) M ≤ N) :
    𝔞 • Submodule.map (LinearMap.lsmul K K c |>.restrictScalars R) (coeffIdeal C M) ≤
      coeffIdeal C N := by
  rw [Submodule.smul_le]
  intro a ha _ hx
  obtain ⟨y, hy, rfl⟩ := hx
  have h_le : coeffIdeal C M ≤
      Submodule.comap (LinearMap.lsmul K K (algebraMap R K a * c) |>.restrictScalars R)
        (coeffIdeal C N) := by
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨m, hm, rfl⟩
    have h_in_N : a • (c • m) ∈ N :=
      hMN (Submodule.smul_mem_smul ha ⟨m, hm, rfl⟩)
    have hC := mem_coeffIdeal_of_mem (C := C) h_in_N i
    change (algebraMap R K a * c) * C i m ∈ coeffIdeal C N
    have h_eq : C i (a • (c • m)) = (algebraMap R K a * c) * C i m := by
      rw [← algebraMap_smul K a (c • m), map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
    rwa [← h_eq]
  change a • (c * y) ∈ coeffIdeal C N
  rw [Algebra.smul_def, ← mul_assoc]
  exact h_le hy

/-- **Exact local ideal sandwich** (`physical-jet-module-criterion.md` §1 eq. (2)):
from `𝔞 • (c • M) ≤ N ≤ c • M`, conclude `𝔞 • (c • I_C(M)) ≤ I_C(N) ≤ c • I_C(M)`. -/
theorem coeffIdeal_sandwich {R K V I : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
    (C : I → (V →ₗ[K] K)) {M N : Submodule R V} {c : K} {𝔞 : Ideal R}
    (h_low : 𝔞 • Submodule.map (LinearMap.lsmul K V c |>.restrictScalars R) M ≤ N)
    (h_high : N ≤ Submodule.map (LinearMap.lsmul K V c |>.restrictScalars R) M) :
    𝔞 • Submodule.map (LinearMap.lsmul K K c |>.restrictScalars R) (coeffIdeal C M) ≤
        coeffIdeal C N ∧
      coeffIdeal C N ≤
        Submodule.map (LinearMap.lsmul K K c |>.restrictScalars R) (coeffIdeal C M) :=
  ⟨ideal_smul_coeffIdeal_le_of_le C h_low, coeffIdeal_le_smul_of_le C h_high⟩

/-- **Ultrametric point-to-generator transfer** (`physical-jet-module-criterion.md` §1 eq. (3),
upper valuation / lower norm half over `valRingCp p ⊆ ℂ_[p]`):
if `a • (c • m)` lies in the `valRingCp p`-span of a finite family `u : J → V`, then for ANY
`ℂ_[p]`-linear functional `L : V →ₗ[ℂ_[p]] ℂ_[p]`, some generator `u j` satisfies
`‖(a : ℂ_[p]) * c * L m‖ ≤ ‖L (u j)‖`. -/
theorem exists_norm_le_of_smul_mem_span {p : ℕ} [Fact p.Prime] {V J : Type*} [Fintype J]
    [AddCommGroup V] [Module ℂ_[p] V] [Module (valRingCp p) V]
    [IsScalarTower (valRingCp p) ℂ_[p] V]
    {u : J → V} {a : valRingCp p} {c : ℂ_[p]} {m : V}
    (hmem : a • (c • m) ∈ Submodule.span (valRingCp p) (Set.range u))
    (L : V →ₗ[ℂ_[p]] ℂ_[p]) :
    (IsEmpty J → L (a • (c • m)) = 0) ∧
      (Nonempty J → ∃ j : J, ‖(a : ℂ_[p]) * c * L m‖ ≤ ‖L (u j)‖) := by
  classical
  have hL_eq : L (a • (c • m)) = (a : ℂ_[p]) * c * L m := by
    rw [← algebraMap_smul ℂ_[p] a (c • m), map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
    rfl
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (valRingCp p)).1 hmem
  constructor
  · intro hEmpty
    have hr0 : a • (c • m) = 0 := by
      rw [← hr]
      exact Finset.sum_eq_zero fun j _ ↦ hEmpty.elim j
    rw [hr0, map_zero]
  · intro hNe
    obtain ⟨j₀, hj₀⟩ := Finite.exists_max fun j : J ↦ ‖L (u j)‖
    refine ⟨j₀, ?_⟩
    rw [← hL_eq, ← hr, map_sum]
    refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ ↦ ?_
    have hsmul : L (r j • u j) = (r j : ℂ_[p]) * L (u j) := by
      rw [← algebraMap_smul ℂ_[p] (r j) (u j), map_smul, smul_eq_mul]; rfl
    rw [hsmul, norm_mul]
    calc ‖(r j : ℂ_[p])‖ * ‖L (u j)‖ ≤ 1 * ‖L (u j)‖ :=
          mul_le_mul_of_nonneg_right (r j).property (norm_nonneg _)
      _ = ‖L (u j)‖ := one_mul _
      _ ≤ ‖L (u j₀)‖ := hj₀ j

end LocalCriterion

/-! ## §2. Matrix, adjugate-minor, mod-`𝔪` Nakayama, and flat-base-change certificates -/

section Certificates

/-- **Integrality upper inclusion** (`physical-jet-module-criterion.md` §2):
if `u j = c • ∑ β, U β j • b β` with entries `U β j ∈ R`, then `span_R u ≤ c • span_R b`. -/
private lemma span_le_smul_of_matrix_repr {R K V ι J : Type*} [Fintype ι] [CommRing R] [CommRing K]
    [Algebra R K] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
    {b : ι → V} {u : J → V} {c : K} (U : Matrix ι J R)
    (hU : ∀ j : J, u j = c • ∑ β : ι, U β j • b β) :
    Submodule.span R (Set.range u) ≤
      Submodule.map (LinearMap.lsmul K V c |>.restrictScalars R)
        (Submodule.span R (Set.range b)) := by
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  refine ⟨∑ β : ι, U β j • b β, Submodule.sum_mem _ fun β _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩), (hU j).symm⟩

/-- **Adjugate / maximal-minor lower inclusion** (`physical-jet-module-criterion.md` §2):
for any square column selection `col : ι → J`, writing `U_sub = U.submatrix id col` and
`δ = U_sub.det`, the adjugate identity `U_sub * adjugate U_sub = δ • 1` proves
`δ • (c • span_R b) ≤ span_R u`. -/
theorem det_smul_le_span_of_matrix_repr {R K V ι J : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing K] [Algebra R K] [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V] {b : ι → V} {u : J → V} {c : K} (U : Matrix ι J R)
    (hU : ∀ j : J, u j = c • ∑ β : ι, U β j • b β) (col : ι → J) :
    let δ : R := (U.submatrix id col).det
    Ideal.span {δ} •
      Submodule.map (LinearMap.lsmul K V c |>.restrictScalars R)
        (Submodule.span R (Set.range b)) ≤
      Submodule.span R (Set.range u) := by
  intro δ
  set A : Matrix ι ι R := U.submatrix id col
  have hadj : A * A.adjugate = δ • (1 : Matrix ι ι R) := Matrix.mul_adjugate A
  have h_basis (γ : ι) : δ • (c • b γ) ∈ Submodule.span R (Set.range u) := by
    have h_comb : ∑ i : ι, A.adjugate i γ • u (col i) = δ • (c • b γ) := by
      have h_step (i : ι) :
          A.adjugate i γ • u (col i) =
            c • ∑ β : ι, (A.adjugate i γ * U β (col i)) • b β := by
        rw [hU (col i), smul_comm (A.adjugate i γ) c, Finset.smul_sum]
        congr 1
        exact Finset.sum_congr rfl fun β _ ↦ smul_smul _ _ _
      simp_rw [h_step, ← Finset.smul_sum]
      rw [Finset.sum_comm]
      have h_inner (β : ι) : (∑ i : ι, (A.adjugate i γ * U β (col i)) • b β) =
          (if β = γ then δ else 0) • b β := by
        rw [← Finset.sum_smul]
        congr 1
        have h_entry := congrFun (congrFun hadj β) γ
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero] at h_entry
        calc ∑ i : ι, A.adjugate i γ * U β (col i)
            = ∑ i : ι, A β i * A.adjugate i γ :=
              Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
          _ = if β = γ then δ else 0 := h_entry
      simp_rw [h_inner, ite_smul, zero_smul]
      rw [Finset.sum_ite_eq' Finset.univ γ]
      simp [smul_comm δ c]
    rw [← h_comb]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨col i, rfl⟩)
  rw [Submodule.smul_le]
  rintro r hr _ ⟨m, hm, rfl⟩
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.1 hr
  have h_in : δ • (c • m) ∈ Submodule.span R (Set.range u) := by
    revert hm
    refine Submodule.span_induction (p := fun m _ ↦ δ • (c • m) ∈ Submodule.span R (Set.range u))
      ?_ ?_ ?_ ?_
    · rintro _ ⟨γ, rfl⟩; exact h_basis γ
    · simp
    · intro x y _ _ hx hy
      rw [smul_add, smul_add]
      exact Submodule.add_mem _ hx hy
    · intro t x _ hx
      rw [smul_comm c t x, smul_comm δ t (c • x)]
      exact Submodule.smul_mem _ t hx
  change (δ * s) • (c • m) ∈ Submodule.span R (Set.range u)
  rw [mul_comm, mul_smul]
  exact Submodule.smul_mem _ s h_in

/-- **Exact saturation from a unit maximal minor** (`physical-jet-module-criterion.md` §2):
if `U.submatrix id col` has unit determinant in `R`, then `span_R u = c • span_R b` with zero
cokernel loss. -/
theorem eq_smul_of_isUnit_submatrix_det {R K V ι J : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing K] [Algebra R K] [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V] {b : ι → V} {u : J → V} {c : K} (U : Matrix ι J R)
    (hU : ∀ j : J, u j = c • ∑ β : ι, U β j • b β) (col : ι → J)
    (hunit : IsUnit (U.submatrix id col).det) :
    Submodule.span R (Set.range u) =
      Submodule.map (LinearMap.lsmul K V c |>.restrictScalars R)
        (Submodule.span R (Set.range b)) := by
  apply le_antisymm (span_le_smul_of_matrix_repr U hU)
  intro x hx
  have h1 : (1 : R) ∈ Ideal.span {(U.submatrix id col).det} := by
    rw [Ideal.span_singleton_eq_top.2 hunit]
    trivial
  have hmem := det_smul_le_span_of_matrix_repr U hU col (Submodule.smul_mem_smul h1 hx)
  simpa using hmem

end Certificates

/-! ## §3. Harmless frame & parameter changes and two essential limits -/

section FrameInvariance

/-- **Unit frame invariance** (`physical-jet-module-criterion.md` §3, `B(w A_d) = B(A_d)`):
multiplying the local frame `f` by `w(T)` for an integral unit `w : MvPowerSeries X R`
(`IsUnit (constantCoeff w)`) leaves `jetFrameLattice d f T` unchanged. -/
theorem jetFrameLattice_mul_unit {X R K : Type*} [Finite X] [CommRing R] [CommRing K]
    [Algebra R K] (d : ℕ) (f : MvPowerSeries X K) {T : X → MvPowerSeries X K}
    (hT0 : ∀ i, MvPowerSeries.constantCoeff (T i) = 0)
    {w : MvPowerSeries X R} (hw : IsUnit (MvPowerSeries.constantCoeff w)) :
    jetFrameLattice (R := R) d (f * (MvPowerSeries.map (algebraMap R K) w).subst T) hT0 =
      jetFrameLattice (R := R) d f hT0 := by
  have hT : MvPowerSeries.HasSubst T := MvPowerSeries.hasSubst_of_constantCoeff_zero hT0
  have hw_unit : IsUnit w := MvPowerSeries.isUnit_iff_constantCoeff.2 hw
  obtain ⟨wInv, hw_mul⟩ := hw_unit.exists_right_inv
  have h_eq (h : MvPowerSeries X R) :
      f * (MvPowerSeries.map (algebraMap R K) w).subst T *
          (MvPowerSeries.map (algebraMap R K) h).subst T =
        f * (MvPowerSeries.map (algebraMap R K) (w * h)).subst T := by
    rw [map_mul, MvPowerSeries.subst_mul hT, mul_assoc]
  apply le_antisymm
  · rintro _ ⟨h, rfl⟩
    refine ⟨w * h, ?_⟩
    change jetTrunc d (f * (MvPowerSeries.map (algebraMap R K) (w * h)).subst T) =
      jetTrunc d (f * (MvPowerSeries.map (algebraMap R K) w).subst T *
        (MvPowerSeries.map (algebraMap R K) h).subst T)
    rw [h_eq]
  · rintro _ ⟨h, rfl⟩
    refine ⟨wInv * h, ?_⟩
    change jetTrunc d (f * (MvPowerSeries.map (algebraMap R K) w).subst T *
        (MvPowerSeries.map (algebraMap R K) (wInv * h)).subst T) =
      jetTrunc d (f * (MvPowerSeries.map (algebraMap R K) h).subst T)
    rw [h_eq, ← mul_assoc, hw_mul, one_mul]

/-- **Negative control 1 (`physical-jet-module-criterion.md` §3, single section vs whole module):**
even for an integral unit `w = 1 + X`, multiplying the single section `h = 1` by `w` changes its
degree-1 coefficient from `0` to `1`. -/
lemma single_section_not_unit_invariant {R : Type*} [CommRing R] [Nontrivial R] :
    let w : MvPowerSeries Unit R := 1 + MvPowerSeries.X ()
    IsUnit (MvPowerSeries.constantCoeff w) ∧
      MvPowerSeries.coeff (Finsupp.single () 1) (1 : MvPowerSeries Unit R) = 0 ∧
      MvPowerSeries.coeff (Finsupp.single () 1) (w * 1) = 1 := by
  refine ⟨by simp [isUnit_one], by simp [MvPowerSeries.coeff_one], ?_⟩
  rw [mul_one, map_add, MvPowerSeries.coeff_one, MvPowerSeries.coeff_X]
  simp

/-- **Negative control 2 (`physical-jet-module-criterion.md` §3, non-integral Gaussian gauge):**
multiplying `f = 1` by `exp(p⁻¹ X²)` does NOT preserve `R[X]/(X)³` over `valRingCp p` because its
degree-2 coefficient is `p⁻¹ ∉ valRingCp p`. -/
theorem nonintegral_quadratic_gauge_not_preserving (p : ℕ) [hp : Fact p.Prime] :
    let T : Unit → MvPowerSeries Unit ℂ_[p] := MvPowerSeries.X
    let hT0 : ∀ i, MvPowerSeries.constantCoeff (T i) = 0 := fun _ ↦ by simp [T]
    let f' : MvPowerSeries Unit ℂ_[p] :=
      New.expSubst ((p : ℂ_[p])⁻¹ • (MvPowerSeries.X () : MvPowerSeries Unit ℂ_[p]) ^ 2)
    jetFrameLattice (R := valRingCp p) 2 f' hT0 ≠
      jetFrameLattice (R := valRingCp p) 2 (1 : MvPowerSeries Unit ℂ_[p]) hT0 := by
  intro T hT0 f' heq
  have hf'_mem : jetTrunc 2 f' ∈
      jetFrameLattice (R := valRingCp p) 2 (1 : MvPowerSeries Unit ℂ_[p]) hT0 := by
    rw [← heq]
    refine ⟨1, ?_⟩
    change jetTrunc 2 (f' * (MvPowerSeries.map (algebraMap (valRingCp p) ℂ_[p])
        (1 : MvPowerSeries Unit (valRingCp p))).subst T) =
      jetTrunc 2 f'
    have hmap1 : MvPowerSeries.map (algebraMap (valRingCp p) ℂ_[p])
        (1 : MvPowerSeries Unit (valRingCp p)) = 1 := map_one _
    have hsub1 : (1 : MvPowerSeries Unit ℂ_[p]).subst T = 1 := by
      change (1 : MvPowerSeries Unit ℂ_[p]).subst MvPowerSeries.X = 1
      rw [congrFun MvPowerSeries.subst_self, id_eq]
    rw [hmap1, hsub1, mul_one]
  obtain ⟨h, hh⟩ := hf'_mem
  let α2 : JetIdx Unit 2 := ⟨Finsupp.single () 2, by simp⟩
  have h2 := congrFun hh α2
  have h_rhs : jetTrunc 2 f' α2 = (p : ℂ_[p])⁻¹ := by
    change MvPowerSeries.coeff (Finsupp.single () 2)
      ((PowerSeries.exp ℂ_[p]).subst ((p : ℂ_[p])⁻¹ • (MvPowerSeries.X ()) ^ 2)) = (p : ℂ_[p])⁻¹
    have ha0 : MvPowerSeries.constantCoeff
        ((p : ℂ_[p])⁻¹ • (MvPowerSeries.X () : MvPowerSeries Unit ℂ_[p]) ^ 2) = 0 := by simp
    rw [PowerSeries.coeff_subst (.of_constantCoeff_zero ha0)]
    rw [finsum_eq_single _ 1]
    · simp [PowerSeries.coeff_exp, MvPowerSeries.coeff_X_pow]
    · intro k hk
      rcases k with _ | _ | k
      · simp [MvPowerSeries.coeff_one]
      · exact absurd rfl hk
      · have hpow : (((p : ℂ_[p])⁻¹ • (MvPowerSeries.X () : MvPowerSeries Unit ℂ_[p]) ^ 2) ^ (k + 2)) =
            ((p : ℂ_[p])⁻¹) ^ (k + 2) • (MvPowerSeries.X ()) ^ (2 * (k + 2)) := by
          rw [smul_pow, ← pow_mul]
        rw [smul_eq_mul, hpow, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_X_pow]
        have hne : Finsupp.single () 2 ≠ Finsupp.single () (2 * (k + 2)) := by
          intro h_eq
          have := congrFun (congrArg DFunLike.coe h_eq) ()
          simp at this
        rw [ite_eq_right hne, mul_zero, mul_zero]
  have h_lhs : jetFrameMap (R := valRingCp p) 2 (1 : MvPowerSeries Unit ℂ_[p]) hT0 h α2 =
      ((MvPowerSeries.coeff (Finsupp.single () 2) h : valRingCp p) : ℂ_[p]) := by
    change MvPowerSeries.coeff (Finsupp.single () 2)
      ((1 : MvPowerSeries Unit ℂ_[p]) *
        (MvPowerSeries.map (algebraMap (valRingCp p) ℂ_[p]) h).subst MvPowerSeries.X) = _
    rw [one_mul, congrFun MvPowerSeries.subst_self, id_eq, MvPowerSeries.coeff_map]
    rfl
  rw [h_lhs, h_rhs] at h2
  have hnorm_le : ‖(p : ℂ_[p])⁻¹‖ ≤ 1 := by
    rw [← h2]
    exact (MvPowerSeries.coeff (Finsupp.single () 2) h).property
  have hp_gt : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hnorm_eq : ‖(p : ℂ_[p])⁻¹‖ = (p : ℝ) := by
    rw [norm_inv, norm_p_eq_inv (p := p) (F := ℂ_[p]), inv_inv]
  linarith

end FrameInvariance

/-! ## §4. Sharp adversarial example (`physical-jet-module-criterion.md` §4) -/

section AdversarialExample

/-- **Sharp adversarial example** (`physical-jet-module-criterion.md` §4):
in `JetSpace Unit 1 ℂ_[p]` (`R = valRingCp p`, `d = 1`, `f = 1`, `T = X`), the two indicators
`u₀ = 1` and `u₁ = p^a • X` are integral (`N ≤ M`) and span the ENTIRE `ℂ_[p]`-vector space
(`span_{ℂ_[p]} {u₀, u₁} = ⊤`), yet their degree-1 functional ideal has exact valuation `a`
(`‖C₁ v‖ ≤ p^(-a)` for every `v ∈ N`, attained at `u₁`, while `‖C₁ (jetTrunc 1 X)‖ = 1`),
proving that integrality + generic spanning supply zero bound on the cokernel loss `a`. -/
theorem adversarial_generic_span_arbitrary_cokernel (p : ℕ) [hp : Fact p.Prime] (a : ℕ) :
    let T : Unit → MvPowerSeries Unit ℂ_[p] := MvPowerSeries.X
    let hT0 : ∀ i, MvPowerSeries.constantCoeff (T i) = 0 := fun _ ↦ by simp [T]
    let M : Submodule (valRingCp p) (JetSpace Unit 1 ℂ_[p]) :=
      jetFrameLattice (R := valRingCp p) 1 (1 : MvPowerSeries Unit ℂ_[p]) hT0
    let u : Fin 2 → JetSpace Unit 1 ℂ_[p] :=
      ![jetTrunc 1 (1 : MvPowerSeries Unit ℂ_[p]),
        ((p : ℂ_[p]) ^ a) • jetTrunc 1 (MvPowerSeries.X () : MvPowerSeries Unit ℂ_[p])]
    let N : Submodule (valRingCp p) (JetSpace Unit 1 ℂ_[p]) :=
      Submodule.span (valRingCp p) (Set.range u)
    let α1 : JetIdx Unit 1 := ⟨Finsupp.single () 1, by simp⟩
    let C₁ : JetSpace Unit 1 ℂ_[p] →ₗ[ℂ_[p]] ℂ_[p] := LinearMap.proj α1
    N ≤ M ∧
      Submodule.span ℂ_[p] (Set.range u) = ⊤ ∧
      Ideal.span {((p : valRingCp p) ^ a)} • M ≤ N ∧
      (∀ v ∈ N, ‖C₁ v‖ ≤ (p : ℝ) ^ (-(a : ℝ))) ∧
      ‖C₁ (u 1)‖ = (p : ℝ) ^ (-(a : ℝ)) ∧
      ‖C₁ (jetTrunc 1 (MvPowerSeries.X () : MvPowerSeries Unit ℂ_[p]))‖ = 1 := by
  intro T hT0 M u N α1 C₁
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hnorm_pa : ‖(p : ℂ_[p]) ^ a‖ = (p : ℝ) ^ (-(a : ℝ)) := by
    rw [norm_pow, norm_p_eq_inv (p := p) (F := ℂ_[p]), Real.rpow_neg hp_pos.le,
      Real.rpow_natCast, inv_pow]
  have hM_mem (g : MvPowerSeries Unit (valRingCp p)) :
      jetTrunc 1 (seriesToCp g) ∈ M := by
    refine ⟨g, ?_⟩
    change jetTrunc 1 ((1 : MvPowerSeries Unit ℂ_[p]) *
        (MvPowerSeries.map (algebraMap (valRingCp p) ℂ_[p]) g).subst T) =
      jetTrunc 1 (seriesToCp g)
    rw [one_mul, congrFun MvPowerSeries.subst_self]
    rfl
  have hN_le_M : N ≤ M := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · simpa [u] using hM_mem 1
    · change u 1 ∈ M
      have h1 : ((p : ℂ_[p]) ^ a) • jetTrunc 1 (MvPowerSeries.X () : MvPowerSeries Unit ℂ_[p]) =
          jetTrunc 1 (seriesToCp (((p : valRingCp p) ^ a) • MvPowerSeries.X ())) := by
        ext α; simp
      rw [show u 1 = ((p : ℂ_[p]) ^ a) • jetTrunc 1 (MvPowerSeries.X ()) from rfl, h1]
      exact hM_mem _
  have h_gen_top : Submodule.span ℂ_[p] (Set.range u) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let α0 : JetIdx Unit 1 := ⟨0, by simp⟩
    have hv_eq : v = v α0 • u 0 + (v α1 * ((p : ℂ_[p]) ^ a)⁻¹) • u 1 := by
      ext ⟨α, hα⟩
      have hcases : α = 0 ∨ α = Finsupp.single () 1 := by
        have hdeg : α () ≤ 1 := by
          have : α.degree = α () := by simp [Finsupp.degree_eq_sum]
          omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdeg with h0 | h1
        · left; ext; exact h0
        · right; ext; simp [h1]
      rcases hcases with rfl | rfl
      · change v α0 = v α0 * MvPowerSeries.coeff 0 (1 : MvPowerSeries Unit ℂ_[p]) +
          (v α1 * ((p : ℂ_[p]) ^ a)⁻¹) *
            ((p : ℂ_[p]) ^ a * MvPowerSeries.coeff 0 (MvPowerSeries.X () : MvPowerSeries Unit ℂ_[p]))
        rw [MvPowerSeries.coeff_one, MvPowerSeries.coeff_X, ite_eq_left rfl,
          ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero).symm]
        ring
      · change v α1 = v α0 * MvPowerSeries.coeff (Finsupp.single () 1) (1 : MvPowerSeries Unit ℂ_[p]) +
          (v α1 * ((p : ℂ_[p]) ^ a)⁻¹) *
            ((p : ℂ_[p]) ^ a *
              MvPowerSeries.coeff (Finsupp.single () 1) (MvPowerSeries.X () : MvPowerSeries Unit ℂ_[p]))
        rw [MvPowerSeries.coeff_one, MvPowerSeries.coeff_X,
          ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero), ite_eq_left rfl]
        simp [mul_assoc, inv_mul_cancel₀ (pow_ne_zero a hp_ne)]
    rw [hv_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have h_cok : Ideal.span {((p : valRingCp p) ^ a)} • M ≤ N := by
    rw [Submodule.smul_le]
    rintro r hr _ ⟨h, rfl⟩
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.1 hr
    have h_eq : ((p : valRingCp p) ^ a * s) • jetFrameMap (R := valRingCp p) 1 1 hT0 h =
        (((p : valRingCp p) ^ a * s) * MvPowerSeries.coeff 0 h) • u 0 +
          (s * MvPowerSeries.coeff (Finsupp.single () 1) h) • u 1 := by
      ext ⟨α, hα⟩
      have hcases : α = 0 ∨ α = Finsupp.single () 1 := by
        have hdeg : α () ≤ 1 := by
          have : α.degree = α () := by simp [Finsupp.degree_eq_sum]
          omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdeg with h0 | h1
        · left; ext; exact h0
        · right; ext; simp [h1]
      have hmap : jetFrameMap (R := valRingCp p) 1 1 hT0 h ⟨α, hα⟩ =
          ((MvPowerSeries.coeff α h : valRingCp p) : ℂ_[p]) := by
        change MvPowerSeries.coeff α
          ((1 : MvPowerSeries Unit ℂ_[p]) *
            (MvPowerSeries.map (algebraMap (valRingCp p) ℂ_[p]) h).subst MvPowerSeries.X) = _
        rw [one_mul, congrFun MvPowerSeries.subst_self, id_eq, MvPowerSeries.coeff_map]
        rfl
      rcases hcases with rfl | rfl
      · change (((p : valRingCp p) ^ a * s : valRingCp p) : ℂ_[p]) *
            jetFrameMap (R := valRingCp p) 1 1 hT0 h ⟨0, hα⟩ = _
        rw [hmap]
        change (((p : valRingCp p) ^ a * s : valRingCp p) : ℂ_[p]) *
            ((MvPowerSeries.coeff 0 h : valRingCp p) : ℂ_[p]) =
          ((((p : valRingCp p) ^ a * s) * MvPowerSeries.coeff 0 h : valRingCp p) : ℂ_[p]) *
              MvPowerSeries.coeff 0 (1 : MvPowerSeries Unit ℂ_[p]) +
            ((s * MvPowerSeries.coeff (Finsupp.single () 1) h : valRingCp p) : ℂ_[p]) *
              ((p : ℂ_[p]) ^ a * MvPowerSeries.coeff 0 (MvPowerSeries.X () : MvPowerSeries Unit ℂ_[p]))
        rw [MvPowerSeries.coeff_one, MvPowerSeries.coeff_X, ite_eq_left rfl,
          ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero).symm]
        simp
      · change (((p : valRingCp p) ^ a * s : valRingCp p) : ℂ_[p]) *
            jetFrameMap (R := valRingCp p) 1 1 hT0 h ⟨Finsupp.single () 1, hα⟩ = _
        rw [hmap]
        change (((p : valRingCp p) ^ a * s : valRingCp p) : ℂ_[p]) *
            ((MvPowerSeries.coeff (Finsupp.single () 1) h : valRingCp p) : ℂ_[p]) =
          ((((p : valRingCp p) ^ a * s) * MvPowerSeries.coeff 0 h : valRingCp p) : ℂ_[p]) *
              MvPowerSeries.coeff (Finsupp.single () 1) (1 : MvPowerSeries Unit ℂ_[p]) +
            ((s * MvPowerSeries.coeff (Finsupp.single () 1) h : valRingCp p) : ℂ_[p]) *
              ((p : ℂ_[p]) ^ a *
                MvPowerSeries.coeff (Finsupp.single () 1) (MvPowerSeries.X () : MvPowerSeries Unit ℂ_[p]))
        rw [MvPowerSeries.coeff_one, MvPowerSeries.coeff_X,
          ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero), ite_eq_left rfl]
        simp only [Subring.coe_mul, SubmonoidClass.coe_pow, mul_zero, zero_add, mul_one]
        change ((p : ℂ_[p]) ^ a * (s : ℂ_[p])) * ((MvPowerSeries.coeff (Finsupp.single () 1) h : valRingCp p) : ℂ_[p]) =
          ((s : ℂ_[p]) * ((MvPowerSeries.coeff (Finsupp.single () 1) h : valRingCp p) : ℂ_[p])) * (p : ℂ_[p]) ^ a
        ring
    rw [h_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hC1_u0 : C₁ (u 0) = 0 := by
    change MvPowerSeries.coeff (Finsupp.single () 1) (1 : MvPowerSeries Unit ℂ_[p]) = 0
    simp [MvPowerSeries.coeff_one]
  have hC1_u1 : C₁ (u 1) = (p : ℂ_[p]) ^ a := by
    change (p : ℂ_[p]) ^ a *
      MvPowerSeries.coeff (Finsupp.single () 1) (MvPowerSeries.X () : MvPowerSeries Unit ℂ_[p]) = _
    simp [MvPowerSeries.coeff_X]
  have h_bound : ∀ v ∈ N, ‖C₁ v‖ ≤ (p : ℝ) ^ (-(a : ℝ)) := by
    intro v hv
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (valRingCp p)).1 hv
    rw [Fin.sum_univ_two, map_add]
    have h0 : C₁ (r 0 • u 0) = 0 := by
      rw [← algebraMap_smul ℂ_[p] (r 0) (u 0), map_smul, hC1_u0, smul_zero]
    have h1 : C₁ (r 1 • u 1) = (r 1 : ℂ_[p]) * (p : ℂ_[p]) ^ a := by
      rw [← algebraMap_smul ℂ_[p] (r 1) (u 1), map_smul, hC1_u1, smul_eq_mul]; rfl
    rw [h0, zero_add, h1, norm_mul, hnorm_pa]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hp_pos.le _) (r 1).property
  refine ⟨hN_le_M, h_gen_top, h_cok, h_bound, by rw [hC1_u1, hnorm_pa], ?_⟩
  change ‖MvPowerSeries.coeff (Finsupp.single () 1) (MvPowerSeries.X () : MvPowerSeries Unit ℂ_[p])‖ = 1
  simp [MvPowerSeries.coeff_X]

end AdversarialExample

/-! ## §5. Multi-cell products, off-`M` unit scaling, norm-similitude limit, & dimension bound -/

section LevelPrimeAndSimilitude

/-- Embedding of one copy `X` into the `b`-th of `t` copies `X × Fin t`. -/
def cellEmb {X : Type*} {t : ℕ} (b : Fin t) : X ↪ X × Fin t :=
  ⟨fun x ↦ (x, b), fun _ _ h ↦ (Prod.mk.inj h).1⟩

/-- Auxiliary binomial-coefficient convergence: if `(N j : ℂ_[p]) → 0`, then for any series `f` with
`constantCoeff f = 1` and any multi-index `α`, `coeff α (f ^ N j) → coeff α 1`. -/
private lemma tendsto_coeff_pow_one {p : ℕ} [Fact p.Prime] {X : Type*} [Fintype X]
    {f : MvPowerSeries X ℂ_[p]} (hf1 : MvPowerSeries.constantCoeff f = 1)
    {N : ℕ → ℕ} (hN : Filter.Tendsto (fun j ↦ (N j : ℂ_[p])) Filter.atTop (nhds 0))
    (α : X →₀ ℕ) :
    Filter.Tendsto (fun j ↦ MvPowerSeries.coeff α (f ^ N j)) Filter.atTop
      (nhds (MvPowerSeries.coeff α (1 : MvPowerSeries X ℂ_[p]))) := by
  classical
  let u : MvPowerSeries X ℂ_[p] := f - 1
  have hu0 : MvPowerSeries.constantCoeff u = 0 := by simp [u, hf1]
  have hf_eq : f = 1 + u := by simp [u]
  by_cases hα : α = 0
  · subst hα
    have hconst (j : ℕ) : MvPowerSeries.coeff 0 (f ^ N j) = 1 := by
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff, map_pow, hf1, one_pow]
    simp_rw [hconst, MvPowerSeries.coeff_one, ite_true]
    exact tendsto_const_nhds
  · have hcoeff_exp (j : ℕ) :
        MvPowerSeries.coeff α (f ^ N j) =
          ∑ k ∈ Finset.Icc 1 α.degree,
            ((N j).choose k : ℂ_[p]) * MvPowerSeries.coeff α (u ^ k) := by
      rw [hf_eq, add_comm, add_pow, map_sum]
      have h_split :
          ∑ k ∈ Finset.range (N j + 1),
              MvPowerSeries.coeff α (u ^ k * 1 ^ (N j - k) * ((N j).choose k : MvPowerSeries X ℂ_[p])) =
            ∑ k ∈ Finset.range (N j + 1),
              ((N j).choose k : ℂ_[p]) * MvPowerSeries.coeff α (u ^ k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [one_pow, mul_one, mul_comm, ← map_natCast MvPowerSeries.C, MvPowerSeries.coeff_C_mul]
      rw [h_split]
      refine Finset.sum_bij_ne_zero (fun k _ _ ↦ k) ?_ ?_ ?_ ?_ |>.symm
      · intro k hk hne
        rw [Finset.mem_range]
        have hchoose : (N j).choose k ≠ 0 := fun h0 ↦ hne (by simp [h0])
        exact Nat.lt_succ_of_le (Nat.le_of_lt_succ (by
          by_contra hgt
          exact hchoose (Nat.choose_eq_zero_of_lt (by omega))))
      · intro _ _ _ _ _ _ h; exact h
      · intro k hk hne
        refine ⟨k, ?_, hne, rfl⟩
        rw [Finset.mem_Icc]
        refine ⟨?_, ?_⟩
        · by_contra hk0
          have hk_eq : k = 0 := by omega
          subst hk_eq
          exact hne (by simp [MvPowerSeries.coeff_one, hα])
        · by_contra hgt
          exact hne (by
            rw [coeff_pow_eq_zero_of_degree_lt hu0 (by omega), mul_zero])
      · intro _ _ _; rfl
    have h_term (k : ℕ) (hk : k ∈ Finset.Icc 1 α.degree) :
        Filter.Tendsto (fun j ↦ ((N j).choose k : ℂ_[p]) * MvPowerSeries.coeff α (u ^ k))
          Filter.atTop (nhds 0) := by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
      have h_choose_zero :
          Filter.Tendsto (fun j ↦ ((N j).choose k : ℂ_[p])) Filter.atTop (nhds 0) := by
        rw [Metric.tendsto_atTop] at hN ⊢
        intro ε hε
        have hk_pos : 0 < ‖(Nat.factorial k : ℂ_[p])‖ :=
          norm_pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k))
        obtain ⟨J, hJ⟩ := hN (ε * ‖(Nat.factorial k : ℂ_[p])‖) (mul_pos hε hk_pos)
        refine ⟨J, fun j hj ↦ ?_⟩
        have hJj := hJ j hj
        rw [dist_zero_right] at hJj ⊢
        have hdesc : (Nat.factorial k : ℂ_[p]) * ((N j).choose k : ℂ_[p]) =
            ((N j).descFactorial k : ℂ_[p]) := by
          exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (N j) k).symm
        have h_dvd_N : N j ∣ (N j).descFactorial k := by
          have h_gen : ∀ m : ℕ, N j ∣ (N j).descFactorial (m + 1) := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
              rw [Nat.descFactorial_succ]
              exact dvd_mul_of_dvd_right ih _
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
          exact h_gen m
        obtain ⟨q, hq⟩ := h_dvd_N
        have h_norm_desc : ‖((N j).descFactorial k : ℂ_[p])‖ ≤ ‖(N j : ℂ_[p])‖ := by
          rw [hq, Nat.cast_mul, norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (IsUltrametricDist.norm_natCast_le_one ℂ_[p] q)
        have h_mul_lt : ‖(Nat.factorial k : ℂ_[p])‖ * ‖((N j).choose k : ℂ_[p])‖ <
            ε * ‖(Nat.factorial k : ℂ_[p])‖ := by
          rw [← norm_mul, hdesc]
          exact h_norm_desc.trans_lt hJj
        have h_mul_lt' : ‖((N j).choose k : ℂ_[p])‖ * ‖(Nat.factorial k : ℂ_[p])‖ <
            ε * ‖(Nat.factorial k : ℂ_[p])‖ := by
          linarith
        exact lt_of_mul_lt_mul_right h_mul_lt' hk_pos.le
      simpa [zero_mul] using h_choose_zero.mul tendsto_const_nhds
    simp_rw [hcoeff_exp]
    have h_sum : Filter.Tendsto
        (fun j ↦ ∑ k ∈ Finset.Icc 1 α.degree,
          ((N j).choose k : ℂ_[p]) * MvPowerSeries.coeff α (u ^ k))
        Filter.atTop (nhds (∑ _k ∈ Finset.Icc 1 α.degree, (0 : ℂ_[p]))) := by
      have h_gen : ∀ s : Finset ℕ,
          (∀ k ∈ s, Filter.Tendsto
            (fun j ↦ ((N j).choose k : ℂ_[p]) * MvPowerSeries.coeff α (u ^ k))
            Filter.atTop (nhds 0)) →
          Filter.Tendsto
            (fun j ↦ ∑ k ∈ s, ((N j).choose k : ℂ_[p]) * MvPowerSeries.coeff α (u ^ k))
            Filter.atTop (nhds (∑ _k ∈ s, (0 : ℂ_[p]))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hs
          simp_rw [Finset.sum_insert ha]
          exact (hs a (Finset.mem_insert_self a s)).add
            (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
      exact h_gen _ h_term
    simpa [MvPowerSeries.coeff_one, hα] using h_sum

/-- **Norm-form similitude limit makes the Hermitian frame `f` an integral unit in smooth
parameters** (`level-prime-jet-image-proof.md` §6 eq. (11) & `sharpness-fixed-support.md` §8.1):
if `f(z)` (`f(0) = 1`) and mutually inverse formal coordinates `T, T_inv` over `ℂ_[p]` satisfy
`f(a_j • z) = f(z)^{N_j} · g_j(T(z))` for integral units `g_j ∈ (valRingCp p)[[X]]` with
`a_j → 1` and `(N_j : ℂ_[p]) → 0`, then `f(z) = g(T(z))` for an integral unit
`g ∈ (valRingCp p)[[X]]` with `g(0) = 1`. -/
theorem exists_integral_unit_of_similitude_limit {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X]
    {f : MvPowerSeries X ℂ_[p]} (hf1 : MvPowerSeries.constantCoeff f = 1)
    {T T_inv : X → MvPowerSeries X ℂ_[p]}
    (hT0 : ∀ i, MvPowerSeries.constantCoeff (T i) = 0)
    (hTinv0 : ∀ i, MvPowerSeries.constantCoeff (T_inv i) = 0)
    (h_T_Tinv : ∀ i, (T i).subst T_inv = MvPowerSeries.X i)
    (h_Tinv_T : ∀ i, (T_inv i).subst T = MvPowerSeries.X i)
    {a : ℕ → X → ℂ_[p]} (ha : ∀ x, Filter.Tendsto (fun j ↦ a j x) Filter.atTop (nhds 1))
    {N : ℕ → ℕ} (hN : Filter.Tendsto (fun j ↦ (N j : ℂ_[p])) Filter.atTop (nhds 0))
    {g : ℕ → MvPowerSeries X (valRingCp p)}
    (hsim : ∀ j, MvPowerSeries.rescale (a j) f = f ^ N j * (seriesToCp (g j)).subst T) :
    ∃ g₀ : MvPowerSeries X (valRingCp p),
      MvPowerSeries.constantCoeff g₀ = 1 ∧
      f = (seriesToCp g₀).subst T := by
  classical
  have hT : MvPowerSeries.HasSubst T := MvPowerSeries.hasSubst_of_constantCoeff_zero hT0
  have hTinv : MvPowerSeries.HasSubst T_inv := MvPowerSeries.hasSubst_of_constantCoeff_zero hTinv0
  let F₀ : MvPowerSeries X ℂ_[p] := f.subst T_inv
  have hF₀_const : MvPowerSeries.constantCoeff F₀ = 1 := by
    rw [MvPowerSeries.constantCoeff_subst hTinv, finsum_eq_single _ (0 : X →₀ ℕ)]
    · simp [hf1]
    · intro e he
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 he
      rw [smul_eq_mul, map_finsuppProd]
      have hprod0 : (e.prod fun k n ↦ MvPowerSeries.constantCoeff ((T_inv k) ^ n)) = 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi)
          (by rw [map_pow, hTinv0 i, zero_pow hi])
      rw [hprod0, mul_zero]
  have hF₀_unit : IsUnit F₀ := MvPowerSeries.isUnit_iff_constantCoeff.2 (by simp [hF₀_const])
  obtain ⟨F₀_inv, hF₀_inv⟩ := hF₀_unit.exists_left_inv
  have hF₀_inv_const : MvPowerSeries.constantCoeff F₀_inv = 1 := by
    have h1 := congrArg MvPowerSeries.constantCoeff hF₀_inv
    simpa [hF₀_const] using h1
  have hg_eq (j : ℕ) :
      seriesToCp (g j) = F₀_inv ^ N j * (MvPowerSeries.rescale (a j) f).subst T_inv := by
    have h1 := congrArg (MvPowerSeries.subst T_inv) (hsim j)
    rw [MvPowerSeries.subst_mul hTinv, MvPowerSeries.subst_pow hTinv,
      MvPowerSeries.subst_comp_subst_apply hT hTinv] at h1
    have h_id : (fun i ↦ (T i).subst T_inv) = fun i ↦ MvPowerSeries.X i := funext h_T_Tinv
    rw [h_id, congrFun MvPowerSeries.subst_self, id_eq] at h1
    have h2 := congrArg (F₀_inv ^ N j * ·) h1
    rw [← mul_assoc, ← mul_pow, hF₀_inv, one_pow, one_mul] at h2
    exact h2.symm
  have h_tendsto_sum {ι : Type} (s : Finset ι) {F : ι → ℕ → ℂ_[p]} {L : ι → ℂ_[p]}
      (hF : ∀ i ∈ s, Filter.Tendsto (F i) Filter.atTop (nhds (L i))) :
      Filter.Tendsto (fun j ↦ ∑ i ∈ s, F i j) Filter.atTop (nhds (∑ i ∈ s, L i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      simp_rw [Finset.sum_insert hx]
      exact (hF x (Finset.mem_insert_self x s)).add
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
  have h_tendsto_prod {ι : Type} (s : Finset ι) {F : ι → ℕ → ℂ_[p]} {L : ι → ℂ_[p]}
      (hF : ∀ i ∈ s, Filter.Tendsto (F i) Filter.atTop (nhds (L i))) :
      Filter.Tendsto (fun j ↦ ∏ i ∈ s, F i j) Filter.atTop (nhds (∏ i ∈ s, L i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      simp_rw [Finset.prod_insert hx]
      exact (hF x (Finset.mem_insert_self x s)).mul
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
  have h_tendsto_rescale (α : X →₀ ℕ) :
      Filter.Tendsto (fun j ↦ MvPowerSeries.coeff α (MvPowerSeries.rescale (a j) f))
        Filter.atTop (nhds (MvPowerSeries.coeff α f)) := by
    have hprod : Filter.Tendsto (fun j ↦ α.prod fun x k ↦ (a j x) ^ k) Filter.atTop (nhds 1) := by
      have h1 : ∀ j, (α.prod fun x k ↦ (a j x) ^ k) = ∏ x ∈ α.support, (a j x) ^ α x :=
        fun _ ↦ rfl
      simp_rw [h1]
      simpa using h_tendsto_prod α.support (L := fun _ ↦ 1) fun x _ ↦ by
        simpa using (ha x).pow (α x)
    simp_rw [MvPowerSeries.coeff_rescale]
    simpa [one_mul] using hprod.mul tendsto_const_nhds
  have h_tendsto_sub (α : X →₀ ℕ) :
      Filter.Tendsto (fun j ↦ MvPowerSeries.coeff α ((MvPowerSeries.rescale (a j) f).subst T_inv))
        Filter.atTop (nhds (MvPowerSeries.coeff α F₀)) := by
    simp_rw [coeff_subst_eq_sum_jetIdx α.degree hTinv0 _ le_rfl]
    rw [show MvPowerSeries.coeff α F₀ =
        ∑ β : JetIdx X α.degree, MvPowerSeries.coeff β.1 f *
          MvPowerSeries.coeff α (β.1.prod fun i k ↦ (T_inv i) ^ k) from
      coeff_subst_eq_sum_jetIdx α.degree hTinv0 f le_rfl]
    exact h_tendsto_sum (Finset.univ : Finset (JetIdx X α.degree)) fun β _ ↦
      (h_tendsto_rescale β.1).mul tendsto_const_nhds
  have h_tendsto_g (α : X →₀ ℕ) :
      Filter.Tendsto (fun j ↦ MvPowerSeries.coeff α (seriesToCp (g j)))
        Filter.atTop (nhds (MvPowerSeries.coeff α F₀)) := by
    simp_rw [hg_eq, MvPowerSeries.coeff_mul]
    have h_sum := h_tendsto_sum (HasAntidiagonal.antidiagonal α) fun xy _ ↦
      (tendsto_coeff_pow_one hF₀_inv_const hN xy.1).mul (h_tendsto_sub xy.2)
    have h_lim :
        (∑ xy ∈ HasAntidiagonal.antidiagonal α,
          MvPowerSeries.coeff xy.1 (1 : MvPowerSeries X ℂ_[p]) * MvPowerSeries.coeff xy.2 F₀) =
        MvPowerSeries.coeff α F₀ := by
      rw [← MvPowerSeries.coeff_mul, one_mul]
    rwa [h_lim] at h_sum
  have hF₀_int (α : X →₀ ℕ) : ‖MvPowerSeries.coeff α F₀‖ ≤ 1 :=
    le_of_tendsto (h_tendsto_g α).norm
      (Filter.Eventually.of_forall fun j ↦ (MvPowerSeries.coeff α (g j)).property)
  let g₀ : MvPowerSeries X (valRingCp p) := fun α ↦ ⟨MvPowerSeries.coeff α F₀, hF₀_int α⟩
  refine ⟨g₀, Subtype.ext hF₀_const, ?_⟩
  have hg₀_map : seriesToCp g₀ = F₀ := by
    ext α; rfl
  rw [hg₀_map, MvPowerSeries.subst_comp_subst_apply hTinv hT]
  have h_id : (fun i ↦ (T_inv i).subst T) = fun i ↦ MvPowerSeries.X i := funext h_Tinv_T
  rw [h_id, congrFun MvPowerSeries.subst_self, id_eq]

/-- **Degree-`M` equals degree-`1` jet lattice at `p ∣ M`** (`level-prime-jet-image-proof.md` §6
eq. (11), `M_M = f^M A_d = f A_d = M_1`): under the norm-form similitude limit, for every `M ≥ 1`,
`jetFrameLattice d (f ^ M) T = jetFrameLattice d f T`. -/
theorem jetFrameLattice_pow_eq_of_similitude_limit {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X]
    (d M : ℕ) (hM : 1 ≤ M)
    {f : MvPowerSeries X ℂ_[p]} (hf1 : MvPowerSeries.constantCoeff f = 1)
    {T T_inv : X → MvPowerSeries X ℂ_[p]}
    (hT0 : ∀ i, MvPowerSeries.constantCoeff (T i) = 0)
    (hTinv0 : ∀ i, MvPowerSeries.constantCoeff (T_inv i) = 0)
    (h_T_Tinv : ∀ i, (T i).subst T_inv = MvPowerSeries.X i)
    (h_Tinv_T : ∀ i, (T_inv i).subst T = MvPowerSeries.X i)
    {a : ℕ → X → ℂ_[p]} (ha : ∀ x, Filter.Tendsto (fun j ↦ a j x) Filter.atTop (nhds 1))
    {N : ℕ → ℕ} (hN : Filter.Tendsto (fun j ↦ (N j : ℂ_[p])) Filter.atTop (nhds 0))
    {g : ℕ → MvPowerSeries X (valRingCp p)}
    (hsim : ∀ j, MvPowerSeries.rescale (a j) f = f ^ N j * (seriesToCp (g j)).subst T) :
    jetFrameLattice (R := valRingCp p) d (f ^ M) hT0 =
      jetFrameLattice (R := valRingCp p) d f hT0 := by
  obtain ⟨g₀, hg₀_const, hf_eq⟩ :=
    exists_integral_unit_of_similitude_limit hf1 hT0 hTinv0 h_T_Tinv h_Tinv_T ha hN hsim
  have hT : MvPowerSeries.HasSubst T := MvPowerSeries.hasSubst_of_constantCoeff_zero hT0
  have hpow_eq : f ^ M = f * (seriesToCp (g₀ ^ (M - 1))).subst T := by
    rw [map_pow, MvPowerSeries.subst_pow hT, ← hf_eq, ← pow_succ', Nat.sub_add_cancel hM]
  rw [hpow_eq]
  exact jetFrameLattice_mul_unit (R := valRingCp p) d f hT0 (w := g₀ ^ (M - 1))
    (by rw [map_pow, hg₀_const, one_pow]; exact isUnit_one)

/-- **Global-section / residue-dimension obstruction** (`level-prime-jet-image-proof.md` §7):
over any field `κ` (the residue field), a family of `p'` vectors with `p' < D + 1` CANNOT span
`JetSpace Unit D κ` (whose dimension is `D + 1`). Thus an unbounded-degree jet equality is false
and `p' ≥ D + 1` (e.g. `p' ≥ 3 D + 2`) is genuinely necessary. -/
theorem not_span_jetSpace_unit_of_lt {κ : Type*} [Field κ] {D p' : ℕ} (h_lt : p' < D + 1)
    (v : Fin p' → JetSpace Unit D κ) :
    Submodule.span κ (Set.range v) ≠ ⊤ := by
  classical
  intro htop
  have hcard : Fintype.card (JetIdx Unit D) = D + 1 := by
    let e : JetIdx Unit D ≃ Fin (D + 1) :=
      { toFun α := ⟨α.1 (), by
          have : α.1.degree = α.1 () := by simp [Finsupp.degree_eq_sum]
          have hle := α.2
          omega⟩
        invFun k := ⟨Finsupp.single () k.1, by simp; omega⟩
        left_inv α := by ext; simp
        right_inv k := by ext; simp }
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hdim_top : Module.finrank κ (JetSpace Unit D κ) = D + 1 := by
    rw [Module.finrank_pi, hcard]
  have hdim_span : Module.finrank κ (Submodule.span κ (Set.range v)) ≤ p' := by
    have h1 := finrank_span_le_card (R := κ) (Set.range v)
    have h2 : (Set.range v).toFinset.card ≤ p' := by
      have hcard_range : (Finset.univ.image v).card ≤ (Finset.univ : Finset (Fin p')).card :=
        Finset.card_image_le
      simpa [Set.toFinset_range] using hcard_range
    exact h1.trans h2
  rw [htop, finrank_top, hdim_top] at hdim_span
  omega

end LevelPrimeAndSimilitude

/-! ## §6. All-prime physical Weil / Fourier jet-image inclusion (arbitrary CM field & per-place scale) -/

section PhysicalFourierInclusion

open NumberField Pointwise

/-- **All-prime physical Fourier jet-image inclusion** (`physical-jet-module-criterion.md` §1 &
`level-prime-jet-image-proof.md` §4): for ANY CM number field `E` with `[WeilData E]`, ANY finite
copy type `ι`, ANY per-place scale `s_τ : InfinitePlace E → ℂ`, ANY prime `p` (INCLUDING `p ∣ M`),
ANY `M ≠ 0` with `πBar * star πBar = M`, ANY modulus `𝔪` with `𝔪.ideal = .span {star πBar}`, ANY
`p`-integral periodic vector `F : 𝒮 ((stdSpace E Unit).hom (stdSpace E ι))`, and ANY truncation
degree `d`, the cleared jet `ιₚ(M^(f·#ι) · vacElem (finVec y)) · jetTrunc d ((V.jetSeriesPi s_τ F).map ιₚ)`
lies in the `valRingCp p`-span of the actual `modDatum` indicator jets. -/
theorem smul_jetTrunc_jetSeriesPi_mem_span_modDatum {E : Type} [Field E] [CMType E] [WeilData E]
    {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {M : ℕ} (hM : M ≠ 0) {πBar : NumberField.RingOfIntegers E}
    (hπBar : (πBar : E) * star (πBar : E) = M)
    {F : 𝒮 ((stdSpace E Unit).hom (stdSpace E ι))}
    (hF_int : ∀ x : ι × Unit → 𝔸f E, ‖(ιₚ (F (finVec x)) : ℂ_[p])‖ ≤ 1)
    (h_periods : IsThetaFunction (star (πBar : E) • idealLattice E (ι × Unit))
      (Space.entireTheta F))
    {𝔪 : Modulus E} (h𝔪 : 𝔪.ideal = .span {star πBar})
    (s_τ : InfinitePlace E → ℂ) (d : ℕ) (y : ι × Unit → 𝔸f E) :
    let V := (stdSpace E Unit).hom (stdSpace E ι)
    let c_fourier : ℂ_[p] :=
      ιₚ ((M : ℂ) ^ (Core.numInfPlaces E * Fintype.card ι) * V.vacElem (finVec y))
    c_fourier • jetTrunc d ((V.jetSeriesPi s_τ F).map ιₚ) ∈
      Submodule.span (valRingCp p) (Set.range fun y₀ : Matrix ι Unit 𝔪.ResidueRing ↦
        jetTrunc d ((V.jetSeriesPi s_τ
          (modDatum (stdSpace E Unit) (stdSpace E ι) 𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ)) := by
  classical
  intro V c_fourier
  set v : ℂ := V.vacElem (finVec y)
  have h_integral : algebraMap E (𝔸f E) (πBar : E) ∈ Ô E := coe_mem_Ô πBar
  obtain ⟨Y, Γ, _, _, u, γ, c, hu, -, -, h_average, h_inversion⟩ :=
    V.exists_fourier_coefficients h_integral hM hπBar h_periods
  have hc (i : Y) : ‖(ιₚ (c i * v) : ℂ_[p])‖ ≤ 1 :=
    V.norm_mul_vacElem_le_one_of_eq_sum hF_int (h_average i) y
  have h_translate (i : Y) : ∃ z : Matrix ι Unit 𝔪.ResidueRing → 𝔸f E,
      V.ϱ (finVec (finiteImage (u i))) V.vacElem =
        ∑ y₀ : Matrix ι Unit 𝔪.ResidueRing,
          stdLattice.selfDualAddChar E (z y₀) •
            modDatum (stdSpace E Unit) (stdSpace E ι) 𝔪 (Pi.single y₀ 1) Fock.vacVector := by
    refine exists_rho_finVec_vacElem_eq_sum_modDatum _ _ h𝔪 fun k ↦ ?_
    simpa [finiteImage, mul_left_comm, Algebra.smul_def] using mem_idealLattice.1 (hu i) k
  choose z hz using h_translate
  have h_char (z' : 𝔸f E) : ‖(ιₚ (stdLattice.selfDualAddChar E z') : ℂ_[p])‖ = 1 :=
    ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder (isOfFinOrder_ψf _)).norm_eq_one
  have h_vec :
      ((M : ℂ) ^ (Core.numInfPlaces E * Fintype.card ι) * v) • F =
        ∑ x : Y × Matrix ι Unit 𝔪.ResidueRing,
          (stdLattice.selfDualAddChar E (z x.1 x.2) * (c x.1 * v)) •
            modDatum (stdSpace E Unit) (stdSpace E ι) 𝔪 (Pi.single x.2 1) Fock.vacVector := by
    have h_card : Fintype.card (InfinitePlace E × ι × Unit) =
        Core.numInfPlaces E * Fintype.card ι := by
      simp [Core.numInfPlaces]
    calc ((M : ℂ) ^ (Core.numInfPlaces E * Fintype.card ι) * v) • F
        = v • ((M : ℂ) ^ Fintype.card (InfinitePlace E × ι × Unit) • F) := by
          rw [h_card, smul_smul, mul_comm]
      _ = v • ∑ i : Y, c i • ∑ y₀ : Matrix ι Unit 𝔪.ResidueRing,
            stdLattice.selfDualAddChar E (z i y₀) •
              modDatum (stdSpace E Unit) (stdSpace E ι) 𝔪 (Pi.single y₀ 1) Fock.vacVector := by
          rw [← h_inversion]; simp_rw [hz]
      _ = _ := by
          simp_rw [Finset.smul_sum, smul_smul, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y₀ _ ↦ ?_
          congr 1; ring
  have h_coeff_int (x : Y × Matrix ι Unit 𝔪.ResidueRing) :
      ιₚ (stdLattice.selfDualAddChar E (z x.1 x.2) * (c x.1 * v)) ∈ valRingCp p := by
    change ‖ιₚ (stdLattice.selfDualAddChar E (z x.1 x.2) * (c x.1 * v))‖ ≤ 1
    rw [map_mul, norm_mul, h_char, one_mul]
    exact hc x.1
  have h_jet_eq :
      c_fourier • jetTrunc d ((V.jetSeriesPi s_τ F).map ιₚ) =
        ∑ x : Y × Matrix ι Unit 𝔪.ResidueRing,
          (⟨ιₚ (stdLattice.selfDualAddChar E (z x.1 x.2) * (c x.1 * v)), h_coeff_int x⟩ :
              valRingCp p) •
            jetTrunc d ((V.jetSeriesPi s_τ
              (modDatum (stdSpace E Unit) (stdSpace E ι) 𝔪 (Pi.single x.2 1)
                Fock.vacVector)).map ιₚ) := by
    ext α
    have h_lin := congrArg (fun G ↦ MvPowerSeries.coeff α.1 (V.jetSeriesPi s_τ G)) h_vec
    simp only [map_smul, map_sum, smul_eq_mul] at h_lin
    have h_map := congrArg ιₚ h_lin
    simp only [map_mul, map_sum] at h_map
    change c_fourier * MvPowerSeries.coeff α.1 ((V.jetSeriesPi s_τ F).map ιₚ) = _
    rw [MvPowerSeries.coeff_map]
    change ιₚ ((M : ℂ) ^ (Core.numInfPlaces E * Fintype.card ι) * v) *
        ιₚ (MvPowerSeries.coeff α.1 (V.jetSeriesPi s_τ F)) = _
    rw [map_mul, h_map]
    simp only [Finset.sum_apply, Pi.smul_apply, jetTrunc_apply, MvPowerSeries.coeff_map]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change _ = ιₚ (stdLattice.selfDualAddChar E (z x.1 x.2) * (c x.1 * v)) *
      ιₚ (MvPowerSeries.coeff α.1 (V.jetSeriesPi s_τ
        (modDatum (stdSpace E Unit) (stdSpace E ι) 𝔪 (Pi.single x.2 1) Fock.vacVector)))
    simp only [map_mul]
  rw [h_jet_eq]
  exact Submodule.sum_mem _ fun x _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.2, rfl⟩)

end PhysicalFourierInclusion

end JetModuleCriterion

end New
