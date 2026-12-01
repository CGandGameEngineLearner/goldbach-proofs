import Lib.Weil.CompactLift.ThetaKernelDefs
import Lib.Weil.DualPair.Defs
import Lib.Weil.DualPair.GaloisLawTo
import New.Derivatives.Field.WeilData
import New.Derivatives.Sharpness.JetModuleCriterion
import New.Derivatives.Vacuum.TightFrames

/-!
# Exact Transport of Marked Theta Coefficients & Unified `ERH.ThetaModel` (PR #1426, Finish-Line Item 7)

This file sits strictly upstream of ALL six theta-dictionary consumer rows (`VacuumDescent`,
`IntegralVacuum`, `ConjugateDatum`, `Divisibility`, `AuxPrimeObjects`, `PatternCountObjects`,
`ThetaLiftGauge`, `LevelPrimeJetImage`, `BoundAttained`, `JetConjugatesAndBounds`) and formalises:

1. **§1 Coefficients, derivatives, profile factorials & one-fixed-profile scalar recovery**
   (`physical-theta-coordinate-transport.md` eqs. (1)–(3)):
   * `ERH.PhysicalTransport.coeff_rescale_pi`, `coeff_jetSeriesPi_eq_profileProd_mul`,
     `monomialFactorial_mul_coeff_jetSeriesPi_eq_jet`, `normalizedCoeff_eq_mul_jet`
   * `ERH.PhysicalTransport.schurJet_jetSeriesPi_eq_profileProd_smul`
   * `ERH.PhysicalTransport.exists_oneFixedProfile_scalar_of_jetSeriesPi` (explicitly tagged
     **one fixed profile** per `lead-c` 17:24 #3)
   * Negative control: `ERH.PhysicalTransport.marginal_ne_monomial_factorial_two_copies`
2. **§2 Primitive marked eigenlines at a ramified reading** (eqs. (4)–(6)):
   * `ERH.PhysicalTransport.mem_integralEigenline_iff_exists_mul_lagrangePoly`
     (`L ∩ K e_j = R · P'(a_j) · e_j` over any integral domain `R`)
   * `ERH.PhysicalTransport.coeff_unitRescale_eq_profileProd_mul` &
     `norm_profileFactorial_mul_coeff_unitRescale`
   * Negative control (`P = X² - 3`): `ERH.PhysicalTransport.unscaled_eigenvector_not_integral_sqrt3`
3. **§3 Level pullback `t_τ = τ(β) s_τ` & archimedean squared-norm identity** (eqs. (7)–(9)):
   * `ERH.PhysicalTransport.log_norm_sq_profileProd_levelPullback`
   * Negative control (omitted `β`): `ERH.PhysicalTransport.omitted_level_factor_ratio`
4. **§4 Multi-copy diagonal extraction without multinomial cost** (eqs. (10)–(11)):
   * `ERH.PhysicalTransport.diagSubst`, `coeff_diagSubst_eq_sum`,
     `profileFactorial_mul_coeff_diagSubst_eq_sum`
   * `ERH.PhysicalTransport.exists_profile_norm_le_of_diagSubst` (no multinomial divisor in the
     extraction direction, contrasted with `New.prod_factorial_mul_coeff_copySubst`)
5. **§5 Root dilation & external finite cut-map transport** (eq. (12)):
   * `ERH.PhysicalTransport.jetSeriesPi_cutMap_smul`, `normalizedCoeff_cutMap_smul`,
     `schurJet_jetSeriesPi_cutMap_smul`
   * Negative control (`{1, 2T, T²}` in `ℤ[X]`):
     `ERH.PhysicalTransport.rational_span_ne_integral_span_two_T`
6. **§6 Unified Physical Theta Dictionary `ERH.ThetaModel` (`theta-dictionary.md` §5, finish-line
   item 7) & separate companion `ERH.HasLevelElement`:**
   * `ERH.ThetaModel` (6 minimal fields: `frame`, `upper`, `level`, `split_unit`,
     `torsion_readings`, `scales`), replacing per-consumer private native-input structures
   * `ERH.HasLevelElement` (explicitly separate, NOT a field of `ThetaModel`; the archimedean
     vacuum companion is mean-only `ERH.VacuumMeanBound` in `VacuumDescent.lean`, strictly
     superseding the retired uniform-house `ERH.HasVacuumBound`)
   * `norm_jet_finHeisenbergOp_jetSeriesPi_le_of_isJetConjugateToPi`
7. **§7 Conjugate-datum repair deductions** (`conjugate-datum-repair.md` §§2–8,
   `per-place-dictionary-verification.md` §2 eq. (2)):
   * `inducedCMType_stabilizer_iff_base`, `unit_finMultiplier_lattice_hyps`,
     `signed_semichar_phase_eq_one_of_four_dvd`, `profileProd_ne_norm_of_nonresonant`
     (strictly supersedes `profileProd_primitive_ne_norm` for arbitrary imprimitive/induced CM types),
     `exists_isJetConjugationToPi_of_translates`, `exists_uniform_gaussian_rate_pos`,
     `norm_map_smul_vac_sq_le_of_unit_and_rate`, `frobPattern_conj_covariance`.
-/

noncomputable section

open Finset Fintype MvPowerSeries NumberField New

namespace ERH.PhysicalTransport

/-! ## §1. Coefficients, derivatives, profile factorials & one-fixed-profile scalar recovery -/

section ProfileFactorials

variable {Φ I : Type*} [Fintype Φ] [Fintype I]

/-- The marginal profile `l_τ = ∑_i α_{τ, i}` of a multi-index `α : Φ × I →₀ ℕ`. -/
def profileOf (α : Φ × I →₀ ℕ) (τ : Φ) : ℕ :=
  ∑ i : I, α (τ, i)

/-- The profile product `P_l(s) = ∏_τ s_τ ^ l_τ`. -/
def profileProd {R : Type*} [CommMonoid R] (s : Φ → R) (l : Φ → ℕ) : R :=
  ∏ τ : Φ, s τ ^ l τ

/-- The marginal profile factorial `L_l = ∏_τ l_τ!`. -/
def profileFactorial (l : Φ → ℕ) : ℕ :=
  ∏ τ : Φ, (l τ).factorial

/-- The monomial factorial `α! = ∏_{τ, i} α_{τ, i}!`. -/
def monomialFactorial (α : Φ × I →₀ ℕ) : ℕ :=
  ∏ x : Φ × I, (α x).factorial

/-- `α!` divides `L_{profileOf α}`: the quotient `L_l / α!` is the product over marks of
multinomial integers (`physical-theta-coordinate-transport.md` §1 eq. (2)). -/
lemma monomialFactorial_dvd_profileFactorial (α : Φ × I →₀ ℕ) :
    monomialFactorial α ∣ profileFactorial (profileOf α) := by
  refine ⟨∏ τ : Φ, Nat.multinomial Finset.univ (fun i : I ↦ α (τ, i)), ?_⟩
  simp only [profileFactorial, monomialFactorial, profileOf, ← Nat.multinomial_spec,
    Fintype.prod_prod_type, Finset.prod_mul_distrib]

/-- **PR #1426 §1 eq. (1) (per-place diagonal rescaling):** for any formal series `F` over any
commutative ring `R` and any per-place scales `s : Φ → R`,
`[Z^α] F((s_τ Z_{τ,i})) = P_{profileOf α}(s) * [y^α] F`. -/
theorem coeff_rescale_pi {R : Type*} [CommRing R] (s : Φ → R)
    (F : MvPowerSeries (Φ × I) R) (α : Φ × I →₀ ℕ) :
    MvPowerSeries.coeff α (F.rescale fun x : Φ × I ↦ s x.1) =
      profileProd s (profileOf α) * MvPowerSeries.coeff α F := by
  rw [MvPowerSeries.coeff_rescale]
  congr 1
  rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) (fun x k ↦ s x.1 ^ k)
    (fun _ _ ↦ pow_zero _), Fintype.prod_prod_type]
  simp only [profileProd, profileOf, Finset.prod_pow_eq_pow_sum]

/-- **PR #1426 §1 eq. (1) on `Space.jetSeriesPi`:**
`[Z^α] (V.jetSeriesPi s f) = P_{profileOf α}(s) * [y^α] (V.jetSeries 1 f)`. -/
theorem coeff_jetSeriesPi_eq_profileProd_mul {E : Type} [Field E] [CMType E] [WeilData E]
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε)
    (s : InfinitePlace E → ℂ) (f : 𝒮 V) (α : InfinitePlace E × n →₀ ℕ) :
    MvPowerSeries.coeff α (V.jetSeriesPi s f) =
      profileProd s (profileOf α) * MvPowerSeries.coeff α (V.jetSeries 1 f) := by
  rw [V.jetSeriesPi_eq_rescale_jetSeries_one s f, coeff_rescale_pi]

/-- **PR #1426 §1 eq. (1) ordinary derivative formula on `Space.jetSeriesPi`:**
`α! * [Z^α] (V.jetSeriesPi s f) = (∂^α (V.jetSeriesPi s f))(0)`. -/
theorem monomialFactorial_mul_coeff_jetSeriesPi_eq_jet {E : Type} [Field E] [CMType E] [WeilData E]
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε)
    (s : InfinitePlace E → ℂ) (f : 𝒮 V) (α : InfinitePlace E × n →₀ ℕ) :
    (monomialFactorial α : ℂ) * MvPowerSeries.coeff α (V.jetSeriesPi s f) =
      jet ℂ (.monomial α 1) (V.jetSeriesPi s f) := by
  rw [jet_monomial, Finsupp.prod_of_support_subset α (Finset.subset_univ _)
    (fun _ k ↦ (k.factorial : ℂ)) (fun _ _ ↦ by simp)]
  simp [monomialFactorial, Nat.cast_prod]

/-- **PR #1426 §1 eq. (2) normalized coefficient identity:**
`a ^ r * L_l * [Z^α] (V.jetSeriesPi s f) = a ^ r * (L_l / α!) * (∂^α (V.jetSeriesPi s f))(0)`,
showing the marginal factorial `L_l` occurs once and `α!` cancels in the derivative formula. -/
theorem normalizedCoeff_eq_mul_jet {E : Type} [Field E] [CMType E] [WeilData E]
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε)
    (a : ℂ) (r : ℕ) (s : InfinitePlace E → ℂ) (f : 𝒮 V) (α : InfinitePlace E × n →₀ ℕ) :
    a ^ r * (profileFactorial (profileOf α) : ℂ) * MvPowerSeries.coeff α (V.jetSeriesPi s f) =
      a ^ r * ((profileFactorial (profileOf α) : ℂ) / (monomialFactorial α : ℂ)) *
        jet ℂ (.monomial α 1) (V.jetSeriesPi s f) := by
  have hα_ne : (monomialFactorial α : ℂ) ≠ 0 := by
    rw [monomialFactorial, Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.2 fun x _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [← monomialFactorial_mul_coeff_jetSeriesPi_eq_jet]
  field_simp [hα_ne]

/-- **PR #1426 §1 eq. (3) Schur-profile per-place transport:**
For every Schur weight profile `κ` fitting `(n, n')`, with per-place degree
`l_τ = ∑ h ∈ range (card n'), h * κ τ h`,
`schurJet κ (V.jetSeriesPi s f) = P_l(s) • schurJet κ (V.jetSeries 1 f)`. -/
theorem schurJet_jetSeriesPi_eq_profileProd_smul {E : Type} [Field E] [CMType E] [WeilData E]
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : InfinitePlace E → ℕ → ℕ}
    (h_fits : FitsRanks (fun _ ↦ n) (fun _ ↦ n') κ)
    (s : InfinitePlace E → ℂ) (f : 𝒮 ((stdSpace E n).hom (stdSpace E n'))) :
    schurJet κ (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi s f) =
      profileProd s (fun τ ↦ ∑ h ∈ Finset.range (Fintype.card n'), h * κ τ h) •
        schurJet κ (((stdSpace E n).hom (stdSpace E n')).jetSeries 1 f) :=
  schurJet_jetSeriesPi_eq_smul h_fits s f

/-- **PR #1426 §1 — ONE FIXED PROFILE scalar recovery (`lead-c` 17:24 UTC #3):**
For **one fixed profile** `l : InfinitePlace E → ℕ`, there exists a complex scalar `b_l : ℂ`
(depending on that fixed profile `l` alone — NOT uniform across distinct profiles!) such that:
1. `b_l ^ (∑ τ, l τ) = P_l(s)` whenever `∑ τ, l τ ≠ 0` (and `b_l = 1` when `∑ τ, l τ = 0`);
2. for EVERY multi-index `α` of that **one fixed profile** (`profileOf α = l`) and EVERY `f : 𝒮 V`,
   `[Z^α] (V.jetSeriesPi s f) = [Z^α] (V.jetSeries b_l f)`.

For a Schur profile `κ` with `l_τ = ∑ h < card n', h * κ τ h`, the same scalar `b_l` satisfies
`schurJet κ (V.jetSeriesPi s f) = schurJet κ (V.jetSeries b_l f)` for that **one fixed profile**
`κ`. -/
theorem exists_oneFixedProfile_scalar_of_jetSeriesPi {E : Type} [Field E] [CMType E] [WeilData E]
    (s : InfinitePlace E → ℂ) (l : InfinitePlace E → ℕ) :
    ∃ b_l : ℂ,
      b_l ^ (∑ τ : InfinitePlace E, l τ) = profileProd s l ∧
      (∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε) (f : 𝒮 V)
        (α : InfinitePlace E × n →₀ ℕ),
        profileOf α = l →
          MvPowerSeries.coeff α (V.jetSeriesPi s f) = MvPowerSeries.coeff α (V.jetSeries b_l f)) ∧
      (∀ {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
        {κ : InfinitePlace E → ℕ → ℕ},
        FitsRanks (fun _ ↦ n) (fun _ ↦ n') κ →
        (∀ τ : InfinitePlace E, ∑ h ∈ Finset.range (Fintype.card n'), h * κ τ h = l τ) →
        ∀ f : 𝒮 ((stdSpace E n).hom (stdSpace E n')),
          schurJet κ (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi s f) =
            schurJet κ (((stdSpace E n).hom (stdSpace E n')).jetSeries b_l f)) := by
  by_cases hsum : ∑ τ : InfinitePlace E, l τ = 0
  · have hl0 : ∀ τ : InfinitePlace E, l τ = 0 := fun τ ↦
      Finset.sum_eq_zero_iff.1 hsum τ (Finset.mem_univ τ)
    have hP1 : profileProd s l = 1 := by simp [profileProd, hl0]
    refine ⟨1, by simp [hsum, hP1], fun V f α hα ↦ ?_, fun {_ _ _ _ _ _ κ} h_fits hκ f ↦ ?_⟩
    · rw [coeff_jetSeriesPi_eq_profileProd_mul, hα, hP1, one_mul]
    · rw [schurJet_jetSeriesPi_eq_profileProd_smul h_fits,
        show (fun τ ↦ ∑ h ∈ Finset.range (Fintype.card _), h * κ τ h) = l from funext hκ,
        hP1, one_smul]
  · obtain ⟨b_l, hb_l⟩ : ∃ b_l : ℂ, b_l ^ (∑ τ : InfinitePlace E, l τ) = profileProd s l := by
      let poly : Polynomial ℂ :=
        Polynomial.X ^ (∑ τ : InfinitePlace E, l τ) - Polynomial.C (profileProd s l)
      have hdeg : poly.natDegree = ∑ τ : InfinitePlace E, l τ := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow _
        · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
          exact Nat.pos_of_ne_zero hsum
      have hdeg_pos : 0 < poly.degree := by
        rw [Polynomial.degree_eq_natDegree (by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; exact hsum hdeg.symm), hdeg]
        exact_mod_cast Nat.pos_of_ne_zero hsum
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root poly hdeg_pos.ne'
      refine ⟨z, ?_⟩
      simpa [poly, Polynomial.IsRoot.def, sub_eq_zero] using hz
    refine ⟨b_l, hb_l, fun V f α hα ↦ ?_, fun {_ _ _ _ _ _ κ} h_fits hκ f ↦ ?_⟩
    · rw [coeff_jetSeriesPi_eq_profileProd_mul, V.jetSeries_eq_jetSeriesPi b_l,
        coeff_jetSeriesPi_eq_profileProd_mul, hα]
      have hconst : profileProd (fun _ : InfinitePlace E ↦ b_l) l =
          b_l ^ (∑ τ : InfinitePlace E, l τ) := by
        simp [profileProd, Finset.prod_pow_eq_pow_sum]
      rw [hconst, hb_l]
    · rw [schurJet_jetSeriesPi_eq_profileProd_smul h_fits,
        Space.jetSeries_eq_jetSeriesPi (a := b_l),
        schurJet_jetSeriesPi_eq_profileProd_smul h_fits,
        show (fun τ ↦ ∑ h ∈ Finset.range (Fintype.card _), h * κ τ h) = l from funext hκ]
      have hconst : profileProd (fun _ : InfinitePlace E ↦ b_l) l =
          b_l ^ (∑ τ : InfinitePlace E, l τ) := by
        simp [profileProd, Finset.prod_pow_eq_pow_sum]
      rw [hconst, hb_l]

/-- **PR #1426 §1 Negative Control (marginal vs monomial factorial on two copies of one mark):**
For `Φ = Unit`, `I = Fin 2`, and `α = (1, 1)` (profile `l = 2`), the marginal factorial is
`L_l = 2` while the monomial factorial is `α! = 1`, so `L_l ≠ α!`. -/
theorem marginal_ne_monomial_factorial_two_copies :
    let α : Unit × Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)
    profileOf α () = 2 ∧
    profileFactorial (profileOf α) = 2 ∧
    monomialFactorial α = 1 ∧
    profileFactorial (profileOf α) ≠ monomialFactorial α := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end ProfileFactorials

/-! ## §2. Primitive marked eigenlines at a ramified reading (`PR #1426` §2 eqs. (4)–(6)) -/

section PrimitiveEigenlines

/-- The Lagrange factor `∏_{k ≠ j} (X - a_k)` over a commutative ring `R`. -/
def lagrangePoly {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (a : ι → R) (j : ι) : Polynomial R :=
  ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (a k))

/-- The marked eigenline scale `c_j = P'(a_j) = ∏_{k ≠ j} (a_j - a_k)`. -/
def markedEigenScale {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (a : ι → R) (j : ι) : R :=
  ∏ k ∈ Finset.univ.erase j, (a j - a k)

private lemma lagrangePoly_monic {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (a : ι → R) (j : ι) : (lagrangePoly a j).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (a k)

private lemma lagrangePoly_natDegree {R ι : Type*} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι]
    (a : ι → R) (j : ι) : (lagrangePoly a j).natDegree = Fintype.card ι - 1 := by
  rw [lagrangePoly, Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (a k)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, smul_eq_mul, mul_one]

private lemma lagrangePoly_eval_self {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (a : ι → R) (j : ι) : (lagrangePoly a j).eval (a j) = markedEigenScale a j := by
  simp [lagrangePoly, markedEigenScale, Polynomial.eval_prod]

private lemma lagrangePoly_eval_ne {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (a : ι → R) {j k : ι} (hjk : k ≠ j) : (lagrangePoly a j).eval (a k) = 0 := by
  rw [lagrangePoly, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hjk, Finset.mem_univ k⟩) (by simp)

/-- **PR #1426 §2 eq. (4) (Primitive marked eigenline `L ∩ K e_j = R · P'(a_j) · e_j`):**
Over ANY integral domain `R` and any finite family of distinct elements `a : ι → R`, a polynomial
`g ∈ R[X]` of degree `< #ι` vanishes at every `a k` (`k ≠ j`) if and only if
`g = C r * ∏_{k ≠ j} (X - a_k)` for some `r ∈ R`, and in that case its `j`-th coordinate is
`g(a_j) = r * P'(a_j) = r * ∏_{k ≠ j} (a_j - a_k)`. Works at every ramified or unramified prime
without assuming `L = ⊕ R e_j`. -/
theorem mem_integralEigenline_iff_exists_mul_lagrangePoly
    {R ι : Type*} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι]
    {a : ι → R} (ha : Function.Injective a) (j : ι)
    {g : Polynomial R} (hg_deg : g.natDegree < Fintype.card ι) :
    (∀ k : ι, k ≠ j → g.eval (a k) = 0) ↔
      ∃ r : R, g = Polynomial.C r * lagrangePoly a j ∧
        g.eval (a j) = r * markedEigenScale a j := by
  classical
  constructor
  · intro hvan
    set Q : Polynomial R := lagrangePoly a j
    have hQ_monic : Q.Monic := lagrangePoly_monic a j
    have hQ_deg : Q.natDegree = Fintype.card ι - 1 := lagrangePoly_natDegree a j
    set q : Polynomial R := g /ₘ Q
    set rem : Polynomial R := g %ₘ Q
    have hdiv : rem + Q * q = g := Polynomial.modByMonic_add_div g Q
    have hrem_van (k : ι) (hk : k ≠ j) : rem.eval (a k) = 0 := by
      have h1 := congrArg (fun p : Polynomial R ↦ p.eval (a k)) hdiv
      rw [Polynomial.eval_add, Polynomial.eval_mul, lagrangePoly_eval_ne a hk, zero_mul, add_zero]
        at h1
      exact h1.trans (hvan k hk)
    have hrem_zero : rem = 0 := by
      by_contra hne
      have h_sub : (Finset.univ.erase j).image a ⊆ rem.roots.toFinset := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
        exact hrem_van k (Finset.mem_erase.1 hk).1
      have hcard_img : ((Finset.univ.erase j).image a).card = Fintype.card ι - 1 := by
        rw [Finset.card_image_of_injective _ ha, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ]
      have hcard_roots : rem.roots.toFinset.card ≤ rem.natDegree :=
        (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' rem)
      have hrem_lt : rem.degree < Q.degree := Polynomial.degree_modByMonic_lt g hQ_monic
      have hrem_natLt : rem.natDegree < Fintype.card ι - 1 := by
        rw [← hQ_deg]
        exact Polynomial.natDegree_lt_natDegree hne hrem_lt
      have hle := Finset.card_le_card h_sub
      omega
    have hg_eq : g = q * Q := by
      rw [← hdiv, hrem_zero, zero_add, mul_comm]
    have hq_deg : q.natDegree = 0 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · have hsum := Polynomial.natDegree_mul hq0 hQ_monic.ne_zero
        rw [← hg_eq, hQ_deg] at hsum
        have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨j⟩
        omega
    obtain ⟨r, hr⟩ := Polynomial.natDegree_eq_zero.1 hq_deg
    rw [← hr] at hg_eq
    refine ⟨r, hg_eq, ?_⟩
    rw [hg_eq, Polynomial.eval_mul, Polynomial.eval_C, lagrangePoly_eval_self]
  · rintro ⟨r, rfl, -⟩ k hk
    rw [Polynomial.eval_mul, lagrangePoly_eval_ne a hk, mul_zero]

/-- **PR #1426 §2 eq. (6) (Exact coefficientwise unit-rescaling transport):**
For per-place units `u : Φ → Rˣ`, rescaling `w_{τ,i} = u_τ Z_{τ,i}` gives
`[Z^α] F_D = P_l(u) * [w^α] F_prim`, preserving valuations and profile contents at every reading. -/
theorem coeff_unitRescale_eq_profileProd_mul {R Φ I : Type*} [CommRing R] [Fintype Φ] [Fintype I]
    (u : Φ → Rˣ) (F_prim : MvPowerSeries (Φ × I) R) (α : Φ × I →₀ ℕ) :
    MvPowerSeries.coeff α (F_prim.rescale fun x : Φ × I ↦ (u x.1 : R)) =
      profileProd (fun τ ↦ (u τ : R)) (profileOf α) * MvPowerSeries.coeff α F_prim :=
  coeff_rescale_pi (fun τ ↦ (u τ : R)) F_prim α

/-- **PR #1426 §2 eq. (6) norm preservation:** over any normed field `K` where each `u_τ` has
norm `1`, rescaling by `u` preserves `‖[w^α] F_prim‖` and `‖L_l * [w^α] F_prim‖` identically. -/
theorem norm_profileFactorial_mul_coeff_unitRescale {K Φ I : Type*} [NormedField K]
    [Fintype Φ] [Fintype I] {u : Φ → K} (hu : ∀ τ : Φ, ‖u τ‖ = 1)
    (F_prim : MvPowerSeries (Φ × I) K) (α : Φ × I →₀ ℕ) :
    ‖(profileFactorial (profileOf α) : K) *
        MvPowerSeries.coeff α (F_prim.rescale fun x : Φ × I ↦ u x.1)‖ =
      ‖(profileFactorial (profileOf α) : K) * MvPowerSeries.coeff α F_prim‖ := by
  rw [coeff_rescale_pi, ← mul_assoc, norm_mul, norm_mul, profileProd, norm_prod]
  have h1 : ∏ τ : Φ, ‖u τ ^ profileOf α τ‖ = 1 :=
    Finset.prod_eq_one fun τ _ ↦ by rw [norm_pow, hu τ, one_pow]
  rw [h1, mul_one, norm_mul]

/-- **PR #1426 §2 Negative Control (`P = X² - 3`):**
For `L = ℤ[X]/(X² - 3)` embedded into `ℝ × ℝ` by `a + b√3 ↦ (a + b√3, a - b√3)`:
1. `(2√3, 0)` lies in `L` (at `a = √3, b = 1`, i.e., `c₀ = P'(√3) = 2√3`);
2. `(1, 0)` does NOT lie in `L` (no integers `a, b ∈ ℤ` satisfy `a + b√3 = 1` and `a - b√3 = 0`). -/
theorem unscaled_eigenvector_not_integral_sqrt3 :
    (∃ a b : ℝ, a = Real.sqrt 3 ∧ b = 1 ∧
      a + b * Real.sqrt 3 = 2 * Real.sqrt 3 ∧ a - b * Real.sqrt 3 = 0) ∧
    ¬∃ a b : ℤ, (a : ℝ) + (b : ℝ) * Real.sqrt 3 = 1 ∧ (a : ℝ) - (b : ℝ) * Real.sqrt 3 = 0 := by
  refine ⟨⟨Real.sqrt 3, 1, rfl, rfl, by ring, by ring⟩, ?_⟩
  rintro ⟨a, b, h1, h2⟩
  have h2a : (2 * a : ℤ) = 1 := by
    have hr : ((2 * a : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    exact Int.cast_injective hr
  omega

end PrimitiveEigenlines

/-! ## §3. Level factor `t_τ = τ(β) s_τ` & archimedean squared-norm identity (`PR #1426` §3 eqs. (7)–(9)) -/

section LevelPullback

/-- **PR #1426 §3 eq. (9) (Archimedean squared-norm identity for `t_τ = τ(β) s_τ`):**
For any CM field `E`, any `β : E` with `β * star β = (M : E)` (`0 < M`), any nonzero per-place
scales `s : InfinitePlace E → ℂ`, and any profile `l : InfinitePlace E → ℕ`, setting
`t τ := Φ τ β * s τ` gives:
1. `‖Φ τ β‖ ^ 2 = M` for every `τ`;
2. `‖P_l(t)‖ ^ 2 = ∏ τ, (M * ‖s τ‖ ^ 2) ^ l τ`;
3. `Real.log (‖P_l(t)‖ ^ 2) = ∑ τ, (l τ : ℝ) * (Real.log M + Real.log (‖s τ‖ ^ 2))`. -/
theorem log_norm_sq_profileProd_levelPullback {E : Type} [Field E] [CMType E]
    {β : E} {M : ℕ} (hM : 0 < M) (hβ : β * star β = (M : E))
    {s : InfinitePlace E → ℂ} (hs : ∀ τ : InfinitePlace E, s τ ≠ 0)
    (l : InfinitePlace E → ℕ) :
    (∀ τ : InfinitePlace E, ‖Φ τ β‖ ^ 2 = M) ∧
    ‖profileProd (fun τ ↦ Φ τ β * s τ) l‖ ^ 2 =
      ∏ τ : InfinitePlace E, ((M : ℝ) * ‖s τ‖ ^ 2) ^ l τ ∧
    Real.log (‖profileProd (fun τ ↦ Φ τ β * s τ) l‖ ^ 2) =
      ∑ τ : InfinitePlace E, (l τ : ℝ) * (Real.log M + Real.log (‖s τ‖ ^ 2)) := by
  have hβ_norm (τ : InfinitePlace E) : ‖Φ τ β‖ ^ 2 = M := by
    have h1 : Φ τ β * starRingEnd ℂ (Φ τ β) = (M : ℂ) := by
      rw [← RCLike.star_def, ← map_star_complex, ← map_mul, hβ, map_natCast]
    have h2 : (‖Φ τ β‖ ^ 2 : ℝ) = (Φ τ β * starRingEnd ℂ (Φ τ β)).re := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [h2, h1, Complex.natCast_re]
  have hprod_sq :
      ‖profileProd (fun τ ↦ Φ τ β * s τ) l‖ ^ 2 =
        ∏ τ : InfinitePlace E, ((M : ℝ) * ‖s τ‖ ^ 2) ^ l τ := by
    rw [profileProd, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [norm_pow, norm_mul, ← pow_mul, mul_comm (l τ) 2, pow_mul, mul_pow, hβ_norm τ]
  refine ⟨hβ_norm, hprod_sq, ?_⟩
  rw [hprod_sq, Real.log_prod fun τ _ ↦ pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 hM.ne')
    (pow_ne_zero 2 (norm_ne_zero_iff.2 (hs τ))))]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Real.log_pow, Real.log_mul (Nat.cast_ne_zero.2 hM.ne')
    (pow_ne_zero 2 (norm_ne_zero_iff.2 (hs τ)))]

/-- **PR #1426 §3 Negative Control (omitted level factor `β`):**
With `β = 3` and profile `(2, 1)` on two marks, `P_l(β · s) / P_l(s) = 3 ^ 3 = 27`, so omitting
`β` shifts the 3-adic valuation by `3` (`physical-theta-coordinate-transport.md` §7). -/
theorem omitted_level_factor_ratio (s : Fin 2 → ℚ) :
    profileProd (fun τ : Fin 2 ↦ (3 : ℚ) * s τ) ![2, 1] =
      (27 : ℚ) * profileProd s ![2, 1] := by
  simp [profileProd, Fin.prod_univ_two]
  ring

end LevelPullback

/-! ## §4. Multi-copy extraction without multinomial cost (`PR #1426` §4 eqs. (10)–(11)) -/

section MultiCopyExtraction

variable {R Φ I : Type*} [CommRing R] [Fintype Φ] [DecidableEq Φ] [Fintype I] [DecidableEq I]

/-- The diagonal multi-copy substitution `H(z) = G((b_{τ,i} z_τ)_{τ,i})` mapping a power series
`G` in `Φ × I` variables to a power series in `Φ` variables (`PR #1426` §4 eq. (10)). -/
def diagSubst (b : Φ × I → R) (G : MvPowerSeries (Φ × I) R) : MvPowerSeries Φ R :=
  G.subst fun x : Φ × I ↦ MvPowerSeries.C (b x) * MvPowerSeries.X x.1

/-- The finite set of all multi-indices `α : Φ × I →₀ ℕ` having marginal profile `l : Φ → ℕ`. -/
def profileFiber (l : Φ → ℕ) : Finset (Φ × I →₀ ℕ) :=
  let box : Finset (Φ × I → ℕ) := Fintype.piFinset fun x : Φ × I ↦ Finset.range (l x.1 + 1)
  (box.image Finsupp.equivFunOnFinite.symm).filter fun α ↦ profileOf α = l

private lemma mem_profileFiber_iff (l : Φ → ℕ) (α : Φ × I →₀ ℕ) :
    α ∈ profileFiber l ↔ profileOf α = l := by
  simp only [profileFiber, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro hα
  refine ⟨fun x ↦ α x, fun x ↦ ?_, by ext y; rfl⟩
  have hle : α x ≤ ∑ i : I, α (x.1, i) :=
    Finset.single_le_sum (f := fun i : I ↦ α (x.1, i)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x.2)
  have heq : ∑ i : I, α (x.1, i) = l x.1 := congrFun hα x.1
  dsimp only
  omega

private lemma prod_mvPowerSeries_monomial_one {R σ ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (f : ι → σ →₀ ℕ) :
    ∏ x ∈ s, MvPowerSeries.monomial (f x) (1 : R) = MvPowerSeries.monomial (∑ x ∈ s, f x) 1 := by
  induction s using Finset.induction with
  | empty => simp [MvPowerSeries.monomial_zero_eq_C]
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, ih, MvPowerSeries.monomial_mul_monomial,
      one_mul]

/-- **PR #1426 §4 eq. (10) (Coefficient of `diagSubst`):**
`[z^l] G((b_{τ,i} z_τ)) = ∑_{α : profileOf α = l} (∏_{τ,i} b_{τ,i}^{α_{τ,i}}) * [Z^α] G`. -/
theorem coeff_diagSubst_eq_sum (b : Φ × I → R) (G : MvPowerSeries (Φ × I) R) (l : Φ →₀ ℕ) :
    MvPowerSeries.coeff l (diagSubst b G) =
      ∑ α ∈ profileFiber (fun τ ↦ l τ),
        (∏ x : Φ × I, b x ^ α x) * MvPowerSeries.coeff α G := by
  have h_sub : MvPowerSeries.HasSubst fun x : Φ × I ↦ MvPowerSeries.C (b x) * MvPowerSeries.X x.1 :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun x ↦ by simp
  rw [diagSubst, MvPowerSeries.coeff_subst h_sub]
  have h_prod (α : Φ × I →₀ ℕ) :
      MvPowerSeries.coeff l
          (α.prod fun x k ↦ (MvPowerSeries.C (b x) * MvPowerSeries.X x.1) ^ k) =
        if profileOf α = fun τ ↦ l τ then ∏ x : Φ × I, b x ^ α x else 0 := by
    have h1 : (α.prod fun x k ↦ (MvPowerSeries.C (b x) * MvPowerSeries.X x.1) ^ k) =
        MvPowerSeries.C (∏ x : Φ × I, b x ^ α x) *
          MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (profileOf α)) 1 := by
      rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _)
        (fun x k ↦ (MvPowerSeries.C (b x) * MvPowerSeries.X x.1) ^ k) (fun _ _ ↦ pow_zero _)]
      simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
      congr 1
      have hX : ∀ x : Φ × I,
          (MvPowerSeries.X x.1 : MvPowerSeries Φ R) ^ α x =
            MvPowerSeries.monomial (Finsupp.single x.1 (α x)) (1 : R) := fun x ↦ by
        rw [MvPowerSeries.X, MvPowerSeries.monomial_pow, one_pow,
          Finsupp.smul_single, smul_eq_mul, mul_one]
      simp_rw [hX]
      rw [prod_mvPowerSeries_monomial_one]
      refine congrArg (fun d ↦ MvPowerSeries.monomial d (1 : R)) ?_
      ext τ
      change (Finsupp.applyAddHom (M := ℕ) τ) (∑ x : Φ × I, Finsupp.single x.1 (α x)) = profileOf α τ
      rw [map_sum, Fintype.sum_prod_type]
      simp only [Finsupp.applyAddHom_apply, Finsupp.single_apply, profileOf]
      rw [Finset.sum_eq_single τ]
      · simp
      · intro τ' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ τ) h
    rw [h1, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial]
    have hiff : l = Finsupp.equivFunOnFinite.symm (profileOf α) ↔ profileOf α = fun τ ↦ l τ := by
      constructor
      · intro h; ext τ; simpa using (DFunLike.congr_fun h τ).symm
      · intro h; ext τ; simpa using (congrFun h τ).symm
    by_cases h : profileOf α = fun τ ↦ l τ
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h, mul_one]
    · rw [ite_eq_right (fun h' ↦ h (hiff.1 h')), ite_eq_right h, mul_zero]
  simp_rw [h_prod]
  rw [finsum_eq_sum_of_support_subset (s := profileFiber (fun τ ↦ l τ))]
  · refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [ite_eq_left ((mem_profileFiber_iff _ _).1 hα), smul_eq_mul, mul_comm]
  · intro α hα
    rw [Function.mem_support] at hα
    have hprof : profileOf α = fun τ ↦ l τ := by
      by_contra hne
      simp [hne] at hα
    exact (mem_profileFiber_iff _ _).2 hprof

/-- **PR #1426 §4 eq. (10) with marginal factorial `L_l`:**
`L_l [z^l] H = ∑_{α : profileOf α = l} (∏_{τ,i} b_{τ,i}^{α_{τ,i}}) * (L_l [Z^α] G)`. -/
theorem profileFactorial_mul_coeff_diagSubst_eq_sum
    (b : Φ × I → R) (G : MvPowerSeries (Φ × I) R) (l : Φ →₀ ℕ) :
    (profileFactorial (fun τ ↦ l τ) : R) * MvPowerSeries.coeff l (diagSubst b G) =
      ∑ α ∈ profileFiber (fun τ ↦ l τ),
        (∏ x : Φ × I, b x ^ α x) *
          ((profileFactorial (fun τ ↦ l τ) : R) * MvPowerSeries.coeff α G) := by
  rw [coeff_diagSubst_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ by ring

/-- **PR #1426 §4 Ultrametric extraction without multinomial cost:**
Over any ultrametric normed commutative ring `K`, if all `b_{τ,i}` are integral (`‖b x‖ ≤ 1`) and
`L_l [z^l] (diagSubst b G) ≠ 0`, then SOME multi-index `α` with `profileOf α = l` satisfies
`‖L_l [z^l] (diagSubst b G)‖ ≤ ‖L_l [Z^α] G‖` (ZERO multinomial divisor loss). -/
theorem exists_profile_norm_le_of_diagSubst {K : Type*} [NormedCommRing K] [NormOneClass K]
    [IsUltrametricDist K] {b : Φ × I → K} (hb : ∀ x : Φ × I, ‖b x‖ ≤ 1)
    (G : MvPowerSeries (Φ × I) K) (l : Φ →₀ ℕ)
    (hne : (profileFactorial (fun τ ↦ l τ) : K) * MvPowerSeries.coeff l (diagSubst b G) ≠ 0) :
    ∃ α : Φ × I →₀ ℕ, profileOf α = (fun τ ↦ l τ) ∧
      ‖(profileFactorial (fun τ ↦ l τ) : K) * MvPowerSeries.coeff l (diagSubst b G)‖ ≤
        ‖(profileFactorial (fun τ ↦ l τ) : K) * MvPowerSeries.coeff α G‖ := by
  have hsum := profileFactorial_mul_coeff_diagSubst_eq_sum b G l
  have hne_fib : (profileFiber (I := I) (fun τ ↦ l τ)).Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty, Finset.sum_empty] at hsum
    exact hne hsum
  obtain ⟨α, hα_mem, hα_max⟩ := Finset.exists_max_image (profileFiber (I := I) (fun τ ↦ l τ))
    (fun α ↦ ‖(∏ x : Φ × I, b x ^ α x) *
      ((profileFactorial (fun τ ↦ l τ) : K) * MvPowerSeries.coeff α G)‖) hne_fib
  have h_le_max :
      ‖(profileFactorial (fun τ ↦ l τ) : K) * MvPowerSeries.coeff l (diagSubst b G)‖ ≤
        ‖(∏ x : Φ × I, b x ^ α x) *
          ((profileFactorial (fun τ ↦ l τ) : K) * MvPowerSeries.coeff α G)‖ := by
    rw [hsum]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hα_max
  have hprod_le : ‖∏ x : Φ × I, b x ^ α x‖ ≤ 1 := by
    refine (Finset.norm_prod_le _ _).trans ?_
    refine Finset.prod_le_one₀ (fun x _ ↦ norm_nonneg _) fun x _ ↦ ?_
    by_cases h0 : α x = 0
    · simp [h0]
    · exact (norm_pow_le' _ (Nat.pos_of_ne_zero h0)).trans (pow_le_one₀ (norm_nonneg _) (hb x))
  refine ⟨α, (mem_profileFiber_iff _ _).1 hα_mem, h_le_max.trans ?_⟩
  calc ‖(∏ x : Φ × I, b x ^ α x) *
          ((profileFactorial (fun τ ↦ l τ) : K) * MvPowerSeries.coeff α G)‖
      ≤ ‖∏ x : Φ × I, b x ^ α x‖ *
          ‖(profileFactorial (fun τ ↦ l τ) : K) * MvPowerSeries.coeff α G‖ := norm_mul_le _ _
    _ ≤ 1 * ‖(profileFactorial (fun τ ↦ l τ) : K) * MvPowerSeries.coeff α G‖ := by gcongr
    _ = _ := one_mul _

end MultiCopyExtraction

/-! ## §5. Root dilation & external finite cut-map transport (`PR #1426` §5 eq. (12)) -/

section CutMapTransport

/-- **PR #1426 §5 eq. (12) (Exact finite cut-map transport on `Space.jetSeriesPi`):**
If two finite cut maps `Z_sharp, Z_old : B_in → 𝒮 V` satisfy the vector identity
`Z_sharp v = c • Z_old v`, then linearity of `V.jetSeriesPi` gives exact global scaling by `c`
(with ZERO profile-sized power `c ^ |l|`) on every jet series, every normalized coefficient, and
every Schur jet matrix. -/
theorem jetSeriesPi_cutMap_smul {E B_in : Type} [Field E] [CMType E] [WeilData E]
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε)
    {Z_sharp Z_old : B_in → 𝒮 V} {c : ℂ} (h_cut : ∀ v : B_in, Z_sharp v = c • Z_old v)
    (t : InfinitePlace E → ℂ) (v : B_in) :
    V.jetSeriesPi t (Z_sharp v) = c • V.jetSeriesPi t (Z_old v) := by
  rw [h_cut v, map_smul]

theorem normalizedCoeff_cutMap_smul {E B_in : Type} [Field E] [CMType E] [WeilData E]
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε)
    {Z_sharp Z_old : B_in → 𝒮 V} {c : ℂ} (h_cut : ∀ v : B_in, Z_sharp v = c • Z_old v)
    (a : ℂ) (r : ℕ) (t : InfinitePlace E → ℂ) (v : B_in) (α : InfinitePlace E × n →₀ ℕ) :
    a ^ r * (profileFactorial (profileOf α) : ℂ) * MvPowerSeries.coeff α (V.jetSeriesPi t (Z_sharp v)) =
      c * (a ^ r * (profileFactorial (profileOf α) : ℂ) *
        MvPowerSeries.coeff α (V.jetSeriesPi t (Z_old v))) := by
  rw [jetSeriesPi_cutMap_smul V h_cut t v, map_smul, smul_eq_mul]
  ring

theorem schurJet_jetSeriesPi_cutMap_smul {E B_in : Type} [Field E] [CMType E] [WeilData E]
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {Z_sharp Z_old : B_in → 𝒮 ((stdSpace E n).hom (stdSpace E n'))} {c : ℂ}
    (h_cut : ∀ v : B_in, Z_sharp v = c • Z_old v)
    (κ : InfinitePlace E → ℕ → ℕ) (t : InfinitePlace E → ℂ) (v : B_in) :
    schurJet κ (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi t (Z_sharp v)) =
      c • schurJet κ (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi t (Z_old v)) := by
  rw [jetSeriesPi_cutMap_smul _ h_cut t v, map_smul]

/-- **PR #1426 §7 Negative Control (rational vs integral span `{1, 2T, T²}`):**
Over `ℚ`, `X` lies in the span of `{1, 2 X, X ^ 2}`; over `ℤ`, `X` does NOT lie in the `ℤ`-span
of `{1, 2 X, X ^ 2}` (every integer combination has even coefficient of `X`), proving that a
complex/rational theta-space identification does not identify integral section lattices. -/
theorem rational_span_ne_integral_span_two_T :
    (Polynomial.X : Polynomial ℚ) ∈
      Submodule.span ℚ ({(1 : Polynomial ℚ), 2 * Polynomial.X, Polynomial.X ^ 2} : Set (Polynomial ℚ)) ∧
    (Polynomial.X : Polynomial ℤ) ∉
      Submodule.span ℤ ({(1 : Polynomial ℤ), 2 * Polynomial.X, Polynomial.X ^ 2} : Set (Polynomial ℤ)) := by
  constructor
  · have h2X : (2 * Polynomial.X : Polynomial ℚ) ∈
        Submodule.span ℚ ({(1 : Polynomial ℚ), 2 * Polynomial.X, Polynomial.X ^ 2} : Set (Polynomial ℚ)) :=
      Submodule.subset_span (by simp)
    have hmem : ((2 : ℚ)⁻¹) • (2 * Polynomial.X : Polynomial ℚ) ∈
        Submodule.span ℚ ({(1 : Polynomial ℚ), 2 * Polynomial.X, Polynomial.X ^ 2} : Set (Polynomial ℚ)) :=
      Submodule.smul_mem _ _ h2X
    have hsm : ((2 : ℚ)⁻¹) • (2 * Polynomial.X : Polynomial ℚ) = Polynomial.X := by
      rw [Algebra.smul_def]
      change Polynomial.C (2 : ℚ)⁻¹ * (Polynomial.C 2 * Polynomial.X) = Polynomial.X
      rw [← mul_assoc, ← map_mul]
      norm_num
    rwa [hsm] at hmem
  · intro hmem
    have heven : ∀ p ∈ Submodule.span ℤ
        ({(1 : Polynomial ℤ), 2 * Polynomial.X, Polynomial.X ^ 2} : Set (Polynomial ℤ)),
        Even (p.coeff 1) := by
      intro p hp
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
        rw [Polynomial.coeff_add]; exact hx.add hy) (fun a x _ hx ↦ by
        rw [zsmul_eq_mul, Polynomial.coeff_intCast_mul]; exact hx.mul_left a) hp
      rintro q (rfl | rfl | rfl)
      · rw [Polynomial.coeff_one, ite_eq_right (by decide)]
        exact Even.zero
      · rw [show (2 * Polynomial.X : Polynomial ℤ) = Polynomial.C 2 * Polynomial.X from rfl,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
        exact even_two
      · rw [Polynomial.coeff_X_pow, ite_eq_right (by decide)]
        exact Even.zero
    have h1 := heven Polynomial.X hmem
    rw [Polynomial.coeff_X_one] at h1
    exact Int.not_even_one h1

end CutMapTransport

/-! ## §6. Unified Physical Theta Dictionary `ERH.ThetaModel` (`theta-dictionary.md` §5, Finish-Line Item 7) -/

section ThetaModelSection

open Matrix

/-- **Per-place Cauchy/Gaussian bound on a Heisenberg translate `finHeisenbergOp x (ω (1, g) F)`:**
Directly absorbs the root-of-unity `stdLattice.semichar x` factor (`‖σ (semichar x)‖ = 1`) into
`GaloisLawTo.Space.norm_jet_jetSeriesPi_le_of_isJetConjugateToPi` (strictly upstream of
`ConjugateDatum.lean` and `JetConjugatesAndBounds.lean`). -/
theorem norm_jet_finHeisenbergOp_jetSeriesPi_le_of_isJetConjugateToPi
    {E E' n n' : Type} [Field E] [CMType E] [WeilData E] [Field E'] [CMType E'] [WeilData E']
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {V : Space E (n' × n) (homSigns (n := n) (n' := n') 1 1)}
    {V' : Space E' (n' × n) (homSigns (n := n) (n' := n') 1 1)}
    {σ σ₁ : ℂ ≃+* ℂ} (hσ₁ : ∀ z : ℂ, ‖σ z‖ = ‖σ₁ z‖)
    {e : InfinitePlace E ≃ InfinitePlace E'} {s₀ : InfinitePlace E → ℂ} {t : InfinitePlace E' → ℂ}
    {β : 𝔸f E →+ 𝔸f E'} {Λ : 𝒮 V →ₛₗ[(σ₁ : ℂ →+* ℂ)] 𝒮 V'}
    (hΛ : V.IsJetConjugationToPi V' (σ₁ : ℂ →+* ℂ) e s₀ t β Λ)
    {F : 𝒮 V} (hF : F ∈ V.finitePart) {M : ℝ}
    {x : n' × n → 𝔸f E} {g : Gf E (n' × n)}
    (hM : ∀ y : InfinitePlace E' × n' × n → ℂ,
      ‖Λ (V.ϱ (finVec x) (V.ω (1, g) F)) (realVec y)‖ ≤ Real.exp M)
    {c : InfinitePlace E → ℂ} {Q : MvPolynomial (InfinitePlace E × n' × n) ℂ}
    {L : ℕ} {w A T : ℝ}
    (hT : ∀ τ : InfinitePlace E, ‖σ (c τ)‖ ^ 2 * ‖t (e τ)‖ ^ 2 ≤ T)
    (hQ : ∀ (z : InfinitePlace E × n' × n → ℂ) (R : ℝ),
      ∑ i, ‖σ (z i)‖ ^ 2 ≤ T * (2 * L + 2) * R → ‖σ (MvPolynomial.eval z Q)‖ ≤ A * Real.exp (w + L * R)) :
    ‖σ (jet ℂ Q (V.jetSeriesPi (fun τ ↦ c τ * s₀ τ)
        (V.finHeisenbergOp x (V.ω (1, g) F))))‖ ≤
      Real.exp (M + w) * (2 * L + 2) ^ Fintype.card (InfinitePlace E × n' × n) * A := by
  have h_fh : V.finHeisenbergOp x (V.ω (1, g) F) =
      stdLattice.semichar x • V.ϱ (finVec x) (V.ω (1, g) F) := rfl
  have hsemi : ‖σ (stdLattice.semichar x)‖ = 1 := by
    have hroot : IsOfFinOrder (stdLattice.semichar x) := stdLattice.isOfFinOrder_semichar x
    exact Complex.norm_eq_one_of_pow_eq_one (by
      rw [← map_pow, pow_orderOf_eq_one (stdLattice.semichar x), map_one]) hroot.orderOf_pos.ne'
  rw [h_fh, map_smul, map_smul, smul_eq_mul, map_mul, norm_mul, hsemi, one_mul, hσ₁]
  have hF' : V.ϱ (finVec x) (V.ω (1, g) F) ∈ V.finitePart :=
    Space.rho_finVec_mem_finitePart x (Space.omega_mem_finitePart g hF)
  exact Space.norm_jet_jetSeriesPi_le_of_isJetConjugateToPi
    (hε := by ext; simp [homSigns, pairSign])
    (hΛ.isJetConjugate _ hF') hM
    (fun τ ↦ by simpa only [← hσ₁] using hT τ)
    (fun z R hz ↦ by rw [← hσ₁]; exact hQ z R (by simpa only [hσ₁] using hz))

/-- **Unified Physical Theta Dictionary on one stage `(P, s)`** (`theta-dictionary.md` §5,
finish-line item 7, `lead-c` 2026-11-26 19:07 / 19:54 UTC).

Replaces local per-consumer "native input" structures across all six consumer rows (`VacuumDescent` /
`IntegralVacuum`, `Divisibility` / `AuxPrimeObjects`, `LevelPrimeJetImage` / `JetModuleCriterion` /
`BoundAttained`, `PatternCountObjects`, `ThetaLiftGauge` / `LocalDivisibility`, `ConjugateDatum`)
with the six minimal arithmetic equalities (`frame`, `upper`, `level`, `split_unit`,
`torsion_readings`, `scales`), sitting strictly upstream of every consumer with zero import cycles.

Explicitly separate (NOT fields of `ThetaModel`):
* `ERH.HasLevelElement` (existence of level element `β` with coprime halves, from HP);
* `ERH.VacuumMeanBound` (`VacuumDescent.lean`: mean-only archimedean vacuum bound on `F_vac`,
  strictly superseding the retired uniform-house `ERH.HasVacuumBound`);
* `ERH.HasConjugateDatum` (conjugate `ThetaModel` per `σ` + CM reciprocity, `ConjugateDatum.lean`);
* quantitative split-wild comparison at ramified primes `p ∣ q₁` (`HasSplitWildThetaModels`);
* unramified non-split formal-group normal form (`GeometricTorusInputs`). -/
structure _root_.ERH.ThetaModel {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) where
  /-- Coefficient number field `K ⊂ ℂ`. -/
  K : IntermediateField ℚ ℂ
  [numberField_K : NumberField K]
  /-- Vacuum normalisation scalar `a ∈ ℂˣ` (`a • entireTheta vac = F_{S_0}`, D0). -/
  a : ℂ
  ha_ne : a ≠ 0
  /-- Single marked Fock scale profile `s_upper : P.Φ s → ℂ` (`D_τ = s_τ ∂/∂y_τ`, O4; unified
  across upper and lower sides per `upper-lower-profile-bridge.md` §§3–4 and `lead-c` 23:55 UTC). -/
  s_upper : P.Φ s → ℂ
  hs_upper_ne : ∀ τ : P.Φ s, s_upper τ ≠ 0
  /-- Section content fractional ideal `v` of `K` (`v ≠ 0`). -/
  v : FractionalIdeal (nonZeroDivisors (𝓞 K)) K
  hv_ne : v ≠ 0
  /-- Formal Hermitian unit `U ∈ K[[Z]]` (`U(0) ≠ 0`, D4(i)). -/
  U : MvPowerSeries (P.Φ s) K
  hU₀ : MvPowerSeries.constantCoeff U ≠ 0
  /-- Formal coordinate change `X(Z) ∈ K[[Z]]^g` (`X(0) = 0`, invertible linear term, D4(i)). -/
  X : P.Φ s → MvPowerSeries (P.Φ s) K
  hX₀ : ∀ τ : P.Φ s, MvPowerSeries.constantCoeff (X τ) = 0
  hX_lin : IsUnit (Matrix.of fun τ τ' : P.Φ s ↦
    MvPowerSeries.coeff (Finsupp.single τ' 1) (X τ)).det
  /-- **Field 1 (`frame`, [D0 + D2 + D4(i)]):**
  (i) For every finite-rank standard space `V`, `a ^ |n| • V.jetSeriesPi s_upper V.vacElem` has
  coefficients in the fixed number field `K`;
  (ii) every 2-torsion reading `ratShift γ₂ F_vac 0` (`2 • γ₂ ∈ idealLattice (P.E s) Unit`) lies
  in `K`; and
  (iii) for every finite Heisenberg translate `x : n → 𝔸f (P.E s)`, every coefficient of
  `a ^ |n| • V.jetSeriesPi s_upper (V.finHeisenbergOp x V.vacElem)` is algebraic over `ℚ`
  (lying in a finite extension depending on `x`, NOT the single fixed `K` or the full `ℂ`-space
  `V.finitePart`). -/
  frame :
    (∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
      (V : Space (P.E s) n ε) [V.IsStd],
      ∃ F_K : MvPowerSeries (P.Φ s × n) K,
        F_K.map K.val.toRingHom =
          (a ^ Fintype.card n) • V.jetSeriesPi s_upper V.vacElem) ∧
    (∀ γ₂ : Unit → P.E s, (2 : ℕ) • γ₂ ∈ idealLattice (P.E s) Unit →
      ratShift γ₂
        (a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0 ∈ K) ∧
    (∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
      (V : Space (P.E s) n ε) [V.IsStd] (x : n → 𝔸f (P.E s)) (α : P.Φ s × n →₀ ℕ),
      IsAlgebraic ℚ (MvPowerSeries.coeff α
        ((a ^ Fintype.card n) • V.jetSeriesPi s_upper (V.finHeisenbergOp x V.vacElem))))
  /-- **Field 2 (`upper`, [D3(ii), form U]):** for EVERY good unramified prime `p`
  (`p ∤ M`, `p ∤ P.q₁ s`, `p ≠ P.d`, `p ∤ discr k` — matching `theta-dictionary.md` §5 `p ∤ M N q`;
  bad primes `p = P.d`, `p ∣ P.q₁ s`, `p ∣ M`, `p ∣ discr k` stay on their separate inputs),
  every standard space `V`, every nonzero base norm-similitude `δ : 𝓞 P.F` with
  `δ * star δ = M` (`M ≠ 0`), and every finite translate `x : n → 𝔸f (P.E s)` with `δ * x`
  integral above `p`, the pullback of `a ^ |n| • V.finHeisenbergOp x V.vacElem` by
  `Φ τ (algebraMap (star δ)) * s_upper τ` factors as `(∏ i, U_i ^ M) * H(X)` with
  `H ∈ (valRingCp p)[[X]]`. -/
  upper : ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space (P.E s) n ε) [V.IsStd] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {δ : 𝓞 P.F} {M : ℕ}, M ≠ 0 → δ * star δ = (M : 𝓞 P.F) →
    ¬ p ∣ M → ¬ p ∣ P.q₁ s → p ≠ P.d → ¬ (p : ℤ) ∣ NumberField.discr k →
    ∀ {x : n → 𝔸f (P.E s)},
      (∀ (i : n) (w : FinPlace (P.E s)), ↑p ∈ w.asIdeal →
        Valued.v (evalAt w (algebraMap (P.E s) (𝔸f (P.E s))
          (algebraMap P.F (P.E s) (δ : P.F)) * x i)) ≤ 1) →
      ∃ H : MvPowerSeries (P.Φ s × n) (valRingCp p),
        ((a ^ Fintype.card n • V.jetSeriesPi
            (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * s_upper τ)
            (V.finHeisenbergOp x V.vacElem)).map ιₚ) =
          (∏ i : n, (MvPowerSeries.rename (fun τ ↦ (τ, i))
            (U.map (ιₚ.comp K.val.toRingHom))) ^ M) *
          (H.map (valRingCp p).subtype).subst
            (fun y : P.Φ s × n ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2))
              ((X y.1).map (ιₚ.comp K.val.toRingHom)))
  /-- **Field 3 (`level`, [D1 + D3(i) + Lefschetz, form J]):** at every split level prime
  `p ∈ {p₀, p₁}` (`p = p₀ ∨ p = p₁`), for `β * star β = p₀ * p₁` (`p₀ ≠ p₁` totally split in
  `P.E s`, coprime halves `(β) + (star β) = ⊤`), the EXACT half-level modulus `𝔪` with
  `𝔪.ideal = (β)` (excluding trivial `𝔪 = ⊤`!), and `3 * D + 2 ≤ min p₀ p₁`, the
  `valRingCp p`-span of the degree-`≤ D` truncated jets of
  `a ^ 12 • modDatum (stdSpace Unit) (stdSpace (Fin 12)) 𝔪 (Pi.single y₀ 1) vacVector` at scale
  `Φ(β) * s_upper` EQUALS `(c_v / D_β) ^ 12 • jetFrameLattice D (∏ b, U_b ^ (p₀ * p₁)) X`. -/
  level : ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ →
    (p = p₀ ∨ p = p₁) →
    SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
    β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
    Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
    ∀ (𝔪 : Modulus (P.E s)),
      𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
      ∀ (D : ℕ), 3 * D + 2 ≤ min p₀ p₁ →
      ∀ (c_v : ℂ_[p]),
        (∀ x : K, x ∈ v → ‖ιₚ (K.val x)‖ ≤ ‖c_v‖) →
        (∃ x : K, x ∈ v ∧ ‖ιₚ (K.val x)‖ = ‖c_v‖) →
        let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
        let c_ratio : ℂ_[p] := c_v / ιₚ D_β
        let f_pow : MvPowerSeries (P.Φ s × Fin 12 × Unit) ℂ_[p] :=
          ∏ b : Fin 12, MvPowerSeries.rename (fun τ ↦ (τ, b, ()))
            ((U.map (ιₚ.comp K.val.toRingHom)) ^ (p₀ * p₁))
        let X_12 : P.Φ s × Fin 12 × Unit → MvPowerSeries (P.Φ s × Fin 12 × Unit) ℂ_[p] :=
          fun y ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2.1, ()))
            ((X y.1).map (ιₚ.comp K.val.toRingHom))
        Submodule.span (valRingCp p)
          (Set.range fun y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing ↦
            JetModuleCriterion.jetTrunc D
              (((a ^ 12 • ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))).jetSeriesPi
                  (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ)
                  (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) (Fin 12))
                    𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ))) =
        Submodule.map
          ((LinearMap.lsmul ℂ_[p] (JetModuleCriterion.JetSpace (P.Φ s × Fin 12 × Unit) D ℂ_[p])
            (c_ratio ^ 12)).restrictScalars (valRingCp p))
          (JetModuleCriterion.jetFrameLattice (R := valRingCp p) D f_pow (T := X_12)
            (fun y ↦ by
              change MvPowerSeries.constantCoeff
                (MvPowerSeries.rename (fun τ' ↦ (τ', y.2.1, ()))
                  ((X y.1).map (ιₚ.comp K.val.toRingHom))) = 0
              rw [MvPowerSeries.constantCoeff_rename, MvPowerSeries.constantCoeff_map, hX₀, map_zero]))
  /-- **Field 4 (`split_unit`, [D4(ii), truncated modulo degree `p`]):** at every prime `p`
  totally split in `P.E s`, `U` and `X` are `valRingCp p`-integral and invertible modulo total
  degree `p` (never asserted beyond degree `p` or at non-ordinary primes). -/
  split_unit : ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p],
    SplitsCompletely (P.E s) p →
    ‖ιₚ (K.val (MvPowerSeries.constantCoeff U))‖ = 1 ∧
    (∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (K.val (MvPowerSeries.coeff α U))‖ ≤ 1) ∧
    (∀ (τ : P.Φ s) (α : P.Φ s →₀ ℕ), α.degree < p →
      ‖ιₚ (K.val (MvPowerSeries.coeff α (X τ)))‖ ≤ 1) ∧
    ‖ιₚ (K.val (Matrix.of fun τ τ' : P.Φ s ↦
      MvPowerSeries.coeff (Finsupp.single τ' 1) (X τ)).det)‖ = 1
  /-- **Field 5 (`torsion_readings`, [D3(iii)]):** `F_vac := a • entireTheta vacElem` has
  `p`-integral rational torsion readings at every prime `p`. (Existence of a nonzero 2-torsion
  reading is already proved unconditionally for every CM field with `[WeilData]` from `ha_ne` in
  `ERH.VacuumDescent.exists_twoTorsion_ratShift_ne_zero`.) -/
  torsion_readings :
    let F_vac := a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem
    ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s),
      ‖ιₚ (ratShift γ F_vac 0)‖ ≤ 1

attribute [instance] ERH.ThetaModel.numberField_K

/-- **Separate Companion 1 (`physical-level-element.md`, HP ray-prime supplier):**
Existence of a level element `β : 𝓞 P.F` with `β * star β = p₀ * p₁` and coprime halves
`(β) + (star β) = ⊤`. Explicitly NOT a field of `ERH.ThetaModel`. -/
def _root_.ERH.HasLevelElement {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (p₀ p₁ : ℕ) : Prop :=
  ∃ β : 𝓞 P.F, β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) ∧
    Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤

/-- The normalized rank-one vacuum theta function `F_vac := M.a • entireTheta vacElem` of a
`ThetaModel`. -/
def _root_.ERH.ThetaModel.F_vac {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {s : ℕ} (M : ERH.ThetaModel P s) :
    (P.Φ s × Unit → ℂ) → ℂ :=
  M.a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem

/-- The per-place marked Fock source profile supplied by a family of `ThetaModel`s across all
tower stages `s`: uses `s_upper` (`lead-c 22:15 UTC`, `upper-lower-profile-bridge.md` §4). -/
def _root_.ERH.ThetaModel.sourceProfile {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k}
    (M : ∀ s : ℕ, ERH.ThetaModel P s) : P.SourceProfile where
  val s := (M s).s_upper
  ne_zero s := (M s).hs_upper_ne

end ThetaModelSection

/-! ## §7. Conjugate-Datum Repair for the Refuted One-Type Predicate (`conjugate-datum-repair.md` §§2–8, `lead-c` 17:48 UTC) -/

section ConjugateDatumRepair

open Matrix

/-- **Conjugate-datum repair §2 eq. (1) (Stage-independent stabilizer & finite induced CM-type orbit):**
On the induced tower `P.E s = P.F(ζ_{q₁})`, an automorphism `σ : ℂ ≃+* ℂ` preserves the induced
CM type `{Φ τ | τ : P.Φ s}` if and only if `σ` keeps `Φ τ (P.rE s)` in the upper half-plane for
every `τ : P.Φ s` (equivalently, `∀ ψ : k →+* ℂ, 0 < (σ (I * √(ψ δ).re)).im`), a condition
**independent of the tower stage `s`** whose orbit of induced CM types has cardinality at most
`2 ^ Module.finrank ℚ k`. -/
theorem inducedCMType_stabilizer_iff_base {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ) :
    (∀ τ : P.Φ s, ∃ τ' : P.Φ s, σ.toRingHom.comp (Φ τ) = Φ τ') ↔
      ∀ τ : P.Φ s, 0 < (σ (Φ τ (P.rE s))).im := by
  constructor
  · intro h τ
    obtain ⟨τ', hτ'⟩ := h τ
    have h1 := RingHom.congr_fun hτ' (P.rE s)
    change σ (Φ τ (P.rE s)) = Φ τ' (P.rE s) at h1
    rw [h1]
    exact P.phi_rE_im_pos s τ'
  · intro him τ
    let φ : P.E s →+* ℂ := σ.toRingHom.comp (Φ τ)
    refine ⟨InfinitePlace.mk φ, ?_⟩
    exact P.embOfPlace_eq_of_mk_eq s rfl (him τ)

/-- **Conjugate-datum repair §3 eq. (3) (Unit finite multiplier supplies the three lattice
hypotheses and matrix intertwining of `GaloisLawTo.norm_map_smul_vac_sq_le` with `u = 1`):**
For any `𝔸f`-ring isomorphism `φAf : 𝔸f E ≃+* 𝔸f E'` carrying `Ô E` bijectively onto `Ô E'` and
preserving `star`, and any unit `b_σ : (Ô E')ˣ`, the additive map
`β := (AddMonoidHom.mulLeft (b_σ : 𝔸f E')).comp φAf.toAddMonoidHom` satisfies:
1. `β` maps `stdLattice E n` into `stdLattice E' n`;
2. `β` maps `stdLattice E n` surjectively onto `stdLattice E' n`;
3. `β` reflects membership in `stdLattice E n`;
4. for any `g : Gf E n`, `g' : Gf E' n` whose matrix entries are `φAf (g i j)`, `β` intertwines
   matrix multiplication `β ∘ (g *ᵥ x) = g' *ᵥ (β ∘ x)`. -/
theorem unit_finMultiplier_lattice_hyps {E E' n : Type} [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] [WeilData E'] [Fintype n] [DecidableEq n]
    (φAf : 𝔸f E ≃+* 𝔸f E') (hφ_int : ∀ z : 𝔸f E, φAf z ∈ Ô E' ↔ z ∈ Ô E)
    (b_σ : (Ô E')ˣ) :
    let β : 𝔸f E →+ 𝔸f E' := (AddMonoidHom.mulLeft ((b_σ : Ô E') : 𝔸f E')).comp φAf.toAddMonoidHom
    (∀ x ∈ stdLattice E n, β ∘ x ∈ stdLattice E' n) ∧
    (∀ y ∈ stdLattice E' n, ∃ x ∈ stdLattice E n, β ∘ x = y) ∧
    (∀ x : n → 𝔸f E, β ∘ x ∈ stdLattice E' n → x ∈ stdLattice E n) ∧
    (∀ (g : Gf E n) (g' : Gf E' n),
      (∀ i j, g'.val.val i j = φAf (g.val.val i j)) →
      ∀ x : n → 𝔸f E, β ∘ (g.val.val *ᵥ x) = g'.val.val *ᵥ (β ∘ x)) := by
  intro β
  have hb_mem : ((b_σ.val : Ô E') : 𝔸f E') ∈ Ô E' := b_σ.val.2
  have hbinv_mem : ((b_σ.inv : Ô E') : 𝔸f E') ∈ Ô E' := b_σ.inv.2
  have hmul_inv : ((b_σ.inv : Ô E') : 𝔸f E') * ((b_σ.val : Ô E') : 𝔸f E') = 1 := by
    exact_mod_cast b_σ.inv_val
  have hmul_right : ((b_σ.val : Ô E') : 𝔸f E') * ((b_σ.inv : Ô E') : 𝔸f E') = 1 := by
    exact_mod_cast b_σ.val_inv
  refine ⟨fun x hx i ↦ ?_, fun y hy ↦ ?_, fun x hx i ↦ ?_, fun g g' hgg' x ↦ ?_⟩
  · exact (Ô E').mul_mem hb_mem ((hφ_int (x i)).2 (hx i))
  · refine ⟨fun i ↦ φAf.symm (((b_σ.inv : Ô E') : 𝔸f E') * y i), fun i ↦ ?_, ?_⟩
    · rw [← hφ_int, φAf.apply_symm_apply]
      exact (Ô E').mul_mem hbinv_mem (hy i)
    · funext i
      change ((b_σ.val : Ô E') : 𝔸f E') * φAf (φAf.symm (((b_σ.inv : Ô E') : 𝔸f E') * y i)) = y i
      rw [φAf.apply_symm_apply, ← mul_assoc, hmul_right, one_mul]
  · have h1 : ((b_σ.inv : Ô E') : 𝔸f E') * (((b_σ.val : Ô E') : 𝔸f E') * φAf (x i)) ∈ Ô E' :=
      (Ô E').mul_mem hbinv_mem (hx i)
    rw [← mul_assoc, hmul_inv, one_mul] at h1
    exact (hφ_int (x i)).1 h1
  · funext i
    change ((b_σ.val : Ô E') : 𝔸f E') * φAf (∑ j : n, g.val.val i j * x j) =
      ∑ j : n, g'.val.val i j * (((b_σ.val : Ô E') : 𝔸f E') * φAf (x j))
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, hgg' i j]
    ring

/-- **Conjugate-datum repair §3 eq. (3a) (Signed semicharacter compatibility for `π_γ ≡ 1 mod 4`):**
For any CM field `E`, any integral finite adele `κ ∈ Ô E` (such as the cyclotomic unit `κ(σ)`),
any `π_γ : 𝓞 E` with `(4 : 𝓞 E) ∣ π_γ - 1` (`π_γ - 1 = 4 * q`), and any integral normalized finite
vector `x ∈ stdLattice E n`, the signed phase quotient
`selfDualAddChar E (-κ * (q : 𝔸f E) * (x ⬝ᵥ star x))` equals `1`. -/
theorem signed_semichar_phase_eq_one_of_four_dvd {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] {κ : 𝔸f E} (hκ : κ ∈ Ô E) {π_γ q : 𝓞 E} (_h4 : π_γ - 1 = 4 * q)
    {x : n → 𝔸f E} (hx : x ∈ stdLattice E n) :
    stdLattice.selfDualAddChar E (-κ * algebraMap (𝓞 E) (𝔸f E) q * (x ⬝ᵥ star x)) = 1 := by
  refine stdLattice.selfDualAddChar_eq_one_of_mem ?_
  have hq_mem : algebraMap (𝓞 E) (𝔸f E) q ∈ Ô E := algebraMap_mem_Ô.2 q.2
  have hdot_mem : x ⬝ᵥ star x ∈ Ô E := by
    rw [dotProduct]
    exact (Ô E).sum_mem fun i _ ↦ (Ô E).mul_mem (hx i) (star_mem_Ô (hx i))
  exact (Ô E).mul_mem ((Ô E).mul_mem ((Ô E).neg_mem hκ) hq_mem) hdot_mem

/-- **Per-place dictionary §2 eq. (2) / Conjugate-datum repair §4 eq. (5) (All-degree nonresonant
denominator nonvanishing for formal Hermitian-frame uniqueness, valid for arbitrary imprimitive /
induced CM types — strictly supersedes `profileProd_primitive_ne_norm`):**
For ANY CM field `E`, ANY `c : E` with `c * star c = (N : E)` (`1 < N`) satisfying the finite
degree-2 nonresonance condition `∀ τ₁ τ₂, Φ τ₁ c * Φ τ₂ c ≠ (N : ℂ)` (which holds automatically for
primitive `c` and also for `c = b · x / star x` on any imprimitive/induced CM type), and ANY
nonzero multi-index `ν : InfinitePlace E →₀ ℕ` (`ν ≠ 0`),
`(∏ τ, (Φ τ c) ^ (ν τ)) - (N : ℂ) ≠ 0`. -/
theorem profileProd_ne_norm_of_nonresonant {E : Type} [Field E] [CMType E]
    {c : E} {N : ℕ} (hN : 1 < N)
    (hdeg2 : ∀ τ₁ τ₂ : InfinitePlace E, Φ τ₁ c * Φ τ₂ c ≠ (N : ℂ))
    (hc_norm : c * star c = (N : E)) {ν : InfinitePlace E →₀ ℕ} (hν : ν ≠ 0) :
    profileProd (fun τ : InfinitePlace E ↦ Φ τ c) (fun τ ↦ ν τ) - (N : ℂ) ≠ 0 := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast hN
  have h_norm_sq (τ : InfinitePlace E) : ‖Φ τ c‖ ^ 2 = N := by
    have h1 : Φ τ c * starRingEnd ℂ (Φ τ c) = (N : ℂ) := by
      rw [← RCLike.star_def, ← map_star_complex, ← map_mul, hc_norm, map_natCast]
    have h2 : (‖Φ τ c‖ ^ 2 : ℝ) = (Φ τ c * starRingEnd ℂ (Φ τ c)).re := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [h2, h1, Complex.natCast_re]
  intro h0
  have heq : profileProd (fun τ : InfinitePlace E ↦ Φ τ c) (fun τ ↦ ν τ) = (N : ℂ) :=
    sub_eq_zero.1 h0
  have hsum_deg : ∑ τ : InfinitePlace E, ν τ = ν.degree := by
    rw [Finsupp.degree_apply]
    exact (Finset.sum_subset (Finset.subset_univ ν.support) fun i _ hi ↦
      Finsupp.notMem_support_iff.1 hi).symm
  have hdeg_eq_two : ν.degree = 2 := by
    have hnorm_eq : ‖profileProd (fun τ : InfinitePlace E ↦ Φ τ c) (fun τ ↦ ν τ)‖ ^ 2 = (N : ℝ) ^ 2 := by
      rw [heq, Complex.norm_natCast]
    have h_lhs : ‖profileProd (fun τ : InfinitePlace E ↦ Φ τ c) (fun τ ↦ ν τ)‖ ^ 2 =
        (N : ℝ) ^ ν.degree := by
      rw [profileProd, norm_prod, ← Finset.prod_pow]
      have h_each (τ : InfinitePlace E) : ‖Φ τ c ^ ν τ‖ ^ 2 = (N : ℝ) ^ ν τ := by
        rw [norm_pow, ← pow_mul, mul_comm (ν τ) 2, pow_mul, h_norm_sq τ]
      simp_rw [h_each]
      rw [Finset.prod_pow_eq_pow_sum, hsum_deg]
    rw [h_lhs] at hnorm_eq
    exact (pow_right_inj₀ hN_pos hN_gt1.ne').1 hnorm_eq
  -- Degree-2 case: `ν = single τ₁ 1 + single τ₂ 1` (allowing `τ₁ = τ₂`).
  have h_ex_pair : ∃ τ₁ τ₂ : InfinitePlace E,
      profileProd (fun τ : InfinitePlace E ↦ Φ τ c) (fun τ ↦ ν τ) = Φ τ₁ c * Φ τ₂ c := by
    have hsum : ∑ τ : InfinitePlace E, ν τ = 2 := hsum_deg.trans hdeg_eq_two
    have hne_supp : ν.support.Nonempty := Finsupp.support_nonempty_iff.2 hν
    obtain ⟨τ₁, hτ₁⟩ := hne_supp
    have hτ₁_pos : 0 < ν τ₁ := Finsupp.mem_support_iff.1 hτ₁ |> Nat.pos_of_ne_zero
    have hτ₁_le : ν τ₁ ≤ 2 := by
      have h1 : ν τ₁ ≤ ∑ τ : InfinitePlace E, ν τ :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ τ₁)
      omega
    rcases (show ν τ₁ = 2 ∨ ν τ₁ = 1 by omega) with h2 | h1
    · refine ⟨τ₁, τ₁, ?_⟩
      have hrest : ∀ τ : InfinitePlace E, τ ≠ τ₁ → ν τ = 0 := by
        intro τ hne
        have hsplit := Finset.add_sum_erase Finset.univ (fun x ↦ ν x) (Finset.mem_univ τ₁)
        rw [h2, hsum] at hsplit
        have hzero : ∑ x ∈ Finset.univ.erase τ₁, ν x = 0 := by omega
        exact Finset.sum_eq_zero_iff.1 hzero τ (Finset.mem_erase.2 ⟨hne, Finset.mem_univ τ⟩)
      rw [profileProd, Finset.prod_eq_single τ₁ (fun τ _ hne ↦ by rw [hrest τ hne, pow_zero])
        (fun h ↦ absurd (Finset.mem_univ τ₁) h), h2, sq]
    · have hrest_sum : ∑ x ∈ Finset.univ.erase τ₁, ν x = 1 := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun x ↦ ν x) (Finset.mem_univ τ₁)
        omega
      obtain ⟨τ₂, hτ₂_mem, hτ₂_pos⟩ : ∃ τ₂ ∈ Finset.univ.erase τ₁, 0 < ν τ₂ := by
        by_contra hall
        push Not at hall
        have h0' : ∑ x ∈ Finset.univ.erase τ₁, ν x = 0 :=
          Finset.sum_eq_zero fun x hx ↦ Nat.eq_zero_of_le_zero (hall x hx)
        omega
      have hτ₂_eq : ν τ₂ = 1 := by
        have hle := Finset.single_le_sum (f := fun x ↦ ν x) (fun _ _ ↦ Nat.zero_le _) hτ₂_mem
        omega
      have hτ₂_ne : τ₂ ≠ τ₁ := (Finset.mem_erase.1 hτ₂_mem).1
      have hrest : ∀ τ : InfinitePlace E, τ ≠ τ₁ → τ ≠ τ₂ → ν τ = 0 := by
        intro τ hne₁ hne₂
        have hsplit := Finset.add_sum_erase (Finset.univ.erase τ₁) (fun x ↦ ν x) hτ₂_mem
        rw [hτ₂_eq, hrest_sum] at hsplit
        have hzero : ∑ x ∈ (Finset.univ.erase τ₁).erase τ₂, ν x = 0 := by omega
        exact Finset.sum_eq_zero_iff.1 hzero τ
          (Finset.mem_erase.2 ⟨hne₂, Finset.mem_erase.2 ⟨hne₁, Finset.mem_univ τ⟩⟩)
      refine ⟨τ₁, τ₂, ?_⟩
      rw [profileProd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₁), h1, pow_one,
        Finset.prod_eq_single τ₂ (fun τ hτ hne₂ ↦ by
          rw [hrest τ (Finset.mem_erase.1 hτ).1 hne₂, pow_zero])
          (fun h ↦ absurd hτ₂_mem h), hτ₂_eq, pow_one]
  obtain ⟨τ₁, τ₂, hpair⟩ := h_ex_pair
  exact hdeg2 τ₁ τ₂ (hpair.symm.trans heq)

/-- **Conjugate-datum repair §4 eqs. (4), (6), (7) (Two-space semilinear jet-equivalence
constructor):**
Replaces single-space `JetConjugatesAndBounds.exists_isJetConjugation_of_translates`!
Given ANY two standard spaces `V : Space E n 1`, `V' : Space E' n 1`, `σ : ℂ ≃+* ℂ`,
`e : InfinitePlace E ≃ InfinitePlace E'`, nonzero per-place scales `s₀ : InfinitePlace E → ℂ`,
`t : InfinitePlace E' → ℂ` (`∀ w, t w ≠ 0`), additive `β : 𝔸f E →+ 𝔸f E'` preserving `semichar`
and the Heisenberg cocycle, a generator `F : 𝒮 V` whose finite translates span `V.finitePart`,
and a target `F' ∈ V'.finitePart` satisfying generator-level two-space per-place jet conjugation,
constructs `L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V'` satisfying **`V.IsJetConjugationToPi V' σ e s₀ t β L`**
on ALL of `V.finitePart`. -/
theorem exists_isJetConjugationToPi_of_translates {E E' n : Type} [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] [WeilData E'] [Fintype n] [DecidableEq n]
    (V : Space E n 1) (V' : Space E' n 1)
    {σ : ℂ ≃+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {s₀ : InfinitePlace E → ℂ} {t : InfinitePlace E' → ℂ} (ht : ∀ w : InfinitePlace E', t w ≠ 0)
    {β : 𝔸f E →+ 𝔸f E'}
    (h_semi : ∀ {x : n → 𝔸f E}, x ∈ stdLattice E n →
      σ (stdLattice.semichar x) = stdLattice.semichar (β ∘ x))
    (h_cocycle : ∀ x y : n → 𝔸f E,
      σ (stdLattice.selfDualAddChar E (stdLattice.half * star y ⬝ᵥ x)) =
        stdLattice.selfDualAddChar E' (stdLattice.half * star (β ∘ y) ⬝ᵥ (β ∘ x)))
    {F : 𝒮 V} (h_span : V.finitePart ≤ Submodule.span ℂ
      (Set.range fun x : n → 𝔸f E ↦ V.ϱ (finVec x) F))
    {F' : 𝒮 V'} (hF' : F' ∈ V'.finitePart)
    (hJ : ∀ x : n → 𝔸f E, Space.IsJetConjugateToPi (σ : ℂ →+* ℂ) e s₀ t
      (V.ϱ (finVec x) F) (V'.ϱ (finVec (β ∘ x)) F')) :
    ∃ L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V',
      V.IsJetConjugationToPi V' (σ : ℂ →+* ℂ) e s₀ t β L ∧ L F = F' := by
  let renamedJet : V'.finitePart →ₗ[ℂ] MvPowerSeries (InfinitePlace E × n) ℂ :=
    LinearMap.domRestrict
      ((MvPowerSeries.rename (e.symm.prodCongr (Equiv.refl n))).toLinearMap ∘ₗ V'.jetSeriesPi t)
      V'.finitePart
  let conjJet : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] MvPowerSeries (InfinitePlace E × n) ℂ :=
    { toFun := fun f ↦ MvPowerSeries.map (σ : ℂ →+* ℂ) (V.jetSeriesPi s₀ f)
      map_add' := by simp
      map_smul' := by simp [smul_eq_C_mul] }
  let L₀ : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] V'.finitePart := renamedJet.leftInverse ∘ₛₗ conjJet
  have h_inj : LinearMap.ker renamedJet = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun f hf ↦ Subtype.ext ?_
    have h_pi : V'.jetSeriesPi t f = 0 := (MvPowerSeries.renameEquiv ..).map_eq_zero_iff.1 hf
    have h_one : V'.jetSeries 1 f = 0 := by
      ext α
      have hα := congrArg (MvPowerSeries.coeff α) h_pi
      rw [coeff_jetSeriesPi_eq_profileProd_mul, map_zero] at hα
      have hP_ne : profileProd t (profileOf α) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun w _ ↦ pow_ne_zero _ (ht w)
      exact (mul_eq_zero.1 hα).resolve_left hP_ne
    exact Space.eq_zero_of_jetSeries_eq_zero f.2 one_ne_zero h_one
  have hL₀ (x : n → 𝔸f E) : L₀ (V.ϱ (finVec x) F) =
      ⟨V'.ϱ (finVec (β ∘ x)) F', Space.rho_finVec_mem_finitePart (β ∘ x) hF'⟩ := by
    have h_jet : conjJet (V.ϱ (finVec x) F) =
        renamedJet ⟨_, Space.rho_finVec_mem_finitePart (β ∘ x) hF'⟩ := by
      simpa [conjJet, renamedJet, Space.IsJetConjugateToPi] using hJ x
    simp [L₀, h_jet, LinearMap.leftInverse_apply_of_inj h_inj]
  let L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V' := V'.finitePart.subtype ∘ₛₗ L₀
  have hL (x : n → 𝔸f E) : L (V.ϱ (finVec x) F) = V'.ϱ (finVec (β ∘ x)) F' :=
    congrArg Subtype.val (hL₀ x)
  have hϱ (f : 𝒮 V) (hf : f ∈ V.finitePart) :
      ∀ x : n → 𝔸f E, L (V.ϱ (finVec x) f) = V'.ϱ (finVec (β ∘ x)) (L f) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (h_span hf)
    · rintro _ ⟨w, rfl⟩ x
      have h_add : β ∘ (x + w) = β ∘ x + β ∘ w := funext fun i ↦ map_add β (x i) (w i)
      rw [Space.rho_finVec_rho_finVec, map_smulₛₗ, hL, h_add, hL,
        Space.rho_finVec_rho_finVec]
      change σ (stdLattice.selfDualAddChar E (stdLattice.half * star w ⬝ᵥ x)) • _ = _
      rw [h_cocycle x w]
    · simp
    · simp +contextual
    · intro a u _ hu x
      rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, hu x]
  have hJC (f : 𝒮 V) (hf : f ∈ V.finitePart) :
      Space.IsJetConjugateToPi (σ : ℂ →+* ℂ) e s₀ t f (L f) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (h_span hf)
    · rintro _ ⟨w, rfl⟩
      simpa [hL] using hJ w
    · simp [Space.IsJetConjugateToPi]
    · simp +contextual [Space.IsJetConjugateToPi]
    · simp +contextual [Space.IsJetConjugateToPi, smul_eq_C_mul]
  have hLF : L F = F' := by
    have h0 := hL 0
    have hβ0 : β ∘ (0 : n → 𝔸f E) = 0 := funext fun _ ↦ map_zero β
    rw [hβ0] at h0
    simpa [finVec] using h0
  exact ⟨L, ⟨⟨fun hx ↦ h_semi hx, fun _ ↦ (L₀ _).2, fun hf ↦ hϱ _ hf⟩, hJC⟩, hLF⟩

/-- **Pointwise product factorization of finite Heisenberg translates of the standard vacuum:**
for any CM field `E`, any standard space `V : Space E n ε` (`[V.IsStd]`), any finite adelic
translate `x : n → 𝔸f E`, and any adelic vector `y : n → 𝔸 E`,
`(V.ϱ (finVec x) V.vacElem) y` factors as the product over `i : n` of the corresponding rank-one
translates on `stdSpace E Unit`. -/
theorem rho_finVec_vacElem_apply_eq_prod {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]
    (x : n → 𝔸f E) (y : n → 𝔸 E) :
    (V.ϱ (finVec x) V.vacElem) y =
      ∏ i : n, ((stdSpace E Unit).ϱ (finVec fun _ : Unit ↦ x i)
        (stdSpace E Unit).vacElem) (fun _ : Unit ↦ y i) := by
  have hε : ε = 1 := Space.IsStd.signs_eq_one V
  subst hε
  simp only [Space.rho_apply]
  rw [Finset.prod_mul_distrib]
  congr 1
  · simp only [adelicHeisenberg, stdForm_one, one_mulVec, dotProduct, Pi.star_apply,
      Fintype.sum_unique, Finset.mul_sum, AddChar.map_sum_eq_prod]
    rw [Circle.coe_prod]
    rfl
  · rw [V.vacElem_apply_eq_prod_lineTheta
      (fun γ ↦ by simp [Space.vecAtPoint, Space.IsStd.point_eq_one, signedSpace])]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [(stdSpace E Unit).vacElem_apply_eq_prod_lineTheta
      (fun γ ↦ by simp [Space.vecAtPoint, stdSpace, signedSpace]), Fintype.prod_unique]
    rfl

/-- **Entire-theta product factorization of finite Heisenberg translates of the standard vacuum:**
`V.entireTheta (V.ϱ (finVec x) V.vacElem) z = ∏ i, (stdSpace E Unit).entireTheta (V₀.ϱ (x i) vac) (z ·, i)`. -/
theorem entireTheta_rho_finVec_vacElem_eq_prod {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]
    (x : n → 𝔸f E) (z : InfinitePlace E × n → ℂ) :
    V.entireTheta (V.ϱ (finVec x) V.vacElem) z =
      ∏ i : n, (stdSpace E Unit).entireTheta
        ((stdSpace E Unit).ϱ (finVec fun _ : Unit ↦ x i) (stdSpace E Unit).vacElem)
        (fun p : InfinitePlace E × Unit ↦ z (p.1, i)) := by
  have h_rvac_prod : Fock.realVac z =
      ∏ i : n, Fock.realVac (fun p : InfinitePlace E × Unit ↦ z (p.1, i)) := by
    simp only [Fock.realVac, ← Complex.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib,
      dotProduct, Fintype.sum_prod_type_right, Fintype.sum_unique]
    rfl
  rw [Space.entireTheta, rho_finVec_vacElem_apply_eq_prod V x (realVec z), h_rvac_prod,
    ← Finset.prod_div_distrib]
  rfl

private lemma taylorAtZero_finset_prod' {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    taylorAtZero (fun t ↦ ∏ i ∈ s, f i t) = ∏ i ∈ s, taylorAtZero (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [taylorAtZero_const]
  | insert i s hi ih =>
    have h_eq : (fun t ↦ ∏ j ∈ insert i s, f j t) = fun t ↦ f i t * ∏ j ∈ s, f j t := by
      funext t; exact Finset.prod_insert hi
    have h_diff_rest : Differentiable ℂ (fun t ↦ ∏ j ∈ s, f j t) := by
      have h' : ∀ j ∈ s, Differentiable ℂ (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      fun_prop
    rw [h_eq, taylorAtZero_mul ((hf i (Finset.mem_insert_self i s)).analyticAt 0)
      (h_diff_rest.analyticAt 0),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj), Finset.prod_insert hi]

/-- **Per-place jet-series product factorization of finite Heisenberg translates of the standard
vacuum (`V.IsStd`, arbitrary CM field `E`, arbitrary rank `n`, arbitrary `x : n → 𝔸f E`):**
`V.jetSeriesPi c (V.ϱ (finVec x) V.vacElem) = ∏ i, rename (·, i) ((stdSpace E Unit).jetSeriesPi c (V₀.ϱ (x i) vac))`. -/
theorem jetSeriesPi_rho_finVec_vacElem_eq_prod {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]
    (c : InfinitePlace E → ℂ) (x : n → 𝔸f E) :
    V.jetSeriesPi c (V.ϱ (finVec x) V.vacElem) =
      ∏ i : n, MvPowerSeries.rename (fun p : InfinitePlace E × Unit ↦ (p.1, i))
        ((stdSpace E Unit).jetSeriesPi c
          ((stdSpace E Unit).ϱ (finVec fun _ : Unit ↦ x i) (stdSpace E Unit).vacElem)) := by
  have hε : ε = 1 := Space.IsStd.signs_eq_one V
  subst hε
  refine mvPowerSeries_eq_of_forall_line fun v ↦ ?_
  let line : MvPowerSeries (InfinitePlace E × n) ℂ →+* PowerSeries ℂ :=
    (MvPowerSeries.rename fun _ ↦ ()).toRingHom.comp (MvPowerSeries.rescale v)
  let line1 (i : n) : MvPowerSeries (InfinitePlace E × Unit) ℂ →+* PowerSeries ℂ :=
    (MvPowerSeries.rename fun _ ↦ ()).toRingHom.comp
      (MvPowerSeries.rescale fun p : InfinitePlace E × Unit ↦ v (p.1, i))
  have h_line_V (U : MvPowerSeries (InfinitePlace E × n) ℂ) :
      line U = U.subst fun p ↦ v p • (PowerSeries.X : PowerSeries ℂ) := by
    simp [line, PowerSeries.X, MvPowerSeries.subst_comp_subst_apply, MvPowerSeries.rename_eq_subst,
      MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_smul, MvPowerSeries.subst_X,
      MvPowerSeries.hasSubst_of_constantCoeff_zero]
  have h_line_1 (i : n) (U : MvPowerSeries (InfinitePlace E × Unit) ℂ) :
      line1 i U = U.subst fun p ↦ v (p.1, i) • (PowerSeries.X : PowerSeries ℂ) := by
    simp [line1, PowerSeries.X, MvPowerSeries.subst_comp_subst_apply, MvPowerSeries.rename_eq_subst,
      MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_smul, MvPowerSeries.subst_X,
      MvPowerSeries.hasSubst_of_constantCoeff_zero]
  have h_line_rename (i : n) (U : MvPowerSeries (InfinitePlace E × Unit) ℂ) :
      line (MvPowerSeries.rename (fun p : InfinitePlace E × Unit ↦ (p.1, i)) U) = line1 i U := by
    rw [h_line_V, h_line_1, MvPowerSeries.rename_eq_subst,
      MvPowerSeries.subst_comp_subst_apply (.X_comp _)
        (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp [PowerSeries.X])]
    congr 1
    funext p
    exact MvPowerSeries.subst_X
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp [PowerSeries.X]) (p.1, i)
  have h_mem (i : n) :
      (stdSpace E Unit).ϱ (finVec fun _ : Unit ↦ x i) (stdSpace E Unit).vacElem ∈
        (stdSpace E Unit).finitePart :=
    Space.rho_finVec_mem_finitePart _ (stdSpace E Unit).vacElem_mem_finitePart
  have h_diff (i : n) : Differentiable ℂ (fun t : ℂ ↦
      (stdSpace E Unit).entireTheta
        ((stdSpace E Unit).ϱ (finVec fun _ : Unit ↦ x i) (stdSpace E Unit).vacElem)
        (fun p : InfinitePlace E × Unit ↦ c p.1 * (t * v (p.1, i)))) := by
    fun_prop (disch := simp [h_mem i])
  calc line (V.jetSeriesPi c (V.ϱ (finVec x) V.vacElem))
      = taylorAtZero fun t : ℂ ↦
          V.entireTheta (V.ϱ (finVec x) V.vacElem) (fun p ↦ c p.1 * (t * v p)) := by
        simp [Space.taylor_line_eq_subst_jetSeriesPi
          (Space.rho_finVec_mem_finitePart _ V.vacElem_mem_finitePart),
          h_line_V, linearSeries, PowerSeries.X]
    _ = taylorAtZero fun t : ℂ ↦
          ∏ i : n, (stdSpace E Unit).entireTheta
            ((stdSpace E Unit).ϱ (finVec fun _ : Unit ↦ x i) (stdSpace E Unit).vacElem)
            (fun p : InfinitePlace E × Unit ↦ c p.1 * (t * v (p.1, i))) := by
        congr 1; funext t; exact entireTheta_rho_finVec_vacElem_eq_prod V x _
    _ = ∏ i : n, taylorAtZero fun t : ℂ ↦
          (stdSpace E Unit).entireTheta
            ((stdSpace E Unit).ϱ (finVec fun _ : Unit ↦ x i) (stdSpace E Unit).vacElem)
            (fun p : InfinitePlace E × Unit ↦ c p.1 * (t * v (p.1, i))) :=
        taylorAtZero_finset_prod' Finset.univ _ fun i _ ↦ h_diff i
    _ = ∏ i : n, line1 i ((stdSpace E Unit).jetSeriesPi c
          ((stdSpace E Unit).ϱ (finVec fun _ : Unit ↦ x i) (stdSpace E Unit).vacElem)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [Space.taylor_line_eq_subst_jetSeriesPi (h_mem i),
          h_line_1, linearSeries, PowerSeries.X]
    _ = line (∏ i : n, MvPowerSeries.rename (fun p : InfinitePlace E × Unit ↦ (p.1, i))
          ((stdSpace E Unit).jetSeriesPi c
            ((stdSpace E Unit).ϱ (finVec fun _ : Unit ↦ x i) (stdSpace E Unit).vacElem))) := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ (h_line_rename i _).symm

/-- **Rank-one to arbitrary-rank ascent for two-space per-place jet conjugations (`Space.IsJetConjugationToPi`):**
Given a **single rank-one** per-place jet conjugation
`L₀ : 𝒮 (stdSpace E Unit) →ₛₗ[σ] 𝒮 (stdSpace E' Unit)` with `L₀ vacElem ≠ 0` and rank-one
Heisenberg cocycle preservation for `β : 𝔸f E →+ 𝔸f E'`, constructs for **EVERY** finite rank `n`
and EVERY pair of standard spaces `V : Space E n ε`, `V' : Space E' n ε` (`[V.IsStd]`, `[V'.IsStd]`)
a `σ`-semilinear map `L : 𝒮 V →ₛₗ[σ] 𝒮 V'` satisfying:
1. `V.IsJetConjugationToPi V' σ e s₀ t β L`;
2. `L V.vacElem ≠ 0`;
3. pointwise external-power formula `L V.vacElem y = ∏ i, L₀ vacElem (fun _ ↦ y i)` for all
   `y : n → 𝔸 E'`.

Eliminates the higher-rank quantifier `∀ n ε (V) [V.IsStd]` from `ERH.HasOneSidedConjugateDatum`. -/
theorem exists_isJetConjugationToPi_of_rankOne {E E' : Type} [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] [WeilData E']
    {σ : ℂ ≃+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {s₀ : InfinitePlace E → ℂ} {t : InfinitePlace E' → ℂ} (ht : ∀ w : InfinitePlace E', t w ≠ 0)
    {β : 𝔸f E →+ 𝔸f E'}
    (h_cocycle₁ : ∀ x y : 𝔸f E,
      σ (stdLattice.selfDualAddChar E (stdLattice.half * star y * x)) =
        stdLattice.selfDualAddChar E' (stdLattice.half * star (β y) * β x))
    {L₀ : 𝒮 (stdSpace E Unit) →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 (stdSpace E' Unit)}
    (hL₀ : (stdSpace E Unit).IsJetConjugationToPi (stdSpace E' Unit) (σ : ℂ →+* ℂ) e s₀ t β L₀)
    (hL₀_vac : L₀ (stdSpace E Unit).vacElem ≠ 0)
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space E n ε) [V.IsStd] (V' : Space E' n ε) [V'.IsStd] :
    ∃ L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V',
      V.IsJetConjugationToPi V' (σ : ℂ →+* ℂ) e s₀ t β L ∧
      L V.vacElem ≠ 0 ∧
      ∀ y : n → 𝔸 E',
        L V.vacElem y = ∏ i : n, L₀ (stdSpace E Unit).vacElem (fun _ : Unit ↦ y i) := by
  classical
  have hε : ε = 1 := Space.IsStd.signs_eq_one V
  subst hε
  let V₀ : Space E Unit 1 := stdSpace E Unit
  let V₀' : Space E' Unit 1 := stdSpace E' Unit
  let f₀' : 𝒮 V₀' := L₀ V₀.vacElem
  have hf₀'_mem : f₀' ∈ V₀'.finitePart := hL₀.scalesTranslations.map_mem V₀.vacElem_mem_finitePart
  -- Express `f₀' ∈ V₀'.finitePart` as a finite linear combination of `V₀'.ϱ (finVec y) V₀'.vacElem`.
  have hf₀'_span : f₀' ∈ Submodule.span ℂ
      (Set.range fun y : Unit → 𝔸f E' ↦ V₀'.finHeisenbergOp y V₀'.vacElem) := by
    unfold Space.finitePart at hf₀'_mem
    exact hf₀'_mem
  obtain ⟨d₀, hd₀⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf₀'_span
  let S : Finset (Unit → 𝔸f E') := d₀.support
  let c (y : Unit → 𝔸f E') : ℂ := d₀ y * stdLattice.semichar y
  have hf₀'_eq : f₀' = ∑ y ∈ S, c y • V₀'.ϱ (finVec y) V₀'.vacElem := by
    rw [← hd₀]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change d₀ y • (stdLattice.semichar y • V₀'.ϱ (finVec y) V₀'.vacElem) =
      (d₀ y * stdLattice.semichar y) • V₀'.ϱ (finVec y) V₀'.vacElem
    rw [smul_smul]
  -- Define the external tensor power `F' ∈ V'.finitePart` explicitly.
  let F' : 𝒮 V' :=
    ∑ y : n → S, (∏ i : n, c (y i).1) • V'.ϱ (finVec fun i ↦ (y i).1 ()) V'.vacElem
  have hF'_mem : F' ∈ V'.finitePart :=
    Submodule.sum_mem _ fun y _ ↦
      Submodule.smul_mem _ _ (Space.rho_finVec_mem_finitePart _ V'.vacElem_mem_finitePart)
  -- Pointwise product formula `F' z = ∏ i, f₀' (fun _ ↦ z i)`.
  have h_sum_apply {m : Type} [Fintype m] [DecidableEq m] (W : Space E' m 1)
      {ι : Type} (t_fin : Finset ι) (g : ι → 𝒮 W) (z : m → 𝔸 E') :
      (∑ a ∈ t_fin, g a) z = ∑ a ∈ t_fin, g a z := by
    induction t_fin using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hF'_apply (z : n → 𝔸 E') : F' z = ∏ i : n, f₀' (fun _ : Unit ↦ z i) := by
    dsimp only [F']
    rw [h_sum_apply V']
    have h_term (y : n → S) :
        ((∏ i : n, c (y i).1) • V'.ϱ (finVec fun i ↦ (y i).1 ()) V'.vacElem) z =
        ∏ i : n, (c (y i).1 * (V₀'.ϱ (finVec (y i).1) V₀'.vacElem) (fun _ : Unit ↦ z i)) := by
      rw [Space.smul_apply, rho_finVec_vacElem_apply_eq_prod V', ← Finset.prod_mul_distrib]
    simp_rw [h_term]
    rw [← Fintype.prod_sum (fun (i : n) (y₀ : S) ↦
      c y₀.1 * (V₀'.ϱ (finVec y₀.1) V₀'.vacElem) (fun _ : Unit ↦ z i))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_coe_sort S fun y ↦ c y * (V₀'.ϱ (finVec y) V₀'.vacElem) (fun _ : Unit ↦ z i),
      hf₀'_eq, h_sum_apply V₀']
    simp [Space.smul_apply]
  -- Nonvanishing of `F'` from `f₀' ≠ 0`.
  have hF'_ne : F' ≠ 0 := by
    intro h0
    by_cases hn : IsEmpty n
    · have h1 := hF'_apply (fun i ↦ IsEmpty.elim hn i)
      rw [h0, Space.zero_apply, Finset.prod_eq_one (fun i _ ↦ IsEmpty.elim hn i)] at h1
      exact zero_ne_one h1
    · rw [not_isEmpty_iff] at hn
      apply hL₀_vac
      refine V₀'.data_ext fun y₀ ↦ ?_
      have h1 := hF'_apply (fun _ : n ↦ y₀ ())
      rw [h0, Space.zero_apply] at h1
      have h_eq : f₀' y₀ ^ Fintype.card n = 0 := by
        have hy₀ : (fun _ : Unit ↦ y₀ ()) = y₀ := funext fun _ ↦ rfl
        simpa [hy₀, Finset.prod_const] using h1.symm
      exact (eq_zero_of_pow_eq_zero h_eq).trans (Space.zero_apply (V := V₀') y₀).symm
  -- Rank-`n` `semichar` and cocycle preservation follow from rank 1.
  have h_semi : ∀ {x : n → 𝔸f E}, x ∈ stdLattice E n →
      σ (stdLattice.semichar x) = stdLattice.semichar (β ∘ x) := by
    intro x hx
    have h_split (E₀ : Type) [Field E₀] [CMType E₀] [WeilData E₀] (u : n → 𝔸f E₀) :
        stdLattice.semichar u = ∏ i : n, stdLattice.semichar (fun _ : Unit ↦ u i) := by
      simp only [stdLattice.semichar, dotProduct, Pi.star_apply, Fintype.sum_unique,
        Finset.mul_sum, AddChar.map_sum_eq_prod]
    rw [h_split E x, h_split E' (β ∘ x), map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : (fun _ : Unit ↦ x i) ∈ stdLattice E Unit := fun _ ↦ hx i
    exact hL₀.scalesTranslations.map_semichar hi
  have h_cocycle : ∀ x y : n → 𝔸f E,
      σ (stdLattice.selfDualAddChar E (stdLattice.half * star y ⬝ᵥ x)) =
        stdLattice.selfDualAddChar E' (stdLattice.half * star (β ∘ y) ⬝ᵥ (β ∘ x)) := by
    intro x y
    simp only [dotProduct, Pi.star_apply, Finset.mul_sum, AddChar.map_sum_eq_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simpa only [Function.comp_apply, mul_assoc] using h_cocycle₁ (x i) (y i)
  -- Finite translates of `V.vacElem` span `V.finitePart`.
  have h_span : V.finitePart ≤ Submodule.span ℂ
      (Set.range fun x : n → 𝔸f E ↦ V.ϱ (finVec x) V.vacElem) := by
    unfold Space.finitePart
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, rfl⟩
    change stdLattice.semichar x • V.ϱ (finVec x) V.vacElem ∈ _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  -- Product formula for `V'.jetSeriesPi t (V'.ϱ (finVec w) F')`.
  have h_jet_F' (w : n → 𝔸f E') :
      V'.jetSeriesPi t (V'.ϱ (finVec w) F') =
        ∏ i : n, MvPowerSeries.rename (fun p : InfinitePlace E' × Unit ↦ (p.1, i))
          (V₀'.jetSeriesPi t (V₀'.ϱ (finVec fun _ : Unit ↦ w i) f₀')) := by
    have h_rho_F' : V'.ϱ (finVec w) F' =
        ∑ y : n → S,
          ((∏ i : n, c (y i).1) *
            stdLattice.selfDualAddChar E'
              (stdLattice.half * star (fun i ↦ (y i).1 ()) ⬝ᵥ w)) •
            V'.ϱ (finVec (w + fun i ↦ (y i).1 ())) V'.vacElem := by
      simp only [F', map_sum, map_smul, Space.rho_finVec_rho_finVec, smul_smul]
    rw [h_rho_F', map_sum]
    have h_term (y : n → S) :
        V'.jetSeriesPi t
            (((∏ i : n, c (y i).1) *
              stdLattice.selfDualAddChar E'
                (stdLattice.half * star (fun i ↦ (y i).1 ()) ⬝ᵥ w)) •
              V'.ϱ (finVec (w + fun i ↦ (y i).1 ())) V'.vacElem) =
          ∏ i : n,
            ((c (y i).1 * stdLattice.selfDualAddChar E' (stdLattice.half * star ((y i).1 ()) * w i)) •
              MvPowerSeries.rename (fun p : InfinitePlace E' × Unit ↦ (p.1, i))
                (V₀'.jetSeriesPi t
                  (V₀'.ϱ (finVec fun _ : Unit ↦ w i + (y i).1 ()) V₀'.vacElem))) := by
      rw [map_smul, jetSeriesPi_rho_finVec_vacElem_eq_prod V' t (w + fun i ↦ (y i).1 ())]
      have h_sd :
          stdLattice.selfDualAddChar E' (stdLattice.half * star (fun i ↦ (y i).1 ()) ⬝ᵥ w) =
            ∏ i : n, stdLattice.selfDualAddChar E' (stdLattice.half * star ((y i).1 ()) * w i) := by
        simp only [dotProduct, Pi.star_apply, Finset.mul_sum, AddChar.map_sum_eq_prod, mul_assoc]
      rw [h_sd, ← Finset.prod_mul_distrib, ← Finset.prod_smul]
      rfl
    simp_rw [h_term]
    rw [← Fintype.prod_sum (fun (i : n) (y₀ : S) ↦
      (c y₀.1 * stdLattice.selfDualAddChar E' (stdLattice.half * star (y₀.1 ()) * w i)) •
        MvPowerSeries.rename (fun p : InfinitePlace E' × Unit ↦ (p.1, i))
          (V₀'.jetSeriesPi t (V₀'.ϱ (finVec fun _ : Unit ↦ w i + y₀.1 ()) V₀'.vacElem)))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_coe_sort S fun y₀ ↦
      (c y₀ * stdLattice.selfDualAddChar E' (stdLattice.half * star (y₀ ()) * w i)) •
        MvPowerSeries.rename (fun p : InfinitePlace E' × Unit ↦ (p.1, i))
          (V₀'.jetSeriesPi t (V₀'.ϱ (finVec fun _ : Unit ↦ w i + y₀ ()) V₀'.vacElem))]
    have h_rho_i : V₀'.ϱ (finVec fun _ : Unit ↦ w i) f₀' =
        ∑ y₀ ∈ S, (c y₀ * stdLattice.selfDualAddChar E' (stdLattice.half * star (y₀ ()) * w i)) •
          V₀'.ϱ (finVec fun _ : Unit ↦ w i + y₀ ()) V₀'.vacElem := by
      rw [hf₀'_eq, map_sum]
      refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
      rw [map_smul, Space.rho_finVec_rho_finVec, smul_smul]
      have h_dot : stdLattice.half * star y₀ ⬝ᵥ (fun _ : Unit ↦ w i) =
          stdLattice.half * star (y₀ ()) * w i := by
        simp [dotProduct, mul_assoc]
      have h_add : (fun _ : Unit ↦ w i) + y₀ = fun _ : Unit ↦ w i + y₀ () := funext fun _ ↦ rfl
      rw [h_dot, h_add]
    rw [h_rho_i, map_sum, map_sum]
    refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
    simp [MvPowerSeries.smul_eq_C_mul, MvPowerSeries.rename_C]
  -- Jet conjugation on every finite translate `V.ϱ (finVec x) V.vacElem`.
  have hJ (x : n → 𝔸f E) :
      Space.IsJetConjugateToPi (σ : ℂ →+* ℂ) e s₀ t
        (V.ϱ (finVec x) V.vacElem) (V'.ϱ (finVec (β ∘ x)) F') := by
    dsimp only [Space.IsJetConjugateToPi]
    rw [jetSeriesPi_rho_finVec_vacElem_eq_prod V s₀ x, h_jet_F' (β ∘ x), map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h_ren_eq :
        (MvPowerSeries.rename (fun p : InfinitePlace E × Unit ↦ (p.1, i))
            (V₀.jetSeriesPi s₀ (V₀.ϱ (finVec fun _ : Unit ↦ x i) V₀.vacElem))).map
          (σ : ℂ →+* ℂ) =
        MvPowerSeries.rename (fun p : InfinitePlace E × Unit ↦ (p.1, i))
          ((V₀.jetSeriesPi s₀ (V₀.ϱ (finVec fun _ : Unit ↦ x i) V₀.vacElem)).map (σ : ℂ →+* ℂ)) := by
      ext α
      have h_inj : Function.Injective (fun p : InfinitePlace E × Unit ↦ (p.1, i)) := fun a b hab ↦
        Prod.ext (Prod.mk.inj hab).1 (Subsingleton.elim _ _)
      have : Filter.TendstoCofinite (fun p : InfinitePlace E × Unit ↦ (p.1, i)) :=
        ⟨h_inj.tendsto_cofinite⟩
      rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rename, MvPowerSeries.coeff_rename, map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ (MvPowerSeries.coeff_map _ _ _).symm
    rw [h_ren_eq]
    have h0 := hL₀.isJetConjugate (V₀.ϱ (finVec fun _ : Unit ↦ x i) V₀.vacElem)
      (Space.rho_finVec_mem_finitePart (fun _ : Unit ↦ x i) V₀.vacElem_mem_finitePart)
    dsimp only [Space.IsJetConjugateToPi] at h0
    have h_rho0 :
        L₀ (V₀.ϱ (finVec fun _ : Unit ↦ x i) V₀.vacElem) =
          V₀'.ϱ (finVec fun _ : Unit ↦ β (x i)) f₀' :=
      hL₀.scalesTranslations.map_rho V₀.vacElem_mem_finitePart (fun _ : Unit ↦ x i)
    rw [h0, h_rho0]
    rw [MvPowerSeries.rename_rename, MvPowerSeries.rename_rename]
    congr 1
  obtain ⟨L, hL_jc, hL_vac⟩ :=
    exists_isJetConjugationToPi_of_translates V V' ht h_semi h_cocycle h_span hF'_mem hJ
  exact ⟨L, hL_jc, hL_vac.symm ▸ hF'_ne, fun y ↦ hL_vac.symm ▸ hF'_apply y⟩

/-- **Rank-one to arbitrary-rank ascent for `(mulLeft b) ∘ adeleMap φE`:**
Specializes `exists_isJetConjugationToPi_of_rankOne` directly to the additive map
`β = (AddMonoidHom.mulLeft b).comp (adeleMap φE.toRingHom).toAddMonoidHom` appearing in
`ERH.HasOneSidedConjugateDatumAt`, deriving the rank-one Heisenberg cocycle condition
automatically from `hsd : ∀ z, σ (selfDualAddChar E z) = selfDualAddChar E' (b * star b * adeleMap φE z)`. -/
theorem exists_isJetConjugationToPi_of_rankOne_mulLeft {E E' : Type} [Field E] [CMType E]
    [WeilData E] [Field E'] [CMType E'] [WeilData E']
    {σ : ℂ ≃+* ℂ} (φE : E ≃+* E') {e : InfinitePlace E ≃ InfinitePlace E'}
    {s₀ : InfinitePlace E → ℂ} {t : InfinitePlace E' → ℂ} (ht : ∀ w : InfinitePlace E', t w ≠ 0)
    (b : 𝔸f E')
    (hsd : ∀ z : 𝔸f E, σ (stdLattice.selfDualAddChar E z) =
      stdLattice.selfDualAddChar E' (b * star b * adeleMap φE.toRingHom z))
    {L₀ : 𝒮 (stdSpace E Unit) →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 (stdSpace E' Unit)}
    (hL₀ : (stdSpace E Unit).IsJetConjugationToPi (stdSpace E' Unit) (σ : ℂ →+* ℂ) e s₀ t
      ((AddMonoidHom.mulLeft b).comp (adeleMap φE.toRingHom).toAddMonoidHom) L₀)
    (hL₀_vac : L₀ (stdSpace E Unit).vacElem ≠ 0)
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space E n ε) [V.IsStd] (V' : Space E' n ε) [V'.IsStd] :
    ∃ L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V',
      V.IsJetConjugationToPi V' (σ : ℂ →+* ℂ) e s₀ t
        ((AddMonoidHom.mulLeft b).comp (adeleMap φE.toRingHom).toAddMonoidHom) L ∧
      L V.vacElem ≠ 0 ∧
      ∀ y : n → 𝔸 E',
        L V.vacElem y = ∏ i : n, L₀ (stdSpace E Unit).vacElem (fun _ : Unit ↦ y i) := by
  refine exists_isJetConjugationToPi_of_rankOne ht (fun x y ↦ ?_) hL₀ hL₀_vac V V'
  rw [hsd]
  have h_half : adeleMap φE.toRingHom (stdLattice.half : 𝔸f E) = (stdLattice.half : 𝔸f E') := by
    have h2 : (2 : 𝔸f E') * adeleMap φE.toRingHom (stdLattice.half : 𝔸f E) = 1 := by
      have h2E : (2 : 𝔸f E) * (stdLattice.half : 𝔸f E) = 1 := stdLattice.two_mul_half
      simpa [map_mul, map_ofNat, map_one] using congrArg (adeleMap φE.toRingHom) h2E
    have h2' : (2 : 𝔸f E') * (stdLattice.half : 𝔸f E') = 1 := stdLattice.two_mul_half
    calc adeleMap φE.toRingHom (stdLattice.half : 𝔸f E)
        = (stdLattice.half : 𝔸f E') * ((2 : 𝔸f E') * adeleMap φE.toRingHom (stdLattice.half : 𝔸f E)) := by
          rw [← mul_assoc, mul_comm (stdLattice.half : 𝔸f E'), h2', one_mul]
      _ = (stdLattice.half : 𝔸f E') := by rw [h2, mul_one]
  have h_star : adeleMap φE.toRingHom (star y) = star (adeleMap φE.toRingHom y) :=
    adeleMap_star φE.toRingHom y
  change stdLattice.selfDualAddChar E'
      (b * star b * adeleMap φE.toRingHom (stdLattice.half * star y * x)) =
    stdLattice.selfDualAddChar E'
      (stdLattice.half * star (b * adeleMap φE.toRingHom y) * (b * adeleMap φE.toRingHom x))
  congr 1
  rw [map_mul, map_mul, h_half, h_star, star_mul']
  ring

/-- **Conjugate-datum repair §5 eq. (9) (Uniform positive Gaussian rate `a_* > 0` across a finite
fixed-base family of conjugate presentations):**
For any nonempty finite index set `Γ` of base presentations with positive imaginary parts
`0 < (Φ τ (j_γ)).im`, there is a single uniform rate `a_* > 0` independent of `γ` and of the
tower stage `s`. -/
theorem exists_uniform_gaussian_rate_pos {Γ : Type*} [Fintype Γ] [Nonempty Γ]
    {E_b : Γ → Type} [∀ γ, Field (E_b γ)] [∀ γ, CMType (E_b γ)]
    (j : ∀ γ : Γ, E_b γ) (hj : ∀ (γ : Γ) (τ : InfinitePlace (E_b γ)), 0 < (Φ τ (j γ)).im) :
    ∃ a_star : ℝ, 0 < a_star ∧
      ∀ (γ : Γ) (τ : InfinitePlace (E_b γ)), a_star ≤ Real.pi * (Φ τ (j γ)).im := by
  classical
  have hne : (Finset.univ : Finset (Σ γ : Γ, InfinitePlace (E_b γ))).Nonempty := by
    obtain ⟨γ₀⟩ := ‹Nonempty Γ›
    exact ⟨⟨γ₀, Classical.choice inferInstance⟩, Finset.mem_univ _⟩
  obtain ⟨⟨γ₀, τ₀⟩, -, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun p : Σ γ : Γ, InfinitePlace (E_b γ) ↦ Real.pi * (Φ p.2 (j p.1)).im) hne
  exact ⟨Real.pi * (Φ τ₀ (j γ₀)).im, mul_pos Real.pi_pos (hj γ₀ τ₀),
    fun γ τ ↦ hmin ⟨γ, τ⟩ (Finset.mem_univ _)⟩

/-- **Conjugate-datum repair §6 eq. (10) (Uniform two-space bound with unit finite multiplier and
ZERO orbit-size or index penalty):**
Combines `unit_finMultiplier_lattice_hyps` (`u = 1`) with
`GaloisLawTo.Space.ScalesTranslationsTo.norm_map_smul_vac_sq_le` and uniform rate `a_* > 0`. -/
theorem norm_map_smul_vac_sq_le_of_unit_and_rate {E E' n : Type} [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] [WeilData E'] [Fintype n] [DecidableEq n]
    {V : Space E n 1} {V' : Space E' n 1} [V'.IsStd]
    {σ : ℂ ≃+* ℂ} (φAf : 𝔸f E ≃+* 𝔸f E') (hφ_int : ∀ z : 𝔸f E, φAf z ∈ Ô E' ↔ z ∈ Ô E)
    (b_σ : (Ô E')ˣ)
    {L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V'}
    (hL : V.ScalesTranslationsTo V' (σ : ℂ →+* ℂ)
      ((AddMonoidHom.mulLeft ((b_σ : Ô E') : 𝔸f E')).comp φAf.toAddMonoidHom) L)
    (c : ℂ) {V_q : ℝ} (hV_q : ∀ v : n → 𝔸f E', ‖L (c • V.vacElem) (finVec v)‖ ≤ Real.exp V_q)
    {a_star : ℝ} (ha : 0 < a_star)
    (hw : ∀ w : InfinitePlace E', a_star ≤ Real.pi * (Φ w (WeilData.j : E')).im)
    (x : n → 𝔸f E) (g : Gf E n) (φ : Gf E n → Gf E' n)
    (hφ_entry : ∀ (h : Gf E n) (i j : n), (φ h).val.val i j = φAf (h.val.val i j)) (y : n → 𝔸 E') :
    ‖L (V.ϱ (finVec x) (V.ω (1, g) (c • V.vacElem))) y‖ ^ 2 ≤
      Real.exp (2 * V_q) *
        (1 / (1 - Real.exp (-a_star / 4)) ^ (2 * (Fintype.card (InfinitePlace E') * Fintype.card n) + 1)) := by
  obtain ⟨hβ, hβ_surj, hβ_refl, hφ⟩ := unit_finMultiplier_lattice_hyps (n := n) φAf hφ_int b_σ
  have h_id : ((AddMonoidHom.mulLeft (1 : unitary (𝔸f E'))⁻¹.val).comp
      ((AddMonoidHom.mulLeft ((b_σ : Ô E') : 𝔸f E')).comp φAf.toAddMonoidHom)) =
      ((AddMonoidHom.mulLeft ((b_σ : Ô E') : 𝔸f E')).comp φAf.toAddMonoidHom) :=
    AddMonoidHom.ext fun z ↦ by simp
  have h1 := hL.norm_map_smul_vac_sq_le (1 : unitary (𝔸f E'))
    (fun v hv ↦ by rw [h_id]; exact hβ v hv)
    (fun v hv ↦ by rw [h_id]; exact hβ_surj v hv)
    (fun v hv ↦ by rw [h_id] at hv; exact hβ_refl v hv)
    (φ := φ) (fun h v ↦ hφ h (φ h) (hφ_entry h) v)
    c hV_q ha hw x g y
  simpa [← Real.exp_nat_mul, mul_comm] using h1

/-- **Conjugate-datum repair §8 eq. (15) (Conjugate covariance of the actual Frobenius partner
pattern):**
In any group `G` (e.g. `Gal(L/ℚ)` of the CM normal closure `L`) with a central element
`c ∈ Subgroup.center G` (complex conjugation), acting on embeddings `τ`, conjugation by `σ ∈ G`
transports the Frobenius partner pattern `τ ↦ c • g_w ^ a • τ` directly to
`σ • (c • g_w ^ a • τ) = c • (σ * g_w * σ⁻¹) ^ a • (σ • τ)`. -/
theorem frobPattern_conj_covariance {G X : Type*} [Group G] [MulAction G X]
    {c : G} (hc : c ∈ Subgroup.center G) (σ g_w : G) (a : ℕ) (τ : X) :
    σ • (c • (g_w ^ a • τ)) = c • ((σ * g_w * σ⁻¹) ^ a • (σ • τ)) := by
  rw [← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, conj_pow]
  have hcomm : σ * c = c * σ := Subgroup.mem_center_iff.1 hc σ
  congr 1
  calc σ * c * g_w ^ a = c * σ * g_w ^ a := by rw [hcomm]
    _ = c * (σ * g_w ^ a * σ⁻¹) * σ := by simp [mul_assoc]

end ConjugateDatumRepair

/-! ## §8. Unconditional Base-Field Actual-Class Transport (`exists_actualClass_base_transport`) -/

section UnconditionalActualClassBase

open NumberField InfinitePlace New.Cohomology QZChar IsCMField

/-- Elementary quadratic Gauss-sum sign law: for any odd prime `p`, `σ : ℂ ≃+* ℂ`, and
`c : (ZMod p)ˣ` with `σ (𝐞 (1 / p)) = (𝐞 (1 / p)) ^ c.val`, every `α : ℂ` with
`α ^ 2 = (quadraticChar (ZMod p) (-1) : ℂ) * p` satisfies `σ α = (quadraticChar (ZMod p) c : ℂ) * α`. -/
private lemma gaussSum_sign_eq_quadraticChar {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (σ : ℂ ≃+* ℂ) (c : (ZMod p)ˣ)
    (hζ_map : σ (Real.fourierChar (1 / (p : ℝ)) : ℂ) =
      ((Real.fourierChar (1 / (p : ℝ)) : ℂ)) ^ c.val.val)
    {α : ℂ} (hα : α ^ 2 = (quadraticChar (ZMod p) (-1) : ℂ) * (p : ℂ)) :
    σ α = (quadraticChar (ZMod p) c.val : ℂ) * α := by
  have hp_pos : (0 : ℕ) < p := (Fact.out : p.Prime).pos
  have hp_ne : p ≠ 0 := hp_pos.ne'
  set ζ : ℂ := (Real.fourierChar (1 / (p : ℝ)) : ℂ)
  have hζ_eq : ζ = Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) := by
    simp only [ζ, Real.fourierChar_apply, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    congr 1
    ring
  have hζ_prim : IsPrimitiveRoot ζ p := by
    rw [hζ_eq]
    exact Complex.isPrimitiveRoot_exp p hp_ne
  have hζ_pow_p : ζ ^ p = 1 := hζ_prim.pow_eq_one
  have hζ_mod (n : ℕ) : ζ ^ (n : ZMod p).val = ζ ^ n := by
    rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hζ_pow_p]
  have hζ_add (a b : ZMod p) : ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
    rw [← pow_add, ← hζ_mod (a.val + b.val), Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  have hζ_sum_ne (u : ZMod p) (hu : u ≠ 0) : ∑ a : ZMod p, ζ ^ (a * u).val = 0 := by
    have h_bij : Function.Bijective (fun a : ZMod p ↦ a * u) :=
      mulRight_bijective₀ u hu
    have h_eq : ∑ a : ZMod p, ζ ^ (a * u).val = ∑ x : ZMod p, ζ ^ x.val :=
      Fintype.sum_bijective _ h_bij _ _ fun _ ↦ rfl
    rw [h_eq]
    have h_range : ∑ x : ZMod p, ζ ^ x.val = ∑ k ∈ Finset.range p, ζ ^ k := by
      refine Finset.sum_nbij (fun x : ZMod p ↦ x.val) (fun x _ ↦ Finset.mem_range.2 x.val_lt)
        (fun x _ y _ h ↦ ZMod.val_injective p h)
        (fun k hk ↦ ⟨(k : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)⟩)
        (fun _ _ ↦ rfl)
    rw [h_range]
    exact hζ_prim.geom_sum_eq_zero (by omega)
  let χ : ZMod p → ℂ := fun a ↦ (quadraticChar (ZMod p) a : ℂ)
  have hχ_mul (a b : ZMod p) : χ (a * b) = χ a * χ b := by
    simp only [χ, map_mul, Int.cast_mul]
  have hχ_sq (a : ZMod p) (ha : a ≠ 0) : χ a * χ a = 1 := by
    have h1 : quadraticChar (ZMod p) a * quadraticChar (ZMod p) a = 1 := by
      rw [← sq]
      exact quadraticChar_sq_one ha
    dsimp only [χ]
    exact_mod_cast h1
  have hχ_sum : ∑ a : ZMod p, χ a = 0 := by
    have h0 : ∑ a : ZMod p, quadraticChar (ZMod p) a = 0 := by
      have hne : quadraticChar (ZMod p) ≠ 1 := by
        obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by
          rw [ZMod.ringChar_zmod_n]; omega)
        have ha0 : a ≠ 0 := by
          intro h0; rw [h0, quadraticChar_zero] at ha; exact absurd ha (by decide)
        intro h1
        rw [h1, MulChar.one_apply (isUnit_iff_ne_zero.2 ha0)] at ha
        exact absurd ha (by decide)
      exact MulChar.sum_eq_zero_of_ne_one hne
    dsimp only [χ]
    exact_mod_cast h0
  let G : ℂ := ∑ a : ZMod p, χ a * ζ ^ a.val
  have hG_sq : G ^ 2 = (quadraticChar (ZMod p) (-1) : ℂ) * (p : ℂ) := by
    rw [sq]
    dsimp only [G]
    rw [Finset.sum_mul_sum]
    have h_zero : ∑ b : ZMod p, χ 0 * ζ ^ (0 : ZMod p).val * (χ b * ζ ^ b.val) = 0 := by
      simp [χ]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), h_zero, zero_add]
    have h_inner (a : ZMod p) (ha : a ≠ 0) :
        ∑ b : ZMod p, χ a * ζ ^ a.val * (χ b * ζ ^ b.val) =
          ∑ u : ZMod p, χ u * ζ ^ (a * (1 + u)).val := by
      have h_bij : Function.Bijective (fun u : ZMod p ↦ a * u) := mulLeft_bijective₀ a ha
      rw [← Fintype.sum_bijective _ h_bij _ _ fun _ ↦ rfl]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hχ_mul, show χ a * ζ ^ a.val * (χ a * χ u * ζ ^ (a * u).val) =
          (χ a * χ a) * χ u * (ζ ^ a.val * ζ ^ (a * u).val) by ring,
        hχ_sq a ha, one_mul, ← hζ_add, mul_add, mul_one]
    have h_step : ∑ a ∈ Finset.univ.erase (0 : ZMod p),
          ∑ b : ZMod p, χ a * ζ ^ a.val * (χ b * ζ ^ b.val) =
        ∑ u : ZMod p, χ u * ∑ a ∈ Finset.univ.erase (0 : ZMod p), ζ ^ (a * (1 + u)).val := by
      rw [Finset.sum_congr rfl fun a ha ↦ h_inner a (Finset.ne_of_mem_erase ha), Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum ..).symm
    rw [h_step]
    have h_eval (u : ZMod p) :
        ∑ a ∈ Finset.univ.erase (0 : ZMod p), ζ ^ (a * (1 + u)).val =
          if u = -1 then (p : ℂ) - 1 else -1 := by
      have h0_term : ζ ^ ((0 : ZMod p) * (1 + u)).val = 1 := by simp
      have h_split := Finset.add_sum_erase Finset.univ
        (fun a : ZMod p ↦ ζ ^ (a * (1 + u)).val) (Finset.mem_univ (0 : ZMod p))
      rw [h0_term] at h_split
      by_cases hu : u = -1
      · subst hu
        simp only [↓reduceIte, add_neg_cancel, mul_zero, ZMod.val_zero, pow_zero, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card,
          nsmul_eq_mul, mul_one, Nat.cast_sub hp_pos, Nat.cast_one]
      · simp only [hu, ↓reduceIte]
        have h1u : (1 : ZMod p) + u ≠ 0 := fun h0 ↦ hu (eq_neg_of_add_eq_zero_right h0)
        rw [hζ_sum_ne (1 + u) h1u] at h_split
        linear_combination h_split
    simp_rw [h_eval]
    have h_sum_split :
        ∑ u : ZMod p, χ u * (if u = -1 then (p : ℂ) - 1 else -1) =
          χ (-1) * (p : ℂ) - ∑ u : ZMod p, χ u := by
      have h_term (u : ZMod p) :
          χ u * (if u = -1 then (p : ℂ) - 1 else -1) =
            (if u = -1 then χ (-1) * (p : ℂ) else 0) - χ u := by
        by_cases hu : u = -1
        · simp [hu]; ring
        · simp [hu]
      simp_rw [h_term]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp
    rw [h_sum_split, hχ_sum, sub_zero]
  have hσG : σ G = χ c.val * G := by
    dsimp only [G]
    rw [map_sum]
    have h_term (a : ZMod p) : σ (χ a * ζ ^ a.val) = χ a * ζ ^ (c.val * a).val := by
      rw [map_mul, map_pow, hζ_map, show σ (χ a) = χ a from map_intCast σ _]
      rw [← pow_mul, ← hζ_mod (c.val.val * a.val), Nat.cast_mul, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
    simp_rw [h_term]
    have h_bij : Function.Bijective (fun a : ZMod p ↦ c.val * a) :=
      mulLeft_bijective₀ c.val (Units.ne_zero c)
    have h_reindex :
        ∑ a : ZMod p, χ a * ζ ^ (c.val * a).val =
          ∑ b : ZMod p, χ (c⁻¹.val * b) * ζ ^ b.val := by
      refine (Fintype.sum_bijective (fun a : ZMod p ↦ c.val * a) h_bij _ _ fun a ↦ ?_)
      rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [h_reindex, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hc_inv : χ c⁻¹.val = χ c.val := by
      have h1 : χ c.val * χ c⁻¹.val = 1 := by
        rw [← hχ_mul, Units.mul_inv]
        change (quadraticChar (ZMod p) 1 : ℂ) = 1
        rw [map_one]
        rfl
      have h2 := hχ_sq c.val (Units.ne_zero c)
      have hc_ne : χ c.val ≠ 0 := fun h0 ↦ by simp [h0] at h2
      exact mul_left_cancel₀ hc_ne (h1.trans h2.symm)
    rw [hχ_mul, hc_inv, mul_assoc]
  have hα_eq : α = G ∨ α = -G := sq_eq_sq_iff_eq_or_eq_neg.1 (hα.trans hG_sq.symm)
  rcases hα_eq with rfl | rfl
  · exact hσG
  · rw [map_neg, hσG, mul_neg]

/-- Existence of the global cyclotomic finite-adele unit `κ : (Ô ℚ)ˣ` for any `σ : ℂ ≃+* ℂ`,
satisfying `σ (ψf E z) = ψf E (finAdeleIncl ℚ E κ * z)` for every number field `E` and every
`z : 𝔸f E`, together with exact mod-`w.q` congruence at every finite place `w` of `ℚ`. -/
private lemma exists_cyclotomic_unit_rat (σ : ℂ ≃+* ℂ) :
    ∃ (κ : (Ô ℚ)ˣ) (c : ∀ N : ℕ+, (ZMod N)ˣ),
      (∀ N : ℕ+,
        σ (Real.fourierChar (1 / (N : ℝ)) : ℂ) =
          ((Real.fourierChar (1 / (N : ℝ)) : ℂ)) ^ (c N).val.val) ∧
      (∀ (E : Type) [Field E] [NumberField E] (z : 𝔸f E),
        σ (ψf E z) = ψf E (finAdeleIncl ℚ E κ.val.val * z)) ∧
      (∀ w : FinPlace ℚ,
        Valued.v (evalAt w (κ⁻¹.val : 𝔸f ℚ) -
          algebraMap ℚ (LocField w) ((c ⟨w.q, FinPlace.q_pos w⟩)⁻¹.val.val : ℚ)) < 1) := by
  classical
  -- Step 1: For every `N : ℕ+`, `σ` acts on `ζ_N = exp(2πi/N)` by a unique unit `c N : (ZMod N)ˣ`.
  let ζ (N : ℕ+) : ℂ := (Real.fourierChar (1 / (N : ℝ)) : ℂ)
  have hζ_eq (N : ℕ+) : ζ N = Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) := by
    simp only [ζ, Real.fourierChar_apply, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    congr 1
    ring
  have hζ_prim (N : ℕ+) : IsPrimitiveRoot (ζ N) N := by
    rw [hζ_eq]
    exact Complex.isPrimitiveRoot_exp N N.ne_zero
  have h_ex_c (N : ℕ+) : ∃ u : (ZMod N)ˣ, σ (ζ N) = (ζ N) ^ u.val.val := by
    have h_prim' : IsPrimitiveRoot (σ (ζ N)) N := (hζ_prim N).map_of_injective σ.injective
    obtain ⟨k, hk_lt, hk_eq⟩ := (hζ_prim N).eq_pow_of_pow_eq_one h_prim'.pow_eq_one
    have hk_cop : Nat.Coprime k N := ((hζ_prim N).pow_iff_coprime N.pos k).1 (hk_eq ▸ h_prim')
    refine ⟨ZMod.unitOfCoprime k hk_cop, ?_⟩
    have hval : (ZMod.unitOfCoprime k hk_cop : ZMod N).val = k := by
      simp [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hk_lt]
    rw [hval, hk_eq]
  choose c hc using h_ex_c
  -- Compatibility of `c` under divisibility `M ∣ N`.
  have hc_dvd {M N : ℕ+} (hMN : (M : ℕ) ∣ (N : ℕ)) :
      ((c N).val.val : ZMod M) = (c M).val := by
    obtain ⟨q, hq⟩ := hMN
    have hq_ne : (q : ℂ) ≠ 0 := by
      intro h0
      have hq0 : q = 0 := Nat.cast_eq_zero.1 h0
      rw [hq0, mul_zero] at hq
      exact N.ne_zero hq
    have hζ_rel : ζ M = (ζ N) ^ q := by
      rw [hζ_eq, hζ_eq, ← Complex.exp_nat_mul]
      congr 1
      have hq' : (N : ℂ) = (M : ℂ) * (q : ℂ) := by exact_mod_cast hq
      have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M.ne_zero
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
      rw [hq']
      field_simp [hM_ne, hq_ne]
    have h_eq : (ζ M) ^ (c M).val.val = (ζ M) ^ (c N).val.val := by
      rw [← hc M, hζ_rel, map_pow, hc N, ← pow_mul, mul_comm, pow_mul]
    have h_mod : (c M).val.val % M = (c N).val.val % M := by
      have h_eq' : (ζ M) ^ ((c M).val.val % M) = (ζ M) ^ ((c N).val.val % M) := by
        rw [← pow_eq_pow_mod (c M).val.val (hζ_prim M).pow_eq_one,
          ← pow_eq_pow_mod (c N).val.val (hζ_prim M).pow_eq_one]
        exact h_eq
      exact (hζ_prim M).injOn_pow
        (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ M.pos)))
        (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ M.pos))) h_eq'
    have h_nat : ((c N).val.val : ZMod M) = ((c M).val.val : ZMod M) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h_mod.symm
    simpa [ZMod.natCast_zmod_val] using h_nat
  have hc_inv_dvd {M N : ℕ+} (hMN : (M : ℕ) ∣ (N : ℕ)) :
      ((c N)⁻¹.val.val : ZMod M) = (c M)⁻¹.val := by
    have h1 : ((c N).val.val : ZMod M) * ((c N)⁻¹.val.val : ZMod M) = 1 := by
      have hN : (((1 : ℤ) : ZMod N)) = (((c N).val.val * (c N)⁻¹.val.val : ℤ) : ZMod N) := by
        simp
      have hdvd : (N : ℤ) ∣ ((c N).val.val * (c N)⁻¹.val.val : ℤ) - 1 :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub 1 _ _).1 hN
      have hdvdM : (M : ℤ) ∣ ((c N).val.val * (c N)⁻¹.val.val : ℤ) - 1 :=
        (Int.ofNat_dvd.2 hMN).trans hdvd
      have h0M := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 _ _).2 hdvdM
      simpa using h0M.symm
    rw [hc_dvd hMN] at h1
    calc ((c N)⁻¹.val.val : ZMod M)
        = (c M)⁻¹.val * ((c M).val * ((c N)⁻¹.val.val : ZMod M)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (c M)⁻¹.val := by rw [h1, mul_one]
  -- Step 2: At each finite place `w` of `ℚ` (prime `p = w.q`), build `u, v ∈ LocInt w` via compactness.
  have h_v_rat (w : FinPlace ℚ) (x : ℚ) :
      Valued.v (algebraMap ℚ (LocField w) x) = w.valuation ℚ x := by
    have heq : (algebraMap ℚ (LocField w)) =
        @algebraMap ℚ (LocField w) _ _
          (IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ w) :=
      Subsingleton.elim _ _
    rw [heq]
    exact v_algebraMap_eq_valuation (w := w) x
  have h_loc (w : FinPlace ℚ) :
      ∃ u v : LocInt w, u * v = 1 ∧
        (∀ r : ℕ, Valued.v (u.val - algebraMap ℚ (LocField w)
            ((c ⟨w.q ^ r, pow_pos (FinPlace.q_pos w) r⟩).val.val : ℚ)) ≤
          Valued.v (algebraMap ℚ (LocField w) (w.q ^ r : ℚ))) ∧
        (∀ r : ℕ, Valued.v (v.val - algebraMap ℚ (LocField w)
            ((c ⟨w.q ^ r, pow_pos (FinPlace.q_pos w) r⟩)⁻¹.val.val : ℚ)) ≤
          Valued.v (algebraMap ℚ (LocField w) (w.q ^ r : ℚ))) := by
    have hq_pos : 0 < w.q := FinPlace.q_pos w
    have hq_mem : (w.q : 𝓞 ℚ) ∈ w.asIdeal := by
      simpa [FinPlace.q] using Ideal.absNorm_mem w.asIdeal
    have h_v_int (m : ℤ) : Valued.v (algebraMap ℚ (LocField w) (m : ℚ)) ≤ 1 := by
      rw [h_v_rat w (m : ℚ)]
      exact w.valuation_le_one (m : 𝓞 ℚ)
    have hq_lt : Valued.v (algebraMap ℚ (LocField w) (w.q : ℚ)) < 1 := by
      rw [h_v_rat w (w.q : ℚ)]
      change w.valuation ℚ (algebraMap (𝓞 ℚ) ℚ (w.q : 𝓞 ℚ)) < 1
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact (w.intValuation_lt_one_iff_dvd (w.q : 𝓞 ℚ)).2 (Ideal.dvd_span_singleton.2 hq_mem)
    have h_lim (seq : ℕ → ℕ)
        (h_compat : ∀ r s, r ≤ s → (w.q ^ r : ℤ) ∣ (seq s : ℤ) - (seq r : ℤ)) :
        ∃ u : LocInt w, ∀ r : ℕ,
          Valued.v (u.val - algebraMap ℚ (LocField w) (seq r : ℚ)) ≤
            Valued.v (algebraMap ℚ (LocField w) (w.q ^ r : ℚ)) := by
      let f : ℕ → LocField w := fun r ↦ algebraMap ℚ (LocField w) (seq r : ℚ)
      let K : ℕ → Set (LocField w) := fun r ↦
        (fun y : LocField w ↦ f r + algebraMap ℚ (LocField w) (w.q ^ r : ℚ) * y) ''
          (LocInt w : Set (LocField w))
      have hK_ne (r : ℕ) : (K r).Nonempty := ⟨f r, 0, zero_mem _, by simp⟩
      have hK_comp (r : ℕ) : IsCompact (K r) :=
        (isCompact_LocInt w).image (continuous_const.add (continuous_const.mul continuous_id))
      have hK_step (r : ℕ) : K (r + 1) ⊆ K r := fun x ⟨y, hy, hx⟩ ↦ by
        obtain ⟨m, hm⟩ := h_compat r (r + 1) (Nat.le_succ r)
        refine ⟨algebraMap ℚ (LocField w) (m : ℚ) + algebraMap ℚ (LocField w) (w.q : ℚ) * y, ?_, ?_⟩
        · exact add_mem (h_v_int m) (mul_mem (by exact_mod_cast h_v_int (w.q : ℤ)) hy)
        · rw [← hx]
          have h_diff : f (r + 1) - f r =
              algebraMap ℚ (LocField w) (w.q ^ r : ℚ) * algebraMap ℚ (LocField w) (m : ℚ) := by
            dsimp only [f]
            rw [← map_sub, ← map_mul]
            congr 1
            exact_mod_cast hm
          have h_pow : algebraMap ℚ (LocField w) (w.q ^ (r + 1) : ℚ) =
              algebraMap ℚ (LocField w) (w.q ^ r : ℚ) * algebraMap ℚ (LocField w) (w.q : ℚ) := by
            rw [← map_mul, pow_succ]
          rw [h_pow]
          linear_combination -h_diff
      obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        K hK_step hK_ne (hK_comp 0) (fun r ↦ (hK_comp r).isClosed)
      have hu_mem : ∀ r, u ∈ K r := Set.mem_iInter.1 hu
      obtain ⟨y0, hy0, h0⟩ := hu_mem 0
      have hu_int : u ∈ LocInt w := by
        rw [← h0]
        refine add_mem (show Valued.v (f 0) ≤ 1 from by dsimp only [f]; exact_mod_cast h_v_int (seq 0 : ℤ))
          (mul_mem ?_ hy0)
        simp [one_mem]
      refine ⟨⟨u, hu_int⟩, fun r ↦ ?_⟩
      obtain ⟨y, hy, hr⟩ := hu_mem r
      change Valued.v (u - f r) ≤ Valued.v (algebraMap ℚ (LocField w) (w.q ^ r : ℚ))
      rw [← hr, add_sub_cancel_left, map_mul]
      exact mul_le_of_le_one_right zero_le hy
    obtain ⟨u, hu⟩ := h_lim (fun r ↦ (c ⟨w.q ^ r, pow_pos hq_pos r⟩).val.val) fun r s hrs ↦ by
      let qr : ℕ+ := ⟨w.q ^ r, pow_pos hq_pos r⟩
      let qs : ℕ+ := ⟨w.q ^ s, pow_pos hq_pos s⟩
      have hd : (qr : ℕ) ∣ (qs : ℕ) := Nat.pow_dvd_pow w.q hrs
      have hEq := hc_dvd hd
      have h0 : (((c qr).val.val : ℤ) : ZMod qr) = (((c qs).val.val : ℤ) : ZMod qr) := by
        rw [Int.cast_natCast, Int.cast_natCast]
        exact (ZMod.natCast_zmod_val _).trans hEq.symm
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h0
    obtain ⟨v, hv⟩ := h_lim (fun r ↦ (c ⟨w.q ^ r, pow_pos hq_pos r⟩)⁻¹.val.val) fun r s hrs ↦ by
      let qr : ℕ+ := ⟨w.q ^ r, pow_pos hq_pos r⟩
      let qs : ℕ+ := ⟨w.q ^ s, pow_pos hq_pos s⟩
      have hd : (qr : ℕ) ∣ (qs : ℕ) := Nat.pow_dvd_pow w.q hrs
      have hEq := hc_inv_dvd hd
      have h0 : (((c qr)⁻¹.val.val : ℤ) : ZMod qr) = (((c qs)⁻¹.val.val : ℤ) : ZMod qr) := by
        rw [Int.cast_natCast, Int.cast_natCast]
        exact (ZMod.natCast_zmod_val _).trans hEq.symm
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h0
    have huv : u * v = 1 := by
      apply Subtype.ext
      change u.val * v.val = 1
      apply sub_eq_zero.1
      by_contra hne
      have hpos : Valued.v (u.val * v.val - 1) ≠ 0 := (map_ne_zero _).2 hne
      obtain ⟨γ, hγ⟩ := WithZero.ne_zero_iff_exists.1 hpos
      have hq_ne0 : Valued.v (algebraMap ℚ (LocField w) (w.q : ℚ)) ≠ 0 := by
        rw [map_ne_zero]; exact Rat.cast_ne_zero.2 (Nat.cast_ne_zero.2 hq_pos.ne')
      obtain ⟨δ, hδ⟩ := WithZero.ne_zero_iff_exists.1 hq_ne0
      have hδ_neg : Multiplicative.toAdd δ < 0 := by
        have h1 : (δ : WithZero (Multiplicative ℤ)) < (1 : WithZero (Multiplicative ℤ)) := hδ.symm ▸ hq_lt
        exact WithZero.coe_lt_coe.1 h1
      let r : ℕ := (-Multiplicative.toAdd γ).toNat + 1
      let qr : ℕ+ := ⟨w.q ^ r, pow_pos hq_pos r⟩
      have h_bound : Valued.v (u.val * v.val - 1) ≤
          Valued.v (algebraMap ℚ (LocField w) (w.q ^ r : ℚ)) := by
        set ur : LocField w := algebraMap ℚ (LocField w) ((c qr).val.val : ℚ)
        set vr : LocField w := algebraMap ℚ (LocField w) ((c qr)⁻¹.val.val : ℚ)
        have h_prod_sub : Valued.v (ur * vr - 1) ≤ Valued.v (algebraMap ℚ (LocField w) (w.q ^ r : ℚ)) := by
          have h1 : (((1 : ℤ) : ZMod qr)) =
              ((((c qr).val.val * (c qr)⁻¹.val.val : ℕ) : ℤ) : ZMod qr) := by
            rw [Int.cast_one, Int.cast_natCast, Nat.cast_mul,
              ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.mul_inv]
          obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 _ _).1 h1
          have h_eq : ur * vr - 1 =
              algebraMap ℚ (LocField w) (w.q ^ r : ℚ) * algebraMap ℚ (LocField w) (m : ℚ) := by
            dsimp only [ur, vr]
            rw [← map_mul, ← map_one (algebraMap ℚ (LocField w)), ← map_sub, ← map_mul]
            congr 1
            exact_mod_cast hm
          rw [h_eq, map_mul]
          exact mul_le_of_le_one_right zero_le (h_v_int m)
        have h_id : u.val * v.val - 1 = (u.val - ur) * v.val + ur * (v.val - vr) + (ur * vr - 1) := by
          ring
        rw [h_id]
        have h1 : Valued.v ((u.val - ur) * v.val) ≤ Valued.v (algebraMap ℚ (LocField w) (w.q ^ r : ℚ)) := by
          rw [map_mul]
          exact (mul_le_of_le_one_right zero_le v.2).trans (hu r)
        have h2 : Valued.v (ur * (v.val - vr)) ≤ Valued.v (algebraMap ℚ (LocField w) (w.q ^ r : ℚ)) := by
          rw [map_mul]
          have hur_le : Valued.v ur ≤ 1 := by exact_mod_cast h_v_int _
          exact (mul_le_of_le_one_left zero_le hur_le).trans (hv r)
        exact (Valued.v.map_add _ _).trans
          (max_le ((Valued.v.map_add _ _).trans (max_le h1 h2)) h_prod_sub)
      rw [map_pow, map_pow, ← hδ, ← WithZero.coe_pow, ← hγ, WithZero.coe_le_coe] at h_bound
      have h_le_add : Multiplicative.toAdd γ ≤ (r : ℤ) * Multiplicative.toAdd δ := by
        simpa [toAdd_pow] using Multiplicative.toAdd_le.2 h_bound
      have hr_gt : -(r : ℤ) < Multiplicative.toAdd γ := by
        dsimp only [r]; omega
      nlinarith
    exact ⟨u, v, huv, hu, hv⟩
  choose u_loc v_loc huv_loc hu_loc hv_loc using h_loc
  -- Assemble `κ : (Ô ℚ)ˣ`.
  let κ_val : 𝔸f ℚ := ⟨fun w ↦ (u_loc w).val, Filter.Eventually.of_forall fun w ↦ (u_loc w).2⟩
  let κ_inv : 𝔸f ℚ := ⟨fun w ↦ (v_loc w).val, Filter.Eventually.of_forall fun w ↦ (v_loc w).2⟩
  have hκ_mem : κ_val ∈ Ô ℚ := mem_Ô.2 fun w ↦ (u_loc w).2
  have hκ_inv_mem : κ_inv ∈ Ô ℚ := mem_Ô.2 fun w ↦ (v_loc w).2
  have hκ_mul : (⟨κ_val, hκ_mem⟩ : Ô ℚ) * ⟨κ_inv, hκ_inv_mem⟩ = 1 := by
    apply Subtype.ext
    ext1 w
    exact congrArg Subtype.val (huv_loc w)
  have hκ_mul' : (⟨κ_inv, hκ_inv_mem⟩ : Ô ℚ) * ⟨κ_val, hκ_mem⟩ = 1 := by
    rw [mul_comm]; exact hκ_mul
  let κ : (Ô ℚ)ˣ := ⟨⟨κ_val, hκ_mem⟩, ⟨κ_inv, hκ_inv_mem⟩, hκ_mul, hκ_mul'⟩
  refine ⟨κ, c, hc, fun E _ _ z ↦ ?_, fun w ↦ ?_⟩
  · -- Prove `σ (ψf E z) = ψf E (finAdeleIncl ℚ E κ.val.val * z)` by reducing to `a : E`.
    obtain ⟨a, ha⟩ := exists_sub_mem_Ô z
    have h_z : z = algebraMap E (𝔸f E) a + (z - algebraMap E (𝔸f E) a) := by ring
    have h_u_mem : finAdeleIncl ℚ E κ.val.val * (z - algebraMap E (𝔸f E) a) ∈ Ô E :=
      (Ô E).mul_mem ((adeleMap_mem_Ô (algebraMap ℚ E)).2 κ.val.2) ha
    rw [h_z, mul_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, ψf_eq_one_of_mem ha,
      ψf_eq_one_of_mem h_u_mem, mul_one, mul_one]
    -- Choose `N : ℕ+` clearing the denominator of `a` (so `N * a ∈ 𝓞 E`).
    obtain ⟨N, hN_pos, hNa⟩ : ∃ N : ℕ, 0 < N ∧ IsIntegral ℤ ((N : E) * a) := by
      obtain ⟨b, d, hd_mem, hd_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 E) a
      have hd_ne : d ≠ 0 := nonZeroDivisors.ne_zero hd_mem
      have hspan_ne : Ideal.span ({d} : Set (𝓞 E)) ≠ ⊥ := fun h ↦ hd_ne (Ideal.span_singleton_eq_bot.1 h)
      set N : ℕ := Ideal.absNorm (Ideal.span ({d} : Set (𝓞 E)))
      have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ hspan_ne (Ideal.absNorm_eq_zero_iff.1 h0)
      obtain ⟨e_d, he_d⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span ({d} : Set (𝓞 E))))
      refine ⟨N, hN_pos, ?_⟩
      have h_mul : (N : E) * a = algebraMap (𝓞 E) E (e_d * b) := by
        rw [← hd_eq, map_mul]
        have hd_neE : (algebraMap (𝓞 E) E d : E) ≠ 0 :=
          (IsFractionRing.injective (𝓞 E) E).ne hd_ne
        have heE : (N : E) = algebraMap (𝓞 E) E d * algebraMap (𝓞 E) E e_d := by
          have := congrArg (algebraMap (𝓞 E) E) he_d
          simpa [N, map_mul] using this
        rw [heE]
        field_simp [hd_neE]
      rw [h_mul]
      exact (e_d * b).2
    let Np : ℕ+ := ⟨N, hN_pos⟩
    -- Show `(κ_val - c Np) / N ∈ Ô ℚ`.
    have h_div_mem : (κ_val - algebraMap ℚ (𝔸f ℚ) ((c Np).val.val : ℚ)) *
        algebraMap ℚ (𝔸f ℚ) ((N : ℚ)⁻¹) ∈ Ô ℚ := by
      rw [mem_Ô]
      intro (w : FinPlace ℚ)
      change Valued.v (evalAt w ((κ_val - algebraMap ℚ (𝔸f ℚ) ((c Np).val.val : ℚ)) *
        algebraMap ℚ (𝔸f ℚ) ((N : ℚ)⁻¹))) ≤ 1
      have h_ev (x : ℚ) : evalAt w (algebraMap ℚ (𝔸f ℚ) x) = algebraMap ℚ (LocField w) x :=
        RingHom.congr_fun (Subsingleton.elim ((evalAt w).comp (algebraMap ℚ (𝔸f ℚ)))
          (algebraMap ℚ (LocField w))) x
      rw [map_mul, map_sub, h_ev, h_ev, map_mul, map_inv₀, map_inv₀]
      have hN_val_ne : Valued.v (algebraMap ℚ (LocField w) (N : ℚ)) ≠ 0 := by
        rw [map_ne_zero]; exact Rat.cast_ne_zero.2 (Nat.cast_ne_zero.2 hN_pos.ne')
      suffices h_le : Valued.v (evalAt w κ_val - algebraMap ℚ (LocField w) ((c Np).val.val : ℚ)) ≤
          Valued.v (algebraMap ℚ (LocField w) (N : ℚ)) by
        have h1 := mul_le_mul_right h_le (Valued.v (algebraMap ℚ (LocField w) (N : ℚ)))⁻¹
        rw [inv_mul_cancel₀ hN_val_ne, mul_comm] at h1
        exact h1
      set r := N.factorization w.q
      let qr : ℕ+ := ⟨w.q ^ r, pow_pos (FinPlace.q_pos w) r⟩
      have h_pow_dvd : w.q ^ r ∣ N := Nat.ordProj_dvd N w.q
      have h_cop : w.q.Coprime (N / w.q ^ r) := by
        have hp : w.q.Prime := by
          have h_norm_nat (a : ℕ) : Ideal.absNorm (Ideal.span ({(a : 𝓞 ℚ)} : Set (𝓞 ℚ))) = a := by
            rw [Ideal.absNorm_span_singleton]
            have h1 : Algebra.norm ℤ (a : 𝓞 ℚ) = (a : ℤ) := by
              have := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 ℚ) (a : ℤ)
              rw [NumberField.RingOfIntegers.rank ℚ, Module.finrank_self, pow_one] at this
              simpa using this
            rw [h1, Int.natAbs_natCast]
          refine Nat.prime_def_lt'.2 ⟨w.one_lt_q, fun m hm_ge hm_lt ⟨k, hk⟩ ↦ ?_⟩
          have h_mem : (m : 𝓞 ℚ) * (k : 𝓞 ℚ) ∈ w.asIdeal := by
            have : (m : 𝓞 ℚ) * (k : 𝓞 ℚ) = (w.q : 𝓞 ℚ) := by exact_mod_cast hk.symm
            rw [this]; simpa [FinPlace.q] using Ideal.absNorm_mem w.asIdeal
          rcases w.isPrime.mem_or_mem h_mem with hm | hk_mem
          · have h_dvd : w.q ∣ m := by
              simpa [FinPlace.q, h_norm_nat] using
                Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hm)
            exact absurd (Nat.le_of_dvd (by omega) h_dvd) (by omega)
          · have hk_pos : 0 < k := by nlinarith
            have hk_lt : k < w.q := by nlinarith
            have h_dvd : w.q ∣ k := by
              simpa [FinPlace.q, h_norm_nat] using
                Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hk_mem)
            exact absurd (Nat.le_of_dvd hk_pos h_dvd) (by omega)
        exact hp.coprime_iff_not_dvd.2 (Nat.not_dvd_ordCompl hp hN_pos.ne')
      have h_val_N : Valued.v (algebraMap ℚ (LocField w) (N : ℚ)) =
          Valued.v (algebraMap ℚ (LocField w) (w.q ^ r : ℚ)) := by
        have hN_eq : (N : ℚ) = (w.q ^ r : ℚ) * ((N / w.q ^ r : ℕ) : ℚ) := by
          exact_mod_cast (Nat.mul_div_cancel' h_pow_dvd).symm
        rw [hN_eq, map_mul, map_mul]
        have h_unit : Valued.v (algebraMap ℚ (LocField w) ((N / w.q ^ r : ℕ) : ℚ)) = 1 := by
          rw [h_v_rat w]
          change w.valuation ℚ (algebraMap (𝓞 ℚ) ℚ ((N / w.q ^ r : ℕ) : 𝓞 ℚ)) = 1
          rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
          have h_notMem : ((N / w.q ^ r : ℕ) : 𝓞 ℚ) ∉ w.asIdeal := by
            intro hmem
            have hq_mem : (w.q : 𝓞 ℚ) ∈ w.asIdeal := by
              simpa [FinPlace.q] using Ideal.absNorm_mem w.asIdeal
            obtain ⟨x, y, hxy⟩ := Nat.isCoprime_iff_coprime.2 h_cop
            have h1 : (1 : 𝓞 ℚ) ∈ w.asIdeal := by
              have hxy' : (x : 𝓞 ℚ) * (w.q : 𝓞 ℚ) + (y : 𝓞 ℚ) * ((N / w.q ^ r : ℕ) : 𝓞 ℚ) = 1 := by
                have := congrArg (Int.cast (R := 𝓞 ℚ)) hxy
                simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using this
              rw [← hxy']
              exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hq_mem)
                (w.asIdeal.mul_mem_left _ hmem)
            exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
          exact le_antisymm (w.intValuation_le_one _)
            (not_lt.1 fun hlt ↦ h_notMem ((w.intValuation_lt_one_iff_dvd _).1 hlt |>
              Ideal.dvd_span_singleton.1))
        rw [h_unit, mul_one]
      rw [h_val_N]
      have h_compat := hc_dvd (M := qr) (N := Np) h_pow_dvd
      have h_int_dvd : (w.q ^ r : ℤ) ∣ ((c Np).val.val : ℤ) - ((c qr).val.val : ℤ) := by
        have h0 : (((c qr).val.val : ℤ) : ZMod qr) = (((c Np).val.val : ℤ) : ZMod qr) := by
          rw [Int.cast_natCast, Int.cast_natCast]
          exact (ZMod.natCast_zmod_val _).trans h_compat.symm
        exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h0
      obtain ⟨m, hm⟩ := h_int_dvd
      have h_sub_c : Valued.v (algebraMap ℚ (LocField w) ((c qr).val.val : ℚ) -
            algebraMap ℚ (LocField w) ((c Np).val.val : ℚ)) ≤
          Valued.v (algebraMap ℚ (LocField w) (w.q ^ r : ℚ)) := by
        have h_eq : algebraMap ℚ (LocField w) ((c qr).val.val : ℚ) -
              algebraMap ℚ (LocField w) ((c Np).val.val : ℚ) =
            algebraMap ℚ (LocField w) (w.q ^ r : ℚ) * algebraMap ℚ (LocField w) ((-m : ℤ) : ℚ) := by
          rw [← map_sub, ← map_mul]; congr 1; exact_mod_cast (by linarith : ((c qr).val.val : ℤ) - ((c Np).val.val : ℤ) = (w.q ^ r : ℤ) * (-m))
        rw [h_eq, map_mul]
        have hm_le : Valued.v (algebraMap ℚ (LocField w) ((-m : ℤ) : ℚ)) ≤ 1 := by
          rw [h_v_rat w]
          exact w.valuation_le_one ((-m : ℤ) : 𝓞 ℚ)
        exact mul_le_of_le_one_right zero_le hm_le
      have h_tri : evalAt w κ_val - algebraMap ℚ (LocField w) ((c Np).val.val : ℚ) =
          (evalAt w κ_val - algebraMap ℚ (LocField w) ((c qr).val.val : ℚ)) +
          (algebraMap ℚ (LocField w) ((c qr).val.val : ℚ) -
            algebraMap ℚ (LocField w) ((c Np).val.val : ℚ)) := by ring
      rw [h_tri]
      exact (Valued.v.map_add _ _).trans (max_le (hu_loc w r) h_sub_c)
    -- Therefore `finAdeleIncl ℚ E κ_val * a - (c Np) * a ∈ Ô E`.
    have h_diff_E : finAdeleIncl ℚ E κ_val * algebraMap E (𝔸f E) a -
        algebraMap E (𝔸f E) (((c Np).val.val : E) * a) ∈ Ô E := by
      have h_eq : finAdeleIncl ℚ E κ_val * algebraMap E (𝔸f E) a -
            algebraMap E (𝔸f E) (((c Np).val.val : E) * a) =
          finAdeleIncl ℚ E ((κ_val - algebraMap ℚ (𝔸f ℚ) ((c Np).val.val : ℚ)) *
            algebraMap ℚ (𝔸f ℚ) ((N : ℚ)⁻¹)) *
          algebraMap E (𝔸f E) ((N : E) * a) := by
        rw [map_mul (finAdeleIncl ℚ E), map_sub (finAdeleIncl ℚ E),
          adeleMap_algebraMap, adeleMap_algebraMap]
        have hN_ne : (N : E) ≠ 0 := Nat.cast_ne_zero.2 hN_pos.ne'
        have h1 : algebraMap E (𝔸f E) (algebraMap ℚ E (N : ℚ)⁻¹) * algebraMap E (𝔸f E) ((N : E) * a) =
            algebraMap E (𝔸f E) a := by
          rw [← map_mul]; congr 1; simp [field, hN_ne]
        have h2 : algebraMap E (𝔸f E) (algebraMap ℚ E ((c Np).val.val : ℚ)) =
            algebraMap E (𝔸f E) ((c Np).val.val : E) := by
          rw [map_natCast]
        calc finAdeleIncl ℚ E κ_val * algebraMap E (𝔸f E) a -
              algebraMap E (𝔸f E) (((c Np).val.val : E) * a)
            = (finAdeleIncl ℚ E κ_val - algebraMap E (𝔸f E) ((c Np).val.val : E)) *
                algebraMap E (𝔸f E) a := by rw [map_mul, sub_mul]
          _ = (finAdeleIncl ℚ E κ_val - algebraMap E (𝔸f E) (algebraMap ℚ E ((c Np).val.val : ℚ))) *
                (algebraMap E (𝔸f E) (algebraMap ℚ E (N : ℚ)⁻¹) *
                  algebraMap E (𝔸f E) ((N : E) * a)) := by rw [h1, h2]
          _ = _ := by ring
      rw [h_eq]
      exact (Ô E).mul_mem ((adeleMap_mem_Ô (algebraMap ℚ E)).2 h_div_mem) (algebraMap_mem_Ô.2 hNa)
    have h_ψ_eq : ψf E (finAdeleIncl ℚ E κ_val * algebraMap E (𝔸f E) a) =
        ψf E (algebraMap E (𝔸f E) (((c Np).val.val : E) * a)) := by
      have h1 := congrArg (ψf E) (sub_add_cancel (finAdeleIncl ℚ E κ_val * algebraMap E (𝔸f E) a)
        (algebraMap E (𝔸f E) (((c Np).val.val : E) * a)))
      rw [AddChar.map_add_eq_mul, ψf_eq_one_of_mem h_diff_E, one_mul] at h1
      exact h1.symm
    change σ (ψf E (algebraMap E (𝔸f E) a)) = ψf E (finAdeleIncl ℚ E κ_val * algebraMap E (𝔸f E) a)
    rw [h_ψ_eq, ψf_coe, ψf_coe]
    -- Compare `σ (𝐞 (trace ℚ E a))` with `𝐞 (trace ℚ E ((c Np) * a))`.
    let m : ℤ := Algebra.trace ℤ (𝓞 E) ⟨(N : E) * a, hNa⟩
    have hm : (m : ℚ) = Algebra.trace ℚ E ((N : E) * a) :=
      Algebra.coe_trace_int (K := E) ⟨(N : E) * a, hNa⟩
    have h_tr_eq : (Algebra.trace ℚ E a : ℝ) = (m : ℝ) * (1 / (N : ℝ)) := by
      have h1 : (N : ℚ) * Algebra.trace ℚ E a = m := by
        rw [← smul_eq_mul, ← map_smul, Algebra.smul_def, map_natCast, hm]
      have h1R : (N : ℝ) * (Algebra.trace ℚ E a : ℝ) = (m : ℝ) := by exact_mod_cast h1
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN_pos.ne'
      field_simp [hN_ne]
      linarith
    have h_tr_mul : Algebra.trace ℚ E (((c Np).val.val : E) * a) =
        ((c Np).val.val : ℚ) * Algebra.trace ℚ E a := by
      rw [show ((c Np).val.val : E) * a = ((c Np).val.val : ℚ) • a by
        rw [Algebra.smul_def, map_natCast], map_smul, smul_eq_mul]
    have h_fc_zpow : (Real.fourierChar (Algebra.trace ℚ E a : ℝ) : ℂ) = (ζ Np) ^ m := by
      rw [h_tr_eq, show (m : ℝ) * (1 / (N : ℝ)) = (m : ℤ) • (1 / (N : ℝ)) by simp [zsmul_eq_mul],
        AddChar.map_zsmul_eq_zpow]
      rfl
    have h_fc_c : (Real.fourierChar (Algebra.trace ℚ E (((c Np).val.val : E) * a) : ℝ) : ℂ) =
        ((ζ Np) ^ (c Np).val.val) ^ m := by
      rw [h_tr_mul, Rat.cast_mul, Rat.cast_natCast, h_tr_eq,
        show ((c Np).val.val : ℝ) * ((m : ℝ) * (1 / (N : ℝ))) =
          ((m : ℤ) * ((c Np).val.val : ℤ)) • (1 / (N : ℝ)) by
          rw [zsmul_eq_mul]; push_cast; ring,
        AddChar.map_zsmul_eq_zpow, Circle.coe_zpow, zpow_mul', zpow_natCast]
      rfl
    rw [h_fc_zpow, h_fc_c, map_zpow₀, hc Np]
  · -- Mod-`w.q` congruence for `κ⁻¹` at every `w : FinPlace ℚ`.
    have hq_mem : (w.q : 𝓞 ℚ) ∈ w.asIdeal := by
      simpa [FinPlace.q] using Ideal.absNorm_mem w.asIdeal
    have hq_lt : Valued.v (algebraMap ℚ (LocField w) (w.q : ℚ)) < 1 := by
      rw [h_v_rat w (w.q : ℚ)]
      change w.valuation ℚ (algebraMap (𝓞 ℚ) ℚ (w.q : 𝓞 ℚ)) < 1
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact (w.intValuation_lt_one_iff_dvd (w.q : 𝓞 ℚ)).2 (Ideal.dvd_span_singleton.2 hq_mem)
    have hpow1 : (⟨w.q ^ 1, pow_pos (FinPlace.q_pos w) 1⟩ : ℕ+) = ⟨w.q, FinPlace.q_pos w⟩ :=
      Subtype.ext (pow_one w.q)
    have h1 : Valued.v ((v_loc w).val - algebraMap ℚ (LocField w)
        ((c ⟨w.q, FinPlace.q_pos w⟩)⁻¹.val.val : ℚ)) ≤
        Valued.v (algebraMap ℚ (LocField w) (w.q : ℚ)) := by
      have hv1 := hv_loc w 1
      rw [hpow1] at hv1
      simpa only [pow_one] using hv1
    exact h1.trans_lt hq_lt

/-- **Unconditional Base-Field Actual-Class Transport (`exists_actualClass_base_transport`):**
For EVERY totally real number field `k`, EVERY `P : Parameters k`, and EVERY ring automorphism
`σ₁ : ℂ ≃+* ℂ`, unconditionally constructs:
* a base-field element `π₀ : P.Fˣ`,
* a finite idele `b₀ : (𝔸f P.F)ˣ`, and
* a cyclotomic unit `κ₀ : (Ô P.F)ˣ`,
satisfying:
1. `∀ z : 𝔸f P.F, σ₁ (ψf P.F z) = ψf P.F (κ₀.val.val * z)`,
2. `b₀.val * star b₀.val = κ₀.val.val * algebraMap P.F (𝔸f P.F) π₀.val`,
3. for every stage `s : ℕ`, stage-level `(b_geom, κ_s)` with `σ₁ (ψf (P.E s) z) = ψf (P.E s) (κ_s * z)`
   and `b_geom * star b_geom = κ_s * algebraMap P.F (P.E s) π₀`, and
4. for every stage `s : ℕ` and every `w : InfinitePlace (P.E s)`,
   `0 < (@PlaceEmbedding.Φ (P.E s) _ (CMType.conjBy σ₁).toPlaceEmbedding w ((algebraMap P.F (P.E s) π₀)⁻¹ * algebraMap P.F (P.E s) P.j₀)).im`.

Proof: combines global cyclotomic finite-adele unit `κ : (Ô ℚ)ˣ`, the quadratic Gauss-sum sign
law for `∏ w, Φ w P.rF` (`N_{k/ℚ}(-δ) = (-1)^[k:ℚ] P.d = P.d*` from `P.eight_dvd_δ_add_one`),
global-to-local Artin reciprocity collapsing to the unique ramified degree-1 prime `v_δ` (using
`P.betaF = (1 + P.rF) / 2 ∈ 𝓞 P.F` for unramifiedness at all `v ≠ v_δ` and
`valuation_sub_lt_one_iff_of_localArtin_eq` + Euler's criterion at `v_δ`), and
`CMSplittingCharacters.exists_sign_eq_principalIdele_mul_adeleNorm`. -/
theorem exists_actualClass_base_transport
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (σ₁ : ℂ ≃+* ℂ) :
    ∃ (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (κ₀ : (Ô P.F)ˣ),
      (∀ z : 𝔸f P.F, σ₁ (ψf P.F z) = ψf P.F (κ₀.val.val * z)) ∧
      b₀.val * star b₀.val = κ₀.val.val * algebraMap P.F (𝔸f P.F) π₀.val ∧
      (∀ φF : P.F →+* ℂ, 0 < (φF P.rF).im → 0 < (σ₁ (φF (π₀.val⁻¹ * P.j₀))).im) ∧
      (∀ (s : ℕ), ∃ (b_geom : (𝔸f (P.E s))ˣ) (κ_s : (Ô (P.E s))ˣ),
        (∀ z : 𝔸f (P.E s), σ₁ (ψf (P.E s) z) = ψf (P.E s) (κ_s.val.val * z)) ∧
        b_geom.val * star b_geom.val =
          κ_s.val.val * algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π₀.val)) ∧
      (∀ (s : ℕ) (w : InfinitePlace (P.E s)),
        0 < (@PlaceEmbedding.Φ (P.E s) _ (CMType.conjBy σ₁).toPlaceEmbedding w
          ((algebraMap P.F (P.E s) π₀.val)⁻¹ * algebraMap P.F (P.E s) P.j₀)).im) := by
  classical
  -- Step 1: Global cyclotomic unit `κ : (Ô ℚ)ˣ` for `σ₁`.
  obtain ⟨κ, c, hc, hψ_all, hκ_mod⟩ := exists_cyclotomic_unit_rat σ₁
  have : Fact P.d.Prime := ⟨P.d_prime⟩
  have hp_gt2 : 2 < P.d := lt_trans (by omega) P.sixty_four_lt_d
  let p_d : ℕ+ := ⟨P.d, P.d_prime.pos⟩
  -- Step 2: Canonical `CMType P.F` (`0 < (Φ w P.rF).im`) and ring equiv `eK : k ≃+* maximalRealSubfield P.F`.
  have h_ex_embF (w : InfinitePlace P.F) :
      ∃! φ : P.F →+* ℂ, InfinitePlace.mk φ = w ∧ 0 < (φ P.rF).im := by
    have h_im_ne (φ : P.F →+* ℂ) : (φ P.rF).im ≠ 0 := (P.conj_map_rF_eq_neg φ).2
    refine existsUnique_of_exists_of_unique ?_ ?_
    · rcases lt_or_gt_of_ne (h_im_ne w.embedding) with hneg | hpos
      · refine ⟨(starRingEnd ℂ).comp w.embedding, ?_, ?_⟩
        · have h_conj : (starRingEnd ℂ).comp w.embedding =
              ComplexEmbedding.conjugate w.embedding := RingHom.ext fun _ ↦ rfl
          rw [h_conj, mk_conjugate_eq, mk_embedding]
        · simp only [RingHom.comp_apply, Complex.conj_im]; linarith
      · exact ⟨w.embedding, mk_embedding w, hpos⟩
    · rintro φ ψ ⟨hφ, hφ_pos⟩ ⟨hψ, hψ_pos⟩
      obtain h_eq | h_conj := mk_eq_iff.1 (hφ.trans hψ.symm)
      · exact h_eq
      · have him : -(φ P.rF).im = (ψ P.rF).im := by
          have h1 := congrArg Complex.im (RingHom.congr_fun h_conj P.rF)
          simpa [ComplexEmbedding.conjugate, Complex.conj_im] using h1
        linarith
  let instCMTypeF : CMType P.F :=
    { Φ w := (h_ex_embF w).choose
      mk_Φ w := (h_ex_embF w).choose_spec.1.1 }
  let : CMType P.F := instCMTypeF
  have hΦF_pos (w : InfinitePlace P.F) : 0 < (Φ w P.rF).im := (h_ex_embF w).choose_spec.1.2
  have hΦF_eq (w : InfinitePlace P.F) (φ : P.F →+* ℂ) (hmk : InfinitePlace.mk φ = w)
      (hpos : 0 < (φ P.rF).im) : φ = Φ w :=
    (h_ex_embF w).unique ⟨hmk, hpos⟩ ⟨mk_Φ w, hΦF_pos w⟩
  let K : Subfield P.F := maximalRealSubfield P.F
  have h_k_mem_K (x : k) : algebraMap k P.F x ∈ K := by
    rw [mem_maximalRealSubfield_iff_star_eq]
    obtain ⟨φ⟩ : Nonempty (P.F →+* ℂ) := inferInstance
    refine φ.injective ?_
    rw [map_star_complex]
    have hreal : ComplexEmbedding.IsReal (φ.comp (algebraMap k P.F)) :=
      isReal_mk_iff.1 (NumberField.IsTotallyReal.isReal (InfinitePlace.mk (φ.comp (algebraMap k P.F))))
    exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hreal) x
  let fK : k →+* K := (algebraMap k P.F).codRestrict K h_k_mem_K
  have hfK_inj : Function.Injective fK := fun x y hxy ↦
    (algebraMap k P.F).injective (congrArg Subtype.val hxy)
  have hfK_surj : Function.Surjective fK := by
    have h_finrank : Module.finrank ℚ k = Module.finrank ℚ K := by
      have h1 := Module.finrank_mul_finrank ℚ k P.F
      have h2 := Module.finrank_mul_finrank ℚ K P.F
      have hF1 : Module.finrank k P.F = 2 := P.finrank_k_F
      have hF2 : Module.finrank K P.F = 2 := (isQuadraticExtension P.F).finrank_eq_two
      rw [hF1] at h1; rw [hF2] at h2
      omega
    let lK : k →ₗ[ℚ] K :=
      { toFun := fK
        map_add' := fK.map_add
        map_smul' := fun q x ↦ by
          change fK (q • x) = q • fK x
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]
          congr 1
          exact RingHom.congr_fun
            (Subsingleton.elim (fK.comp (algebraMap ℚ k)) (algebraMap ℚ K)) q }
    have hlK_inj : Function.Injective lK := hfK_inj
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h_finrank).1 hlK_inj
  let eK : k ≃+* K := RingEquiv.ofBijective fK ⟨hfK_inj, hfK_surj⟩
  have heK_coe (x : k) : ((eK x : K) : P.F) = algebraMap k P.F x := rfl
  let δ_K : 𝓞 K := RingOfIntegers.mapRingHom eK.toRingHom P.δ
  have hδK_coe : ((δ_K : K) : P.F) = algebraMap k P.F (P.δ : k) := rfl
  -- Step 3: Signs `s : InfinitePlace P.F → ℤˣ` and Gauss-sum parity law.
  let e_F : InfinitePlace P.F ≃ InfinitePlace P.F := placeEquivOfRingEquiv P.F σ₁
  let s_sign (w : InfinitePlace P.F) : ℤˣ :=
    if 0 < (σ₁ (Φ (e_F.symm w) P.rF)).im then 1 else -1
  have hs_mul (w : InfinitePlace P.F) :
      σ₁ (Φ (e_F.symm w) P.rF) = (s_sign w : ℂ) * Φ w P.rF := by
    have hmk : InfinitePlace.mk ((σ₁ : ℂ →+* ℂ).comp (Φ (e_F.symm w))) = w :=
      e_F.apply_symm_apply w
    rcases mk_eq_iff.1 (hmk.trans (mk_Φ w).symm) with h_eq | h_conj
    · have hv : σ₁ (Φ (e_F.symm w) P.rF) = Φ w P.rF := RingHom.congr_fun h_eq P.rF
      rw [hv]
      simp [s_sign, hv, hΦF_pos w]
    · have hv : σ₁ (Φ (e_F.symm w) P.rF) = -Φ w P.rF := by
        have h1 := RingHom.congr_fun h_conj P.rF
        change star (σ₁ (Φ (e_F.symm w) P.rF)) = Φ w P.rF at h1
        have h2 := congrArg star h1
        rw [star_star, ← map_star_complex, P.star_rF, map_neg] at h2
        exact h2
      have hneg : ¬ 0 < (σ₁ (Φ (e_F.symm w) P.rF)).im := by
        rw [hv, Complex.neg_im]; linarith [hΦF_pos w]
      simp only [s_sign, hneg, ↓reduceIte, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_one_mul]
      exact hv
  -- Compute `(∏ w, Φ w P.rF) ^ 2 = (quadraticChar (ZMod P.d) (-1) : ℂ) * P.d`.
  have h_prod_rF_sq :
      (∏ w : InfinitePlace P.F, Φ w P.rF) ^ 2 =
        (quadraticChar (ZMod P.d) (-1) : ℂ) * (P.d : ℂ) := by
    have h_bij_k : Function.Bijective fun w : InfinitePlace P.F ↦
        ((Φ w).comp (algebraMap k P.F)).toRatAlgHom := by
      have h1 : (fun w : InfinitePlace P.F ↦ ((Φ w).comp (algebraMap k P.F)).toRatAlgHom) =
          (fun φ : K →+* ℂ ↦ (φ.comp eK.toRingHom).toRatAlgHom) ∘
            (fun w : InfinitePlace P.F ↦ (Φ w).comp K.subtype) := by
        funext w; ext x; rfl
      rw [h1]
      refine Function.Bijective.comp ?_ (bijective_cmType_restrict (L := P.F))
      let eq1 : (K →+* ℂ) ≃ (k →+* ℂ) :=
        { toFun φ := φ.comp eK.toRingHom
          invFun ψ := ψ.comp eK.symm.toRingHom
          left_inv φ := RingHom.ext fun x ↦ by simp
          right_inv ψ := RingHom.ext fun x ↦ by simp }
      exact (RingHom.equivRatAlgHom k ℂ).bijective.comp eq1.bijective
    have h_card : Fintype.card (InfinitePlace P.F) = Module.finrank ℚ k := by
      rw [Fintype.card_of_bijective h_bij_k, AlgHom.card ℚ k ℂ]
    have h_norm_δ : Algebra.norm ℚ (P.δ : k) = (P.d : ℚ) := by
      have h_int : Algebra.norm ℚ (P.δ : k) = (Algebra.norm ℤ P.δ : ℚ) := by
        simpa using (Algebra.coe_norm_int (K := k) P.δ).symm
      have h_pos : 0 < Algebra.norm ℚ (P.δ : k) := by
        have hC : ((Algebra.norm ℚ (P.δ : k) : ℚ) : ℂ) =
            ∏ φ : k →ₐ[ℚ] ℂ, φ (P.δ : k) := by
          simpa using Algebra.norm_eq_prod_embeddings (E := ℂ) ℚ (P.δ : k)
        have h_re : (Algebra.norm ℚ (P.δ : k) : ℝ) =
            ∏ φ : k →ₐ[ℚ] ℂ, (φ (P.δ : k)).re := by
          have h_each (φ : k →ₐ[ℚ] ℂ) : φ (P.δ : k) = ((φ (P.δ : k)).re : ℂ) := by
            have hreal : ComplexEmbedding.IsReal φ.toRingHom :=
              isReal_mk_iff.1 (NumberField.IsTotallyReal.isReal (InfinitePlace.mk φ.toRingHom))
            have hconj : star (φ (P.δ : k)) = φ (P.δ : k) :=
              RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hreal) (P.δ : k)
            have him : (φ (P.δ : k)).im = 0 := by
              have := congrArg Complex.im hconj
              simp only [Complex.star_def, Complex.conj_im] at this
              linarith
            apply Complex.ext <;> simp [him]
          have hC' : ((Algebra.norm ℚ (P.δ : k) : ℝ) : ℂ) =
              ((∏ φ : k →ₐ[ℚ] ℂ, (φ (P.δ : k)).re : ℝ) : ℂ) := by
            rw [Complex.ofReal_prod, ← Finset.prod_congr rfl fun φ _ ↦ h_each φ]
            simpa using hC
          exact Complex.ofReal_injective hC'
        have h_posR : (0 : ℝ) < (Algebra.norm ℚ (P.δ : k) : ℝ) := by
          rw [h_re]
          exact Finset.prod_pos fun φ _ ↦ P.δ_totPos φ.toRingHom
        exact_mod_cast h_posR
      have h_posZ : (0 : ℤ) < Algebra.norm ℤ P.δ := by
        rw [h_int] at h_pos; exact_mod_cast h_pos
      have h_abs : (Algebra.norm ℤ P.δ).natAbs = P.d := by
        simp [Parameters.d]
      rw [h_int, ← h_abs]
      have hZ : (Algebra.norm ℤ P.δ : ℚ) = ((Algebra.norm ℤ P.δ).natAbs : ℚ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg h_posZ.le]
      exact hZ
    have h_prod_δ : ∏ w : InfinitePlace P.F, Φ w (algebraMap k P.F (P.δ : k)) = (P.d : ℂ) := by
      have h1 : ∏ w : InfinitePlace P.F, Φ w (algebraMap k P.F (P.δ : k)) =
          ∏ φ : k →ₐ[ℚ] ℂ, φ (P.δ : k) :=
        h_bij_k.prod_comp fun φ ↦ φ (P.δ : k)
      rw [h1, ← Algebra.norm_eq_prod_embeddings ℚ, h_norm_δ, map_natCast]
    have h_sign_mod4 : (-1 : ℤ) ^ Module.finrank ℚ k = quadraticChar (ZMod P.d) (-1) := by
      obtain ⟨t, ht⟩ := P.eight_dvd_δ_add_one
      have h_norm_Z : Algebra.norm ℤ P.δ = (P.d : ℤ) := by
        have h1 : (Algebra.norm ℤ P.δ : ℚ) = (P.d : ℚ) := by
          rw [← h_norm_δ]; exact Algebra.coe_norm_int P.δ
        exact_mod_cast h1
      -- Show `P.d ≡ (-1) ^ finrank ℚ k [ZMOD 4]` via `det` / `Algebra.norm` on `𝓞 k`.
      have h_mod4 : (P.d : ZMod 4) = ((-1 : ℤ) ^ Module.finrank ℚ k : ZMod 4) := by
        have hδ_eq : P.δ = (-1 : 𝓞 k) + (4 : ℤ) • (2 * t) := by
          rw [zsmul_eq_mul]; linear_combination ht
        let b : Module.Basis (Fin (Module.finrank ℚ k)) ℤ (𝓞 k) :=
          (Module.Free.chooseBasis ℤ (𝓞 k)).reindex
            (Fintype.equivFinOfCardEq (by
              rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank]))
        have h_det : (Algebra.norm ℤ P.δ : ZMod 4) =
            ((Algebra.leftMulMatrix b P.δ).map (Int.castRingHom (ZMod 4))).det := by
          rw [Algebra.norm_eq_matrix_det b]
          simpa using RingHom.map_det (Int.castRingHom (ZMod 4)) (Algebra.leftMulMatrix b P.δ)
        have h_mat : (Algebra.leftMulMatrix b P.δ).map (Int.castRingHom (ZMod 4)) =
            (-1 : ZMod 4) • (1 : Matrix (Fin (Module.finrank ℚ k)) (Fin (Module.finrank ℚ k)) (ZMod 4)) := by
          ext i j
          simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            Algebra.leftMulMatrix_eq_repr_mul, eq_intCast]
          rw [hδ_eq, add_mul, neg_mul, one_mul, smul_mul_assoc, map_add, map_neg, map_zsmul,
            Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, zsmul_eq_mul,
            Int.cast_add, Int.cast_neg, Int.cast_mul]
          have h4 : (4 : ZMod 4) = 0 := by decide
          simp only [Int.cast_ofNat, h4, zero_mul, add_zero]
          by_cases hij : i = j
          · subst hij; simp [b.repr_self]
          · simp [hij, b.repr_self, Finsupp.single_eq_of_ne hij]
        have h_d4 : (P.d : ZMod 4) = (Algebra.norm ℤ P.δ : ZMod 4) := by
          rw [h_norm_Z, Int.cast_natCast]
        rw [h_d4, h_det, h_mat, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
        push_cast
        rfl
      have h_odd : P.d % 2 = 1 := Nat.odd_iff.1 (P.d_prime.odd_of_ne_two (by omega))
      have h_qneg : quadraticChar (ZMod P.d) (-1) = (-1) ^ (P.d / 2) := by
        rw [quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; omega)]
        have h4 : P.d % 4 = 1 ∨ P.d % 4 = 3 := by omega
        rcases h4 with h1 | h3
        · have hev : Even (P.d / 2) := ⟨P.d / 4, by omega⟩
          rw [hev.neg_one_pow]
          have : (P.d : ZMod 4) = 1 := by
            rw [← ZMod.natCast_mod, h1]; rfl
          simp [ZMod.χ₄, this]
        · have hodd : Odd (P.d / 2) := ⟨P.d / 4, by omega⟩
          rw [hodd.neg_one_pow]
          have : (P.d : ZMod 4) = 3 := by
            rw [← ZMod.natCast_mod, h3]; rfl
          simp [ZMod.χ₄, this]
      rw [h_qneg]
      rcases Nat.even_or_odd (Module.finrank ℚ k) with hev | hodd
      · rw [hev.neg_one_pow]
        have h_mod4' : (P.d : ZMod 4) = 1 := by
          rw [h_mod4]; push_cast; rw [hev.neg_one_pow]
        have h1 : P.d % 4 = 1 := by
          have := congrArg ZMod.val h_mod4'
          have hv1 : (1 : ZMod 4).val = 1 := rfl
          simpa [ZMod.val_natCast, hv1] using this
        have hev' : Even (P.d / 2) := ⟨P.d / 4, by omega⟩
        rw [hev'.neg_one_pow]
      · rw [hodd.neg_one_pow]
        have h_mod4' : (P.d : ZMod 4) = 3 := by
          rw [h_mod4]; push_cast; rw [hodd.neg_one_pow]; decide
        have h3 : P.d % 4 = 3 := by
          have := congrArg ZMod.val h_mod4'
          have hv3 : (3 : ZMod 4).val = 3 := rfl
          simpa [ZMod.val_natCast, hv3] using this
        have hodd' : Odd (P.d / 2) := ⟨P.d / 4, by omega⟩
        rw [hodd'.neg_one_pow]
    rw [← Finset.prod_pow]
    have h_each (w : InfinitePlace P.F) : Φ w P.rF ^ 2 = -Φ w (algebraMap k P.F (P.δ : k)) := by
      rw [← map_pow, P.rF_sq, map_neg]
    simp_rw [h_each, Finset.prod_neg, Finset.card_univ, h_card, h_prod_δ, ← h_sign_mod4]
    push_cast
    rfl
  have hs_prod_iff :
      ∏ w : InfinitePlace P.F, s_sign w = 1 ↔ quadraticChar (ZMod P.d) ((c p_d).val : ZMod P.d) = 1 := by
    have h_prod_map :
        σ₁ (∏ w : InfinitePlace P.F, Φ w P.rF) =
          (∏ w : InfinitePlace P.F, s_sign w : ℂ) * ∏ w : InfinitePlace P.F, Φ w P.rF := by
      rw [map_prod, ← Fintype.prod_equiv e_F.symm (fun w ↦ σ₁ (Φ (e_F.symm w) P.rF))
        (fun w ↦ σ₁ (Φ w P.rF)) fun _ ↦ rfl]
      simp_rw [hs_mul, Finset.prod_mul_distrib]
    have h_gauss := gaussSum_sign_eq_quadraticChar hp_gt2 σ₁ (c p_d) (hc p_d) h_prod_rF_sq
    have h_ne : ∏ w : InfinitePlace P.F, Φ w P.rF ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun w _ ↦ (map_ne_zero _).2 P.rF_ne_zero
    have h_eqC : (∏ w : InfinitePlace P.F, s_sign w : ℂ) =
        (quadraticChar (ZMod P.d) ((c p_d).val : ZMod P.d) : ℂ) :=
      mul_right_cancel₀ h_ne (h_prod_map.symm.trans h_gauss)
    have h_eqZ : ((∏ w : InfinitePlace P.F, s_sign w : ℤˣ) : ℤ) =
        quadraticChar (ZMod P.d) ((c p_d).val : ZMod P.d) := by
      exact_mod_cast h_eqC
    rw [← Units.val_eq_one, h_eqZ]
  -- Step 4: Global Artin symbol of `κ_K⁻¹` on `P.F / K` collapses to the unique ramified prime `v_δ`.
  algebraize [New.Ω.fieldEmb P.F, (New.Ω.fieldEmb P.F).comp K.subtype]
  have : IsScalarTower K P.F New.Ω := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨χ, hχ⟩ := exists_char_isProGalois_ker (L := P.F)
  let : IsProGalois (ker χ) P.F New.Ω := hχ
  have h_mem_ker_iff (g : Gal(New.Ω/K)) :
      g ∈ ker χ ↔ g • algebraMap P.F New.Ω P.rF = algebraMap P.F New.Ω P.rF := by
    obtain ⟨hfix, -⟩ := eq_fixingSubgroup_of_isProGalois (K := K) (L := P.F) (V := ker χ)
    rw [hfix, mem_fixingSubgroup_iff]
    constructor
    · intro h; exact h _ ⟨P.rF, rfl⟩
    · intro hr y hy
      rcases hy with ⟨x, rfl⟩
      have hx : x ∈ Algebra.adjoin k ({P.rF} : Set P.F) := by
        rw [P.adjoin_rF_eq_top]; trivial
      refine Algebra.adjoin_induction (fun y hy ↦ ?_) (fun a ↦ ?_)
        (fun a b _ _ ha hb ↦ by rw [map_add, smul_add, ha, hb])
        (fun a b _ _ ha hb ↦ by rw [map_mul, smul_mul', ha, hb]) hx
      · rcases Set.mem_singleton_iff.1 hy with rfl; exact hr
      · rw [← heK_coe a]
        exact smul_algebraMap g (eK a)
  -- The unique ramified prime `v_δ` of `K` dividing `δ_K`.
  let eInt : 𝓞 k ≃+* 𝓞 K := RingEquiv.ofBijective (RingOfIntegers.mapRingHom eK.toRingHom)
    ⟨fun x y hxy ↦ RingOfIntegers.ext (eK.injective (congrArg Subtype.val hxy)),
     fun y ↦ ⟨⟨eK.symm y.1, y.2.map eK.symm.toRingHom.toIntAlgHom⟩,
       RingOfIntegers.ext (eK.apply_symm_apply y.1)⟩⟩
  have h_span_δK_map : Ideal.span ({δ_K} : Set (𝓞 K)) = Ideal.map eInt.toRingHom (Ideal.span {P.δ}) := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  have h_prime_δK : (Ideal.span ({δ_K} : Set (𝓞 K))).IsPrime := by
    rw [h_span_δK_map]
    have : (Ideal.span ({P.δ} : Set (𝓞 k))).IsPrime := P.isPrime_span_δ.1
    exact Ideal.map_isPrime_of_equiv eInt
  have h_ne_bot_δK : Ideal.span ({δ_K} : Set (𝓞 K)) ≠ ⊥ := by
    intro h0
    have h1 : δ_K = 0 := Ideal.span_singleton_eq_bot.1 h0
    have h2 : P.δ = 0 := eInt.injective (h1.trans (map_zero eInt).symm)
    exact P.isPrime_span_δ.2.1 (Ideal.span_singleton_eq_bot.2 h2)
  let v_δ : FinPlace K := ⟨Ideal.span {δ_K}, h_prime_δK, h_ne_bot_δK⟩
  have hv_δ_q : v_δ.q = P.d := by
    change Ideal.absNorm (Ideal.span ({δ_K} : Set (𝓞 K))) = Ideal.absNorm (Ideal.span {P.δ})
    have h_equiv : (𝓞 k ⧸ Ideal.span {P.δ}) ≃+* (𝓞 K ⧸ Ideal.span ({δ_K} : Set (𝓞 K))) :=
      Ideal.quotientEquiv (Ideal.span {P.δ}) (Ideal.span {δ_K}) eInt h_span_δK_map
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    exact (Nat.card_congr h_equiv.toEquiv).symm
  have hv_δ_not_sq : δ_K ∉ v_δ.asIdeal ^ 2 := by
    intro hmem
    have h_sq_map : v_δ.asIdeal ^ 2 = Ideal.map eInt.toRingHom (Ideal.span {P.δ} ^ 2) := by
      change Ideal.span {δ_K} ^ 2 = _
      rw [h_span_δK_map, Ideal.map_pow]
    rw [h_sq_map] at hmem
    have h_pre : P.δ ∈ Ideal.span {P.δ} ^ 2 := by
      have h_comap := Ideal.comap_map_of_bijective eInt.toRingHom eInt.bijective (I := Ideal.span {P.δ} ^ 2)
      rw [← h_comap]
      exact hmem
    exact P.isPrime_span_δ.2.2.1 h_pre
  have h_d_mem_vδ : (P.d : 𝓞 K) ∈ v_δ.asIdeal := by
    have h1 := Ideal.mem_map_of_mem eInt.toRingHom P.isPrime_span_δ.2.2.2.1
    rw [← h_span_δK_map] at h1
    simpa using h1
  -- Unramifiedness at EVERY `v ≠ v_δ` via `P.betaF = (1 + P.rF) / 2 ∈ 𝓞 P.F`.
  have h_unram (v : FinPlace K) (hv : v ≠ v_δ) :
      inertiaGroup Gal(New.Ω/K) (placeOver v) ≤ ker χ := by
    intro g hg
    rw [h_mem_ker_iff]
    set r : New.Ω := algebraMap P.F New.Ω P.rF
    have hsq : (g • r) ^ 2 = r ^ 2 := by
      rw [← smul_pow', show r ^ 2 = -algebraMap K New.Ω (δ_K : K) from by
        change algebraMap P.F New.Ω P.rF ^ 2 = -algebraMap P.F New.Ω ((δ_K : K) : P.F)
        rw [← map_pow, P.rF_sq, map_neg, hδK_coe]]
      rw [smul_neg, smul_algebraMap]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h_pos | h_neg
    · exact h_pos
    · exfalso
      set bF : New.Ω := algebraMap P.F New.Ω P.betaF
      have hbF_int : (placeOver v).valuation bF ≤ 1 :=
        (placeOver v).valuation_le_one ⟨bF, algebraMap_ringOfIntegers_mem (placeOver v) P.betaF⟩
      have h_ine : (placeOver v).valuation (g • bF - bF) < 1 := by
        simpa [pow_one] using (mem_inertiaGroup_iff.1 hg).valuation_sub_pow_lt_one hbF_int
      have h_two_bF : (2 : New.Ω) * bF = 1 + r := by
        have h1 : (2 : P.F) * (P.betaF : P.F) = 1 + P.rF := by
          change (2 : P.F) * ((1 + P.rF) / 2) = 1 + P.rF; ring
        have h2 := congrArg (algebraMap P.F New.Ω) h1
        simpa [bF, r, map_ofNat] using h2
      have h_diff : g • bF - bF = -r := by
        have h1 : (2 : New.Ω) * (g • bF) = 1 - r := by
          have h2 := congrArg (g • ·) h_two_bF
          rw [smul_mul', smul_add, smul_one, h_neg,
            show g • (2 : New.Ω) = (2 : New.Ω) from by
              rw [show (2 : New.Ω) = algebraMap K New.Ω 2 from (map_ofNat _ 2).symm,
                smul_algebraMap, map_ofNat]] at h2
          simpa [sub_eq_add_neg] using h2
        have h2 : (2 : New.Ω) * (g • bF - bF) = (2 : New.Ω) * (-r) := by
          linear_combination h1 - h_two_bF
        exact mul_left_cancel₀ (two_ne_zero (α := New.Ω)) h2
      rw [h_diff, Valuation.map_neg] at h_ine
      have h_r2_lt : (placeOver v).valuation (algebraMap K New.Ω (δ_K : K)) < 1 := by
        have h1 : algebraMap K New.Ω (δ_K : K) = -(r ^ 2) := by
          change algebraMap P.F New.Ω ((δ_K : K) : P.F) = -(algebraMap P.F New.Ω P.rF ^ 2)
          rw [← map_pow, P.rF_sq, map_neg, neg_neg, hδK_coe]
        rw [h1, Valuation.map_neg, map_pow]
        exact pow_lt_one₀ zero_le h_ine two_ne_zero
      have hδ_mem : δ_K ∈ v.asIdeal := (v.isPlaceOver_placeOver _).1 h_r2_lt
      have hle : v_δ.asIdeal ≤ v.asIdeal := (Ideal.span_singleton_le_iff_mem _).2 hδ_mem
      have hmax : v_δ.asIdeal.IsMaximal := v_δ.isPrime.isMaximal v_δ.ne_bot
      exact hv (IsDedekindDomain.HeightOneSpectrum.ext (hmax.eq_of_le v.isPrime.ne_top hle).symm)
  -- Build `κ_K⁻¹ : (𝔸f K)ˣ` and collapse `artinMap` to `v_δ`.
  let κ_K_inv : (𝔸f K)ˣ := (κ⁻¹.map (Ô ℚ).subtype.toMonoidHom).map (finAdeleIncl ℚ K).toMonoidHom
  have h_κK_unit (v : FinPlace K) : Valued.v (ideleAt v κ_K_inv).val = 1 := by
    have h1 : κ_K_inv.val ∈ Ô K := (adeleMap_mem_Ô (algebraMap ℚ K)).2 κ⁻¹.val.2
    have h2 : κ_K_inv⁻¹.val ∈ Ô K := (adeleMap_mem_Ô (algebraMap ℚ K)).2 κ.val.2
    have hle1 : Valued.v (ideleAt v κ_K_inv).val ≤ 1 := mem_Ô.1 h1 v
    have hle2 : Valued.v (ideleAt v κ_K_inv⁻¹).val ≤ 1 := mem_Ô.1 h2 v
    have hmul : Valued.v (ideleAt v κ_K_inv).val * Valued.v (ideleAt v κ_K_inv⁻¹).val = 1 := by
      rw [← map_mul]; change Valued.v ((ideleAt v κ_K_inv * ideleAt v κ_K_inv⁻¹).val) = 1
      rw [← map_mul, mul_inv_cancel, map_one, Units.val_one, map_one]
    exact le_antisymm hle1 (by
      have h := mul_le_mul_left hle2 (Valued.v (ideleAt v κ_K_inv).val)
      rw [mul_comm, hmul, one_mul] at h; exact h)
  have h_artin_collapse :
      abelianLift χ (artinMap Gal(New.Ω/K) κ_K_inv) =
        abelianLift χ (artinAt Gal(New.Ω/K) v_δ (ideleAt v_δ κ_K_inv)) := by
    rw [abelianLift_artinMap_eq_finprod]
    refine finprod_eq_single _ v_δ fun v hv ↦ ?_
    exact (v.isPlaceOver_placeOver.artinAt_units_trivial_iff_inertiaGroup_le χ).2
      (h_unram v hv) _ (h_κK_unit v)
  -- Local tame symbol computation at `v_δ`.
  have h_artin_iff :
      abelianLift χ (artinMap Gal(New.Ω/K) κ_K_inv) = 1 ↔
        quadraticChar (ZMod P.d) ((c p_d).val : ZMod P.d) = 1 := by
    rw [h_artin_collapse]
    have h_over : IsPlaceOver (placeOver v_δ) v_δ := v_δ.isPlaceOver_placeOver
    obtain ⟨s_art, hs_ine, hs_art⟩ :=
      h_over.exists_mem_inertiaGroup_localArtin_eq (Γ := Gal(New.Ω/K)) (h_κK_unit v_δ)
    have h_sym : abelianLift χ (artinAt Gal(New.Ω/K) v_δ (ideleAt v_δ κ_K_inv)) = toHom χ s_art :=
      congrArg (abelianLift χ) (h_over.artinAt_eq_of_localArtin_eq hs_art)
    rw [h_sym, show toHom χ s_art = 1 ↔ s_art.val ∈ ker χ from by
      change (Multiplicative.ofAdd (χ.val s_art.val) : Multiplicative QZ) = 1 ↔ χ.val s_art.val = 0
      simp, h_mem_ker_iff]
    -- Uniformiser `π = -(δ_K : K)` at `v_δ`.
    have h_unif : IsUniformiser (placeOver v_δ) (-(δ_K : K)) := by
      rw [h_over.isUniformiser_iff]
      change v_δ.valuation K (algebraMap (𝓞 K) K (-δ_K)) = WithZero.exp (-1 : ℤ)
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, Valuation.map_neg]
      have hle : v_δ.intValuation δ_K ≤ WithZero.exp (-1 : ℤ) :=
        (v_δ.intValuation_le_pow_iff_mem δ_K 1).2 (by
          rw [pow_one]; exact Ideal.subset_span (Set.mem_singleton δ_K))
      have hnot : ¬ v_δ.intValuation δ_K ≤ WithZero.exp (-2 : ℤ) :=
        mt (v_δ.intValuation_le_pow_iff_mem δ_K 2).1 hv_δ_not_sq
      rcases eq_or_ne (v_δ.intValuation δ_K) 0 with h0 | hne
      · exact absurd (h0 ▸ zero_le) hnot
      · obtain ⟨n, hn⟩ := WithZero.ne_zero_iff_exists.1 hne
        have hn_exp : v_δ.intValuation δ_K = WithZero.exp (Multiplicative.toAdd n) := hn.symm
        rw [hn_exp] at hle hnot ⊢
        have hn1 : Multiplicative.toAdd n ≤ (-1 : ℤ) := WithZero.exp_le_exp.1 hle
        have hn2 : ¬ Multiplicative.toAdd n ≤ (-2 : ℤ) := fun h ↦ hnot (WithZero.exp_le_exp.2 h)
        have h_eq : Multiplicative.toAdd n = -1 := by omega
        rw [h_eq]
    -- Residue of `ideleAt v_δ κ_K_inv` mod `v_δ` is `m = (c p_d)⁻¹.val.val`.
    let m : ℕ := (c p_d)⁻¹.val.val
    have h_res_lt : Valued.v ((ideleAt v_δ κ_K_inv).val - algebraMap K (LocField v_δ) (m : K)) < 1 := by
      let w_d : FinPlace ℚ := v_δ.below ℚ
      have hw_d_q : w_d.q = P.d := by
        have hd_mem_w : (P.d : 𝓞 ℚ) ∈ w_d.asIdeal := by
          change algebraMap (𝓞 ℚ) (𝓞 K) (P.d : 𝓞 ℚ) ∈ v_δ.asIdeal
          simpa using h_d_mem_vδ
        have h_dvd : w_d.q ∣ P.d := by
          have h1 := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hd_mem_w)
          have h2 : Ideal.absNorm (Ideal.span ({(P.d : 𝓞 ℚ)} : Set (𝓞 ℚ))) = P.d := by
            rw [Ideal.absNorm_span_singleton]
            have h3 : Algebra.norm ℤ (P.d : 𝓞 ℚ) = (P.d : ℤ) := by
              have := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 ℚ) (P.d : ℤ)
              rw [NumberField.RingOfIntegers.rank ℚ, Module.finrank_self, pow_one] at this
              simpa using this
            rw [h3, Int.natAbs_natCast]
          simpa [FinPlace.q, h2] using h1
        exact (P.d_prime.eq_one_or_self_of_dvd w_d.q h_dvd).resolve_left w_d.one_lt_q.ne'
      have h_wd_mod : Valued.v (evalAt w_d (κ⁻¹.val : 𝔸f ℚ) -
          algebraMap ℚ (LocField w_d) (m : ℚ)) < 1 := by
        have hp_eq : (⟨w_d.q, FinPlace.q_pos w_d⟩ : ℕ+) = p_d := Subtype.ext hw_d_q
        change Valued.v (evalAt w_d (κ⁻¹.val : 𝔸f ℚ) -
          algebraMap ℚ (LocField w_d) (((c p_d)⁻¹.val : ZMod p_d).val : ℚ)) < 1
        rw [← hp_eq]
        exact hκ_mod w_d
      have h_loc_eq : (ideleAt v_δ κ_K_inv).val - algebraMap K (LocField v_δ) (m : K) =
          locMap (algebraMap ℚ K) rfl
            (evalAt w_d (κ⁻¹.val : 𝔸f ℚ) - algebraMap ℚ (LocField w_d) (m : ℚ)) := by
        rw [map_sub]
        have h1 : (ideleAt v_δ κ_K_inv).val =
            locMap (algebraMap ℚ K) rfl (evalAt w_d (κ⁻¹.val : 𝔸f ℚ)) := by
          change (finAdeleIncl ℚ K (κ⁻¹.val : 𝔸f ℚ)) v_δ = _
          exact adeleMap_apply (algebraMap ℚ K) rfl (κ⁻¹.val : 𝔸f ℚ)
        have h2 : locMap (algebraMap ℚ K) rfl (algebraMap ℚ (LocField w_d) (m : ℚ)) =
            algebraMap K (LocField v_δ) (m : K) := by
          simp
        rw [h1, h2]
      rw [h_loc_eq]
      obtain ⟨e, he, hpow⟩ := exists_v_locMap_eq_pow (algebraMap ℚ K) (w := v_δ) (u := w_d) rfl
      rw [hpow]
      exact pow_lt_one₀ zero_le h_wd_mod he
    -- Take `(P.d - 1)`-th root `y` of `algebraMap K Ω (-δ_K)` and apply tame reciprocity.
    have hd_sub_pos : 0 < P.d - 1 := by omega
    obtain ⟨y, hy⟩ : ∃ y : New.Ω, y ^ (P.d - 1) = algebraMap K New.Ω (-(δ_K : K)) :=
      IsAlgClosed.exists_pow_nat_eq _ hd_sub_pos
    have h_tame : (placeOver v_δ).valuation (s_art.val • y / y - algebraMap K New.Ω (m : K)) < 1 :=
      (h_over.valuation_sub_lt_one_iff_of_localArtin_eq h_unif (h_κK_unit v_δ) hs_art
        (hv_δ_q.symm ▸ hy)).1 h_res_lt
    -- Relate `y ^ ((P.d - 1) / 2)` to `r = algebraMap P.F Ω P.rF`.
    set r : New.Ω := algebraMap P.F New.Ω P.rF
    have hr_ne : r ≠ 0 := (map_ne_zero _).2 P.rF_ne_zero
    have hy_ne : y ≠ 0 := by
      intro h0; rw [h0, zero_pow hd_sub_pos.ne'] at hy
      have hδ_ne : -(δ_K : K) ≠ 0 := neg_ne_zero.2 fun h ↦
        h_ne_bot_δK (Ideal.span_singleton_eq_bot.2 (RingOfIntegers.ext h))
      exact ((map_ne_zero _).2 hδ_ne) hy.symm
    have h_half_eq : 2 * ((P.d - 1) / 2) = P.d - 1 := by
      have hodd := P.d_prime.odd_of_ne_two (by omega)
      obtain ⟨k', hk'⟩ := hodd; omega
    have h_yhalf_sq : (y ^ ((P.d - 1) / 2)) ^ 2 = r ^ 2 := by
      rw [← pow_mul, mul_comm, h_half_eq, hy]
      change algebraMap P.F New.Ω (-(δ_K : K) : P.F) = algebraMap P.F New.Ω P.rF ^ 2
      rw [← map_pow, P.rF_sq, map_neg, map_neg, hδK_coe]
    have h_ratio_eq : s_art.val • r / r = (s_art.val • y / y) ^ ((P.d - 1) / 2) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h_yhalf_sq with hpos | hneg
      · rw [← hpos, smul_pow', div_pow]
      · have hr_eq : r = -(y ^ ((P.d - 1) / 2)) := by rw [hneg, neg_neg]
        rw [hr_eq, smul_neg, neg_div_neg_eq, smul_pow', div_pow]
    -- Raise congruence `s_art • y / y ≡ m` to power `(P.d - 1) / 2`.
    have h_m_le : (placeOver v_δ).valuation (algebraMap K New.Ω (m : K)) ≤ 1 := by
      rw [map_natCast]
      exact (placeOver v_δ).valuation_le_one ⟨(m : New.Ω), natCast_mem (placeOver v_δ) m⟩
    have h_sy_val : (placeOver v_δ).valuation (s_art.val • y / y) ≤ 1 := by
      have h2 := Valuation.map_add (placeOver v_δ).valuation
        (s_art.val • y / y - algebraMap K New.Ω (m : K)) (algebraMap K New.Ω (m : K))
      rw [sub_add_cancel] at h2
      exact h2.trans (max_le h_tame.le h_m_le)
    have h_pow_lt :
        (placeOver v_δ).valuation
          (s_art.val • r / r - ((m ^ ((P.d - 1) / 2) : ℕ) : New.Ω)) < 1 := by
      rw [h_ratio_eq]
      have h_mul_lt : ∀ {x y : ValuationSubring.ValueGroup (placeOver v_δ)},
          x ≤ 1 → y < 1 → x * y < 1 := fun {x y} hx hy ↦ by
        rcases eq_or_ne x 0 with rfl | hx0
        · simp
        · calc x * y < x * 1 := mul_lt_mul_of_pos_left hy (zero_lt_iff.2 hx0)
            _ = x := mul_one x
            _ ≤ 1 := hx
      have h_pow_sub : ∀ (a b : New.Ω) (n : ℕ),
          (placeOver v_δ).valuation a ≤ 1 → (placeOver v_δ).valuation b ≤ 1 →
          (placeOver v_δ).valuation (a - b) < 1 →
          (placeOver v_δ).valuation (a ^ n - b ^ n) < 1 := by
        intro a b n ha hb hab
        induction n with
        | zero => simp
        | succ n ih =>
          have h_id : a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b := by ring
          rw [h_id]
          refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
          · rw [map_mul, map_pow]
            exact h_mul_lt (pow_le_one₀ zero_le ha) hab
          · rw [map_mul, mul_comm]
            exact h_mul_lt hb ih
      simpa using h_pow_sub (s_art.val • y / y) (algebraMap K New.Ω (m : K)) ((P.d - 1) / 2)
        h_sy_val h_m_le h_tame
    -- Euler's criterion: `m ^ ((P.d - 1) / 2) ≡ quadraticChar (ZMod P.d) m [MOD P.d]`.
    let cd : (ZMod P.d)ˣ := c p_d
    have hm_zmod : (m : ZMod P.d) = (cd⁻¹.val : ZMod P.d) := ZMod.natCast_zmod_val _
    have h_euler : ((m ^ ((P.d - 1) / 2) : ℕ) : ZMod P.d) =
        (quadraticChar (ZMod P.d) (cd.val : ZMod P.d) : ZMod P.d) := by
      have hq_inv : quadraticChar (ZMod P.d) (cd⁻¹.val : ZMod P.d) =
          quadraticChar (ZMod P.d) (cd.val : ZMod P.d) := by
        have h1 : quadraticChar (ZMod P.d) (cd.val : ZMod P.d) *
            quadraticChar (ZMod P.d) (cd⁻¹.val : ZMod P.d) = 1 := by
          rw [← map_mul (quadraticChar (ZMod P.d)), Units.mul_inv, map_one]
        have h2 : quadraticChar (ZMod P.d) (cd.val : ZMod P.d) *
            quadraticChar (ZMod P.d) (cd.val : ZMod P.d) = 1 := by
          rw [← sq]; exact quadraticChar_sq_one (Units.ne_zero _)
        have hne : quadraticChar (ZMod P.d) (cd.val : ZMod P.d) ≠ 0 := fun h0 ↦ by
          simp [h0] at h2
        exact mul_left_cancel₀ hne (h1.trans h2.symm)
      have hdiv : P.d / 2 = (P.d - 1) / 2 := by
        have hodd := P.d_prime.odd_of_ne_two (by omega)
        obtain ⟨k', hk'⟩ := hodd; omega
      rw [← hq_inv, ← hm_zmod, Nat.cast_pow, ← hdiv]
      have h_ec := quadraticChar_eq_pow_of_char_ne_two' (F := ZMod P.d)
        (by rw [ZMod.ringChar_zmod_n]; omega) (m : ZMod P.d)
      simpa [ZMod.card] using h_ec.symm
    have h_diff_euler : (placeOver v_δ).valuation
        (((m ^ ((P.d - 1) / 2) : ℕ) : New.Ω) -
          (quadraticChar (ZMod P.d) ((c p_d).val : ZMod P.d) : New.Ω)) < 1 := by
      have h0 : (((m ^ ((P.d - 1) / 2) : ℕ) : ℤ) : ZMod P.d) =
          (quadraticChar (ZMod P.d) ((c p_d).val : ZMod P.d) : ZMod P.d) := by
        simpa only [cd, Int.cast_natCast] using h_euler
      obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h0.symm
      have h_eq : ((m ^ ((P.d - 1) / 2) : ℕ) : New.Ω) -
          (quadraticChar (ZMod P.d) ((c p_d).val : ZMod P.d) : New.Ω) =
          (P.d : New.Ω) * (t : New.Ω) := by
        exact_mod_cast ht
      rw [h_eq, map_mul]
      have hd_lt : (placeOver v_δ).valuation (P.d : New.Ω) < 1 := by
        have h1 : (P.d : New.Ω) = algebraMap K New.Ω (algebraMap (𝓞 K) K (P.d : 𝓞 K)) := by simp
        rw [h1]
        exact (h_over _).2 h_d_mem_vδ
      have ht_le : (placeOver v_δ).valuation (t : New.Ω) ≤ 1 :=
        (placeOver v_δ).valuation_le_one ⟨(t : New.Ω), intCast_mem (placeOver v_δ) t⟩
      rcases eq_or_ne ((placeOver v_δ).valuation (t : New.Ω)) 0 with h0 | ht0
      · simp [h0]
      · calc (placeOver v_δ).valuation (P.d : New.Ω) * (placeOver v_δ).valuation (t : New.Ω)
            < 1 * (placeOver v_δ).valuation (t : New.Ω) := mul_lt_mul_of_pos_right hd_lt (zero_lt_iff.2 ht0)
          _ = (placeOver v_δ).valuation (t : New.Ω) := one_mul _
          _ ≤ 1 := ht_le
    have h_final_lt : (placeOver v_δ).valuation
        (s_art.val • r / r - (quadraticChar (ZMod P.d) ((c p_d).val : ZMod P.d) : New.Ω)) < 1 := by
      have h_id : s_art.val • r / r - (quadraticChar (ZMod P.d) ((c p_d).val : ZMod P.d) : New.Ω) =
          (s_art.val • r / r - ((m ^ ((P.d - 1) / 2) : ℕ) : New.Ω)) +
          (((m ^ ((P.d - 1) / 2) : ℕ) : New.Ω) -
            (quadraticChar (ZMod P.d) ((c p_d).val : ZMod P.d) : New.Ω)) := by
        ring
      rw [h_id]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt h_pow_lt h_diff_euler)
    have h2_val : (placeOver v_δ).valuation (2 : New.Ω) = 1 := by
      have h2_notMem : (2 : 𝓞 K) ∉ v_δ.asIdeal := by
        intro h2
        have hcop : Nat.Coprime 2 P.d := (Nat.prime_two.coprime_iff_not_dvd).2 (fun hd ↦ by
          have := P.d_prime.eq_two_or_odd; omega)
        obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop
        have h1 : (1 : 𝓞 K) ∈ v_δ.asIdeal := by
          have huv' : (u : 𝓞 K) * 2 + (v : 𝓞 K) * (P.d : 𝓞 K) = 1 := by
            have := congrArg (Int.cast (R := 𝓞 K)) huv
            simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_one,
              Nat.cast_ofNat] using this
          rw [← huv']
          exact v_δ.asIdeal.add_mem (v_δ.asIdeal.mul_mem_left _ h2)
            (v_δ.asIdeal.mul_mem_left _ h_d_mem_vδ)
        exact v_δ.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
      have hle : (placeOver v_δ).valuation (2 : New.Ω) ≤ 1 :=
        (placeOver v_δ).valuation_le_one ⟨(2 : New.Ω), natCast_mem (placeOver v_δ) 2⟩
      exact le_antisymm hle (not_lt.1 fun hlt ↦ h2_notMem ((h_over (2 : 𝓞 K)).1 (by
        simpa only [map_ofNat] using hlt)))
    have hr_sq_s : (s_art.val • r) ^ 2 = r ^ 2 := by
      rw [← smul_pow', show r ^ 2 = -algebraMap K New.Ω (δ_K : K) from by
        change algebraMap P.F New.Ω P.rF ^ 2 = -algebraMap P.F New.Ω ((δ_K : K) : P.F)
        rw [← map_pow, P.rF_sq, map_neg, hδK_coe]]
      rw [smul_neg, smul_algebraMap]
    have hq_pm : quadraticChar (ZMod P.d) ((c p_d).val : ZMod P.d) = 1 ∨
        quadraticChar (ZMod P.d) ((c p_d).val : ZMod P.d) = -1 := by
      have h2 : quadraticChar (ZMod P.d) ((c p_d).val : ZMod P.d) ^ 2 = 1 :=
        quadraticChar_sq_one (Units.ne_zero _)
      exact sq_eq_one_iff.1 h2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hr_sq_s with hsr | hsr
    · rw [hsr, div_self hr_ne] at h_final_lt
      constructor
      · intro _
        rcases hq_pm with h1 | hm1
        · exact h1
        · rw [hm1] at h_final_lt
          have h2 : (1 : New.Ω) - ((-1 : ℤ) : New.Ω) = 2 := by norm_num
          rw [h2, h2_val] at h_final_lt
          exact absurd h_final_lt (lt_irrefl _)
      · intro _; exact hsr
    · rw [hsr, neg_div, div_self hr_ne] at h_final_lt
      constructor
      · intro h_eq
        have h0 : r = 0 := by
          have : (2 : New.Ω) * r = 0 := by linear_combination hsr - h_eq
          exact (mul_eq_zero.1 this).resolve_left two_ne_zero
        exact absurd h0 hr_ne
      · intro h1
        rw [h1] at h_final_lt
        have h2 : (-1 : New.Ω) - ((1 : ℤ) : New.Ω) = -2 := by norm_num
        rw [h2, Valuation.map_neg, h2_val] at h_final_lt
        exact absurd h_final_lt (lt_irrefl _)
  -- Step 5: Apply `CMSplittingCharacters.exists_sign_eq_principalIdele_mul_adeleNorm`!
  obtain ⟨x_K, y_F, hx_sign, h_idele_eq⟩ :=
    exists_sign_eq_principalIdele_mul_adeleNorm (L := P.F) (χ := χ) (b := κ_K_inv) (s := s_sign)
      (h_artin_iff.trans hs_prod_iff.symm)
  -- Step 6: Map `κ_K_inv = principalIdele x_K * y_F.map (adeleNorm K P.F)` into `𝔸f P.F` and invert!
  let κ₀ : (Ô P.F)ˣ :=
    ⟨⟨finAdeleIncl ℚ P.F κ.val.val, (adeleMap_mem_Ô (algebraMap ℚ P.F)).2 κ.val.2⟩,
     ⟨finAdeleIncl ℚ P.F κ⁻¹.val.val, (adeleMap_mem_Ô (algebraMap ℚ P.F)).2 κ⁻¹.val.2⟩,
     Subtype.ext (by
       change finAdeleIncl ℚ P.F κ.val.val * finAdeleIncl ℚ P.F κ⁻¹.val.val = 1
       rw [← map_mul]
       have h1 : κ.val.val * κ⁻¹.val.val = 1 := congrArg (fun u : Ô ℚ ↦ u.val) κ.val_inv
       rw [h1, map_one]),
     Subtype.ext (by
       change finAdeleIncl ℚ P.F κ⁻¹.val.val * finAdeleIncl ℚ P.F κ.val.val = 1
       rw [← map_mul]
       have h1 : κ⁻¹.val.val * κ.val.val = 1 := congrArg (fun u : Ô ℚ ↦ u.val) κ.inv_val
       rw [h1, map_one])⟩
  let π₀ : P.Fˣ := x_K.map K.subtype.toMonoidHom
  let b₀ : (𝔸f P.F)ˣ := y_F⁻¹
  have h_fin_eq : b₀.val * star b₀.val = κ₀.val.val * algebraMap P.F (𝔸f P.F) π₀.val := by
    have h_map := congrArg (Units.map (finAdeleIncl K P.F).toMonoidHom) h_idele_eq
    rw [map_finAdeleIncl_principalIdele_mul_adeleNorm] at h_map
    have h_lhs : (Units.map (finAdeleIncl K P.F).toMonoidHom κ_K_inv).val = κ₀⁻¹.val.val := by
      change finAdeleIncl K P.F (finAdeleIncl ℚ K κ⁻¹.val.val) = finAdeleIncl ℚ P.F κ⁻¹.val.val
      rw [finAdeleIncl, finAdeleIncl, finAdeleIncl, adeleMap_adeleMap]
      rfl
    have h_val : κ₀⁻¹.val.val = algebraMap P.F (𝔸f P.F) π₀.val * (y_F.val * star y_F.val) := by
      have := congrArg Units.val h_map
      rw [h_lhs] at this
      simpa [principalIdele, π₀] using this
    have hκ_prod : κ₀.val.val * κ₀⁻¹.val.val = 1 := congrArg (fun u : Ô P.F ↦ u.val) κ₀.val_inv
    have hy_star : (b₀.val * star b₀.val) * (y_F.val * star y_F.val) = 1 := by
      have h1 : b₀.val * y_F.val = 1 := y_F.inv_mul
      have h2 : star b₀.val * star y_F.val = 1 := by
        rw [← star_mul, mul_comm, h1, star_one]
      calc (b₀.val * star b₀.val) * (y_F.val * star y_F.val)
          = (b₀.val * y_F.val) * (star b₀.val * star y_F.val) := by ring
        _ = 1 := by rw [h1, h2, mul_one]
    calc b₀.val * star b₀.val
        = (κ₀.val.val * κ₀⁻¹.val.val) * (b₀.val * star b₀.val) := by rw [hκ_prod, one_mul]
      _ = κ₀.val.val * algebraMap P.F (𝔸f P.F) π₀.val *
            ((b₀.val * star b₀.val) * (y_F.val * star y_F.val)) := by rw [h_val]; ring
      _ = κ₀.val.val * algebraMap P.F (𝔸f P.F) π₀.val := by rw [hy_star, mul_one]
  have h_pos_F (φF : P.F →+* ℂ) (hφF : 0 < (φF P.rF).im) :
      0 < (σ₁ (φF (π₀.val⁻¹ * P.j₀))).im := by
    let w_F : InfinitePlace P.F := e_F (InfinitePlace.mk φF)
    have hφ_eq : φF = Φ (e_F.symm w_F) := by
      rw [e_F.symm_apply_apply]
      exact hΦF_eq _ φF rfl hφF
    rw [hφ_eq]
    have h_val_x : σ₁ (Φ (e_F.symm w_F) π₀.val⁻¹) = (Φ w_F (x_K.val : P.F))⁻¹ := by
      rw [map_inv₀, map_inv₀]
      congr 1
      change σ₁ (Φ (e_F.symm w_F) (x_K.val : P.F)) = Φ w_F (x_K.val : P.F)
      have hmk : InfinitePlace.mk ((σ₁ : ℂ →+* ℂ).comp (Φ (e_F.symm w_F))) = w_F :=
        e_F.apply_symm_apply w_F
      rcases mk_eq_iff.1 (hmk.trans (mk_Φ w_F).symm) with h_eq | h_conj
      · exact RingHom.congr_fun h_eq (x_K.val : P.F)
      · have h1 := RingHom.congr_fun h_conj (x_K.val : P.F)
        have h2 : star (star (σ₁ (Φ (e_F.symm w_F) (x_K.val : P.F)))) =
            star (Φ w_F (x_K.val : P.F)) := congrArg star h1
        rw [star_star] at h2
        have h_real : star (Φ w_F (x_K.val : P.F)) = Φ w_F (x_K.val : P.F) := by
          rw [← map_star_complex, mem_maximalRealSubfield_iff_star_eq.1 x_K.val.2]
        exact h2.trans h_real
    have h_val_j : σ₁ (Φ (e_F.symm w_F) P.j₀) = (s_sign w_F : ℂ) * Φ w_F P.j₀ := by
      rw [Parameters.j₀, map_neg, map_inv₀, map_neg, map_inv₀, map_neg, map_inv₀,
        hs_mul w_F, mul_inv, mul_neg]
      have hs_inv : ((s_sign w_F : ℂ))⁻¹ = (s_sign w_F : ℂ) := by
        rcases Int.units_eq_one_or (s_sign w_F) with h1 | h1 <;> simp [h1]
      rw [hs_inv]
    rw [map_mul, map_mul, h_val_x, h_val_j]
    have h_pos_real : (0 : ℝ) < ((s_sign w_F : ℂ) * (Φ w_F (x_K.val : P.F))⁻¹).re ∧
        ((s_sign w_F : ℂ) * (Φ w_F (x_K.val : P.F))⁻¹).im = 0 := by
      have hx_s := hx_sign (Φ w_F)
      rw [mk_Φ] at hx_s
      have h_im0 : (Φ w_F (x_K.val : P.F)).im = 0 := by
        have h_real : star (Φ w_F (x_K.val : P.F)) = Φ w_F (x_K.val : P.F) := by
          rw [← map_star_complex, mem_maximalRealSubfield_iff_star_eq.1 x_K.val.2]
        have := congrArg Complex.im h_real
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith
      have hx_re : Φ w_F (x_K.val : P.F) = ((Φ w_F (x_K.val : P.F)).re : ℂ) := by
        apply Complex.ext <;> simp [h_im0]
      have h_s_re : ((s_sign w_F : ℂ) * Φ w_F (x_K.val : P.F)) =
          ((((s_sign w_F : ℤ) : ℝ) * (Φ w_F (x_K.val : P.F)).re : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_intCast, ← hx_re]
      have h_pos_mul : (0 : ℝ) < ((s_sign w_F : ℤ) : ℝ) * (Φ w_F (x_K.val : P.F)).re := by
        rw [h_s_re] at hx_s
        exact Complex.zero_lt_real.1 hx_s
      have h_s_inv_re : ((s_sign w_F : ℂ) * (Φ w_F (x_K.val : P.F))⁻¹) =
          ((((s_sign w_F : ℤ) : ℝ) * ((Φ w_F (x_K.val : P.F)).re)⁻¹ : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_inv, ← hx_re]
      rw [h_s_inv_re, Complex.ofReal_re, Complex.ofReal_im]
      refine ⟨?_, rfl⟩
      have h_sq_pos : (0 : ℝ) < (Φ w_F (x_K.val : P.F)).re ^ 2 := by
        have hne : (Φ w_F (x_K.val : P.F)).re ≠ 0 := by
          intro h0; rw [h0, mul_zero] at h_pos_mul; exact lt_irrefl 0 h_pos_mul
        exact sq_pos_of_ne_zero hne
      have h_eq_div : ((s_sign w_F : ℤ) : ℝ) * ((Φ w_F (x_K.val : P.F)).re)⁻¹ =
          (((s_sign w_F : ℤ) : ℝ) * (Φ w_F (x_K.val : P.F)).re) / (Φ w_F (x_K.val : P.F)).re ^ 2 := by
        field_simp
      rw [h_eq_div]
      exact div_pos h_pos_mul h_sq_pos
    have hj_im : 0 < (Φ w_F P.j₀).im := by
      have h_jF : Φ w_F P.j₀ = -(Φ w_F P.rF)⁻¹ := by simp [Parameters.j₀]
      rw [h_jF, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      exact div_pos (hΦF_pos w_F) (Complex.normSq_pos.2 ((map_ne_zero _).2 P.rF_ne_zero))
    have h_mul_eq : (Φ w_F (x_K.val : P.F))⁻¹ * ((s_sign w_F : ℂ) * Φ w_F P.j₀) =
        ((s_sign w_F : ℂ) * (Φ w_F (x_K.val : P.F))⁻¹) * Φ w_F P.j₀ := by ring
    rw [h_mul_eq, Complex.mul_im, h_pos_real.2, zero_mul, add_zero]
    exact mul_pos h_pos_real.1 hj_im
  refine ⟨π₀, b₀, κ₀, fun z ↦ hψ_all P.F z, h_fin_eq, h_pos_F, fun s ↦ ?_, fun s w ↦ ?_⟩
  · -- Stage-`s` lift `(b_geom, κ_s)` via `finAdeleIncl P.F (P.E s)`.
    let b_geom : (𝔸f (P.E s))ˣ := b₀.map (finAdeleIncl P.F (P.E s)).toMonoidHom
    let κ_s : (Ô (P.E s))ˣ :=
      ⟨⟨finAdeleIncl ℚ (P.E s) κ.val.val, (adeleMap_mem_Ô (algebraMap ℚ (P.E s))).2 κ.val.2⟩,
       ⟨finAdeleIncl ℚ (P.E s) κ⁻¹.val.val, (adeleMap_mem_Ô (algebraMap ℚ (P.E s))).2 κ⁻¹.val.2⟩,
       Subtype.ext (by
         change finAdeleIncl ℚ (P.E s) κ.val.val * finAdeleIncl ℚ (P.E s) κ⁻¹.val.val = 1
         rw [← map_mul]
         have h1 : κ.val.val * κ⁻¹.val.val = 1 := congrArg (fun u : Ô ℚ ↦ u.val) κ.val_inv
         rw [h1, map_one]),
       Subtype.ext (by
         change finAdeleIncl ℚ (P.E s) κ⁻¹.val.val * finAdeleIncl ℚ (P.E s) κ.val.val = 1
         rw [← map_mul]
         have h1 : κ⁻¹.val.val * κ.val.val = 1 := congrArg (fun u : Ô ℚ ↦ u.val) κ.inv_val
         rw [h1, map_one])⟩
    refine ⟨b_geom, κ_s, fun z ↦ hψ_all (P.E s) z, ?_⟩
    have h_map := congrArg (finAdeleIncl P.F (P.E s)) h_fin_eq
    have h_comp : finAdeleIncl P.F (P.E s) κ₀.val.val = κ_s.val.val := by
      change finAdeleIncl P.F (P.E s) (finAdeleIncl ℚ P.F κ.val.val) =
        finAdeleIncl ℚ (P.E s) κ.val.val
      rw [finAdeleIncl, finAdeleIncl, finAdeleIncl, adeleMap_adeleMap]
      rfl
    change finAdeleIncl P.F (P.E s) b₀.val * star (finAdeleIncl P.F (P.E s) b₀.val) =
      κ_s.val.val * algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π₀.val)
    simpa only [map_mul, finAdeleIncl, adeleMap_star, h_comp, adeleMap_algebraMap] using h_map
  · -- Positivity at stage `s` follows in one line from `h_pos_F`.
    let u : InfinitePlace (P.E s) := (placeEquivOfRingEquiv (P.E s) σ₁).symm w
    change 0 < (σ₁ (Φ u ((algebraMap P.F (P.E s) π₀.val)⁻¹ * algebraMap P.F (P.E s) P.j₀))).im
    have h_eq : ((algebraMap P.F (P.E s) π₀.val)⁻¹ * algebraMap P.F (P.E s) P.j₀) =
        algebraMap P.F (P.E s) (π₀.val⁻¹ * P.j₀) := by rw [map_mul, map_inv₀]
    rw [h_eq]
    exact h_pos_F ((Φ u).comp (algebraMap P.F (P.E s))) (P.phi_rE_im_pos s u)

/-- **Unconditional base-field norm-and-positivity reciprocity on `P.F` for any rational cyclotomic
unit `κ_rat : (Ô ℚ)ˣ` realizing `σ₁ ∘ ψf P.F = ψf P.F ∘ (finAdeleIncl ℚ P.F κ_rat * ·)`** (such as
`ERH.IntrinsicWeil.cyclotomicUnit σ₁`). Directly discharges all base-field reciprocity hypotheses in
`ERH.IntrinsicWeil.exists_explicit_stageUniform_actualClass_weilData_conjBy_of_baseField`,
`ConjugateDatum.exists_actualClass_twoWeilData_join`,
`ConjugateDatum.hasOneSidedConjugateDatumAt_of_actualClass`, and
`ConjugateDatum.hasOneSidedConjugateDatum_of_actualClass_and_yuanZhang`. -/
theorem exists_actualClass_base_reciprocity_of_cyclotomic
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (σ₁ : ℂ ≃+* ℂ) (κ_rat : (Ô ℚ)ˣ)
    (hκ : ∀ z : 𝔸f P.F, σ₁ (ψf P.F z) = ψf P.F (finAdeleIncl ℚ P.F κ_rat.val.val * z)) :
    ∃ (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ),
      b₀.val * star b₀.val =
        finAdeleIncl ℚ P.F κ_rat.val.val * algebraMap P.F (𝔸f P.F) π₀.val ∧
      ∀ φF : P.F →+* ℂ, 0 < (φF P.rF).im → 0 < (σ₁ (φF (π₀.val⁻¹ * P.j₀))).im := by
  obtain ⟨π₀, b₀, κ₀, hψ₀, hnorm, hpos, -, -⟩ := exists_actualClass_base_transport P σ₁
  have hκ_eq : κ₀.val.val = finAdeleIncl ℚ P.F κ_rat.val.val := by
    refine eq_of_forall_ψf_mul_eq fun t ↦ ?_
    have h1 : (ψf P.F (κ₀.val.val * t) : ℂ) = (ψf P.F (finAdeleIncl ℚ P.F κ_rat.val.val * t) : ℂ) :=
      (hψ₀ t).symm.trans (hκ t)
    rw [mul_comm t κ₀.val.val, mul_comm t (finAdeleIncl ℚ P.F κ_rat.val.val)]
    exact Subtype.ext h1
  rw [hκ_eq] at hnorm
  exact ⟨π₀, b₀, hnorm, hpos⟩

end UnconditionalActualClassBase

/-! ## §9. Complex-Conjugate CM-Type Symmetry & Rational-Translate Vacuum Descent -/

section RatTranslateDescent

/-- The complex-conjugated automorphism `σ' = starRingAut * σ * starRingAut` induces the EXACT
SAME `PlaceEmbedding` as `σ` on any CM field `E`, allowing a single-target actual-class supplier
at `(σ, W)` to generate BOTH targets `(W₁, t₁, F₁)` and `(W₂, t₂, F₂)` by symmetry. -/
lemma conjBy_toPlaceEmbedding_star_conj (E : Type*) [Field E] [cE : CMType E] (σ : ℂ ≃+* ℂ) :
    (cE.conjBy (starRingAut * σ * starRingAut)).toPlaceEmbedding = (cE.conjBy σ).toPlaceEmbedding := by
  have he : placeEquivOfRingEquiv E (starRingAut * σ * starRingAut) = placeEquivOfRingEquiv E σ :=
    placeEquivOfRingEquiv_star_conj E (fun _ ↦ rfl)
  have hΦ : (cE.conjBy (starRingAut * σ * starRingAut)).toPlaceEmbedding.Φ =
      (cE.conjBy σ).toPlaceEmbedding.Φ := by
    funext w
    ext x
    obtain ⟨v, rfl⟩ := (placeEquivOfRingEquiv E σ).surjective w
    have hL : (cE.conjBy (starRingAut * σ * starRingAut)).toPlaceEmbedding.Φ
        (placeEquivOfRingEquiv E σ v) x =
        (starRingAut * σ * starRingAut : ℂ ≃+* ℂ) (Φ v x) := by
      rw [← he]
      exact (cE.conjBy_Phi (starRingAut * σ * starRingAut) v x).symm
    have hR : (cE.conjBy σ).toPlaceEmbedding.Φ (placeEquivOfRingEquiv E σ v) x =
        (starRingAut * σ * starRingAut : ℂ ≃+* ℂ) (Φ v x) :=
      (cE.conjBy_Phi_star_conj σ v x).symm
    exact hL.trans hR.symm
  let pe₁ := (cE.conjBy (starRingAut * σ * starRingAut)).toPlaceEmbedding
  let pe₂ := (cE.conjBy σ).toPlaceEmbedding
  change pe₁ = pe₂
  change pe₁.Φ = pe₂.Φ at hΦ
  rcases pe₁ with ⟨Φ₁, m₁⟩
  rcases pe₂ with ⟨Φ₂, m₂⟩
  dsimp only at hΦ
  subst hΦ
  rfl

/-- Translation of the standard vacuum by `y + u` with `u ∈ stdLattice E n` differs from
translation by `y` only by the explicit root-of-unity phase
`(selfDualAddChar E (half * star u ⬝ᵥ y))⁻¹ * (semichar u)⁻¹`. -/
lemma rho_finVec_add_stdLattice_vacElem {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] (V : Space E n 1) (y u : n → 𝔸f E) (hu : u ∈ stdLattice E n) :
    V.ϱ (finVec (y + u)) V.vacElem =
      ((stdLattice.selfDualAddChar E (stdLattice.half * star u ⬝ᵥ y) : ℂ)⁻¹ *
        (stdLattice.semichar u)⁻¹) • V.ϱ (finVec y) V.vacElem := by
  have h_vac : V.ϱ (finVec u) V.vacElem = (stdLattice.semichar u)⁻¹ • V.vacElem := by
    have h_fix : stdLattice.semichar u • V.ϱ (finVec u) V.vacElem = V.vacElem :=
      V.finHeisenbergOp_vacElem hu
    calc V.ϱ (finVec u) V.vacElem
        = ((stdLattice.semichar u)⁻¹ * stdLattice.semichar u) • V.ϱ (finVec u) V.vacElem := by
            rw [inv_mul_cancel₀ (Space.semichar_ne_zero u), one_smul]
      _ = (stdLattice.semichar u)⁻¹ • V.vacElem := by rw [mul_smul, h_fix]
  have h_mul := V.rho_finVec_rho_finVec y u V.vacElem
  rw [h_vac, map_smul] at h_mul
  have h_ne : (stdLattice.selfDualAddChar E (stdLattice.half * star u ⬝ᵥ y) : ℂ) ≠ 0 :=
    Circle.coe_ne_zero _
  calc V.ϱ (finVec (y + u)) V.vacElem
      = ((stdLattice.selfDualAddChar E (stdLattice.half * star u ⬝ᵥ y) : ℂ)⁻¹ *
          (stdLattice.selfDualAddChar E (stdLattice.half * star u ⬝ᵥ y) : ℂ)) •
            V.ϱ (finVec (y + u)) V.vacElem := by
          rw [inv_mul_cancel₀ h_ne, one_smul]
    _ = (stdLattice.selfDualAddChar E (stdLattice.half * star u ⬝ᵥ y) : ℂ)⁻¹ •
          ((stdLattice.semichar u)⁻¹ • V.ϱ (finVec y) V.vacElem) := by
          rw [mul_smul, ← h_mul]
    _ = ((stdLattice.selfDualAddChar E (stdLattice.half * star u ⬝ᵥ y) : ℂ)⁻¹ *
          (stdLattice.semichar u)⁻¹) • V.ϱ (finVec y) V.vacElem := by
          rw [smul_smul]

/-- **Coset phase reduction onto a rational torsion point `γ'`:** whenever `x - finiteImage γ' ∈ Ôⁿ`,
`V'.ϱ (finVec x) V'.vacElem` is an explicit root-of-unity multiple of
`V'.ϱ (finVec (finiteImage γ')) V'.vacElem`, whose entire theta function is
`ratShift (-γ') (entireTheta V'.vacElem)`. -/
lemma rho_finVec_eq_phase_smul_finiteImage {E' n : Type} [Field E'] [CMType E'] [WeilData E']
    [Fintype n] [DecidableEq n] (V' : Space E' n 1) [V'.IsStd]
    (x : n → 𝔸f E') (γ' : n → E') (hu : x - finiteImage γ' ∈ stdLattice E' n) :
    let u' : n → 𝔸f E' := x - finiteImage γ'
    let ζ : ℂ := (stdLattice.selfDualAddChar E' (stdLattice.half * star u' ⬝ᵥ finiteImage γ') : ℂ)⁻¹ *
      (stdLattice.semichar u')⁻¹
    V'.ϱ (finVec x) V'.vacElem = ζ • V'.ϱ (finVec (finiteImage γ')) V'.vacElem ∧
    V'.entireTheta (V'.ϱ (finVec x) V'.vacElem) = ζ • ratShift (-γ') (V'.entireTheta V'.vacElem) := by
  intro u' ζ
  have hx : x = finiteImage γ' + u' := (add_sub_cancel _ _).symm
  have h1 : V'.ϱ (finVec x) V'.vacElem = ζ • V'.ϱ (finVec (finiteImage γ')) V'.vacElem := by
    rw [hx]
    exact rho_finVec_add_stdLattice_vacElem V' (finiteImage γ') u' hu
  refine ⟨h1, ?_⟩
  rw [h1, ← V'.entireThetaHom_apply, map_smul, V'.entireThetaHom_apply, V'.entireTheta_rho]

/-- **Strong-approximation reduction from all adelic translates `x : n → 𝔸f E` to rational
translates `finiteImage γ` (`γ : n → E`) for a scalar multiple `c • V'.vacElem`:**
eliminates both the adelic quantifier `∀ x : n → 𝔸f E` and the finite-part vector witness `F'`. -/
theorem isJetConjugateToPi_finVec_of_finiteImage {E E' n : Type} [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] [WeilData E'] [Fintype n] [DecidableEq n]
    (V : Space E n 1) (V' : Space E' n 1)
    {σ : ℂ ≃+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {s₀ : InfinitePlace E → ℂ} {t : InfinitePlace E' → ℂ}
    {β : 𝔸f E →+ 𝔸f E'}
    (hβ_mem : ∀ {u : n → 𝔸f E}, u ∈ stdLattice E n → β ∘ u ∈ stdLattice E' n)
    (h_semi : ∀ {u : n → 𝔸f E}, u ∈ stdLattice E n →
      σ (stdLattice.semichar u) = stdLattice.semichar (β ∘ u))
    (h_cocycle : ∀ x y : n → 𝔸f E,
      σ (stdLattice.selfDualAddChar E (stdLattice.half * star y ⬝ᵥ x)) =
        stdLattice.selfDualAddChar E' (stdLattice.half * star (β ∘ y) ⬝ᵥ (β ∘ x)))
    {c : ℂ}
    (hJ_rat : ∀ γ : n → E, Space.IsJetConjugateToPi (σ : ℂ →+* ℂ) e s₀ t
      (V.ϱ (finVec (finiteImage γ)) V.vacElem)
      (V'.ϱ (finVec (β ∘ finiteImage γ)) (c • V'.vacElem))) :
    ∀ x : n → 𝔸f E, Space.IsJetConjugateToPi (σ : ℂ →+* ℂ) e s₀ t
      (V.ϱ (finVec x) V.vacElem)
      (V'.ϱ (finVec (β ∘ x)) (c • V'.vacElem)) := by
  intro x
  have h_open : IsOpen {y : n → 𝔸f E | x - y ∈ stdLattice E n} :=
    stdLattice.isOpen_stdLattice.preimage (continuous_const.sub continuous_id)
  obtain ⟨γ, hu⟩ : ∃ γ : n → E, x - finiteImage γ ∈ stdLattice E n :=
    denseRange_finiteImage.exists_mem_open h_open ⟨x, by simp⟩
  let u : n → 𝔸f E := x - finiteImage γ
  have hx : x = finiteImage γ + u := (add_sub_cancel _ _).symm
  have hβx : β ∘ x = β ∘ finiteImage γ + β ∘ u := funext fun i ↦ by
    change β (x i) = β (finiteImage γ i) + β (u i)
    rw [← map_add, ← Pi.add_apply, ← hx]
  have hL : V.ϱ (finVec x) V.vacElem =
      ((stdLattice.selfDualAddChar E (stdLattice.half * star u ⬝ᵥ finiteImage γ) : ℂ)⁻¹ *
        (stdLattice.semichar u)⁻¹) • V.ϱ (finVec (finiteImage γ)) V.vacElem := by
    rw [hx]
    exact rho_finVec_add_stdLattice_vacElem V (finiteImage γ) u hu
  have hR : V'.ϱ (finVec (β ∘ x)) (c • V'.vacElem) =
      ((stdLattice.selfDualAddChar E' (stdLattice.half * star (β ∘ u) ⬝ᵥ (β ∘ finiteImage γ)) : ℂ)⁻¹ *
        (stdLattice.semichar (β ∘ u))⁻¹) • V'.ϱ (finVec (β ∘ finiteImage γ)) (c • V'.vacElem) := by
    rw [map_smul, map_smul, hβx, rho_finVec_add_stdLattice_vacElem V' (β ∘ finiteImage γ) (β ∘ u)
      (hβ_mem hu), smul_comm]
  have h_phase :
      σ ((stdLattice.selfDualAddChar E (stdLattice.half * star u ⬝ᵥ finiteImage γ) : ℂ)⁻¹ *
          (stdLattice.semichar u)⁻¹) =
        (stdLattice.selfDualAddChar E'
          (stdLattice.half * star (β ∘ u) ⬝ᵥ (β ∘ finiteImage γ)) : ℂ)⁻¹ *
          (stdLattice.semichar (β ∘ u))⁻¹ := by
    rw [map_mul, map_inv₀, map_inv₀, h_cocycle (finiteImage γ) u, h_semi hu]
  have hrat := hJ_rat γ
  dsimp only [Space.IsJetConjugateToPi] at hrat ⊢
  rw [hL, hR, LinearMap.map_smul, LinearMap.map_smul, smul_eq_C_mul, smul_eq_C_mul,
    map_mul (MvPowerSeries.map _), map_mul (MvPowerSeries.rename _),
    MvPowerSeries.map_C, MvPowerSeries.rename_C, hrat]
  congr 1
  exact congrArg MvPowerSeries.C h_phase

end RatTranslateDescent

/-! ## §10. Zero-Order-to-All-Orders Formal Jet Conjugation from Cubical & Rosati Identities -/

section CubicalRosatiJetConjugation

open MvPowerSeries

/-- For any `r : MvPowerSeries X ℂ` with no terms of degree `< d` (`d ≥ 1`), the degree-`d`
coefficient of `(1 + r) ^ m` is `m * coeff α r`. -/
private lemma coeff_one_add_pow_of_lt_degree_zero {X : Type*} (r : MvPowerSeries X ℂ)
    (d : ℕ) (hd : 0 < d) (hr : ∀ β : X →₀ ℕ, β.degree < d → MvPowerSeries.coeff β r = 0)
    (m : ℕ) (α : X →₀ ℕ) (hα : α.degree = d) :
    MvPowerSeries.coeff α ((1 + r) ^ m) = (m : ℂ) * MvPowerSeries.coeff α r := by
  classical
  have hmul_zero (s : MvPowerSeries X ℂ) (hs : ∀ β : X →₀ ℕ, β.degree < d → MvPowerSeries.coeff β s = 0)
      (γ : X →₀ ℕ) (hγ : γ.degree ≤ d) :
      MvPowerSeries.coeff γ (r * s) = 0 := by
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hsum : pq.1 + pq.2 = γ := Finset.HasAntidiagonal.mem_antidiagonal.1 hpq
    have hdeg : pq.1.degree + pq.2.degree = γ.degree := by
      rw [← hsum, map_add]
    by_cases h1 : pq.1.degree < d
    · rw [hr pq.1 h1, zero_mul]
    · have h2 : pq.2.degree < d := by omega
      rw [hs pq.2 h2, mul_zero]
  induction m with
  | zero =>
    have hα0 : α ≠ 0 := fun h0 ↦ by simp [h0] at hα; omega
    simp [MvPowerSeries.coeff_one, hα0]
  | succ m ih =>
    rw [pow_succ, mul_add, mul_one, map_add, ih]
    have hpow_sub : ∀ β : X →₀ ℕ, β.degree < d → MvPowerSeries.coeff β ((1 + r) ^ m - 1) = 0 := by
      intro β hβ
      have h_ind : ∀ k : ℕ, ∀ γ : X →₀ ℕ, γ.degree < d →
          MvPowerSeries.coeff γ ((1 + r) ^ k) = if γ = 0 then 1 else 0 := by
        intro k
        induction k with
        | zero => intro γ _; simp [MvPowerSeries.coeff_one]
        | succ k ihk =>
          intro γ hγ
          rw [pow_succ, mul_add, mul_one, map_add, ihk γ hγ]
          have hmul : MvPowerSeries.coeff γ ((1 + r) ^ k * r) = 0 := by
            rw [MvPowerSeries.coeff_mul]
            refine Finset.sum_eq_zero fun pq hpq ↦ ?_
            have hsum : pq.1 + pq.2 = γ := Finset.HasAntidiagonal.mem_antidiagonal.1 hpq
            have hdeg : pq.1.degree + pq.2.degree = γ.degree := by rw [← hsum, map_add]
            rw [hr pq.2 (by omega), mul_zero]
          rw [hmul, add_zero]
      rw [map_sub, h_ind m β hβ, MvPowerSeries.coeff_one]
      by_cases hβ0 : β = 0 <;> simp [hβ0]
    have h_split : (1 + r) ^ m * r = r + r * ((1 + r) ^ m - 1) := by ring
    rw [h_split, map_add, hmul_zero _ hpow_sub α hα.le, add_zero]
    push_cast
    ring

/-- **Uniqueness of `m`-th roots of `1` in `MvPowerSeries X ℂ` with constant term `1` (`m ≠ 0`):**
if `constantCoeff q = 1` and `q ^ m = 1`, then `q = 1`. -/
theorem mvPowerSeries_eq_one_of_pow_eq_one {X : Type*} {q : MvPowerSeries X ℂ}
    (hq0 : MvPowerSeries.constantCoeff q = 1) {m : ℕ} (hm : m ≠ 0) (hqm : q ^ m = 1) :
    q = 1 := by
  classical
  let r : MvPowerSeries X ℂ := q - 1
  have hr_eq : q = 1 + r := by ring
  have hr_zero : ∀ d : ℕ, ∀ α : X →₀ ℕ, α.degree = d → MvPowerSeries.coeff α r = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro α hα
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · have hα0 : α = 0 := (Finsupp.degree_eq_zero_iff α).1 hα
        subst hα0
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff]
        simp [r, hq0]
      · have hlt : ∀ β : X →₀ ℕ, β.degree < d → MvPowerSeries.coeff β r = 0 :=
          fun β hβ ↦ ih β.degree hβ β rfl
        have h1 : MvPowerSeries.coeff α ((1 + r) ^ m) = 0 := by
          rw [← hr_eq, hqm, MvPowerSeries.coeff_one]
          have hα0 : α ≠ 0 := fun h0 ↦ by simp [h0] at hα; omega
          simp [hα0]
        rw [coeff_one_add_pow_of_lt_degree_zero r d hd hlt m α hα] at h1
        exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 hm)
  ext α
  have := hr_zero α.degree α rfl
  simp only [r, map_sub, sub_eq_zero] at this
  exact this

/-- **Uniqueness of cubical degree-`2` normalized power series in characteristic zero:**
if `constantCoeff q = 1`, `q ^ 4 = MvPowerSeries.rescale (fun _ ↦ 2) q`, and every second partial
derivative of `q` vanishes at `0`, then `q = 1`. -/
theorem mvPowerSeries_eq_one_of_pow_four_eq_rescale_two {X : Type*} {q : MvPowerSeries X ℂ}
    (hq0 : MvPowerSeries.constantCoeff q = 1)
    (h_cub : q ^ 4 = MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) q)
    (h_hess : ∀ i j : X, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (MvPowerSeries.pderiv i q)) = 0) :
    q = 1 := by
  classical
  let r : MvPowerSeries X ℂ := q - 1
  have hr_eq : q = 1 + r := by ring
  have hr_zero : ∀ d : ℕ, ∀ α : X →₀ ℕ, α.degree = d → MvPowerSeries.coeff α r = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro α hα
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · have hα0 : α = 0 := (Finsupp.degree_eq_zero_iff α).1 hα
        subst hα0
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff]
        simp [r, hq0]
      · by_cases hd2 : d = 2
        · subst hd2
          -- Every degree-2 multi-index has the form `single i 1 + single j 1`.
          have h_ne0 : α ≠ 0 := fun h0 ↦ by simp [h0] at hα
          obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 h_ne0
          simp only [Finsupp.zero_apply] at hi
          let β : X →₀ ℕ := α - Finsupp.single i 1
          have hα_i : α = β + Finsupp.single i 1 := by
            ext k
            by_cases hk : k = i
            · subst hk; simp only [β, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
            · simp [β, hk]
          have hβ_deg : β.degree = 1 := by
            have := congrArg Finsupp.degree hα_i
            rw [map_add, Finsupp.degree_single] at this
            omega
          have hβ_ne0 : β ≠ 0 := fun h0 ↦ by simp [h0] at hβ_deg
          obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hβ_ne0
          simp only [Finsupp.zero_apply] at hj
          have hβ_eq : β = Finsupp.single j 1 := by
            have hle : Finsupp.single j 1 ≤ β := by
              intro k
              by_cases hk : k = j
              · subst hk; simp only [Finsupp.single_eq_same]; omega
              · simp [hk]
            have hdeg_sub : (β - Finsupp.single j 1).degree = 0 := by
              have hadd : (β - Finsupp.single j 1) + Finsupp.single j 1 = β := tsub_add_cancel_of_le hle
              have := congrArg Finsupp.degree hadd
              rw [map_add, Finsupp.degree_single, hβ_deg] at this
              omega
            have hsub0 : β - Finsupp.single j 1 = 0 := (Finsupp.degree_eq_zero_iff _).1 hdeg_sub
            have := tsub_add_cancel_of_le hle
            rw [hsub0, zero_add] at this
            exact this.symm
          have hα_eq : α = Finsupp.single j 1 + Finsupp.single i 1 := hβ_eq ▸ hα_i
          have hpd := h_hess i j
          rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_pderiv,
            MvPowerSeries.coeff_pderiv, zero_add, ← hα_eq] at hpd
          have h_nz1 : (((0 : X →₀ ℕ) j : ℂ) + 1) ≠ 0 := by simp
          have h_nz2 : (((Finsupp.single j 1 : X →₀ ℕ) i : ℂ) + 1) ≠ 0 := by
            exact_mod_cast Nat.succ_ne_zero ((Finsupp.single j 1 : X →₀ ℕ) i)
          have hqα : MvPowerSeries.coeff α q = 0 := by
            have h1 := (mul_eq_zero.1 hpd).resolve_right h_nz1
            exact (mul_eq_zero.1 h1).resolve_right h_nz2
          have h1α : MvPowerSeries.coeff α (1 : MvPowerSeries X ℂ) = 0 := by
            rw [MvPowerSeries.coeff_one]; simp [h_ne0]
          simp [r, hqα, h1α]
        · have hlt : ∀ β : X →₀ ℕ, β.degree < d → MvPowerSeries.coeff β r = 0 :=
            fun β hβ ↦ ih β.degree hβ β rfl
          have hα0 : α ≠ 0 := fun h0 ↦ by simp [h0] at hα; omega
          have hL : MvPowerSeries.coeff α (q ^ 4) = 4 * MvPowerSeries.coeff α r := by
            rw [hr_eq]
            simpa using coeff_one_add_pow_of_lt_degree_zero r d hd hlt 4 α hα
          have hR : MvPowerSeries.coeff α (MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) q) =
              (2 : ℂ) ^ d * MvPowerSeries.coeff α r := by
            rw [MvPowerSeries.coeff_rescale]
            have hprod : α.prod (fun (_ : X) (k : ℕ) ↦ (2 : ℂ) ^ k) = (2 : ℂ) ^ d := by
              rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
              exact congrArg ((2 : ℂ) ^ ·) hα
            have hqα : MvPowerSeries.coeff α q = MvPowerSeries.coeff α r := by
              simp [r, MvPowerSeries.coeff_one, hα0]
            rw [hprod, hqα]
          have heq : (4 - (2 : ℂ) ^ d) * MvPowerSeries.coeff α r = 0 := by
            have hc := congrArg (MvPowerSeries.coeff α) h_cub
            rw [hL, hR] at hc
            linear_combination hc
          have h4_ne : (4 : ℂ) - (2 : ℂ) ^ d ≠ 0 := by
            intro h0
            have hN : (2 ^ d : ℕ) = 4 := by
              have hC : ((2 ^ d : ℕ) : ℂ) = ((4 : ℕ) : ℂ) := by
                push_cast; linear_combination -h0
              exact Nat.cast_injective hC
            have : d = 2 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt2 | hgt2
              · interval_cases d
                norm_num at hN
              · have : 2 ^ 3 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hgt2
                omega
            exact hd2 this
          exact (mul_eq_zero.1 heq).resolve_left h4_ne
  ext α
  have := hr_zero α.degree α rfl
  simp only [r, map_sub, sub_eq_zero] at this
  exact this

/-- Logarithmic Hessian `∂_j (f⁻¹ * ∂_i f)` of a unit `f : (MvPowerSeries X ℂ)ˣ`. -/
def logHessian {X : Type*} (f : (MvPowerSeries X ℂ)ˣ) (i j : X) : MvPowerSeries X ℂ :=
  MvPowerSeries.pderiv j ((f⁻¹ : (MvPowerSeries X ℂ)ˣ).val * MvPowerSeries.pderiv i f.val)

private lemma logHessian_mul {X : Type*} (f g : (MvPowerSeries X ℂ)ˣ) (i j : X) :
    logHessian (f * g) i j = logHessian f i j + logHessian g i j := by
  have hgrad : ((f * g)⁻¹ : (MvPowerSeries X ℂ)ˣ).val * MvPowerSeries.pderiv i (f * g).val =
      (f⁻¹ : (MvPowerSeries X ℂ)ˣ).val * MvPowerSeries.pderiv i f.val +
        (g⁻¹ : (MvPowerSeries X ℂ)ˣ).val * MvPowerSeries.pderiv i g.val := by
    have h1 : (f * g).val = f.val * g.val := rfl
    have h2 : ((f * g)⁻¹ : (MvPowerSeries X ℂ)ˣ).val = g⁻¹.val * f⁻¹.val := rfl
    rw [h1, h2, Derivation.leibniz, mul_add]
    have hf : f⁻¹.val * f.val = 1 := f.inv_val
    have hg : g⁻¹.val * g.val = 1 := g.inv_val
    calc g⁻¹.val * f⁻¹.val * (f.val • MvPowerSeries.pderiv i g.val) +
          g⁻¹.val * f⁻¹.val * (g.val • MvPowerSeries.pderiv i f.val)
        = (f⁻¹.val * f.val) * (g⁻¹.val * MvPowerSeries.pderiv i g.val) +
            (g⁻¹.val * g.val) * (f⁻¹.val * MvPowerSeries.pderiv i f.val) := by
            simp only [smul_eq_mul]; ring
      _ = f⁻¹.val * MvPowerSeries.pderiv i f.val + g⁻¹.val * MvPowerSeries.pderiv i g.val := by
            rw [hf, hg, one_mul, one_mul, add_comm]
  simp only [logHessian, hgrad, map_add]

private lemma logHessian_div {X : Type*} (f g : (MvPowerSeries X ℂ)ˣ) (i j : X) :
    logHessian (f / g) i j = logHessian f i j - logHessian g i j := by
  have h := logHessian_mul (f / g) g i j
  rw [div_mul_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- Diagonal pullback `pullDiag a : MvPowerSeries X ℂ →ₐ[ℂ] MvPowerSeries (Fin 2 × X) ℂ`
sending `X_x ↦ a 0 x • X_(0, x) + a 1 x • X_(1, x)`. -/
def pullDiag {X : Type*} [Fintype X] (a : Fin 2 → X → ℂ) :
    MvPowerSeries X ℂ →ₐ[ℂ] MvPowerSeries (Fin 2 × X) ℂ :=
  MvPowerSeries.substAlgHom (a := fun x ↦ ∑ t : Fin 2, a t x • MvPowerSeries.X (t, x))
    (MvPowerSeries.hasSubst_of_constantCoeff_zero (by simp))

/-- The Rosati comparison quotient `poincare f a 1 / poincare f 1 b` on `Fin 2 × X`. -/
def rosatiRatio {X : Type*} [Fintype X] (f : (MvPowerSeries X ℂ)ˣ) (a b : X → ℂ) :
    (MvPowerSeries (Fin 2 × X) ℂ)ˣ :=
  let P (u v : X → ℂ) : (MvPowerSeries (Fin 2 × X) ℂ)ˣ :=
    Units.map (pullDiag ![u, v]).toMonoidHom f /
      (Units.map (pullDiag ![u, 0]).toMonoidHom f * Units.map (pullDiag ![0, v]).toMonoidHom f)
  P a 1 / P 1 b

private lemma coeff_rename_symm {X X' : Type*} (e : X ≃ X') (F' : MvPowerSeries X' ℂ) (α : X →₀ ℕ) :
    MvPowerSeries.coeff α (F'.rename e.symm) = MvPowerSeries.coeff (α.mapDomain e) F' := by
  classical
  have hmap : (α.mapDomain e).mapDomain e.symm = α := by
    ext i; simp
  rw [MvPowerSeries.coeff_rename, Finset.sum_eq_single (α.mapDomain e)]
  · intro d hd hne
    exfalso
    apply hne
    have h1 : d.mapDomain e.symm = α := (Set.Finite.mem_toFinset _).1 hd
    rw [← h1]
    ext j
    simp
  · intro hnot
    exact absurd ((Set.Finite.mem_toFinset _).2 hmap) hnot

private lemma constantCoeff_pullDiag {X : Type*} [Fintype X] (a : Fin 2 → X → ℂ)
    (F : MvPowerSeries X ℂ) :
    MvPowerSeries.constantCoeff (pullDiag a F) = MvPowerSeries.constantCoeff F := by
  classical
  have hs : MvPowerSeries.HasSubst (fun x : X ↦ ∑ r : Fin 2, a r x •
      (MvPowerSeries.X (r, x) : MvPowerSeries (Fin 2 × X) ℂ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (by simp)
  rw [pullDiag, MvPowerSeries.substAlgHom_apply, MvPowerSeries.constantCoeff_subst hs,
    finsum_eq_single _ 0 fun d hd ↦ ?_]
  · simp only [Finsupp.prod_zero_index, map_one, smul_eq_mul, mul_one,
      MvPowerSeries.coeff_zero_eq_constantCoeff]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd
  simp only [Finsupp.zero_apply] at hi
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
  have hzero : ∏ x : X, MvPowerSeries.constantCoeff
      ((∑ r : Fin 2, a r x • (MvPowerSeries.X (r, x) : MvPowerSeries (Fin 2 × X) ℂ)) ^ d x) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [map_pow, map_sum, Finset.sum_eq_zero (fun r _ ↦ by simp [MvPowerSeries.constantCoeff_X])]
    exact zero_pow hi
  rw [hzero, smul_zero]

private lemma coeff_linear_finsuppProd_eq_zero_of_ne_degree {X : Type*} [Fintype X]
    (a : Fin 2 → X → ℂ) (d : X →₀ ℕ) (γ : Fin 2 × X →₀ ℕ) (hdeg : d.degree ≠ γ.degree) :
    MvPowerSeries.coeff γ (d.prod fun x k ↦
      (∑ r : Fin 2, a r x • (MvPowerSeries.X (r, x) : MvPowerSeries (Fin 2 × X) ℂ)) ^ k) = 0 := by
  classical
  have hhom : ∀ (k : ℕ) (x : X) (β : Fin 2 × X →₀ ℕ), β.degree ≠ k →
      MvPowerSeries.coeff β ((∑ r : Fin 2, a r x • (MvPowerSeries.X (r, x) : MvPowerSeries (Fin 2 × X) ℂ)) ^ k) = 0 := by
    intro k x
    induction k with
    | zero =>
      intro β hβ
      have hβ0 : β ≠ 0 := fun h0 ↦ hβ (by simp [h0])
      simp [MvPowerSeries.coeff_one, hβ0]
    | succ k ih =>
      intro β hβ
      rw [pow_succ, MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      have hsum : pq.1 + pq.2 = β := Finset.HasAntidiagonal.mem_antidiagonal.1 hpq
      have hdeg_sum : pq.1.degree + pq.2.degree = β.degree := by rw [← hsum, map_add]
      by_cases h1 : pq.1.degree = k
      · have h2 : pq.2.degree ≠ 1 := by omega
        have hlin : MvPowerSeries.coeff pq.2
            (∑ r : Fin 2, a r x • (MvPowerSeries.X (r, x) : MvPowerSeries (Fin 2 × X) ℂ)) = 0 := by
          rw [map_sum]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          rw [map_smul, MvPowerSeries.coeff_X]
          have hne : pq.2 ≠ Finsupp.single (r, x) 1 := fun heq ↦
            h2 (by rw [heq, Finsupp.degree_single])
          simp [hne]
        rw [hlin, mul_zero]
      · rw [ih pq.1 h1, zero_mul]
  have hprod : ∀ (S : Finset X) (β : Fin 2 × X →₀ ℕ), β.degree ≠ ∑ x ∈ S, d x →
      MvPowerSeries.coeff β (∏ x ∈ S, (∑ r : Fin 2, a r x •
        (MvPowerSeries.X (r, x) : MvPowerSeries (Fin 2 × X) ℂ)) ^ d x) = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro β hβ
      have hβ0 : β ≠ 0 := fun h0 ↦ by simp [h0] at hβ
      simp [MvPowerSeries.coeff_one, hβ0]
    | @insert x S hx ih =>
      intro β hβ
      rw [Finset.prod_insert hx, MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      have hsum : pq.1 + pq.2 = β := Finset.HasAntidiagonal.mem_antidiagonal.1 hpq
      have hdeg_sum : pq.1.degree + pq.2.degree = β.degree := by rw [← hsum, map_add]
      rw [Finset.sum_insert hx] at hβ
      by_cases h1 : pq.1.degree = d x
      · rw [ih pq.2 (by omega), mul_zero]
      · rw [hhom (d x) x pq.1 h1, zero_mul]
  rw [Finsupp.prod]
  exact hprod d.support γ hdeg.symm

private lemma coeff_single_pullDiag {X : Type*} [Fintype X] (a : Fin 2 → X → ℂ)
    (F : MvPowerSeries X ℂ) (t : Fin 2) (i : X) :
    MvPowerSeries.coeff (Finsupp.single (t, i) 1) (pullDiag a F) =
      a t i * MvPowerSeries.coeff (Finsupp.single i 1) F := by
  classical
  have hs : MvPowerSeries.HasSubst (fun x : X ↦ ∑ r : Fin 2, a r x •
      (MvPowerSeries.X (r, x) : MvPowerSeries (Fin 2 × X) ℂ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (by simp)
  rw [pullDiag, MvPowerSeries.substAlgHom_apply, MvPowerSeries.coeff_subst hs,
    finsum_eq_single _ (Finsupp.single i 1)]
  · rw [Finsupp.prod_single_index (by simp), pow_one, map_sum, Finset.sum_eq_single t]
    · simp [MvPowerSeries.coeff_X, mul_comm]
    · intro r _ hrt
      rw [map_smul, MvPowerSeries.coeff_X]
      simp [Finsupp.single_eq_single_iff, hrt.symm]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  · intro d hd
    by_cases hdeg : d.degree = 1
    · have hd0 : d ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hd0
      simp only [Finsupp.zero_apply] at hj
      have hd_eq : d = Finsupp.single j 1 := by
        have hle : Finsupp.single j 1 ≤ d := fun k ↦ by
          by_cases hk : k = j
          · subst hk; simp only [Finsupp.single_eq_same]; omega
          · simp [hk]
        have hsub0 : d - Finsupp.single j 1 = 0 := (Finsupp.degree_eq_zero_iff _).1 (by
          have := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
          rw [map_add, Finsupp.degree_single, hdeg] at this; omega)
        have := tsub_add_cancel_of_le hle; rw [hsub0, zero_add] at this; exact this.symm
      have hji : j ≠ i := fun h ↦ hd (by rw [hd_eq, h])
      rw [hd_eq, Finsupp.prod_single_index (by simp), pow_one, map_sum, Finset.sum_eq_zero]
      · simp
      · intro r _
        rw [map_smul, MvPowerSeries.coeff_X]
        simp [Finsupp.single_eq_single_iff, hji.symm]
    · rw [coeff_linear_finsuppProd_eq_zero_of_ne_degree a d _ (by simpa using hdeg), smul_zero]

private lemma coeff_mixed_pullDiag {X : Type*} [Fintype X] (a : Fin 2 → X → ℂ)
    (F : MvPowerSeries X ℂ) (i j : X) :
    MvPowerSeries.coeff (Finsupp.single (0, i) 1 + Finsupp.single (1, j) 1) (pullDiag a F) =
      (a 0 i * a 1 j) * MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (MvPowerSeries.pderiv i F)) := by
  classical
  have hs : MvPowerSeries.HasSubst (fun x : X ↦ ∑ r : Fin 2, a r x •
      (MvPowerSeries.X (r, x) : MvPowerSeries (Fin 2 × X) ℂ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (by simp)
  let γ : Fin 2 × X →₀ ℕ := Finsupp.single (0, i) 1 + Finsupp.single (1, j) 1
  have hγ_deg : γ.degree = 2 := by simp [γ]
  have hRHS : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (MvPowerSeries.pderiv i F)) =
      MvPowerSeries.coeff (Finsupp.single i 1 + Finsupp.single j 1) F * (if i = j then 2 else 1) := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_pderiv,
      MvPowerSeries.coeff_pderiv, zero_add, add_comm (Finsupp.single j 1)]
    by_cases hij : i = j
    · subst hij; simp; norm_num
    · simp [hij]
  have hX_mul (p q : Fin 2 × X) :
      (MvPowerSeries.X p : MvPowerSeries (Fin 2 × X) ℂ) * MvPowerSeries.X q =
        MvPowerSeries.monomial (Finsupp.single p 1 + Finsupp.single q 1) 1 := by
    rw [show (MvPowerSeries.X p : MvPowerSeries (Fin 2 × X) ℂ) =
        MvPowerSeries.monomial (Finsupp.single p 1) 1 from rfl,
      show (MvPowerSeries.X q : MvPowerSeries (Fin 2 × X) ℂ) =
        MvPowerSeries.monomial (Finsupp.single q 1) 1 from rfl,
      MvPowerSeries.monomial_mul_monomial, mul_one]
  rw [hRHS, pullDiag, MvPowerSeries.substAlgHom_apply, MvPowerSeries.coeff_subst hs,
    finsum_eq_single _ (Finsupp.single i 1 + Finsupp.single j 1)]
  · by_cases hij : i = j
    · subst hij
      have h2 : Finsupp.single i 1 + Finsupp.single i 1 = Finsupp.single i 2 := by
        ext k; by_cases hk : k = i <;> simp [hk]
      rw [h2, Finsupp.prod_single_index (by simp), Fin.sum_univ_two, sq]
      simp only [↓reduceIte]
      have h_expand :
          (a 0 i • (MvPowerSeries.X (0, i) : MvPowerSeries (Fin 2 × X) ℂ) +
              a 1 i • MvPowerSeries.X (1, i)) *
            (a 0 i • MvPowerSeries.X (0, i) + a 1 i • MvPowerSeries.X (1, i)) =
          (a 0 i * a 0 i) • (MvPowerSeries.X (0, i) * MvPowerSeries.X (0, i)) +
          (2 * (a 0 i * a 1 i)) • (MvPowerSeries.X (0, i) * MvPowerSeries.X (1, i)) +
          (a 1 i * a 1 i) • (MvPowerSeries.X (1, i) * MvPowerSeries.X (1, i)) := by
        simp only [smul_eq_C_mul, map_mul, map_ofNat]; ring
      rw [h_expand, map_add, map_add, map_smul, map_smul, map_smul, hX_mul, hX_mul, hX_mul,
        MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
      have hne00 : γ ≠ Finsupp.single (0, i) 1 + Finsupp.single (0, i) 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 × X →₀ ℕ ↦ f (1, i)) h; simp [γ] at this
      have hne11 : γ ≠ Finsupp.single (1, i) 1 + Finsupp.single (1, i) 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 × X →₀ ℕ ↦ f (0, i)) h; simp [γ] at this
      simp only [hne00, hne11, ↓reduceIte, smul_eq_mul, γ]
      ring
    · rw [ite_eq_right (fun h ↦ absurd h hij), mul_one]
      have hprod : (Finsupp.single i 1 + Finsupp.single j 1).prod (fun x k ↦
          (∑ r : Fin 2, a r x • (MvPowerSeries.X (r, x) : MvPowerSeries (Fin 2 × X) ℂ)) ^ k) =
          (a 0 i • MvPowerSeries.X (0, i) + a 1 i • MvPowerSeries.X (1, i)) *
          (a 0 j • MvPowerSeries.X (0, j) + a 1 j • MvPowerSeries.X (1, j)) := by
        rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
          pow_one, pow_one, Fin.sum_univ_two, Fin.sum_univ_two]
      rw [hprod]
      have h_expand :
          (a 0 i • (MvPowerSeries.X (0, i) : MvPowerSeries (Fin 2 × X) ℂ) +
              a 1 i • MvPowerSeries.X (1, i)) *
            (a 0 j • MvPowerSeries.X (0, j) + a 1 j • MvPowerSeries.X (1, j)) =
          (a 0 i * a 0 j) • (MvPowerSeries.X (0, i) * MvPowerSeries.X (0, j)) +
          (a 0 i * a 1 j) • (MvPowerSeries.X (0, i) * MvPowerSeries.X (1, j)) +
          (a 1 i * a 0 j) • (MvPowerSeries.X (1, i) * MvPowerSeries.X (0, j)) +
          (a 1 i * a 1 j) • (MvPowerSeries.X (1, i) * MvPowerSeries.X (1, j)) := by
        simp only [smul_eq_C_mul, map_mul]; ring
      rw [h_expand, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        hX_mul, hX_mul, hX_mul, hX_mul,
        MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial,
        MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
      have hne00 : γ ≠ Finsupp.single (0, i) 1 + Finsupp.single (0, j) 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 × X →₀ ℕ ↦ f (1, j)) h; simp [γ] at this
      have hne10 : γ ≠ Finsupp.single (1, i) 1 + Finsupp.single (0, j) 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 × X →₀ ℕ ↦ f (0, i)) h; simp [γ, hij] at this
      have hne11 : γ ≠ Finsupp.single (1, i) 1 + Finsupp.single (1, j) 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 × X →₀ ℕ ↦ f (0, i)) h; simp [γ] at this
      simp only [hne00, hne10, hne11, ↓reduceIte, smul_eq_mul, γ]
      ring
  · intro d hd
    by_cases hdeg : d.degree = 2
    · -- Any degree-2 `d` has `d = single k 1 + single l 1`; its expansion only has variables `(·, k)` and `(·, l)`.
      have hd0 : d ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
      obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 hd0
      simp only [Finsupp.zero_apply] at hk
      let d1 : X →₀ ℕ := d - Finsupp.single k 1
      have hd_k : d = d1 + Finsupp.single k 1 := by
        ext x; by_cases hx : x = k
        · subst hx; simp only [d1, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [d1, hx]
      have hd1_deg : d1.degree = 1 := by
        have := congrArg Finsupp.degree hd_k; rw [map_add, Finsupp.degree_single, hdeg] at this; omega
      have hd1_0 : d1 ≠ 0 := fun h0 ↦ by simp [h0] at hd1_deg
      obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd1_0
      simp only [Finsupp.zero_apply] at hl
      have hd1_eq : d1 = Finsupp.single l 1 := by
        have hle : Finsupp.single l 1 ≤ d1 := fun x ↦ by
          by_cases hx : x = l
          · subst hx; simp only [Finsupp.single_eq_same]; omega
          · simp [hx]
        have hsub0 : d1 - Finsupp.single l 1 = 0 := (Finsupp.degree_eq_zero_iff _).1 (by
          have := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
          rw [map_add, Finsupp.degree_single, hd1_deg] at this; omega)
        have := tsub_add_cancel_of_le hle; rw [hsub0, zero_add] at this; exact this.symm
      have hd_eq : d = Finsupp.single l 1 + Finsupp.single k 1 := hd1_eq ▸ hd_k
      have hprod : d.prod (fun x m ↦
          (∑ r : Fin 2, a r x • (MvPowerSeries.X (r, x) : MvPowerSeries (Fin 2 × X) ℂ)) ^ m) =
          (∑ r : Fin 2, a r l • MvPowerSeries.X (r, l)) *
          (∑ r : Fin 2, a r k • MvPowerSeries.X (r, k)) := by
        rw [hd_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), pow_one, pow_one]
      have hcoeff0 : MvPowerSeries.coeff γ
          ((∑ r : Fin 2, a r l • (MvPowerSeries.X (r, l) : MvPowerSeries (Fin 2 × X) ℂ)) *
            (∑ r : Fin 2, a r k • MvPowerSeries.X (r, k))) = 0 := by
        rw [Finset.sum_mul, map_sum]
        refine Finset.sum_eq_zero fun r1 _ ↦ ?_
        rw [Finset.mul_sum, map_sum]
        refine Finset.sum_eq_zero fun r2 _ ↦ ?_
        rw [smul_mul_smul_comm, map_smul, hX_mul, MvPowerSeries.coeff_monomial]
        have hne : Finsupp.single (r1, l) 1 + Finsupp.single (r2, k) 1 ≠ γ := by
          intro h
          have hmap := congrArg (Finsupp.mapDomain Prod.snd) h
          simp only [γ, Finsupp.mapDomain_add, Finsupp.mapDomain_single] at hmap
          exact hd (hd_eq.trans hmap)
        simp [hne.symm]
      rw [hprod, hcoeff0, smul_zero]
    · rw [coeff_linear_finsuppProd_eq_zero_of_ne_degree a d γ (by omega), smul_zero]

private lemma constantCoeff_logHessian_formula {Y : Type*} (u : (MvPowerSeries Y ℂ)ˣ) (p q : Y) :
    MvPowerSeries.constantCoeff (logHessian u p q) =
      MvPowerSeries.constantCoeff u⁻¹.val *
          MvPowerSeries.constantCoeff (MvPowerSeries.pderiv q (MvPowerSeries.pderiv p u.val)) -
        (MvPowerSeries.constantCoeff u⁻¹.val) ^ 2 *
          MvPowerSeries.constantCoeff (MvPowerSeries.pderiv p u.val) *
          MvPowerSeries.constantCoeff (MvPowerSeries.pderiv q u.val) := by
  have h_pd_inv : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv q u⁻¹.val) =
      -(MvPowerSeries.constantCoeff u⁻¹.val) ^ 2 *
        MvPowerSeries.constantCoeff (MvPowerSeries.pderiv q u.val) := by
    have h1 := congrArg (fun F ↦ MvPowerSeries.constantCoeff (MvPowerSeries.pderiv q F)) u.inv_val
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      Derivation.map_one_eq_zero, MvPowerSeries.constantCoeff_zero] at h1
    have hmul : MvPowerSeries.constantCoeff u⁻¹.val * MvPowerSeries.constantCoeff u.val = 1 := by
      rw [← map_mul, u.inv_mul, map_one]
    have h2 := congrArg (MvPowerSeries.constantCoeff u⁻¹.val * ·) h1
    simp only [mul_zero] at h2
    linear_combination h2 - MvPowerSeries.constantCoeff (MvPowerSeries.pderiv q u⁻¹.val) * hmul
  rw [logHessian, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, h_pd_inv]
  ring

private lemma constantCoeff_logHessian_pullDiag {X : Type*} [Fintype X] (a : Fin 2 → X → ℂ)
    (f : (MvPowerSeries X ℂ)ˣ) (i j : X) :
    MvPowerSeries.constantCoeff (logHessian (Units.map (pullDiag a).toMonoidHom f) (0, i) (1, j)) =
      (a 0 i * a 1 j) * MvPowerSeries.constantCoeff (logHessian f i j) := by
  rw [constantCoeff_logHessian_formula, constantCoeff_logHessian_formula]
  have hinv0 : MvPowerSeries.constantCoeff ((Units.map (pullDiag a).toMonoidHom f)⁻¹).val =
      MvPowerSeries.constantCoeff f⁻¹.val :=
    constantCoeff_pullDiag a f⁻¹.val
  have hpd0 : MvPowerSeries.constantCoeff
      (MvPowerSeries.pderiv (0, i) (Units.map (pullDiag a).toMonoidHom f).val) =
      a 0 i * MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i f.val) := by
    change MvPowerSeries.constantCoeff (MvPowerSeries.pderiv (0, i) (pullDiag a f.val)) = _
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_pderiv, zero_add,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_pderiv, zero_add,
      coeff_single_pullDiag]
    simp
  have hpd1 : MvPowerSeries.constantCoeff
      (MvPowerSeries.pderiv (1, j) (Units.map (pullDiag a).toMonoidHom f).val) =
      a 1 j * MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j f.val) := by
    change MvPowerSeries.constantCoeff (MvPowerSeries.pderiv (1, j) (pullDiag a f.val)) = _
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_pderiv, zero_add,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_pderiv, zero_add,
      coeff_single_pullDiag]
    simp
  have hpd01 : MvPowerSeries.constantCoeff
      (MvPowerSeries.pderiv (1, j) (MvPowerSeries.pderiv (0, i)
        (Units.map (pullDiag a).toMonoidHom f).val)) =
      (a 0 i * a 1 j) * MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (MvPowerSeries.pderiv i f.val)) := by
    change MvPowerSeries.constantCoeff
      (MvPowerSeries.pderiv (1, j) (MvPowerSeries.pderiv (0, i) (pullDiag a f.val))) = _
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_pderiv,
      MvPowerSeries.coeff_pderiv, zero_add, add_comm (Finsupp.single (1, j) 1)]
    simpa using coeff_mixed_pullDiag a f.val i j
  rw [hinv0, hpd0, hpd1, hpd01]
  ring

/-- Exact origin log-Hessian of `rosatiRatio f a b`:
`constantCoeff (logHessian (rosatiRatio f a b) (0, i) (1, j)) = constantCoeff (logHessian f i j) * (a i - b j)`. -/
lemma constantCoeff_logHessian_rosatiRatio {X : Type*} [Fintype X] (f : (MvPowerSeries X ℂ)ˣ)
    (a b : X → ℂ) (i j : X) :
    MvPowerSeries.constantCoeff (logHessian (rosatiRatio f a b) (0, i) (1, j)) =
      MvPowerSeries.constantCoeff (logHessian f i j) * (a i - b j) := by
  simp only [rosatiRatio, logHessian_div, logHessian_mul, map_sub, map_add,
    constantCoeff_logHessian_pullDiag, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.one_apply, Pi.zero_apply]
  ring

private lemma pderiv_map_ringHom {X : Type*} (σ : ℂ →+* ℂ) (F : MvPowerSeries X ℂ) (i : X) :
    MvPowerSeries.pderiv i (F.map σ) = (MvPowerSeries.pderiv i F).map σ := by
  ext α
  simp [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_map, map_mul, map_natCast]

private lemma pderiv_rename_equiv {X X' : Type*} (e : X ≃ X') (F' : MvPowerSeries X' ℂ) (i : X) :
    MvPowerSeries.pderiv i (F'.rename e.symm) = (MvPowerSeries.pderiv (e i) F').rename e.symm := by
  ext α
  rw [MvPowerSeries.coeff_pderiv, coeff_rename_symm, coeff_rename_symm, MvPowerSeries.coeff_pderiv]
  have h1 : (α + Finsupp.single i 1).mapDomain e = α.mapDomain e + Finsupp.single (e i) 1 := by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  have h2 : (α.mapDomain e) (e i) = α i := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain]
    simp
  rw [h1, h2]

private lemma constantCoeff_logHessian_map {X : Type*} (σ : ℂ →+* ℂ) (f : (MvPowerSeries X ℂ)ˣ)
    (i j : X) :
    MvPowerSeries.constantCoeff (logHessian (Units.map (MvPowerSeries.map σ).toMonoidHom f) i j) =
      σ (MvPowerSeries.constantCoeff (logHessian f i j)) := by
  have h1 : logHessian (Units.map (MvPowerSeries.map σ).toMonoidHom f) i j =
      (logHessian f i j).map σ := by
    change MvPowerSeries.pderiv j ((f⁻¹.val.map σ) * MvPowerSeries.pderiv i (f.val.map σ)) =
      (MvPowerSeries.pderiv j (f⁻¹.val * MvPowerSeries.pderiv i f.val)).map σ
    rw [pderiv_map_ringHom, ← map_mul, pderiv_map_ringHom]
  rw [h1, MvPowerSeries.constantCoeff_map]

private lemma constantCoeff_logHessian_rename {X X' : Type*} (e : X ≃ X')
    (f' : (MvPowerSeries X' ℂ)ˣ) (i j : X) :
    MvPowerSeries.constantCoeff
      (logHessian (Units.map (MvPowerSeries.rename e.symm).toMonoidHom f') i j) =
      MvPowerSeries.constantCoeff (logHessian f' (e i) (e j)) := by
  have h1 : logHessian (Units.map (MvPowerSeries.rename e.symm).toMonoidHom f') i j =
      (logHessian f' (e i) (e j)).rename e.symm := by
    change MvPowerSeries.pderiv j
      ((f'⁻¹.val.rename e.symm) * MvPowerSeries.pderiv i (f'.val.rename e.symm)) =
      (MvPowerSeries.pderiv (e j) (f'⁻¹.val * MvPowerSeries.pderiv (e i) f'.val)).rename e.symm
    rw [pderiv_rename_equiv, ← map_mul, pderiv_rename_equiv]
  rw [h1, MvPowerSeries.constantCoeff_rename]

/-- **Automatic `σ`-conjugation of the canonical normalized analytic theta frame `f` from the
`N = 2` cubical functional equation and ONE non-degenerate Rosati comparison `a i ≠ b j`:**
determines EVERY degree `d ≥ 0` (including degree 2 via `constantCoeff_logHessian_rosatiRatio`
and all `d ≠ 2` via `mvPowerSeries_eq_one_of_pow_four_eq_rescale_two`) with ZERO continuity
assumptions on `σ : ℂ ≃+* ℂ`. -/
theorem frameSeries_map_eq_rename_of_cubical_and_rosati
    {X X' : Type*} [Fintype X] [Fintype X']
    (σ : ℂ ≃+* ℂ) (e : X ≃ X')
    (f : (MvPowerSeries X ℂ)ˣ) (f' : (MvPowerSeries X' ℂ)ˣ)
    (hf0 : MvPowerSeries.constantCoeff f.val = 1)
    (hf'0 : MvPowerSeries.constantCoeff f'.val = 1)
    {g : MvPowerSeries X ℂ} {g' : MvPowerSeries X' ℂ}
    (h_cub : f.val ^ 4 = g * MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) f.val)
    (h_cub' : f'.val ^ 4 = g' * MvPowerSeries.rescale (fun _ : X' ↦ (2 : ℂ)) f'.val)
    (hg : g.map (σ : ℂ →+* ℂ) = g'.rename e.symm)
    {a b : X → ℂ} {a' b' : X' → ℂ}
    (ha : ∀ i, σ (a i) = a' (e i)) (hb : ∀ j, σ (b j) = b' (e j))
    (hab : ∀ i j, a i ≠ b j)
    (h_rosati : (rosatiRatio f a b).val.map (σ : ℂ →+* ℂ) =
      (rosatiRatio f' a' b').val.rename (Prod.map id e.symm)) :
    f.val.map (σ : ℂ →+* ℂ) = f'.val.rename e.symm := by
  classical
  let h : (MvPowerSeries X ℂ)ˣ := Units.map (MvPowerSeries.map (σ : ℂ →+* ℂ)).toMonoidHom f
  let h' : (MvPowerSeries X ℂ)ˣ := Units.map (MvPowerSeries.rename e.symm).toMonoidHom f'
  let q : (MvPowerSeries X ℂ)ˣ := h / h'
  have hh0 : MvPowerSeries.constantCoeff h.val = 1 := by
    change MvPowerSeries.constantCoeff (f.val.map (σ : ℂ →+* ℂ)) = 1
    rw [MvPowerSeries.constantCoeff_map, hf0, map_one]
  have hh'0 : MvPowerSeries.constantCoeff h'.val = 1 := by
    change MvPowerSeries.constantCoeff (f'.val.rename e.symm) = 1
    rw [MvPowerSeries.constantCoeff_rename, hf'0]
  have hq0 : MvPowerSeries.constantCoeff q.val = 1 := by
    have h1 := congrArg MvPowerSeries.constantCoeff (show q.val * h'.val = h.val from by
      change (h / h' * h').val = h.val; rw [div_mul_cancel])
    rw [map_mul, hh'0, mul_one, hh0] at h1
    exact h1
  have h_resc_map (F : MvPowerSeries X ℂ) :
      (MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) F).map (σ : ℂ →+* ℂ) =
        MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) (F.map (σ : ℂ →+* ℂ)) := by
    ext α
    simp [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rescale, map_mul, Finsupp.prod, map_prod,
      map_pow, map_ofNat]
  have h_resc_rename (F' : MvPowerSeries X' ℂ) :
      (MvPowerSeries.rescale (fun _ : X' ↦ (2 : ℂ)) F').rename e.symm =
        MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) (F'.rename e.symm) := by
    ext α
    rw [coeff_rename_symm, MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_rescale,
      coeff_rename_symm]
    congr 1
    have hdeg : (α.mapDomain e).degree = α.degree := by
      simp
    rw [Finsupp.prod, Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    exact congrArg ((2 : ℂ) ^ ·) hdeg
  have h_cub_h : h.val ^ 4 = g.map (σ : ℂ →+* ℂ) * MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) h.val := by
    change (f.val.map (σ : ℂ →+* ℂ)) ^ 4 =
      g.map (σ : ℂ →+* ℂ) * MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) (f.val.map (σ : ℂ →+* ℂ))
    have h1 := congrArg (MvPowerSeries.map (σ : ℂ →+* ℂ)) h_cub
    simpa only [map_pow, map_mul, h_resc_map] using h1
  have h_cub_h' : h'.val ^ 4 = g.map (σ : ℂ →+* ℂ) * MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) h'.val := by
    change (f'.val.rename e.symm) ^ 4 =
      g.map (σ : ℂ →+* ℂ) * MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) (f'.val.rename e.symm)
    have h1 := congrArg (MvPowerSeries.rename e.symm) h_cub'
    simpa only [map_pow, map_mul, h_resc_rename, ← hg] using h1
  have h_resc_h'_unit : IsUnit (MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) h'.val) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, ← MvPowerSeries.coeff_zero_eq_constantCoeff,
      MvPowerSeries.coeff_rescale]
    simp [hh'0]
  have h_g_eq : g.map (σ : ℂ →+* ℂ) =
      h'.val ^ 4 * (h_resc_h'_unit.unit⁻¹ : (MvPowerSeries X ℂ)ˣ).val := by
    have h1 := congrArg (· * (h_resc_h'_unit.unit⁻¹ : (MvPowerSeries X ℂ)ˣ).val) h_cub_h'
    rw [mul_assoc, show MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) h'.val *
        (h_resc_h'_unit.unit⁻¹ : (MvPowerSeries X ℂ)ˣ).val = 1 from h_resc_h'_unit.unit.val_inv,
      mul_one] at h1
    exact h1.symm
  have h_cub_q : q.val ^ 4 = MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) q.val := by
    have hmul : q.val ^ 4 * h'.val ^ 4 =
        MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) q.val * h'.val ^ 4 := by
      have hqh : q.val * h'.val = h.val := by
        change (h / h' * h').val = h.val; rw [div_mul_cancel]
      have h_resc_qh : MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) q.val *
          MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) h'.val =
          MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) h.val := by
        rw [← map_mul, hqh]
      calc q.val ^ 4 * h'.val ^ 4
          = (q.val * h'.val) ^ 4 := (mul_pow _ _ _).symm
        _ = h.val ^ 4 := by rw [hqh]
        _ = g.map (σ : ℂ →+* ℂ) * MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) h.val := h_cub_h
        _ = (h'.val ^ 4 * (h_resc_h'_unit.unit⁻¹ : (MvPowerSeries X ℂ)ˣ).val) *
              (MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) q.val *
                MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) h'.val) := by
            rw [h_g_eq, h_resc_qh]
        _ = MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) q.val * h'.val ^ 4 *
              (MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) h'.val *
                (h_resc_h'_unit.unit⁻¹ : (MvPowerSeries X ℂ)ˣ).val) := by ring
        _ = MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) q.val * h'.val ^ 4 := by
            rw [show MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) h'.val *
                (h_resc_h'_unit.unit⁻¹ : (MvPowerSeries X ℂ)ˣ).val = 1 from
                h_resc_h'_unit.unit.val_inv, mul_one]
    exact (h'.isUnit.pow 4).mul_right_cancel hmul
  -- Degree 1 of `q` vanishes from `q ^ 4 = rescale 2 q`.
  have hq_deg1 (i : X) : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i q.val) = 0 := by
    have hα : (Finsupp.single i 1).degree = 1 := Finsupp.degree_single i 1
    have hlt : ∀ β : X →₀ ℕ, β.degree < 1 → MvPowerSeries.coeff β (q.val - 1) = 0 := fun β hβ ↦ by
      have hβ0 : β = 0 := (Finsupp.degree_eq_zero_iff β).1 (by omega)
      subst hβ0
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff]
      simp [hq0]
    have hne0 : (Finsupp.single i 1 : X →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
    have hq_sub_eq : MvPowerSeries.coeff (Finsupp.single i 1) (q.val - 1) =
        MvPowerSeries.coeff (Finsupp.single i 1) q.val := by
      simp [MvPowerSeries.coeff_one, hne0]
    have hL : MvPowerSeries.coeff (Finsupp.single i 1) (q.val ^ 4) =
        4 * MvPowerSeries.coeff (Finsupp.single i 1) q.val := by
      rw [show q.val = 1 + (q.val - 1) by ring]
      simpa [hq_sub_eq] using coeff_one_add_pow_of_lt_degree_zero (q.val - 1) 1 one_pos hlt 4 _ hα
    have hR : MvPowerSeries.coeff (Finsupp.single i 1) (MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) q.val) =
        2 * MvPowerSeries.coeff (Finsupp.single i 1) q.val := by
      rw [MvPowerSeries.coeff_rescale]
      simp [Finsupp.prod_single_index]
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) h_cub_q
    rw [hL, hR] at hc
    have hq1 : MvPowerSeries.coeff (Finsupp.single i 1) q.val = 0 := by
      have : (2 : ℂ) * MvPowerSeries.coeff (Finsupp.single i 1) q.val = 0 := by
        linear_combination hc
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_pderiv, zero_add]
    simp [hq1]
  -- Degree 2 of `q` vanishes from the Rosati comparison `h_rosati` and `a i ≠ b j`.
  have h_logHess_eq (i j : X) :
      MvPowerSeries.constantCoeff (logHessian q i j) = 0 := by
    rw [show q = h / h' from rfl, logHessian_div, map_sub, sub_eq_zero]
    rw [constantCoeff_logHessian_map, constantCoeff_logHessian_rename]
    have h_u_eq : Units.map (MvPowerSeries.map (σ : ℂ →+* ℂ)).toMonoidHom (rosatiRatio f a b) =
        Units.map (MvPowerSeries.rename (Prod.map id e.symm)).toMonoidHom (rosatiRatio f' a' b') :=
      Units.ext h_rosati
    have h_lhs := constantCoeff_logHessian_map (σ : ℂ →+* ℂ) (rosatiRatio f a b) (0, i) (1, j)
    have h_rhs := constantCoeff_logHessian_rename (Equiv.prodCongr (Equiv.refl (Fin 2)) e)
      (rosatiRatio f' a' b') (0, i) (1, j)
    have h_eq : (σ : ℂ →+* ℂ) (MvPowerSeries.constantCoeff (logHessian (rosatiRatio f a b) (0, i) (1, j))) =
        MvPowerSeries.constantCoeff (logHessian (rosatiRatio f' a' b') (0, e i) (1, e j)) := by
      rw [← h_lhs, h_u_eq]
      exact h_rhs
    rw [constantCoeff_logHessian_rosatiRatio, constantCoeff_logHessian_rosatiRatio,
      map_mul, map_sub] at h_eq
    have ha' : (σ : ℂ →+* ℂ) (a i) = a' (e i) := ha i
    have hb' : (σ : ℂ →+* ℂ) (b j) = b' (e j) := hb j
    rw [ha', hb'] at h_eq
    have hne : a' (e i) - b' (e j) ≠ 0 := by
      rw [← ha', ← hb', ← map_sub]
      exact (map_ne_zero (σ : ℂ →+* ℂ)).2 (sub_ne_zero.2 (hab i j))
    exact mul_right_cancel₀ hne h_eq
  have hq_hess (i j : X) :
      MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (MvPowerSeries.pderiv i q.val)) = 0 := by
    have h0 := h_logHess_eq i j
    have h_pd_inv : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j q⁻¹.val) = 0 := by
      have h1 := congrArg (fun F ↦ MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j F)) q.inv_val
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hq0, hq_deg1 j,
        mul_zero, zero_add, one_mul, Derivation.map_one_eq_zero,
        MvPowerSeries.constantCoeff_zero] at h1
      exact h1
    have hq_inv0 : MvPowerSeries.constantCoeff q⁻¹.val = 1 := by
      have h1 := congrArg MvPowerSeries.constantCoeff q.inv_val
      rw [map_mul, hq0, mul_one, map_one] at h1
      exact h1
    rw [logHessian, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul] at h0
    simp only [hq_inv0, hq_deg1 i, h_pd_inv, mul_zero, one_mul, add_zero] at h0
    exact h0
  have hq_one : q.val = 1 :=
    mvPowerSeries_eq_one_of_pow_four_eq_rescale_two hq0 h_cub_q hq_hess
  have hqh : q.val * h'.val = h.val := by
    change (h / h' * h').val = h.val; rw [div_mul_cancel]
  rw [hq_one, one_mul] at hqh
  exact hqh.symm

/-- **Automatic `σ`-conjugation of every normalized torsion-translate frame `B_γ` (`B_γ(0) = 1`)**
from its cubical `N²`-th power equation `B ^ (N^2) * F = rescale N f` and the already-conjugated
origin frame `f.map σ = f'.rename e.symm`. -/
theorem normalizedTranslateFrame_map_eq_rename
    {X X' : Type*} (σ : ℂ ≃+* ℂ) (e : X ≃ X')
    {f : MvPowerSeries X ℂ} {f' : MvPowerSeries X' ℂ}
    (hf : f.map (σ : ℂ →+* ℂ) = f'.rename e.symm)
    {B : MvPowerSeries X ℂ} {B' : MvPowerSeries X' ℂ}
    (hB0 : MvPowerSeries.constantCoeff B = 1) (hB'0 : MvPowerSeries.constantCoeff B' = 1)
    {N : ℕ} (hN : N ≠ 0)
    {F : MvPowerSeries X ℂ} {F' : MvPowerSeries X' ℂ}
    (hF_unit : IsUnit F) (hF : F.map (σ : ℂ →+* ℂ) = F'.rename e.symm)
    (h_pow : B ^ (N ^ 2) * F = MvPowerSeries.rescale (fun _ : X ↦ (N : ℂ)) f)
    (h_pow' : B' ^ (N ^ 2) * F' = MvPowerSeries.rescale (fun _ : X' ↦ (N : ℂ)) f') :
    B.map (σ : ℂ →+* ℂ) = B'.rename e.symm := by
  have hB'_unit : IsUnit (B'.rename e.symm) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_rename, hB'0]
    exact isUnit_one
  let q : MvPowerSeries X ℂ := B.map (σ : ℂ →+* ℂ) * (hB'_unit.unit⁻¹ : (MvPowerSeries X ℂ)ˣ).val
  have hq0 : MvPowerSeries.constantCoeff q = 1 := by
    have h_inv0 : MvPowerSeries.constantCoeff (hB'_unit.unit⁻¹ : (MvPowerSeries X ℂ)ˣ).val = 1 := by
      have h1 := congrArg MvPowerSeries.constantCoeff hB'_unit.unit.inv_val
      rw [map_mul, show MvPowerSeries.constantCoeff hB'_unit.unit.val = 1 from by
        change MvPowerSeries.constantCoeff (B'.rename e.symm) = 1
        rw [MvPowerSeries.constantCoeff_rename, hB'0], mul_one, map_one] at h1
      exact h1
    rw [map_mul, MvPowerSeries.constantCoeff_map, hB0, map_one, h_inv0, mul_one]
  have h_resc_map (H : MvPowerSeries X ℂ) :
      (MvPowerSeries.rescale (fun _ : X ↦ (N : ℂ)) H).map (σ : ℂ →+* ℂ) =
        MvPowerSeries.rescale (fun _ : X ↦ (N : ℂ)) (H.map (σ : ℂ →+* ℂ)) := by
    ext α
    simp [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rescale, map_mul, Finsupp.prod, map_prod,
      map_pow, map_natCast]
  have h_resc_rename (H' : MvPowerSeries X' ℂ) :
      (MvPowerSeries.rescale (fun _ : X' ↦ (N : ℂ)) H').rename e.symm =
        MvPowerSeries.rescale (fun _ : X ↦ (N : ℂ)) (H'.rename e.symm) := by
    ext α
    rw [coeff_rename_symm, MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_rescale,
      coeff_rename_symm]
    congr 1
    have hdeg : (α.mapDomain e).degree = α.degree := by
      simp
    rw [Finsupp.prod, Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    exact congrArg ((N : ℂ) ^ ·) hdeg
  have h_eq_pow : (B.map (σ : ℂ →+* ℂ)) ^ (N ^ 2) = (B'.rename e.symm) ^ (N ^ 2) := by
    have h1 : (B.map (σ : ℂ →+* ℂ)) ^ (N ^ 2) * F.map (σ : ℂ →+* ℂ) =
        MvPowerSeries.rescale (fun _ : X ↦ (N : ℂ)) (f.map (σ : ℂ →+* ℂ)) := by
      have := congrArg (MvPowerSeries.map (σ : ℂ →+* ℂ)) h_pow
      simpa only [map_mul, map_pow, h_resc_map] using this
    have h2 : (B'.rename e.symm) ^ (N ^ 2) * F.map (σ : ℂ →+* ℂ) =
        MvPowerSeries.rescale (fun _ : X ↦ (N : ℂ)) (f.map (σ : ℂ →+* ℂ)) := by
      have := congrArg (MvPowerSeries.rename e.symm) h_pow'
      simpa only [map_mul, map_pow, h_resc_rename, ← hF, ← hf] using this
    exact (hF_unit.map (MvPowerSeries.map (σ : ℂ →+* ℂ))).mul_right_cancel (h1.trans h2.symm)
  have hq_pow : q ^ (N ^ 2) = 1 := by
    dsimp only [q]
    rw [mul_pow, h_eq_pow, ← mul_pow,
      show B'.rename e.symm * (hB'_unit.unit⁻¹ : (MvPowerSeries X ℂ)ˣ).val = 1 from
        hB'_unit.unit.val_inv, one_pow]
  have hq_one : q = 1 := mvPowerSeries_eq_one_of_pow_eq_one hq0 (pow_ne_zero 2 hN) hq_pow
  calc B.map (σ : ℂ →+* ℂ)
      = q * B'.rename e.symm := by
          dsimp only [q]
          rw [mul_assoc,
            show (hB'_unit.unit⁻¹ : (MvPowerSeries X ℂ)ˣ).val * B'.rename e.symm = 1 from
              hB'_unit.unit.inv_val, mul_one]
    _ = B'.rename e.symm := by rw [hq_one, one_mul]

/-- Unconditional Rosati non-degeneracy for `P.rF` at every stage `s` and every pair of infinite
places `(i, j)` of `P.E s`: `Φ i rF ≠ Φ j (star rF)` because `(Φ i rF + Φ j rF).im > 0`. -/
lemma phi_rE_ne_phi_star_rE {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (i j : InfinitePlace (P.E s)) :
    Φ i (algebraMap P.F (P.E s) P.rF) ≠ Φ j (star (algebraMap P.F (P.E s) P.rF)) := by
  intro heq
  have hstar : star (algebraMap P.F (P.E s) P.rF) = -algebraMap P.F (P.E s) P.rF := by
    rw [← New.map_star_CM, P.star_rF, map_neg]
  rw [hstar, map_neg] at heq
  have him := congrArg Complex.im heq
  rw [Complex.neg_im] at him
  linarith [P.phi_rE_im_pos s i, P.phi_rE_im_pos s j]

/-- Unconditional Rosati non-degeneracy for the integral trace-one generator `P.betaF ∈ 𝓞 P.F`
(`P.betaF = (1 + P.rF) / 2`, `P.betaF + star P.betaF = 1`) at every stage `s` and every pair of
infinite places `(i, j)` of `P.E s`: `Im(Φ i betaF) > 0 > Im(Φ j (star betaF))`. -/
lemma phi_betaE_ne_phi_star_betaE {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (i j : InfinitePlace (P.E s)) :
    Φ i (algebraMap P.F (P.E s) (P.betaF : P.F)) ≠
      Φ j (star (algebraMap P.F (P.E s) (P.betaF : P.F))) := by
  have htwo : (2 : P.F) * (P.betaF : P.F) = 1 + P.rF := by
    change (2 : P.F) * ((1 + P.rF) / 2) = 1 + P.rF
    ring
  have hbeta_im (w : InfinitePlace (P.E s)) :
      0 < (Φ w (algebraMap P.F (P.E s) (P.betaF : P.F))).im := by
    have h1 := congrArg (fun x : P.F ↦ (Φ w (algebraMap P.F (P.E s) x)).im) htwo
    simp only [map_mul, map_ofNat, map_add, map_one, Complex.mul_im, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, add_zero, Complex.add_im, Complex.one_im, zero_add] at h1
    have hpos : 0 < (Φ w (algebraMap P.F (P.E s) P.rF)).im := P.phi_rE_im_pos s w
    linarith
  have hstar_im :
      (Φ j (star (algebraMap P.F (P.E s) (P.betaF : P.F)))).im < 0 := by
    rw [map_star_complex, Complex.star_def, Complex.conj_im]
    linarith [hbeta_im j]
  intro heq
  have him := congrArg Complex.im heq
  linarith [hbeta_im i, hstar_im]

private lemma constantCoeff_logHessian_eq_sub {Y : Type*} (u : (MvPowerSeries Y ℂ)ˣ)
    (hu0 : MvPowerSeries.constantCoeff u.val = 1) (p q : Y) :
    MvPowerSeries.constantCoeff (logHessian u p q) =
      MvPowerSeries.constantCoeff (MvPowerSeries.pderiv q (MvPowerSeries.pderiv p u.val)) -
        MvPowerSeries.constantCoeff (MvPowerSeries.pderiv p u.val) *
          MvPowerSeries.constantCoeff (MvPowerSeries.pderiv q u.val) := by
  have hinv0 : MvPowerSeries.constantCoeff u⁻¹.val = 1 := by
    have h1 := congrArg MvPowerSeries.constantCoeff u.inv_val
    change MvPowerSeries.constantCoeff (u⁻¹.val * u.val) = MvPowerSeries.constantCoeff 1 at h1
    rw [map_mul, hu0, mul_one, map_one] at h1
    exact h1
  have hpd_inv : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv q u⁻¹.val) =
      -MvPowerSeries.constantCoeff (MvPowerSeries.pderiv q u.val) := by
    have h1 := congrArg (fun F ↦ MvPowerSeries.constantCoeff (MvPowerSeries.pderiv q F)) u.inv_val
    change MvPowerSeries.constantCoeff (MvPowerSeries.pderiv q (u⁻¹.val * u.val)) =
      MvPowerSeries.constantCoeff (MvPowerSeries.pderiv q 1) at h1
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hinv0, hu0,
      one_mul, one_mul, Derivation.map_one_eq_zero, MvPowerSeries.constantCoeff_zero] at h1
    linear_combination h1
  rw [logHessian, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
    hinv0, hpd_inv]
  ring

/-- **Pure degree-2 Hessian conjugation from degree-1 conjugation + ONE Rosati comparison:**
For normalized units `f, f'` (`constantCoeff = 1`), if the degree-1 partial derivatives conjugate
under `(σ, e)` and ONE non-degenerate Rosati ratio `rosatiRatio f a b` (`∀ i j, a i ≠ b j`)
conjugates under `(σ, e)`, then EVERY degree-2 mixed partial derivative at the origin conjugates:
`σ (constantCoeff (pderiv j (pderiv i f.val))) = constantCoeff (pderiv (e j) (pderiv (e i) f'.val))`. -/
theorem pderiv_pderiv_map_eq_of_rosatiRatio
    {X X' : Type*} [Fintype X] [Fintype X']
    (σ : ℂ ≃+* ℂ) (e : X ≃ X')
    (f : (MvPowerSeries X ℂ)ˣ) (f' : (MvPowerSeries X' ℂ)ˣ)
    (hf0 : MvPowerSeries.constantCoeff f.val = 1)
    (hf'0 : MvPowerSeries.constantCoeff f'.val = 1)
    (h_deg1 : ∀ i : X,
      σ (MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i f.val)) =
        MvPowerSeries.constantCoeff (MvPowerSeries.pderiv (e i) f'.val))
    {a b : X → ℂ} {a' b' : X' → ℂ}
    (ha : ∀ i, σ (a i) = a' (e i)) (hb : ∀ j, σ (b j) = b' (e j))
    (hab : ∀ i j, a i ≠ b j)
    (h_rosati : (rosatiRatio f a b).val.map (σ : ℂ →+* ℂ) =
      (rosatiRatio f' a' b').val.rename (Prod.map id e.symm)) (i j : X) :
    σ (MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (MvPowerSeries.pderiv i f.val))) =
      MvPowerSeries.constantCoeff (MvPowerSeries.pderiv (e j) (MvPowerSeries.pderiv (e i) f'.val)) := by
  have hlog_eq :
      σ (MvPowerSeries.constantCoeff (logHessian f i j)) =
        MvPowerSeries.constantCoeff (logHessian f' (e i) (e j)) := by
    have h_u_eq : Units.map (MvPowerSeries.map (σ : ℂ →+* ℂ)).toMonoidHom (rosatiRatio f a b) =
        Units.map (MvPowerSeries.rename (Prod.map id e.symm)).toMonoidHom (rosatiRatio f' a' b') :=
      Units.ext h_rosati
    have h_lhs := constantCoeff_logHessian_map (σ : ℂ →+* ℂ) (rosatiRatio f a b) (0, i) (1, j)
    have h_rhs := constantCoeff_logHessian_rename (Equiv.prodCongr (Equiv.refl (Fin 2)) e)
      (rosatiRatio f' a' b') (0, i) (1, j)
    have h_eq : (σ : ℂ →+* ℂ) (MvPowerSeries.constantCoeff (logHessian (rosatiRatio f a b) (0, i) (1, j))) =
        MvPowerSeries.constantCoeff (logHessian (rosatiRatio f' a' b') (0, e i) (1, e j)) := by
      rw [← h_lhs, h_u_eq]
      exact h_rhs
    rw [constantCoeff_logHessian_rosatiRatio, constantCoeff_logHessian_rosatiRatio,
      map_mul, map_sub] at h_eq
    have ha' : (σ : ℂ →+* ℂ) (a i) = a' (e i) := ha i
    have hb' : (σ : ℂ →+* ℂ) (b j) = b' (e j) := hb j
    rw [ha', hb'] at h_eq
    have hne : a' (e i) - b' (e j) ≠ 0 := by
      rw [← ha', ← hb', ← map_sub]
      exact (map_ne_zero (σ : ℂ →+* ℂ)).2 (sub_ne_zero.2 (hab i j))
    exact mul_right_cancel₀ hne h_eq
  rw [constantCoeff_logHessian_eq_sub f hf0 i j, constantCoeff_logHessian_eq_sub f' hf'0 (e i) (e j),
    map_sub, map_mul, h_deg1 i, h_deg1 j] at hlog_eq
  linear_combination hlog_eq

/-- Exact degree-2 directional Taylor coefficient formula in terms of origin second partial
derivatives:
`PowerSeries.coeff 2 (rename (fun _ ↦ ()) (rescale v F)) = (1/2) * ∑ i, ∑ j, v i * v j * constantCoeff (pderiv j (pderiv i F))`. -/
lemma coeff_two_alongLine_eq_half_sum_pderiv {X : Type*} [Fintype X] (v : X → ℂ)
    (F : MvPowerSeries X ℂ) :
    PowerSeries.coeff 2 (MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale v F)) =
      (1 / 2 : ℂ) * ∑ i : X, ∑ j : X, v i * v j *
        MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (MvPowerSeries.pderiv i F)) := by
  classical
  have h_sum_eq :
      ∑ i : X, ∑ j : X, v i * v j *
          MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (MvPowerSeries.pderiv i F)) =
        2 * PowerSeries.coeff 2 (MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale v F)) := by
    have h_pd (i j : X) :
        MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (MvPowerSeries.pderiv i F)) =
          (((Finsupp.single j 1 : X →₀ ℕ) i + 1 : ℕ) : ℂ) *
            MvPowerSeries.coeff (Finsupp.single j 1 + Finsupp.single i 1) F := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_pderiv,
        MvPowerSeries.coeff_pderiv, zero_add]
      simp [mul_comm]
    simp_rw [h_pd]
    let S : Finset (X →₀ ℕ) :=
      (Filter.TendstoCofinite.finite_preimage_singleton
        (Finsupp.mapDomain (fun _ : X ↦ ())) (Finsupp.single () 2)).toFinset
    have h_rhs :
        PowerSeries.coeff 2 (MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale v F)) =
          ∑ α ∈ S, (α.prod fun i k ↦ v i ^ k) * MvPowerSeries.coeff α F := by
      change MvPowerSeries.coeff (Finsupp.single () 2)
          (MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale v F)) = _
      rw [MvPowerSeries.coeff_rename]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [MvPowerSeries.coeff_rescale]
    rw [h_rhs, Finset.mul_sum]
    have h_mem_S (p : X × X) : Finsupp.single p.2 1 + Finsupp.single p.1 1 ∈ S := by
      simp only [S, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
        Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      ext; simp
    have h_lhs_prod :
        ∑ i : X, ∑ j : X, v i * v j *
            ((((Finsupp.single j 1 : X →₀ ℕ) i + 1 : ℕ) : ℂ) *
              MvPowerSeries.coeff (Finsupp.single j 1 + Finsupp.single i 1) F) =
          ∑ p : X × X, v p.1 * v p.2 *
            ((((Finsupp.single p.2 1 : X →₀ ℕ) p.1 + 1 : ℕ) : ℂ) *
              MvPowerSeries.coeff (Finsupp.single p.2 1 + Finsupp.single p.1 1) F) := by
      rw [Fintype.sum_prod_type]
    rw [h_lhs_prod, ← Finset.sum_fiberwise_of_maps_to (t := S)
      (g := fun p : X × X ↦ Finsupp.single p.2 1 + Finsupp.single p.1 1)
      (fun p _ ↦ h_mem_S p)]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hdeg : α.degree = 2 := by
      have hm : α.mapDomain (fun _ : X ↦ ()) = Finsupp.single () 2 := by
        simpa [S, Set.Finite.mem_toFinset] using hα
      have h0 := congrArg (fun f : Unit →₀ ℕ ↦ f ()) hm
      rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h0
      simpa [Finsupp.degree_eq_sum, Finset.sum_apply] using h0
    have hα0 : α ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
    obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.1 hα0
    simp only [Finsupp.zero_apply] at hi₀
    let α₁ : X →₀ ℕ := α - Finsupp.single i₀ 1
    have hα_split : α = α₁ + Finsupp.single i₀ 1 := by
      ext x; by_cases hx : x = i₀
      · subst hx; simp only [α₁, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp [α₁, hx]
    have hα₁_deg : α₁.degree = 1 := by
      have := congrArg Finsupp.degree hα_split
      rw [map_add, Finsupp.degree_single, hdeg] at this; omega
    have hα₁0 : α₁ ≠ 0 := fun h0 ↦ by simp [h0] at hα₁_deg
    obtain ⟨j₀, hj₀⟩ := Finsupp.ne_iff.1 hα₁0
    simp only [Finsupp.zero_apply] at hj₀
    have hα₁_eq : α₁ = Finsupp.single j₀ 1 := by
      have hle : Finsupp.single j₀ 1 ≤ α₁ := fun x ↦ by
        by_cases hx : x = j₀
        · subst hx; simp only [Finsupp.single_eq_same]; omega
        · simp [hx]
      have hsub0 : α₁ - Finsupp.single j₀ 1 = 0 := (Finsupp.degree_eq_zero_iff _).1 (by
        have := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
        rw [map_add, Finsupp.degree_single, hα₁_deg] at this; omega)
      have := tsub_add_cancel_of_le hle; rw [hsub0, zero_add] at this; exact this.symm
    have hα_eq : α = Finsupp.single j₀ 1 + Finsupp.single i₀ 1 := hα₁_eq ▸ hα_split
    have hprod_α : (α.prod fun i k ↦ v i ^ k) = v i₀ * v j₀ := by
      rw [hα_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), pow_one, pow_one,
        mul_comm]
    by_cases hij : i₀ = j₀
    · subst hij
      have hfib : Finset.filter (fun p : X × X ↦ Finsupp.single p.2 1 + Finsupp.single p.1 1 = α)
          Finset.univ = {(i₀, i₀)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · intro heq
          have ha : (Finsupp.single b 1 + Finsupp.single a 1 : X →₀ ℕ) a = α a :=
            congrArg (fun f : X →₀ ℕ ↦ f a) heq
          have hb : (Finsupp.single b 1 + Finsupp.single a 1 : X →₀ ℕ) b = α b :=
            congrArg (fun f : X →₀ ℕ ↦ f b) heq
          have ha_pos : 0 < α a := by
            rw [← ha]; simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
          have hb_pos : 0 < α b := by
            rw [← hb]; simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
          have hmem (x : X) (hx : 0 < α x) : x = i₀ := by
            by_contra hne
            rw [hα_eq] at hx
            simp [hne] at hx
          exact ⟨hmem a ha_pos, hmem b hb_pos⟩
        · rintro ⟨rfl, rfl⟩; exact hα_eq.symm
      rw [hfib, Finset.sum_singleton, hprod_α, ← hα_eq]
      simp only [Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
      ring
    · have hfib : Finset.filter (fun p : X × X ↦ Finsupp.single p.2 1 + Finsupp.single p.1 1 = α)
          Finset.univ = {(i₀, j₀), (j₀, i₀)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · intro heq
          have hmem (x : X) (hx : 0 < α x) : x = i₀ ∨ x = j₀ := by
            by_contra hnot
            push Not at hnot
            rw [hα_eq] at hx
            simp [hnot.1, hnot.2] at hx
          have ha_pos : 0 < α a := by
            rw [← heq]; simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
          have hb_pos : 0 < α b := by
            rw [← heq]; simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
          have hab_ne : a ≠ b := by
            intro h; subst h
            have h2 := congrArg (fun f : X →₀ ℕ ↦ f a) heq
            rw [hα_eq] at h2
            rcases hmem a ha_pos with rfl | rfl
            · simp [hij] at h2
            · simp [Ne.symm hij] at h2
          rcases hmem a ha_pos with rfl | rfl <;> rcases hmem b hb_pos with rfl | rfl
          · exact absurd rfl hab_ne
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hab_ne
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hα_eq.symm
          · rw [add_comm]; exact hα_eq.symm
      have hpair_ne : (i₀, j₀) ≠ (j₀, i₀) := fun h ↦ hij (congrArg Prod.fst h)
      rw [hfib, Finset.sum_pair hpair_ne, hprod_α, ← hα_eq, add_comm (Finsupp.single i₀ 1), ← hα_eq]
      simp [Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne (Ne.symm hij)]
      ring
  rw [h_sum_eq]
  ring

/-- **1-variable directional quadratic-coefficient conjugation from degree-1 + ONE Rosati comparison:**
Directly discharges the origin quadratic-coefficient obligation
`σ (coeff 2 (alongLine v f)) = coeff 2 (alongLine v' f')` along ANY pair of `σ`-conjugate
directions `(v, v')`. -/
theorem coeff_two_alongLine_map_eq_of_rosatiRatio
    {X X' : Type*} [Fintype X] [Fintype X']
    (σ : ℂ ≃+* ℂ) (e : X ≃ X')
    (f : (MvPowerSeries X ℂ)ˣ) (f' : (MvPowerSeries X' ℂ)ˣ)
    (hf0 : MvPowerSeries.constantCoeff f.val = 1)
    (hf'0 : MvPowerSeries.constantCoeff f'.val = 1)
    (h_deg1 : ∀ i : X,
      σ (MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i f.val)) =
        MvPowerSeries.constantCoeff (MvPowerSeries.pderiv (e i) f'.val))
    {a b : X → ℂ} {a' b' : X' → ℂ}
    (ha : ∀ i, σ (a i) = a' (e i)) (hb : ∀ j, σ (b j) = b' (e j))
    (hab : ∀ i j, a i ≠ b j)
    (h_rosati : (rosatiRatio f a b).val.map (σ : ℂ →+* ℂ) =
      (rosatiRatio f' a' b').val.rename (Prod.map id e.symm))
    (v : X → ℂ) (v' : X' → ℂ) (hv : ∀ i, σ (v i) = v' (e i)) :
    σ (PowerSeries.coeff 2 (MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale v f.val))) =
      PowerSeries.coeff 2 (MvPowerSeries.rename (fun _ : X' ↦ ()) (MvPowerSeries.rescale v' f'.val)) := by
  rw [coeff_two_alongLine_eq_half_sum_pderiv, coeff_two_alongLine_eq_half_sum_pderiv,
    map_mul, map_div₀, map_one, map_ofNat, map_sum]
  congr 1
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_mul, hv i, hv j,
    pderiv_pderiv_map_eq_of_rosatiRatio σ e f f' hf0 hf'0 h_deg1 ha hb hab h_rosati i j]

/-- **All-order 1-variable directional conjugation from multivariate conjugation
`F.map σ = F'.rename e.symm`:**
For ANY directions `v : X → ℂ`, `v' : X' → ℂ` with `∀ i, σ (v i) = v' (e i)`, the 1-variable
directional restrictions satisfy `(alongLine v F).map σ = alongLine v' F'`. -/
theorem alongLine_map_eq_of_map_eq_rename
    {X X' : Type*} [Fintype X] [Fintype X']
    (σ : ℂ ≃+* ℂ) (e : X ≃ X')
    {F : MvPowerSeries X ℂ} {F' : MvPowerSeries X' ℂ}
    (hF : F.map (σ : ℂ →+* ℂ) = F'.rename e.symm)
    (v : X → ℂ) (v' : X' → ℂ) (hv : ∀ i, σ (v i) = v' (e i)) :
    (MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale v F)).map (σ : ℂ →+* ℂ) =
      MvPowerSeries.rename (fun _ : X' ↦ ()) (MvPowerSeries.rescale v' F') := by
  classical
  refine MvPowerSeries.ext fun n ↦ ?_
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rename, MvPowerSeries.coeff_rename, map_sum]
  let S : Finset (X →₀ ℕ) :=
    (Filter.TendstoCofinite.finite_preimage_singleton (Finsupp.mapDomain (fun _ : X ↦ ())) n).toFinset
  let S' : Finset (X' →₀ ℕ) :=
    (Filter.TendstoCofinite.finite_preimage_singleton (Finsupp.mapDomain (fun _ : X' ↦ ())) n).toFinset
  change ∑ α ∈ S, σ (MvPowerSeries.coeff α (MvPowerSeries.rescale v F)) =
    ∑ β ∈ S', MvPowerSeries.coeff β (MvPowerSeries.rescale v' F')
  refine Finset.sum_nbij' (fun α ↦ α.mapDomain e) (fun β ↦ β.mapDomain e.symm) ?_ ?_ ?_ ?_ ?_
  · intro α hα
    simp only [S, S', Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hα ⊢
    rw [← Finsupp.mapDomain_comp]
    exact hα
  · intro β hβ
    simp only [S, S', Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hβ ⊢
    rw [← Finsupp.mapDomain_comp]
    exact hβ
  · intro α _; rw [← Finsupp.mapDomain_comp]; simp
  · intro β _; rw [← Finsupp.mapDomain_comp]; simp
  · intro α _
    rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_rescale, map_mul]
    have hcoeff : σ (MvPowerSeries.coeff α F) = MvPowerSeries.coeff (α.mapDomain e) F' := by
      have h1 := congrArg (MvPowerSeries.coeff α) hF
      rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rename] at h1
      change (σ : ℂ →+* ℂ) (MvPowerSeries.coeff α F) = _
      rw [h1, Finset.sum_eq_single (α.mapDomain e)]
      · intro γ hγ hne
        have hmem : γ.mapDomain e.symm = α := by simpa [Set.Finite.mem_toFinset] using hγ
        exact absurd (by rw [← hmem, ← Finsupp.mapDomain_comp]; simp) hne
      · intro hnot
        refine absurd ?_ hnot
        simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
        rw [← Finsupp.mapDomain_comp]; simp
    rw [hcoeff]
    congr 1
    rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Finsupp.prod_of_support_subset (α.mapDomain e) (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      map_prod, ← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_pow, hv i, ← Finsupp.equivMapDomain_eq_mapDomain]
    simp

/-- Unconditional trace-one non-degeneracy for the integral trace-one generator `P.betaF ∈ 𝓞 P.F`:
`Φ i P.betaF + Φ j P.betaF ≠ 1` at every stage `s` and every pair of infinite places `(i, j)` of
`P.E s` (since `Im(Φ i P.betaF) > 0` and `Im(Φ j P.betaF) > 0`). -/
lemma phi_betaE_add_ne_one {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (i j : InfinitePlace (P.E s)) :
    Φ i (algebraMap P.F (P.E s) (P.betaF : P.F)) +
      Φ j (algebraMap P.F (P.E s) (P.betaF : P.F)) ≠ 1 := by
  have htwo : (2 : P.F) * (P.betaF : P.F) = 1 + P.rF := by
    change (2 : P.F) * ((1 + P.rF) / 2) = 1 + P.rF
    ring
  have hbeta_im (w : InfinitePlace (P.E s)) :
      0 < (Φ w (algebraMap P.F (P.E s) (P.betaF : P.F))).im := by
    have h1 := congrArg (fun x : P.F ↦ (Φ w (algebraMap P.F (P.E s) x)).im) htwo
    simp only [map_mul, map_ofNat, map_add, map_one, Complex.mul_im, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, add_zero, Complex.add_im, Complex.one_im, zero_add] at h1
    linarith [P.phi_rE_im_pos s w]
  intro heq
  have him := congrArg Complex.im heq
  rw [Complex.add_im, Complex.one_im] at him
  linarith [hbeta_im i, hbeta_im j]

/-- Unconditional trace-one non-degeneracy for `WeilData.traceOne = (1 - j⁻¹) / 2` on ANY CM field
with `[WeilData E]`: `Im(Φ w traceOne) > 0`, hence `Φ i traceOne + Φ j traceOne ≠ 1`. -/
lemma phi_traceOne_add_ne_one {E : Type} [Field E] [CMType E] [WeilData E]
    (i j : InfinitePlace E) :
    Φ i (WeilData.traceOne : E) + Φ j (WeilData.traceOne : E) ≠ 1 := by
  have htr_im (w : InfinitePlace E) : 0 < (Φ w (WeilData.traceOne : E)).im := by
    have htwo : (2 : E) * (WeilData.traceOne : E) = 1 - (WeilData.j : E)⁻¹ := by
      change (2 : E) * ((1 - (WeilData.j : E)⁻¹) / 2) = 1 - (WeilData.j : E)⁻¹
      ring
    have h1 := congrArg (fun x : E ↦ (Φ w x).im) htwo
    simp only [map_mul, map_ofNat, map_sub, map_one, map_inv₀, Complex.mul_im, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, add_zero, Complex.sub_im, Complex.one_im, zero_sub,
      Complex.inv_im] at h1
    have hj_pos : 0 < (Φ w (WeilData.j : E)).im := WeilData.im_pos w
    have hns_pos : 0 < Complex.normSq (Φ w (WeilData.j : E)) :=
      Complex.normSq_pos.2 fun h0 ↦ by simp [h0] at hj_pos
    have hdiv_pos : 0 < (Φ w (WeilData.j : E)).im / Complex.normSq (Φ w (WeilData.j : E)) :=
      div_pos hj_pos hns_pos
    rw [neg_div, neg_neg] at h1
    linarith
  intro heq
  have him := congrArg Complex.im heq
  rw [Complex.add_im, Complex.one_im] at him
  linarith [htr_im i, htr_im j]

/-- Unconditional trace-one non-degeneracy for `star (WeilData.traceOne)` on ANY CM field with
`[WeilData E]`: `Im(Φ w (star traceOne)) < 0`, hence `Φ i (star traceOne) + Φ j (star traceOne) ≠ 1`. -/
lemma phi_star_traceOne_add_ne_one {E : Type} [Field E] [CMType E] [WeilData E]
    (i j : InfinitePlace E) :
    Φ i (star (WeilData.traceOne : E)) + Φ j (star (WeilData.traceOne : E)) ≠ 1 := by
  have h_sum (w : InfinitePlace E) :
      Φ w (star (WeilData.traceOne : E)) = 1 - Φ w (WeilData.traceOne : E) := by
    have hst : star (WeilData.traceOne : E) = 1 - (WeilData.traceOne : E) := by
      change star ((1 - (WeilData.j : E)⁻¹) / 2) = 1 - (1 - (WeilData.j : E)⁻¹) / 2
      rw [star_div₀, star_sub, star_one, star_inv₀, WeilData.star_j, star_ofNat]
      ring
    rw [hst, map_sub, map_one]
  intro heq
  rw [h_sum i, h_sum j] at heq
  exact phi_traceOne_add_ne_one i j (by linear_combination -heq)

/-- **1-variable trace-one Picard ratio on `A` itself (ZERO `A × A` product scheme):**
`(f(Z)² · f(β Z) / f((1 + β) Z)) ^ m` in `(MvPowerSeries X ℂ)ˣ`.
Matches the algebraic line bundle `(L^2 ⊗ b^* L ⊗ (c^* L)⁻¹)^m` on `A` for any endomorphism
`b = β • 𝟙 A`, `c = (1 + β) • 𝟙 A` with `β + star β = 1` (`m = 1` from `HasTraceOnePicardLaw`,
or `m = 2` universally for every symmetric rigidified line bundle on both source and conjugate
fibres regardless of `W.j`). -/
noncomputable def traceOneRatioPow {X : Type*} (m : ℕ) (f : (MvPowerSeries X ℂ)ˣ)
    (β : X → ℂ) : (MvPowerSeries X ℂ)ˣ :=
  (f ^ 2 * Units.map (MvPowerSeries.rescale β).toMonoidHom f /
    Units.map (MvPowerSeries.rescale (fun i ↦ 1 + β i)).toMonoidHom f) ^ m

lemma constantCoeff_traceOneRatioPow {X : Type*} (m : ℕ) (f : (MvPowerSeries X ℂ)ˣ)
    (hf0 : MvPowerSeries.constantCoeff f.val = 1) (β : X → ℂ) :
    MvPowerSeries.constantCoeff (traceOneRatioPow m f β).val = 1 := by
  have hresc (c : X → ℂ) :
      MvPowerSeries.constantCoeff (Units.map (MvPowerSeries.rescale c).toMonoidHom f).val = 1 := by
    change MvPowerSeries.constantCoeff (MvPowerSeries.rescale c f.val) = 1
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_rescale]
    simpa [MvPowerSeries.coeff_zero_eq_constantCoeff] using hf0
  have hinv : MvPowerSeries.constantCoeff
      ((Units.map (MvPowerSeries.rescale (fun i ↦ 1 + β i)).toMonoidHom f)⁻¹).val = 1 := by
    have h1 := congrArg MvPowerSeries.constantCoeff
      (Units.map (MvPowerSeries.rescale (fun i ↦ 1 + β i)).toMonoidHom f).inv_val
    change MvPowerSeries.constantCoeff (_ * _) = MvPowerSeries.constantCoeff 1 at h1
    rw [map_mul, hresc, mul_one, map_one] at h1
    exact h1
  change MvPowerSeries.constantCoeff
    ((f.val ^ 2 * (Units.map (MvPowerSeries.rescale β).toMonoidHom f).val *
      ((Units.map (MvPowerSeries.rescale (fun i ↦ 1 + β i)).toMonoidHom f)⁻¹).val) ^ m) = 1
  rw [map_pow, map_mul, map_mul, map_pow, hf0, hresc, hinv]
  norm_num

private lemma constantCoeff_pderiv_mul_of_one {Y : Type*} (A B : MvPowerSeries Y ℂ)
    (hA0 : MvPowerSeries.constantCoeff A = 1) (hB0 : MvPowerSeries.constantCoeff B = 1) (i : Y) :
    MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i (A * B)) =
      MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i A) +
        MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i B) := by
  rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hA0, hB0]
  ring

private lemma constantCoeff_pderiv_pow_of_one {Y : Type*} (A : MvPowerSeries Y ℂ)
    (hA0 : MvPowerSeries.constantCoeff A = 1) (n : ℕ) (i : Y) :
    MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i (A ^ n)) =
      (n : ℂ) * MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i A) := by
  induction n with
  | zero =>
    simp [Derivation.map_one_eq_zero]
  | succ k ih =>
    rw [pow_succ, constantCoeff_pderiv_mul_of_one (A ^ k) A (by rw [map_pow, hA0, one_pow]) hA0 i, ih]
    push_cast
    ring

private lemma constantCoeff_pderiv_inv_of_one {Y : Type*} (u : (MvPowerSeries Y ℂ)ˣ)
    (hu0 : MvPowerSeries.constantCoeff u.val = 1) (i : Y) :
    MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i u⁻¹.val) =
      -MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i u.val) := by
  have hinv0 : MvPowerSeries.constantCoeff u⁻¹.val = 1 := by
    have h1 := congrArg MvPowerSeries.constantCoeff u.inv_val
    change MvPowerSeries.constantCoeff (u⁻¹.val * u.val) = MvPowerSeries.constantCoeff 1 at h1
    rw [map_mul, hu0, mul_one, map_one] at h1
    exact h1
  have h1 := congrArg (fun F ↦ MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i F)) u.inv_val
  change MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i (u⁻¹.val * u.val)) =
    MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i 1) at h1
  rw [constantCoeff_pderiv_mul_of_one u⁻¹.val u.val hinv0 hu0 i, Derivation.map_one_eq_zero,
    MvPowerSeries.constantCoeff_zero] at h1
  linear_combination h1

private lemma constantCoeff_pderiv_rescale {Y : Type*} (c : Y → ℂ) (F : MvPowerSeries Y ℂ) (i : Y) :
    MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i (MvPowerSeries.rescale c F)) =
      c i * MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i F) := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_pderiv,
    MvPowerSeries.coeff_pderiv, zero_add, MvPowerSeries.coeff_rescale,
    Finsupp.prod_single_index (by simp), pow_one]
  ring

private lemma constantCoeff_pderiv_pderiv_rescale {Y : Type*} (c : Y → ℂ)
    (F : MvPowerSeries Y ℂ) (i j : Y) :
    MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (MvPowerSeries.pderiv i (MvPowerSeries.rescale c F))) =
      c i * c j * MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (MvPowerSeries.pderiv i F)) := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_pderiv,
    MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv,
    zero_add, MvPowerSeries.coeff_rescale,
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), pow_one, pow_one]
  ring

private lemma logHessian_pow {Y : Type*} (u : (MvPowerSeries Y ℂ)ˣ) (n : ℕ) (p q : Y) :
    logHessian (u ^ n) p q = (n : ℂ) • logHessian u p q := by
  induction n with
  | zero =>
    simp [logHessian, pow_zero, Derivation.map_one_eq_zero]
  | succ k ih =>
    rw [pow_succ, logHessian_mul, ih]
    push_cast
    rw [add_smul, one_smul]

private lemma constantCoeff_logHessian_rescale {Y : Type*} (c : Y → ℂ)
    (f : (MvPowerSeries Y ℂ)ˣ) (i j : Y) :
    MvPowerSeries.constantCoeff (logHessian (Units.map (MvPowerSeries.rescale c).toMonoidHom f) i j) =
      c i * c j * MvPowerSeries.constantCoeff (logHessian f i j) := by
  rw [constantCoeff_logHessian_formula, constantCoeff_logHessian_formula]
  have hinv0 : MvPowerSeries.constantCoeff ((Units.map (MvPowerSeries.rescale c).toMonoidHom f)⁻¹).val =
      MvPowerSeries.constantCoeff f⁻¹.val := by
    change MvPowerSeries.constantCoeff (MvPowerSeries.rescale c f⁻¹.val) = _
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_rescale]
    simp [MvPowerSeries.coeff_zero_eq_constantCoeff]
  change _ * MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (MvPowerSeries.pderiv i (MvPowerSeries.rescale c f.val))) -
      _ ^ 2 * MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i (MvPowerSeries.rescale c f.val)) *
        MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (MvPowerSeries.rescale c f.val)) = _
  rw [hinv0, constantCoeff_pderiv_pderiv_rescale, constantCoeff_pderiv_rescale,
    constantCoeff_pderiv_rescale]
  ring

/-- **Exact degree-1 origin derivative of `traceOneRatioPow m f β`:**
`constantCoeff (pderiv i (traceOneRatioPow m f β)) = m * constantCoeff (pderiv i f)`.
Because `2 + β_i - (1 + β_i) = 1`, the degree-1 derivatives of `f` are recovered directly without
any `N = 2` cubical equation! -/
lemma constantCoeff_pderiv_traceOneRatioPow {X : Type*} (m : ℕ) (f : (MvPowerSeries X ℂ)ˣ)
    (hf0 : MvPowerSeries.constantCoeff f.val = 1) (β : X → ℂ) (i : X) :
    MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i (traceOneRatioPow m f β).val) =
      (m : ℂ) * MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i f.val) := by
  let fβ : (MvPowerSeries X ℂ)ˣ := Units.map (MvPowerSeries.rescale β).toMonoidHom f
  let f1β : (MvPowerSeries X ℂ)ˣ := Units.map (MvPowerSeries.rescale (fun r ↦ 1 + β r)).toMonoidHom f
  have hresc0 (c : X → ℂ) :
      MvPowerSeries.constantCoeff (Units.map (MvPowerSeries.rescale c).toMonoidHom f).val = 1 := by
    change MvPowerSeries.constantCoeff (MvPowerSeries.rescale c f.val) = 1
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_rescale]
    simpa [MvPowerSeries.coeff_zero_eq_constantCoeff] using hf0
  have hbase0 : MvPowerSeries.constantCoeff ((f ^ 2 * fβ / f1β : (MvPowerSeries X ℂ)ˣ).val) = 1 := by
    simpa [traceOneRatioPow, pow_one, fβ, f1β] using constantCoeff_traceOneRatioPow 1 f hf0 β
  have hinv0 : MvPowerSeries.constantCoeff f1β⁻¹.val = 1 := by
    have h1 := congrArg MvPowerSeries.constantCoeff f1β.inv_val
    change MvPowerSeries.constantCoeff (f1β⁻¹.val * f1β.val) = MvPowerSeries.constantCoeff 1 at h1
    rw [map_mul, hresc0, mul_one, map_one] at h1
    exact h1
  change MvPowerSeries.constantCoeff
    (MvPowerSeries.pderiv i ((f ^ 2 * fβ / f1β : (MvPowerSeries X ℂ)ˣ).val ^ m)) = _
  rw [constantCoeff_pderiv_pow_of_one _ hbase0 m i]
  change (m : ℂ) * MvPowerSeries.constantCoeff
    (MvPowerSeries.pderiv i ((f.val ^ 2 * fβ.val) * f1β⁻¹.val)) = _
  rw [constantCoeff_pderiv_mul_of_one (f.val ^ 2 * fβ.val) f1β⁻¹.val
      (by rw [map_mul, map_pow, hf0, hresc0]; norm_num) hinv0 i,
    constantCoeff_pderiv_mul_of_one (f.val ^ 2) fβ.val (by rw [map_pow, hf0, one_pow]) (hresc0 β) i,
    constantCoeff_pderiv_pow_of_one f.val hf0 2 i,
    constantCoeff_pderiv_inv_of_one f1β (hresc0 _) i]
  change (m : ℂ) * (((2 : ℕ) : ℂ) * MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i f.val) +
      MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i (MvPowerSeries.rescale β f.val)) +
      -MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i (MvPowerSeries.rescale (fun r ↦ 1 + β r) f.val))) = _
  rw [constantCoeff_pderiv_rescale, constantCoeff_pderiv_rescale]
  push_cast
  ring

/-- **Exact degree-2 origin log-Hessian of `traceOneRatioPow m f β`:**
`constantCoeff (logHessian (traceOneRatioPow m f β) i j) = m * (1 - β i - β j) * constantCoeff (logHessian f i j)`. -/
lemma constantCoeff_logHessian_traceOneRatioPow {X : Type*} (m : ℕ) (f : (MvPowerSeries X ℂ)ˣ)
    (β : X → ℂ) (i j : X) :
    MvPowerSeries.constantCoeff (logHessian (traceOneRatioPow m f β) i j) =
      (m : ℂ) * (1 - β i - β j) * MvPowerSeries.constantCoeff (logHessian f i j) := by
  rw [traceOneRatioPow, logHessian_pow, logHessian_div, logHessian_mul, logHessian_pow]
  simp only [MvPowerSeries.smul_eq_C_mul, map_mul, map_sub, map_add, MvPowerSeries.constantCoeff_C,
    constantCoeff_logHessian_rescale]
  push_cast
  ring

private lemma logHessian_prod {X ι : Type*} (s : Finset ι)
    (f : ι → (MvPowerSeries X ℂ)ˣ) (i j : X) :
    logHessian (∏ c ∈ s, f c) i j = ∑ c ∈ s, logHessian (f c) i j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [logHessian, Derivation.map_one_eq_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, logHessian_mul, ih]

/-- **Exact origin log-Hessian identity for CM-polarized comparison maps (`C-CONJ-MAPS` /
`C-CONJ-JETS`):**
If two normalized local theta frames `f₁ ∈ (MvPowerSeries X ℂ)ˣ` and `f₂ ∈ (MvPowerSeries X' ℂ)ˣ`
are intertwined along a monomial/permuted-diagonal comparison tangent map `(e : X ≃ X', d : X' → ℂ)`
and CM polarization `M • f^* L₂ = ∑_{c ∈ s} (b c • 𝟙)^* L₁` by an algebraic pullback frame
`W ∈ (MvPowerSeries X ℂ)ˣ`,
`(rename e.symm (rescale d f₂)) ^ M * W = ∏ c ∈ s, rescale (b c) f₁`,
then at the origin every log-Hessian entry satisfies
`M * d (e i) * d (e j) * H(f₂)(e i, e j) + H(W)(i, j) = (∑ c ∈ s, b c i * b c j) * H(f₁)(i, j)`. -/
lemma constantCoeff_logHessian_cmPolarized_eq {X X' ι : Type*} (e : X ≃ X')
    (d : X' → ℂ) (M : ℕ) (s : Finset ι) (b : ι → X → ℂ)
    (f₁ W : (MvPowerSeries X ℂ)ˣ) (f₂ : (MvPowerSeries X' ℂ)ˣ)
    (h_eq :
      (Units.map (MvPowerSeries.rename e.symm).toMonoidHom
          (Units.map (MvPowerSeries.rescale d).toMonoidHom f₂)) ^ M * W =
        ∏ c ∈ s, Units.map (MvPowerSeries.rescale (b c)).toMonoidHom f₁)
    (i j : X) :
    (M : ℂ) * (d (e i) * d (e j)) * MvPowerSeries.constantCoeff (logHessian f₂ (e i) (e j)) +
        MvPowerSeries.constantCoeff (logHessian W i j) =
      (∑ c ∈ s, b c i * b c j) * MvPowerSeries.constantCoeff (logHessian f₁ i j) := by
  have hH := congrArg (fun u ↦ MvPowerSeries.constantCoeff (logHessian u i j)) h_eq
  rw [logHessian_mul, logHessian_pow, logHessian_prod, map_add, map_sum,
    MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.constantCoeff_C,
    constantCoeff_logHessian_rename, constantCoeff_logHessian_rescale] at hH
  simp_rw [constantCoeff_logHessian_rescale] at hH
  rw [← Finset.sum_mul] at hH
  simpa only [mul_assoc] using hH

/-- Exact degree-1 directional Taylor coefficient formula in terms of origin first partial
derivatives:
`PowerSeries.coeff 1 (rename (fun _ ↦ ()) (rescale v F)) = ∑ i, v i * constantCoeff (pderiv i F)`. -/
lemma coeff_one_alongLine_eq_sum_pderiv {X : Type*} [Fintype X] (v : X → ℂ)
    (F : MvPowerSeries X ℂ) :
    PowerSeries.coeff 1 (MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale v F)) =
      ∑ i : X, v i * MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i F) := by
  classical
  let S : Finset (X →₀ ℕ) :=
    (Filter.TendstoCofinite.finite_preimage_singleton
      (Finsupp.mapDomain (fun _ : X ↦ ())) (Finsupp.single () 1)).toFinset
  have h_lhs :
      PowerSeries.coeff 1 (MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale v F)) =
        ∑ α ∈ S, (α.prod fun i k ↦ v i ^ k) * MvPowerSeries.coeff α F := by
    change MvPowerSeries.coeff (Finsupp.single () 1)
        (MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale v F)) = _
    rw [MvPowerSeries.coeff_rename]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPowerSeries.coeff_rescale]
  rw [h_lhs]
  have hS_eq : S = Finset.univ.image (fun i : X ↦ Finsupp.single i 1) := by
    ext α
    simp only [S, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hm
      have hdeg : α.degree = 1 := by
        have h0 := congrArg (fun f : Unit →₀ ℕ ↦ f ()) hm
        rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h0
        simpa [Finsupp.degree_eq_sum, Finset.sum_apply] using h0
      have hα0 : α ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
      obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.1 hα0
      simp only [Finsupp.zero_apply] at hi₀
      refine ⟨i₀, ?_⟩
      have hle : Finsupp.single i₀ 1 ≤ α := fun x ↦ by
        by_cases hx : x = i₀
        · subst hx; simp only [Finsupp.single_eq_same]; omega
        · simp [hx]
      have hsub0 : α - Finsupp.single i₀ 1 = 0 := (Finsupp.degree_eq_zero_iff _).1 (by
        have := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
        rw [map_add, Finsupp.degree_single, hdeg] at this; omega)
      have := tsub_add_cancel_of_le hle; rw [hsub0, zero_add] at this; exact this
    · rintro ⟨i₀, rfl⟩
      rw [Finsupp.mapDomain_single]
  rw [hS_eq, Finset.sum_image (fun a _ b _ h ↦ by
    have := congrArg (fun f : X →₀ ℕ ↦ f a) h
    by_contra hne
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at this
    exact one_ne_zero this)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.prod_single_index (by simp), pow_one, ← MvPowerSeries.coeff_zero_eq_constantCoeff,
    MvPowerSeries.coeff_pderiv, zero_add]
  simp

private lemma pderiv_comm_const {X : Type*} (F : MvPowerSeries X ℂ) (i j : X) :
    MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (MvPowerSeries.pderiv i F)) =
      MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i (MvPowerSeries.pderiv j F)) := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_pderiv,
    MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv]
  simp only [zero_add]
  rw [add_comm (Finsupp.single j 1)]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne (Ne.symm hij)]

private lemma logHessian_symm_const {X : Type*} (u : (MvPowerSeries X ℂ)ˣ)
    (hu0 : MvPowerSeries.constantCoeff u.val = 1) (i j : X) :
    MvPowerSeries.constantCoeff (logHessian u i j) =
      MvPowerSeries.constantCoeff (logHessian u j i) := by
  rw [constantCoeff_logHessian_eq_sub u hu0 i j, constantCoeff_logHessian_eq_sub u hu0 j i,
    pderiv_comm_const u.val i j, mul_comm]

private lemma two_coeff_two_sub_coeff_one_sq_alongLine {X : Type*} [Fintype X]
    (u : (MvPowerSeries X ℂ)ˣ) (hu0 : MvPowerSeries.constantCoeff u.val = 1) (v : X → ℂ) :
    2 * PowerSeries.coeff 2 (MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale v u.val)) -
        PowerSeries.coeff 1 (MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale v u.val)) ^ 2 =
      ∑ i : X, ∑ j : X, v i * v j * MvPowerSeries.constantCoeff (logHessian u i j) := by
  rw [coeff_two_alongLine_eq_half_sum_pderiv, coeff_one_alongLine_eq_sum_pderiv]
  have h1 : 2 * ((1 / 2 : ℂ) * ∑ i : X, ∑ j : X, v i * v j *
        MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (MvPowerSeries.pderiv i u.val))) =
      ∑ i : X, ∑ j : X, v i * v j *
        MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (MvPowerSeries.pderiv i u.val)) := by
    ring
  have h2 : (∑ i : X, v i * MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i u.val)) ^ 2 =
      ∑ i : X, ∑ j : X, v i * v j *
        (MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i u.val) *
          MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j u.val)) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [constantCoeff_logHessian_eq_sub u hu0 i j]
  ring

private lemma sum_pair_logHessian {Y : Type*} [Fintype Y] [DecidableEq Y]
    (w : (MvPowerSeries Y ℂ)ˣ) (hw0 : MvPowerSeries.constantCoeff w.val = 1)
    (a b : Y) (hab : a ≠ b) :
    ∑ r : Y, ∑ t : Y, (Pi.single a (1 : ℂ) + Pi.single b (1 : ℂ) : Y → ℂ) r *
        (Pi.single a (1 : ℂ) + Pi.single b (1 : ℂ) : Y → ℂ) t *
        MvPowerSeries.constantCoeff (logHessian w r t) =
      MvPowerSeries.constantCoeff (logHessian w a a) +
        MvPowerSeries.constantCoeff (logHessian w b b) +
        2 * MvPowerSeries.constantCoeff (logHessian w a b) := by
  have h_inner (r : Y) :
      ∑ t : Y, (Pi.single a (1 : ℂ) + Pi.single b (1 : ℂ) : Y → ℂ) r *
          (Pi.single a (1 : ℂ) + Pi.single b (1 : ℂ) : Y → ℂ) t *
          MvPowerSeries.constantCoeff (logHessian w r t) =
        (Pi.single a (1 : ℂ) + Pi.single b (1 : ℂ) : Y → ℂ) r *
          (MvPowerSeries.constantCoeff (logHessian w r a) +
            MvPowerSeries.constantCoeff (logHessian w r b)) := by
    rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hab]
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hab,
        Pi.single_eq_of_ne (Ne.symm hab), add_zero, zero_add]
      ring
    · intro t _ ht
      have hta : t ≠ a := fun h ↦ ht (by simp [h])
      have htb : t ≠ b := fun h ↦ ht (by simp [h])
      simp [Pi.single_eq_of_ne hta, Pi.single_eq_of_ne htb]
  simp_rw [h_inner]
  rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair hab]
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hab,
      Pi.single_eq_of_ne (Ne.symm hab), add_zero, zero_add]
    rw [logHessian_symm_const w hw0 b a]
    ring
  · intro r _ hr
    have hra : r ≠ a := fun h ↦ hr (by simp [h])
    have hrb : r ≠ b := fun h ↦ hr (by simp [h])
    simp [Pi.single_eq_of_ne hra, Pi.single_eq_of_ne hrb]

private lemma sum_pair_pderiv {Y : Type*} [Fintype Y] [DecidableEq Y]
    (F : MvPowerSeries Y ℂ) (a b : Y) (hab : a ≠ b) :
    ∑ r : Y, (Pi.single a (1 : ℂ) + Pi.single b (1 : ℂ) : Y → ℂ) r *
        MvPowerSeries.constantCoeff (MvPowerSeries.pderiv r F) =
      MvPowerSeries.constantCoeff (MvPowerSeries.pderiv a F) +
        MvPowerSeries.constantCoeff (MvPowerSeries.pderiv b F) := by
  rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair hab]
    simp [Pi.single_eq_of_ne hab, Pi.single_eq_of_ne (Ne.symm hab)]
  · intro r _ hr
    have hra : r ≠ a := fun h ↦ hr (by simp [h])
    have hrb : r ≠ b := fun h ↦ hr (by simp [h])
    simp [Pi.single_eq_of_ne hra, Pi.single_eq_of_ne hrb]

/-- **Degree-1 AND Degree-2 origin conjugation purely from 1-variable `traceOneRatioPow` along
standard basis rays `Pi.single i 1` and pair rays `Pi.single i 1 + Pi.single j 1` (ZERO `A × A`,
ZERO `h_deg1`, ZERO multivariate formal points!):**
For normalized units `f, f'` (`constantCoeff = 1`), any `m ≠ 0`, and any trace-one eigenvalues
`β, β'` with `∀ i, σ (β i) = β' (e i)` and `∀ i j, β i + β j ≠ 1`:
checking `coeff 1` and `coeff 2` of `alongLine v (traceOneRatioPow m f β)` ONLY on the `ℕ`-valued
rays `v = Pi.single i 1` and `v = Pi.single i 1 + Pi.single j 1` simultaneously forces BOTH:
1. every first partial derivative `constantCoeff (pderiv i f.val)` to conjugate under `(σ, e)`; and
2. every second partial derivative `constantCoeff (pderiv j (pderiv i f.val))` to conjugate under
   `(σ, e)`. -/
theorem pderiv_and_pderiv_pderiv_map_eq_of_traceOneRatioPow_alongBasis
    {X X' : Type*} [Fintype X] [Fintype X'] [DecidableEq X] [DecidableEq X']
    (σ : ℂ ≃+* ℂ) (e : X ≃ X') (m : ℕ) (hm : m ≠ 0)
    (f : (MvPowerSeries X ℂ)ˣ) (f' : (MvPowerSeries X' ℂ)ˣ)
    (hf0 : MvPowerSeries.constantCoeff f.val = 1)
    (hf'0 : MvPowerSeries.constantCoeff f'.val = 1)
    {β : X → ℂ} {β' : X' → ℂ}
    (hβ : ∀ i, σ (β i) = β' (e i))
    (hβ_ne : ∀ i j, β i + β j ≠ 1)
    (h_deg1_single : ∀ i : X,
      σ (PowerSeries.coeff 1 (MvPowerSeries.rename (fun _ : X ↦ ())
        (MvPowerSeries.rescale (Pi.single i (1 : ℂ)) (traceOneRatioPow m f β).val))) =
      PowerSeries.coeff 1 (MvPowerSeries.rename (fun _ : X' ↦ ())
        (MvPowerSeries.rescale (Pi.single (e i) (1 : ℂ)) (traceOneRatioPow m f' β').val)))
    (h_deg2_single : ∀ i : X,
      σ (PowerSeries.coeff 2 (MvPowerSeries.rename (fun _ : X ↦ ())
        (MvPowerSeries.rescale (Pi.single i (1 : ℂ)) (traceOneRatioPow m f β).val))) =
      PowerSeries.coeff 2 (MvPowerSeries.rename (fun _ : X' ↦ ())
        (MvPowerSeries.rescale (Pi.single (e i) (1 : ℂ)) (traceOneRatioPow m f' β').val)))
    (h_deg2_pair : ∀ i j : X,
      σ (PowerSeries.coeff 2 (MvPowerSeries.rename (fun _ : X ↦ ())
        (MvPowerSeries.rescale (Pi.single i (1 : ℂ) + Pi.single j (1 : ℂ)) (traceOneRatioPow m f β).val))) =
      PowerSeries.coeff 2 (MvPowerSeries.rename (fun _ : X' ↦ ())
        (MvPowerSeries.rescale (Pi.single (e i) (1 : ℂ) + Pi.single (e j) (1 : ℂ))
          (traceOneRatioPow m f' β').val))) :
    (∀ i : X,
      σ (MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i f.val)) =
        MvPowerSeries.constantCoeff (MvPowerSeries.pderiv (e i) f'.val)) ∧
    (∀ i j : X,
      σ (MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (MvPowerSeries.pderiv i f.val))) =
        MvPowerSeries.constantCoeff (MvPowerSeries.pderiv (e j) (MvPowerSeries.pderiv (e i) f'.val))) := by
  let u := traceOneRatioPow m f β
  let u' := traceOneRatioPow m f' β'
  have hu0 : MvPowerSeries.constantCoeff u.val = 1 := constantCoeff_traceOneRatioPow m f hf0 β
  have hu'0 : MvPowerSeries.constantCoeff u'.val = 1 := constantCoeff_traceOneRatioPow m f' hf'0 β'
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have h_deg1 : ∀ i : X,
      σ (MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i f.val)) =
        MvPowerSeries.constantCoeff (MvPowerSeries.pderiv (e i) f'.val) := by
    intro i
    have h1 := h_deg1_single i
    rw [coeff_one_alongLine_eq_sum_pderiv, coeff_one_alongLine_eq_sum_pderiv] at h1
    have hsumL : ∑ r : X, (Pi.single i (1 : ℂ) : X → ℂ) r * MvPowerSeries.constantCoeff (MvPowerSeries.pderiv r u.val) =
        MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i u.val) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hri; simp [Pi.single_eq_of_ne hri]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsumR : ∑ r : X', (Pi.single (e i) (1 : ℂ) : X' → ℂ) r * MvPowerSeries.constantCoeff (MvPowerSeries.pderiv r u'.val) =
        MvPowerSeries.constantCoeff (MvPowerSeries.pderiv (e i) u'.val) := by
      rw [Finset.sum_eq_single (e i)]
      · simp
      · intro r _ hri; simp [Pi.single_eq_of_ne hri]
      · intro hi; exact absurd (Finset.mem_univ (e i)) hi
    rw [hsumL, hsumR, constantCoeff_pderiv_traceOneRatioPow m f hf0 β i,
      constantCoeff_pderiv_traceOneRatioPow m f' hf'0 β' (e i), map_mul, map_natCast] at h1
    exact mul_left_cancel₀ hmC h1
  have h_q_single (i : X) :
      σ (MvPowerSeries.constantCoeff (logHessian u i i)) =
        MvPowerSeries.constantCoeff (logHessian u' (e i) (e i)) := by
    have hqL := two_coeff_two_sub_coeff_one_sq_alongLine u hu0 (Pi.single i (1 : ℂ))
    have hqR := two_coeff_two_sub_coeff_one_sq_alongLine u' hu'0 (Pi.single (e i) (1 : ℂ))
    have hsL : ∑ r : X, ∑ t : X, (Pi.single i (1 : ℂ) : X → ℂ) r * (Pi.single i (1 : ℂ) : X → ℂ) t *
        MvPowerSeries.constantCoeff (logHessian u r t) =
        MvPowerSeries.constantCoeff (logHessian u i i) := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro t _ hti; simp [Pi.single_eq_of_ne hti]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro r _ hri; simp [Pi.single_eq_of_ne hri]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsR : ∑ r : X', ∑ t : X', (Pi.single (e i) (1 : ℂ) : X' → ℂ) r * (Pi.single (e i) (1 : ℂ) : X' → ℂ) t *
        MvPowerSeries.constantCoeff (logHessian u' r t) =
        MvPowerSeries.constantCoeff (logHessian u' (e i) (e i)) := by
      rw [Finset.sum_eq_single (e i)]
      · rw [Finset.sum_eq_single (e i)]
        · simp
        · intro t _ hti; simp [Pi.single_eq_of_ne hti]
        · intro hi; exact absurd (Finset.mem_univ (e i)) hi
      · intro r _ hri; simp [Pi.single_eq_of_ne hri]
      · intro hi; exact absurd (Finset.mem_univ (e i)) hi
    rw [hsL] at hqL
    rw [hsR] at hqR
    rw [← hqL, ← hqR, map_sub, map_mul, map_ofNat, map_pow, h_deg2_single i, h_deg1_single i]
  have h_q_all (i j : X) :
      σ (MvPowerSeries.constantCoeff (logHessian u i j)) =
        MvPowerSeries.constantCoeff (logHessian u' (e i) (e j)) := by
    by_cases hij : i = j
    · subst hij; exact h_q_single i
    · have hqL := two_coeff_two_sub_coeff_one_sq_alongLine u hu0
        (Pi.single i (1 : ℂ) + Pi.single j (1 : ℂ))
      have hqR := two_coeff_two_sub_coeff_one_sq_alongLine u' hu'0
        (Pi.single (e i) (1 : ℂ) + Pi.single (e j) (1 : ℂ))
      rw [sum_pair_logHessian u hu0 i j hij] at hqL
      rw [sum_pair_logHessian u' hu'0 (e i) (e j) (e.injective.ne hij)] at hqR
      have h_deg1_pair :
          σ (PowerSeries.coeff 1 (MvPowerSeries.rename (fun _ : X ↦ ())
            (MvPowerSeries.rescale (Pi.single i (1 : ℂ) + Pi.single j (1 : ℂ)) u.val))) =
          PowerSeries.coeff 1 (MvPowerSeries.rename (fun _ : X' ↦ ())
            (MvPowerSeries.rescale (Pi.single (e i) (1 : ℂ) + Pi.single (e j) (1 : ℂ)) u'.val)) := by
        rw [coeff_one_alongLine_eq_sum_pderiv, coeff_one_alongLine_eq_sum_pderiv,
          sum_pair_pderiv u.val i j hij, sum_pair_pderiv u'.val (e i) (e j) (e.injective.ne hij),
          map_add,
          constantCoeff_pderiv_traceOneRatioPow m f hf0 β i,
          constantCoeff_pderiv_traceOneRatioPow m f hf0 β j,
          constantCoeff_pderiv_traceOneRatioPow m f' hf'0 β' (e i),
          constantCoeff_pderiv_traceOneRatioPow m f' hf'0 β' (e j),
          map_mul, map_mul, map_natCast, h_deg1 i, h_deg1 j]
      have h_sum_eq :
          σ (MvPowerSeries.constantCoeff (logHessian u i i) +
              MvPowerSeries.constantCoeff (logHessian u j j) +
              2 * MvPowerSeries.constantCoeff (logHessian u i j)) =
            MvPowerSeries.constantCoeff (logHessian u' (e i) (e i)) +
              MvPowerSeries.constantCoeff (logHessian u' (e j) (e j)) +
              2 * MvPowerSeries.constantCoeff (logHessian u' (e i) (e j)) := by
        rw [← hqL, ← hqR, map_sub, map_mul, map_ofNat, map_pow, h_deg2_pair i j, h_deg1_pair]
      rw [map_add, map_add, map_mul, map_ofNat, h_q_single i, h_q_single j] at h_sum_eq
      have h2_eq : (2 : ℂ) * σ (MvPowerSeries.constantCoeff (logHessian u i j)) =
          (2 : ℂ) * MvPowerSeries.constantCoeff (logHessian u' (e i) (e j)) := by
        linear_combination h_sum_eq
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2_eq
  refine ⟨h_deg1, fun i j ↦ ?_⟩
  have hlog : σ (MvPowerSeries.constantCoeff (logHessian f i j)) =
      MvPowerSeries.constantCoeff (logHessian f' (e i) (e j)) := by
    have hq := h_q_all i j
    rw [constantCoeff_logHessian_traceOneRatioPow, constantCoeff_logHessian_traceOneRatioPow,
      map_mul, map_mul, map_natCast, map_sub, map_sub, map_one, hβ i, hβ j] at hq
    have hne : (m : ℂ) * (1 - β' (e i) - β' (e j)) ≠ 0 := by
      refine mul_ne_zero hmC ?_
      rw [← hβ i, ← hβ j, ← map_one σ, ← map_sub σ, ← map_sub σ]
      exact (map_ne_zero σ).2 fun h0 ↦ hβ_ne i j (by linear_combination -h0)
    exact mul_left_cancel₀ hne hq
  rw [constantCoeff_logHessian_eq_sub f hf0 i j, constantCoeff_logHessian_eq_sub f' hf'0 (e i) (e j),
    map_sub, map_mul, h_deg1 i, h_deg1 j] at hlog
  linear_combination hlog

/-- **1-variable directional quadratic-coefficient conjugation from 1-variable `traceOneRatioPow`
on standard basis & pair rays (ZERO `h_deg1`, ZERO `A × A`):**
Directly discharges `σ (coeff 2 (alongLine v f)) = coeff 2 (alongLine v' f')` along EVERY pair of
`σ`-conjugate directions `(v, v')`! -/
theorem coeff_two_alongLine_map_eq_of_traceOneRatioPow_alongBasis
    {X X' : Type*} [Fintype X] [Fintype X'] [DecidableEq X] [DecidableEq X']
    (σ : ℂ ≃+* ℂ) (e : X ≃ X') (m : ℕ) (hm : m ≠ 0)
    (f : (MvPowerSeries X ℂ)ˣ) (f' : (MvPowerSeries X' ℂ)ˣ)
    (hf0 : MvPowerSeries.constantCoeff f.val = 1)
    (hf'0 : MvPowerSeries.constantCoeff f'.val = 1)
    {β : X → ℂ} {β' : X' → ℂ}
    (hβ : ∀ i, σ (β i) = β' (e i))
    (hβ_ne : ∀ i j, β i + β j ≠ 1)
    (h_deg1_single : ∀ i : X,
      σ (PowerSeries.coeff 1 (MvPowerSeries.rename (fun _ : X ↦ ())
        (MvPowerSeries.rescale (Pi.single i (1 : ℂ)) (traceOneRatioPow m f β).val))) =
      PowerSeries.coeff 1 (MvPowerSeries.rename (fun _ : X' ↦ ())
        (MvPowerSeries.rescale (Pi.single (e i) (1 : ℂ)) (traceOneRatioPow m f' β').val)))
    (h_deg2_single : ∀ i : X,
      σ (PowerSeries.coeff 2 (MvPowerSeries.rename (fun _ : X ↦ ())
        (MvPowerSeries.rescale (Pi.single i (1 : ℂ)) (traceOneRatioPow m f β).val))) =
      PowerSeries.coeff 2 (MvPowerSeries.rename (fun _ : X' ↦ ())
        (MvPowerSeries.rescale (Pi.single (e i) (1 : ℂ)) (traceOneRatioPow m f' β').val)))
    (h_deg2_pair : ∀ i j : X,
      σ (PowerSeries.coeff 2 (MvPowerSeries.rename (fun _ : X ↦ ())
        (MvPowerSeries.rescale (Pi.single i (1 : ℂ) + Pi.single j (1 : ℂ)) (traceOneRatioPow m f β).val))) =
      PowerSeries.coeff 2 (MvPowerSeries.rename (fun _ : X' ↦ ())
        (MvPowerSeries.rescale (Pi.single (e i) (1 : ℂ) + Pi.single (e j) (1 : ℂ))
          (traceOneRatioPow m f' β').val)))
    (v : X → ℂ) (v' : X' → ℂ) (hv : ∀ i, σ (v i) = v' (e i)) :
    σ (PowerSeries.coeff 2 (MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale v f.val))) =
      PowerSeries.coeff 2 (MvPowerSeries.rename (fun _ : X' ↦ ()) (MvPowerSeries.rescale v' f'.val)) := by
  have h2 := (pderiv_and_pderiv_pderiv_map_eq_of_traceOneRatioPow_alongBasis σ e m hm f f' hf0 hf'0
    hβ hβ_ne h_deg1_single h_deg2_single h_deg2_pair).2
  rw [coeff_two_alongLine_eq_half_sum_pderiv, coeff_two_alongLine_eq_half_sum_pderiv,
    map_mul, map_div₀, map_one, map_ofNat, map_sum]
  congr 1
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_mul, hv i, hv j, h2 i j]

/-- Corollary of `coeff_two_alongLine_map_eq_of_traceOneRatioPow_alongBasis` when the full
multivariate `traceOneRatioPow` conjugates under `(σ, e)`. -/
theorem coeff_two_alongLine_map_eq_of_traceOneRatioPow
    {X X' : Type*} [Fintype X] [Fintype X']
    (σ : ℂ ≃+* ℂ) (e : X ≃ X') (m : ℕ) (hm : m ≠ 0)
    (f : (MvPowerSeries X ℂ)ˣ) (f' : (MvPowerSeries X' ℂ)ˣ)
    (hf0 : MvPowerSeries.constantCoeff f.val = 1)
    (hf'0 : MvPowerSeries.constantCoeff f'.val = 1)
    {β : X → ℂ} {β' : X' → ℂ}
    (hβ : ∀ i, σ (β i) = β' (e i))
    (hβ_ne : ∀ i j, β i + β j ≠ 1)
    (h_tr : (traceOneRatioPow m f β).val.map (σ : ℂ →+* ℂ) =
      (traceOneRatioPow m f' β').val.rename e.symm)
    (v : X → ℂ) (v' : X' → ℂ) (hv : ∀ i, σ (v i) = v' (e i)) :
    σ (PowerSeries.coeff 2 (MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale v f.val))) =
      PowerSeries.coeff 2 (MvPowerSeries.rename (fun _ : X' ↦ ()) (MvPowerSeries.rescale v' f'.val)) := by
  classical
  have h_along (w : X → ℂ) (w' : X' → ℂ) (hw : ∀ i, σ (w i) = w' (e i)) (d : ℕ) :
      σ (PowerSeries.coeff d (MvPowerSeries.rename (fun _ : X ↦ ())
        (MvPowerSeries.rescale w (traceOneRatioPow m f β).val))) =
      PowerSeries.coeff d (MvPowerSeries.rename (fun _ : X' ↦ ())
        (MvPowerSeries.rescale w' (traceOneRatioPow m f' β').val)) := by
    have hline := alongLine_map_eq_of_map_eq_rename σ e h_tr w w' hw
    have hc := congrArg (PowerSeries.coeff d) hline
    exact hc
  refine coeff_two_alongLine_map_eq_of_traceOneRatioPow_alongBasis σ e m hm f f' hf0 hf'0
    hβ hβ_ne ?_ ?_ ?_ v v' hv
  · intro i
    exact h_along (Pi.single i 1) (Pi.single (e i) 1) (fun r ↦ by
      by_cases hri : r = i
      · subst hri; simp
      · simp [Pi.single_eq_of_ne hri, Pi.single_eq_of_ne (e.injective.ne hri)]) 1
  · intro i
    exact h_along (Pi.single i 1) (Pi.single (e i) 1) (fun r ↦ by
      by_cases hri : r = i
      · subst hri; simp
      · simp [Pi.single_eq_of_ne hri, Pi.single_eq_of_ne (e.injective.ne hri)]) 2
  · intro i j
    exact h_along (Pi.single i 1 + Pi.single j 1) (Pi.single (e i) 1 + Pi.single (e j) 1) (fun r ↦ by
      simp only [Pi.add_apply, map_add]
      congr 1
      · by_cases hri : r = i
        · subst hri; simp
        · simp [Pi.single_eq_of_ne hri, Pi.single_eq_of_ne (e.injective.ne hri)]
      · by_cases hrj : r = j
        · subst hrj; simp
        · simp [Pi.single_eq_of_ne hrj, Pi.single_eq_of_ne (e.injective.ne hrj)]) 2

/-- **Automatic all-order `σ`-conjugation of the canonical normalized analytic theta frame `f`
from the `N = 2` cubical equation + 1-variable `traceOneRatioPow` on `A` itself (ZERO `A × A`!):**
Replaces the 2-variable `Fin 2 × X` Rosati ratio `rosatiRatio` by the 1-variable trace-one Picard
ratio `traceOneRatioPow m f β` (`m ≠ 0`, `∀ i j, β i + β j ≠ 1`). -/
theorem frameSeries_map_eq_rename_of_cubical_and_traceOneRatioPow
    {X X' : Type*} [Fintype X] [Fintype X']
    (σ : ℂ ≃+* ℂ) (e : X ≃ X') (m : ℕ) (hm : m ≠ 0)
    (f : (MvPowerSeries X ℂ)ˣ) (f' : (MvPowerSeries X' ℂ)ˣ)
    (hf0 : MvPowerSeries.constantCoeff f.val = 1)
    (hf'0 : MvPowerSeries.constantCoeff f'.val = 1)
    {g : MvPowerSeries X ℂ} {g' : MvPowerSeries X' ℂ}
    (h_cub : f.val ^ 4 = g * MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) f.val)
    (h_cub' : f'.val ^ 4 = g' * MvPowerSeries.rescale (fun _ : X' ↦ (2 : ℂ)) f'.val)
    (hg : g.map (σ : ℂ →+* ℂ) = g'.rename e.symm)
    {β : X → ℂ} {β' : X' → ℂ}
    (hβ : ∀ i, σ (β i) = β' (e i))
    (hβ_ne : ∀ i j, β i + β j ≠ 1)
    (h_tr : (traceOneRatioPow m f β).val.map (σ : ℂ →+* ℂ) =
      (traceOneRatioPow m f' β').val.rename e.symm) :
    f.val.map (σ : ℂ →+* ℂ) = f'.val.rename e.symm := by
  classical
  let h : (MvPowerSeries X ℂ)ˣ := Units.map (MvPowerSeries.map (σ : ℂ →+* ℂ)).toMonoidHom f
  let h' : (MvPowerSeries X ℂ)ˣ := Units.map (MvPowerSeries.rename e.symm).toMonoidHom f'
  let q : (MvPowerSeries X ℂ)ˣ := h / h'
  have hh0 : MvPowerSeries.constantCoeff h.val = 1 := by
    change MvPowerSeries.constantCoeff (f.val.map (σ : ℂ →+* ℂ)) = 1
    rw [MvPowerSeries.constantCoeff_map, hf0, map_one]
  have hh'0 : MvPowerSeries.constantCoeff h'.val = 1 := by
    change MvPowerSeries.constantCoeff (f'.val.rename e.symm) = 1
    rw [MvPowerSeries.constantCoeff_rename, hf'0]
  have hq0 : MvPowerSeries.constantCoeff q.val = 1 := by
    have h1 := congrArg MvPowerSeries.constantCoeff (show q.val * h'.val = h.val from by
      change (h / h' * h').val = h.val; rw [div_mul_cancel])
    rw [map_mul, hh'0, mul_one, hh0] at h1
    exact h1
  have h_resc_map (F : MvPowerSeries X ℂ) :
      (MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) F).map (σ : ℂ →+* ℂ) =
        MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) (F.map (σ : ℂ →+* ℂ)) := by
    ext α
    simp [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rescale, map_mul, Finsupp.prod, map_prod,
      map_pow, map_ofNat]
  have h_resc_rename (F' : MvPowerSeries X' ℂ) :
      (MvPowerSeries.rescale (fun _ : X' ↦ (2 : ℂ)) F').rename e.symm =
        MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) (F'.rename e.symm) := by
    ext α
    rw [coeff_rename_symm, MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_rescale,
      coeff_rename_symm]
    congr 1
    have hdeg : (α.mapDomain e).degree = α.degree := by simp
    rw [Finsupp.prod, Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    exact congrArg ((2 : ℂ) ^ ·) hdeg
  have hh_cub : h.val ^ 4 = g.map (σ : ℂ →+* ℂ) * MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) h.val := by
    change (f.val.map (σ : ℂ →+* ℂ)) ^ 4 =
      g.map (σ : ℂ →+* ℂ) * MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) (f.val.map (σ : ℂ →+* ℂ))
    have h1 := congrArg (MvPowerSeries.map (σ : ℂ →+* ℂ)) h_cub
    simpa only [map_pow, map_mul, h_resc_map] using h1
  have hh'_cub : h'.val ^ 4 = g.map (σ : ℂ →+* ℂ) * MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) h'.val := by
    change (f'.val.rename e.symm) ^ 4 =
      g.map (σ : ℂ →+* ℂ) * MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) (f'.val.rename e.symm)
    have h1 := congrArg (MvPowerSeries.rename e.symm) h_cub'
    simpa only [map_pow, map_mul, h_resc_rename, ← hg] using h1
  have hq_eq : q.val ^ 4 = MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) q.val := by
    have h_resc_h'_unit : IsUnit (MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) h'.val) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, ← MvPowerSeries.coeff_zero_eq_constantCoeff,
        MvPowerSeries.coeff_rescale]
      simp [hh'0]
    have h_g_eq : g.map (σ : ℂ →+* ℂ) =
        h'.val ^ 4 * (h_resc_h'_unit.unit⁻¹ : (MvPowerSeries X ℂ)ˣ).val := by
      have h1 := congrArg (· * (h_resc_h'_unit.unit⁻¹ : (MvPowerSeries X ℂ)ˣ).val) hh'_cub
      rw [mul_assoc, show MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) h'.val *
          (h_resc_h'_unit.unit⁻¹ : (MvPowerSeries X ℂ)ˣ).val = 1 from h_resc_h'_unit.unit.val_inv,
        mul_one] at h1
      exact h1.symm
    have h_mul : q.val ^ 4 * h'.val ^ 4 =
        MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) q.val * h'.val ^ 4 := by
      have hqh' : q.val * h'.val = h.val := by change (h / h' * h').val = h.val; rw [div_mul_cancel]
      have h_resc_qh : MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) q.val *
          MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) h'.val =
          MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) h.val := by
        rw [← map_mul, hqh']
      calc q.val ^ 4 * h'.val ^ 4
          = (q.val * h'.val) ^ 4 := (mul_pow _ _ _).symm
        _ = h.val ^ 4 := by rw [hqh']
        _ = g.map (σ : ℂ →+* ℂ) * MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) h.val := hh_cub
        _ = (h'.val ^ 4 * (h_resc_h'_unit.unit⁻¹ : (MvPowerSeries X ℂ)ˣ).val) *
              (MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) q.val *
                MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) h'.val) := by
            rw [h_g_eq, h_resc_qh]
        _ = MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) q.val * h'.val ^ 4 *
              (MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) h'.val *
                (h_resc_h'_unit.unit⁻¹ : (MvPowerSeries X ℂ)ˣ).val) := by ring
        _ = MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) q.val * h'.val ^ 4 := by
            rw [show MvPowerSeries.rescale (fun _ : X ↦ (2 : ℂ)) h'.val *
                (h_resc_h'_unit.unit⁻¹ : (MvPowerSeries X ℂ)ˣ).val = 1 from
                h_resc_h'_unit.unit.val_inv, mul_one]
    exact (h'.isUnit.pow 4).mul_right_cancel h_mul
  have h_deg1_eq (i : X) :
      MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i h.val) =
        MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i h'.val) := by
    have hL : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i h.val) =
        σ (MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i f.val)) := by
      change MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i (f.val.map (σ : ℂ →+* ℂ))) = _
      rw [pderiv_map_ringHom, MvPowerSeries.constantCoeff_map]
      rfl
    have hR : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i h'.val) =
        MvPowerSeries.constantCoeff (MvPowerSeries.pderiv (e i) f'.val) := by
      change MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i (f'.val.rename e.symm)) = _
      rw [pderiv_rename_equiv, MvPowerSeries.constantCoeff_rename]
    rw [hL, hR]
    have hpd := congrArg (fun F ↦ MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i F)) h_tr
    rw [pderiv_map_ringHom, MvPowerSeries.constantCoeff_map, pderiv_rename_equiv,
      MvPowerSeries.constantCoeff_rename, constantCoeff_pderiv_traceOneRatioPow m f hf0 β i,
      constantCoeff_pderiv_traceOneRatioPow m f' hf'0 β' (e i), map_mul, map_natCast] at hpd
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hm) hpd
  have h_log_eq (i j : X) :
      MvPowerSeries.constantCoeff (logHessian h i j) =
        MvPowerSeries.constantCoeff (logHessian h' i j) := by
    rw [constantCoeff_logHessian_map, constantCoeff_logHessian_rename]
    have h_u_eq : Units.map (MvPowerSeries.map (σ : ℂ →+* ℂ)).toMonoidHom (traceOneRatioPow m f β) =
        Units.map (MvPowerSeries.rename e.symm).toMonoidHom (traceOneRatioPow m f' β') :=
      Units.ext h_tr
    have h_lhs := constantCoeff_logHessian_map (σ : ℂ →+* ℂ) (traceOneRatioPow m f β) i j
    have h_rhs := constantCoeff_logHessian_rename e (traceOneRatioPow m f' β') i j
    have h_eq : (σ : ℂ →+* ℂ) (MvPowerSeries.constantCoeff (logHessian (traceOneRatioPow m f β) i j)) =
        MvPowerSeries.constantCoeff (logHessian (traceOneRatioPow m f' β') (e i) (e j)) := by
      rw [← h_lhs, h_u_eq]
      exact h_rhs
    have hβ' (r : X) : (σ : ℂ →+* ℂ) (β r) = β' (e r) := hβ r
    rw [constantCoeff_logHessian_traceOneRatioPow, constantCoeff_logHessian_traceOneRatioPow,
      map_mul, map_mul, map_natCast, map_sub, map_sub, map_one, hβ' i, hβ' j] at h_eq
    have hne : (m : ℂ) * (1 - β' (e i) - β' (e j)) ≠ 0 := by
      refine mul_ne_zero (Nat.cast_ne_zero.2 hm) ?_
      rw [← hβ' i, ← hβ' j, ← map_one (σ : ℂ →+* ℂ), ← map_sub, ← map_sub]
      exact (map_ne_zero (σ : ℂ →+* ℂ)).2 fun h0 ↦ hβ_ne i j (by linear_combination -h0)
    exact mul_left_cancel₀ hne h_eq
  have hq_deg1 (r : X) : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv r q.val) = 0 := by
    have hqh' : q.val * h'.val = h.val := by change (h / h' * h').val = h.val; rw [div_mul_cancel]
    have h1 := congrArg (fun F ↦ MvPowerSeries.constantCoeff (MvPowerSeries.pderiv r F)) hqh'
    rw [constantCoeff_pderiv_mul_of_one q.val h'.val hq0 hh'0 r, h_deg1_eq r] at h1
    linear_combination h1
  have hq_deg2 (i j : X) :
      MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (MvPowerSeries.pderiv i q.val)) = 0 := by
    have hq_hess : MvPowerSeries.constantCoeff (logHessian q i j) = 0 := by
      rw [show q = h / h' from rfl, logHessian_div, map_sub, h_log_eq i j, sub_self]
    rw [constantCoeff_logHessian_eq_sub q hq0 i j, hq_deg1 i, hq_deg1 j] at hq_hess
    linear_combination hq_hess
  have hq_one : q.val = 1 := mvPowerSeries_eq_one_of_pow_four_eq_rescale_two hq0 hq_eq hq_deg2
  have hqh' : q.val * h'.val = h.val := by change (h / h' * h').val = h.val; rw [div_mul_cancel]
  rw [hq_one, one_mul] at hqh'
  exact hqh'.symm

/-- **All-order, all-adelic rank-1 vacuum jet conjugation from 0-th order torsion values +
`N = 2`/`N²` cubical frames + 1-variable `traceOneRatioPow` on `A` itself (ZERO `A × A`!):**
Replaces the 2-variable `Fin 2 × X` Rosati ratio in `isJetConjugateToPi_finVec_of_zeroOrder_and_cubicalRosati`
with the 1-variable trace-one Picard ratio `traceOneRatioPow m f β` (`m ≠ 0`, `∀ i j, β i + β j ≠ 1`). -/
theorem isJetConjugateToPi_finVec_of_zeroOrder_and_cubicalTraceOne
    {E E' : Type} [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] [WeilData E']
    (V : Space E Unit 1) (V' : Space E' Unit 1) [V'.IsStd]
    {σ : ℂ ≃+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {s₀ : InfinitePlace E → ℂ} {t : InfinitePlace E' → ℂ}
    {β_ad : 𝔸f E →+ 𝔸f E'}
    (hβ_mem : ∀ {u : Unit → 𝔸f E}, u ∈ stdLattice E Unit → β_ad ∘ u ∈ stdLattice E' Unit)
    (h_semi : ∀ {u : Unit → 𝔸f E}, u ∈ stdLattice E Unit →
      σ (stdLattice.semichar u) = stdLattice.semichar (β_ad ∘ u))
    (h_cocycle : ∀ x y : Unit → 𝔸f E,
      σ (stdLattice.selfDualAddChar E (stdLattice.half * star y ⬝ᵥ x)) =
        stdLattice.selfDualAddChar E' (stdLattice.half * star (β_ad ∘ y) ⬝ᵥ (β_ad ∘ x)))
    (m : ℕ) (hm : m ≠ 0)
    (f : (MvPowerSeries (InfinitePlace E × Unit) ℂ)ˣ)
    (f' : (MvPowerSeries (InfinitePlace E' × Unit) ℂ)ˣ)
    (hf0 : MvPowerSeries.constantCoeff f.val = 1)
    (hf'0 : MvPowerSeries.constantCoeff f'.val = 1)
    {g : MvPowerSeries (InfinitePlace E × Unit) ℂ}
    {g' : MvPowerSeries (InfinitePlace E' × Unit) ℂ}
    (h_cub : f.val ^ 4 = g * MvPowerSeries.rescale (fun _ ↦ (2 : ℂ)) f.val)
    (h_cub' : f'.val ^ 4 = g' * MvPowerSeries.rescale (fun _ ↦ (2 : ℂ)) f'.val)
    (hg : g.map (σ : ℂ →+* ℂ) = g'.rename (Prod.map e.symm id))
    {β : InfinitePlace E × Unit → ℂ} {β' : InfinitePlace E' × Unit → ℂ}
    (hβ : ∀ i, σ (β i) = β' (Prod.map e id i))
    (hβ_ne : ∀ i j, β i + β j ≠ 1)
    (h_tr : (traceOneRatioPow m f β).val.map (σ : ℂ →+* ℂ) =
      (traceOneRatioPow m f' β').val.rename (Prod.map e.symm id))
    {c : ℂ}
    (h_tor : ∀ γ : Unit → E,
      ∃ (γ' : Unit → E')
        (_ : β_ad ∘ finiteImage γ - finiteImage γ' ∈ stdLattice E' Unit)
        (N : ℕ) (_ : N ≠ 0)
        (B : MvPowerSeries (InfinitePlace E × Unit) ℂ)
        (B' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
        (F : MvPowerSeries (InfinitePlace E × Unit) ℂ)
        (F' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
        (S : MvPowerSeries (InfinitePlace E × Unit) ℂ)
        (S' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
        (val val' : ℂ),
        MvPowerSeries.constantCoeff B = 1 ∧
        MvPowerSeries.constantCoeff B' = 1 ∧
        IsUnit F ∧
        F.map (σ : ℂ →+* ℂ) = F'.rename (Prod.map e.symm id) ∧
        B ^ (N ^ 2) * F = MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) f.val ∧
        B' ^ (N ^ 2) * F' = MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) f'.val ∧
        S.map (σ : ℂ →+* ℂ) = S'.rename (Prod.map e.symm id) ∧
        V.jetSeriesPi s₀ (V.ϱ (finVec (finiteImage γ)) V.vacElem) = val • (B * S) ∧
        V'.jetSeriesPi t (V'.ϱ (finVec (finiteImage γ')) V'.vacElem) = val' • (B' * S') ∧
        σ val = c *
          ((stdLattice.selfDualAddChar E'
            (stdLattice.half * star (β_ad ∘ finiteImage γ - finiteImage γ') ⬝ᵥ finiteImage γ') : ℂ)⁻¹ *
            (stdLattice.semichar (β_ad ∘ finiteImage γ - finiteImage γ'))⁻¹) * val') :
    ∀ x : Unit → 𝔸f E, Space.IsJetConjugateToPi (σ : ℂ →+* ℂ) e s₀ t
      (V.ϱ (finVec x) V.vacElem)
      (V'.ϱ (finVec (β_ad ∘ x)) (c • V'.vacElem)) := by
  let eU : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit := Equiv.prodCongr e (Equiv.refl Unit)
  have hf_eq : f.val.map (σ : ℂ →+* ℂ) = f'.val.rename eU.symm :=
    frameSeries_map_eq_rename_of_cubical_and_traceOneRatioPow σ eU m hm f f' hf0 hf'0
      h_cub h_cub' hg hβ hβ_ne h_tr
  refine isJetConjugateToPi_finVec_of_finiteImage V V' hβ_mem h_semi h_cocycle fun γ ↦ ?_
  obtain ⟨γ', hu', N, hN, B, B', F, F', S, S', val, val', hB0, hB'0, hFu, hF, hpow, hpow',
    hS, hJ, hJ', hval⟩ := h_tor γ
  have hB_eq : B.map (σ : ℂ →+* ℂ) = B'.rename eU.symm :=
    normalizedTranslateFrame_map_eq_rename σ eU hf_eq hB0 hB'0 hN hFu hF hpow hpow'
  have h_phase := (rho_finVec_eq_phase_smul_finiteImage V' (β_ad ∘ finiteImage γ) γ' hu').1
  dsimp only [Space.IsJetConjugateToPi]
  rw [hJ, map_smul (V'.ϱ _), h_phase, smul_smul, LinearMap.map_smul, hJ', smul_smul,
    smul_eq_C_mul, smul_eq_C_mul, map_mul (MvPowerSeries.map _), map_mul (MvPowerSeries.rename _),
    map_mul (MvPowerSeries.map _), map_mul (MvPowerSeries.rename _),
    MvPowerSeries.map_C, MvPowerSeries.rename_C, hB_eq, hS]
  change MvPowerSeries.C (σ val) * _ = _
  rw [hval]
  congr 1

/-! #### Pure Analytic 1-Variable Ray Version (ZERO `MvPowerSeries` required from caller) -/

private lemma hasDerivAt_smul_pi {X : Type*} [Fintype X] (w : X → ℂ) (z : ℂ) :
    HasDerivAt (fun t : ℂ ↦ t • w) w z := by
  have hfun : (fun t : ℂ ↦ t • w) = (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) w) :=
    funext fun t ↦ by simp
  rw [hfun]
  simpa using ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) w).hasFDerivAt (x := z)).hasDerivAt

private lemma deriv_comp_smul_at_zero {X : Type*} [Fintype X] {g : (X → ℂ) → ℂ}
    (hg : AnalyticAt ℂ g 0) (w : X → ℂ) :
    deriv (fun z : ℂ ↦ g (z • w)) 0 = fderiv ℂ g 0 w := by
  have h1 : HasFDerivAt g (fderiv ℂ g 0) ((0 : ℂ) • w) := by
    simpa only [zero_smul] using hg.differentiableAt.hasFDerivAt
  exact (h1.comp_hasDerivAt 0 (hasDerivAt_smul_pi w 0)).deriv

private lemma iteratedDeriv_two_comp_smul_at_zero {X : Type*} [Fintype X] {g : (X → ℂ) → ℂ}
    (hg : AnalyticAt ℂ g 0) (w : X → ℂ) :
    iteratedDeriv 2 (fun z : ℂ ↦ g (z • w)) 0 = (fderiv ℂ (fderiv ℂ g) 0 w) w := by
  have hcd : ContDiffAt ℂ 2 g 0 := hg.contDiffAt.of_le le_top
  have h_ev : ∀ᶠ z in nhds (0 : ℂ), deriv (fun t : ℂ ↦ g (t • w)) z = fderiv ℂ g (z • w) w := by
    have hdiff_ev : ∀ᶠ x in nhds (0 : X → ℂ), DifferentiableAt ℂ g x :=
      (hg.eventually_analyticAt).mono fun _ hx ↦ hx.differentiableAt
    have hcont : ContinuousAt (fun z : ℂ ↦ z • w) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have h_ev_z : ∀ᶠ z in nhds (0 : ℂ), DifferentiableAt ℂ g (z • w) :=
      hcont.eventually (by simpa only [zero_smul] using hdiff_ev)
    filter_upwards [h_ev_z] with z hz
    exact (hz.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_smul_pi w z)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq h_ev]
  have hfd_diff : DifferentiableAt ℂ (fderiv ℂ g) 0 :=
    (hcd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
  have h_ev_map : HasFDerivAt (fun x : X → ℂ ↦ fderiv ℂ g x w)
      ((ContinuousLinearMap.apply ℂ ℂ w).comp (fderiv ℂ (fderiv ℂ g) 0)) ((0 : ℂ) • w) := by
    rw [zero_smul]
    exact ((ContinuousLinearMap.apply ℂ ℂ w).hasFDerivAt).comp 0 hfd_diff.hasFDerivAt
  exact (h_ev_map.comp_hasDerivAt 0 (hasDerivAt_smul_pi w 0)).deriv

private lemma powerSeries_coeff_eq_of_le_two_mul {P₁ P₂ Q₁ Q₂ : PowerSeries ℂ}
    (hP : ∀ k ≤ 2, PowerSeries.coeff k P₁ = PowerSeries.coeff k P₂)
    (hQ : ∀ k ≤ 2, PowerSeries.coeff k Q₁ = PowerSeries.coeff k Q₂) :
    ∀ k ≤ 2, PowerSeries.coeff k (P₁ * Q₁) = PowerSeries.coeff k (P₂ * Q₂) := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [hP p.1 (by omega), hQ p.2 (by omega)]

private lemma powerSeries_coeff_eq_of_le_two_pow {P₁ P₂ : PowerSeries ℂ}
    (hP : ∀ k ≤ 2, PowerSeries.coeff k P₁ = PowerSeries.coeff k P₂) (n : ℕ) :
    ∀ k ≤ 2, PowerSeries.coeff k (P₁ ^ n) = PowerSeries.coeff k (P₂ ^ n) := by
  induction n with
  | zero => intro k _; simp
  | succ r ih =>
    simpa only [pow_succ] using powerSeries_coeff_eq_of_le_two_mul ih hP

private lemma powerSeries_coeff_eq_of_le_two_cancel_right {P₁ P₂ U₁ U₂ : PowerSeries ℂ}
    (hU0 : PowerSeries.coeff 0 U₁ = 1)
    (hU : ∀ k ≤ 2, PowerSeries.coeff k U₁ = PowerSeries.coeff k U₂)
    (hmul : ∀ k ≤ 2, PowerSeries.coeff k (P₁ * U₁) = PowerSeries.coeff k (P₂ * U₂)) :
    ∀ k ≤ 2, PowerSeries.coeff k P₁ = PowerSeries.coeff k P₂ := by
  have h0 : PowerSeries.coeff 0 P₁ = PowerSeries.coeff 0 P₂ := by
    have h := hmul 0 (by omega)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at h
    have hU20 : PowerSeries.coeff 0 U₂ = 1 := (hU 0 (by omega)).symm.trans hU0
    simpa [hU0, hU20] using h
  have h1 : PowerSeries.coeff 1 P₁ = PowerSeries.coeff 1 P₂ := by
    have h := hmul 1 (by omega)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at h
    have hU20 : PowerSeries.coeff 0 U₂ = 1 := (hU 0 (by omega)).symm.trans hU0
    have hU12 := hU 1 (by omega)
    have hanti : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
    rw [hanti, Finset.sum_pair (by decide), Finset.sum_pair (by decide), h0, hU0, hU20, hU12] at h
    linear_combination h
  have h2 : PowerSeries.coeff 2 P₁ = PowerSeries.coeff 2 P₂ := by
    have h := hmul 2 (by omega)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at h
    have hU20 : PowerSeries.coeff 0 U₂ = 1 := (hU 0 (by omega)).symm.trans hU0
    have hU12 := hU 1 (by omega)
    have hU22 := hU 2 (by omega)
    have hanti : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
    rw [hanti, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      h0, h1, hU0, hU20, hU12, hU22] at h
    linear_combination h
  intro k hk
  interval_cases k
  · exact h0
  · exact h1
  · exact h2

private lemma taylorAtZero_pow_analytic {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) :
    ∀ n : ℕ, New.taylorAtZero (fun z ↦ φ z ^ n) = New.taylorAtZero φ ^ n
  | 0 => by
    ext k
    simp only [pow_zero, New.coeff_taylorAtZero, iteratedDeriv_const]
    cases k <;> simp
  | n + 1 => by
    simp only [pow_succ, ← taylorAtZero_pow_analytic hφ n]
    exact New.taylorAtZero_mul (hφ.pow n) hφ

private lemma exists_unit_taylorQuad {X : Type*} [Fintype X] [DecidableEq X]
    {g : (X → ℂ) → ℂ} (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 1) (a : X → ℂ) :
    ∃ f : (MvPowerSeries X ℂ)ˣ,
      MvPowerSeries.constantCoeff f.val = 1 ∧
      ∀ (v : X → ℂ) (k : ℕ), k ≤ 2 →
        PowerSeries.coeff k (MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale v f.val)) =
          PowerSeries.coeff k (New.taylorAtZero fun z : ℂ ↦ g (z • (a * v))) := by
  let L : (X → ℂ) →L[ℂ] ℂ := fderiv ℂ g 0
  let B : (X → ℂ) →L[ℂ] (X → ℂ) →L[ℂ] ℂ := fderiv ℂ (fderiv ℂ g) 0
  let P : MvPowerSeries X ℂ :=
    1 + ∑ i : X, MvPowerSeries.C (L (a * Pi.single i 1)) * MvPowerSeries.X i +
      (1 / 2 : ℂ) • ∑ i : X, ∑ j : X,
        MvPowerSeries.C (B (a * Pi.single i 1) (a * Pi.single j 1)) *
          (MvPowerSeries.X i * MvPowerSeries.X j)
  have hP0 : MvPowerSeries.constantCoeff P = 1 := by
    simp [P, map_add, map_sum, map_mul, MvPowerSeries.constantCoeff_X]
  have hP_u : IsUnit P := (MvPowerSeries.isUnit_iff_constantCoeff).2 (by rw [hP0]; exact isUnit_one)
  refine ⟨hP_u.unit, by simpa [hP_u.unit_spec] using hP0, fun v k hk ↦ ?_⟩
  let al : MvPowerSeries X ℂ →+* PowerSeries ℂ :=
    (MvPowerSeries.rename fun _ : X ↦ ()).toRingHom.comp (MvPowerSeries.rescale v)
  have hal_C (c : ℂ) : al (MvPowerSeries.C c) = PowerSeries.C c := by
    ext n
    change MvPowerSeries.coeff (Finsupp.single () n)
        (MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale v (MvPowerSeries.C c))) = _
    rw [MvPowerSeries.coeff_rename]
    cases n with
    | zero =>
      have h0 : Finsupp.single () 0 = 0 := Finsupp.single_zero _
      rw [h0]
      rw [Finset.sum_eq_single (0 : X →₀ ℕ)]
      · simp [MvPowerSeries.coeff_rescale]
      · intro α hα hne
        have hmap : α.mapDomain (fun _ : X ↦ ()) = 0 := by simpa [Set.Finite.mem_toFinset] using hα
        have hdeg : α.degree = 0 := by
          have := congrArg (fun f : Unit →₀ ℕ ↦ f ()) hmap
          rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at this
          simpa [Finsupp.degree_eq_sum, Finset.sum_apply] using this
        exact absurd ((Finsupp.degree_eq_zero_iff _).1 hdeg) hne
      · intro hnot; exact absurd (by simp [Set.Finite.mem_toFinset]) hnot
    | succ n =>
      rw [PowerSeries.coeff_C, ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero n))]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hmap : α.mapDomain (fun _ : X ↦ ()) = Finsupp.single () (n + 1) := by
        simpa [Set.Finite.mem_toFinset] using hα
      have hα0 : α ≠ 0 := fun h ↦ by
        rw [h, Finsupp.mapDomain_zero] at hmap
        have := congrArg (fun f : Unit →₀ ℕ ↦ f ()) hmap
        simp at this
      rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C, ite_eq_right (fun h ↦ absurd h hα0),
        mul_zero]
  have hal_X (i : X) : al (MvPowerSeries.X i) = PowerSeries.C (v i) * PowerSeries.X := by
    ext n
    change MvPowerSeries.coeff (Finsupp.single () n)
        (MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale v (MvPowerSeries.X i))) = _
    rw [MvPowerSeries.coeff_rename]
    by_cases hn : n = 1
    · subst hn
      rw [Finset.sum_eq_single (Finsupp.single i 1)]
      · simp [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_X]
      · intro α _ hne
        rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_X,
          ite_eq_right (fun h ↦ absurd h hne), mul_zero]
      · intro hnot
        refine absurd ?_ hnot
        simp [Set.Finite.mem_toFinset, Finsupp.mapDomain_single]
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right (fun h ↦ absurd h hn), mul_zero]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hne : α ≠ Finsupp.single i 1 := by
        intro h; subst h
        have hmap : (Finsupp.single i 1).mapDomain (fun _ : X ↦ ()) = Finsupp.single () n := by
          simpa [Set.Finite.mem_toFinset] using hα
        rw [Finsupp.mapDomain_single] at hmap
        have := congrArg (fun f : Unit →₀ ℕ ↦ f ()) hmap
        simp at this
        exact hn this.symm
      rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_X,
        ite_eq_right (fun h ↦ absurd h hne), mul_zero]
  have h_decomp : a * v = ∑ i : X, v i • (a * Pi.single i (1 : ℂ)) := by
    ext r
    simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single r]
    · simp [mul_comm]
    · intro i _ hir; simp [Pi.single_eq_of_ne (Ne.symm hir)]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hal_P : al P =
      1 + PowerSeries.C (L (a * v)) * PowerSeries.X +
        PowerSeries.C ((1 / 2 : ℂ) * B (a * v) (a * v)) * PowerSeries.X ^ 2 := by
    have hL_sum : ∑ i : X, L (a * Pi.single i 1) * v i = L (a * v) := by
      conv_rhs => rw [h_decomp, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hB_sum : ∑ i : X, ∑ j : X, B (a * Pi.single i 1) (a * Pi.single j 1) * (v i * v j) =
        B (a * v) (a * v) := by
      calc ∑ i : X, ∑ j : X, B (a * Pi.single i 1) (a * Pi.single j 1) * (v i * v j)
          = ∑ i : X, v i • ∑ j : X, v j • B (a * Pi.single i 1) (a * Pi.single j 1) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [smul_eq_mul]; ring
        _ = ∑ i : X, v i • B (a * Pi.single i 1) (a * v) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              congr 1
              rw [h_decomp, map_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [map_smul]
        _ = B (a * v) (a * v) := by
              conv_rhs => arg 1; rw [h_decomp]
              rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul, smul_apply]
    have hsmul_al (c : ℂ) (F : MvPowerSeries X ℂ) : al (c • F) = PowerSeries.C c * al F := by
      rw [MvPowerSeries.smul_eq_C_mul, map_mul, hal_C]
    have h1 : ∑ i : X, PowerSeries.C (L (a * Pi.single i 1)) * (PowerSeries.C (v i) * PowerSeries.X) =
        PowerSeries.C (L (a * v)) * PowerSeries.X := by
      rw [← hL_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, ← map_mul]
    have h2 : PowerSeries.C (1 / 2 : ℂ) * ∑ i : X, ∑ j : X,
          PowerSeries.C (B (a * Pi.single i 1) (a * Pi.single j 1)) *
            (PowerSeries.C (v i) * PowerSeries.X * (PowerSeries.C (v j) * PowerSeries.X)) =
        PowerSeries.C ((1 / 2 : ℂ) * B (a * v) (a * v)) * PowerSeries.X ^ 2 := by
      have h_inner : ∑ i : X, ∑ j : X,
            PowerSeries.C (B (a * Pi.single i 1) (a * Pi.single j 1)) *
              (PowerSeries.C (v i) * PowerSeries.X * (PowerSeries.C (v j) * PowerSeries.X)) =
          PowerSeries.C (B (a * v) (a * v)) * PowerSeries.X ^ 2 := by
        rw [← hB_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul PowerSeries.C, map_mul PowerSeries.C, sq]
        ring
      rw [h_inner, ← mul_assoc, ← map_mul]
    calc al P
        = 1 + ∑ i : X, PowerSeries.C (L (a * Pi.single i 1)) * (PowerSeries.C (v i) * PowerSeries.X) +
            PowerSeries.C (1 / 2 : ℂ) * ∑ i : X, ∑ j : X,
              PowerSeries.C (B (a * Pi.single i 1) (a * Pi.single j 1)) *
                (PowerSeries.C (v i) * PowerSeries.X * (PowerSeries.C (v j) * PowerSeries.X)) := by
            simp only [P, map_add, map_one, map_sum, map_mul, hsmul_al, hal_C, hal_X]
      _ = 1 + PowerSeries.C (L (a * v)) * PowerSeries.X +
            PowerSeries.C ((1 / 2 : ℂ) * B (a * v) (a * v)) * PowerSeries.X ^ 2 := by
            rw [h1, h2]
  have hEq : MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale v hP_u.unit.val) = al P := by
    rw [hP_u.unit_spec]; rfl
  rw [hEq, hal_P, New.coeff_taylorAtZero]
  interval_cases k
  · simp [hg0]
  · rw [map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    simp [iteratedDeriv_one, deriv_comp_smul_at_zero hg (a * v), L]
  · rw [map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    simp [iteratedDeriv_two_comp_smul_at_zero hg (a * v), B, Nat.factorial]
    ring

private lemma coeff_traceOneRatioPow_eq_taylorAtZero {Y : Type*} [Fintype Y] [DecidableEq Y]
    (m : ℕ) {G : (Y → ℂ) → ℂ} (hG : AnalyticAt ℂ G 0) (hG0 : G 0 = 1) (c γ : Y → ℂ)
    (F : (MvPowerSeries Y ℂ)ˣ)
    (hF_eq : ∀ (w : Y → ℂ) (k : ℕ), k ≤ 2 →
      PowerSeries.coeff k (MvPowerSeries.rename (fun _ : Y ↦ ()) (MvPowerSeries.rescale w F.val)) =
        PowerSeries.coeff k (New.taylorAtZero fun z : ℂ ↦ G (z • (c * w))))
    (w : Y → ℂ) (k : ℕ) (hk : k ≤ 2) :
    PowerSeries.coeff k (MvPowerSeries.rename (fun _ : Y ↦ ())
        (MvPowerSeries.rescale w (traceOneRatioPow m F γ).val)) =
      PowerSeries.coeff k (New.taylorAtZero fun z : ℂ ↦
        (G (z • (c * w)) ^ 2 * G (z • (c * (γ * w))) /
          G (z • (c * ((fun r ↦ 1 + γ r) * w)))) ^ m) := by
  let al : MvPowerSeries Y ℂ →+* PowerSeries ℂ :=
    (MvPowerSeries.rename fun _ : Y ↦ ()).toRingHom.comp (MvPowerSeries.rescale w)
  have h_al_resc (d : Y → ℂ) (H : MvPowerSeries Y ℂ) :
      al (MvPowerSeries.rescale d H) =
        MvPowerSeries.rename (fun _ : Y ↦ ()) (MvPowerSeries.rescale (d * w) H) := by
    change MvPowerSeries.rename (fun _ : Y ↦ ()) (MvPowerSeries.rescale w (MvPowerSeries.rescale d H)) = _
    congr 1
    ext α
    simp only [MvPowerSeries.coeff_rescale, Finsupp.prod]
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Pi.mul_apply, mul_pow, mul_comm]
  let A₁ := al F.val
  let B₁ := al (MvPowerSeries.rescale γ F.val)
  let C₁ := al (MvPowerSeries.rescale (fun r ↦ 1 + γ r) F.val)
  let P₁ := al (traceOneRatioPow m F γ).val
  let φA (z : ℂ) := G (z • (c * w))
  let φB (z : ℂ) := G (z • (c * (γ * w)))
  let φC (z : ℂ) := G (z • (c * ((fun r ↦ 1 + γ r) * w)))
  let φP (z : ℂ) := (φA z ^ 2 * φB z / φC z) ^ m
  have hφA_an : AnalyticAt ℂ φA 0 :=
    hG.comp_of_eq (analyticAt_id.smul analyticAt_const) (by simp)
  have hφB_an : AnalyticAt ℂ φB 0 :=
    hG.comp_of_eq (analyticAt_id.smul analyticAt_const) (by simp)
  have hφC_an : AnalyticAt ℂ φC 0 :=
    hG.comp_of_eq (analyticAt_id.smul analyticAt_const) (by simp)
  have hφC0 : φC 0 = 1 := by simp [φC, hG0]
  have hφP_an : AnalyticAt ℂ φP 0 :=
    (((hφA_an.pow 2).mul hφB_an).div hφC_an (by rw [hφC0]; exact one_ne_zero)).pow m
  have h_alg_mul : P₁ * C₁ ^ m = (A₁ ^ 2 * B₁) ^ m := by
    have h_u : (traceOneRatioPow m F γ).val *
        (MvPowerSeries.rescale (fun r ↦ 1 + γ r) F.val) ^ m =
        (F.val ^ 2 * MvPowerSeries.rescale γ F.val) ^ m := by
      change ((traceOneRatioPow m F γ) *
        (Units.map (MvPowerSeries.rescale (fun r ↦ 1 + γ r)).toMonoidHom F) ^ m).val = _
      rw [traceOneRatioPow, ← mul_pow, div_mul_cancel]
      rfl
    simpa only [P₁, C₁, A₁, B₁, map_mul, map_pow] using congrArg al h_u
  have h_an_mul : New.taylorAtZero φP * New.taylorAtZero φC ^ m =
      (New.taylorAtZero φA ^ 2 * New.taylorAtZero φB) ^ m := by
    have h1 : New.taylorAtZero φP * New.taylorAtZero φC ^ m =
        New.taylorAtZero (fun z ↦ φP z * φC z ^ m) := by
      rw [← taylorAtZero_pow_analytic hφC_an m]
      exact (New.taylorAtZero_mul hφP_an (hφC_an.pow m)).symm
    have h2 : (New.taylorAtZero φA ^ 2 * New.taylorAtZero φB) ^ m =
        New.taylorAtZero (fun z ↦ (φA z ^ 2 * φB z) ^ m) := by
      have h2a : (New.taylorAtZero fun z ↦ φA z ^ 2) * New.taylorAtZero φB =
          New.taylorAtZero (fun z ↦ φA z ^ 2 * φB z) :=
        (New.taylorAtZero_mul (hφA_an.pow 2) hφB_an).symm
      rw [← taylorAtZero_pow_analytic hφA_an 2, h2a]
      exact (taylorAtZero_pow_analytic (φ := fun z ↦ φA z ^ 2 * φB z)
        ((hφA_an.pow 2).mul hφB_an) m).symm
    rw [h1, h2]
    have h_ev : (fun z ↦ φP z * φC z ^ m) =ᶠ[nhds 0] (fun z ↦ (φA z ^ 2 * φB z) ^ m) := by
      filter_upwards [hφC_an.continuousAt.eventually_ne (by rw [hφC0]; exact one_ne_zero)] with z hz
      simp only [φP]
      rw [← mul_pow, div_mul_cancel₀ _ hz]
    ext n
    rw [New.coeff_taylorAtZero, New.coeff_taylorAtZero]
    congr 1
    obtain ⟨U, hU_sub, hU_open, h0U⟩ := mem_nhds_iff.1 h_ev
    exact Set.EqOn.iteratedDeriv_of_isOpen hU_sub hU_open n h0U
  have hA_eq : ∀ r ≤ 2, PowerSeries.coeff r A₁ = PowerSeries.coeff r (New.taylorAtZero φA) :=
    hF_eq w
  have hB_eq : ∀ r ≤ 2, PowerSeries.coeff r B₁ = PowerSeries.coeff r (New.taylorAtZero φB) := by
    intro r hr; simpa only [B₁, h_al_resc] using hF_eq (γ * w) r hr
  have hC_eq : ∀ r ≤ 2, PowerSeries.coeff r C₁ = PowerSeries.coeff r (New.taylorAtZero φC) := by
    intro r hr; simpa only [C₁, h_al_resc] using hF_eq ((fun i ↦ 1 + γ i) * w) r hr
  have hC0 : PowerSeries.coeff 0 (C₁ ^ m) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
      hC_eq 0 (by omega), New.coeff_taylorAtZero]
    simp [hφC0]
  change PowerSeries.coeff k P₁ = PowerSeries.coeff k (New.taylorAtZero φP)
  exact powerSeries_coeff_eq_of_le_two_cancel_right hC0
    (powerSeries_coeff_eq_of_le_two_pow hC_eq m)
    (fun r hr ↦ by
      rw [h_alg_mul, h_an_mul]
      exact powerSeries_coeff_eq_of_le_two_pow
        (powerSeries_coeff_eq_of_le_two_mul (powerSeries_coeff_eq_of_le_two_pow hA_eq 2) hB_eq) m r hr)
    k hk

/-- **Pure Analytic 1-Variable Ray Quadratic-Coefficient Conjugation from `traceOneRatioPow` on
Standard Basis & Pair Rays (ZERO `MvPowerSeries`, ZERO `h_deg1`, ZERO `A × A`!):**
Directly discharges the quadratic-coefficient obligation
`σ (coeff 2 (taylorAtZero (fun z ↦ g (z • (a * v))))) = coeff 2 (taylorAtZero (fun z ↦ g' (z • (a' * v'))))`
for EVERY pair of `σ`-conjugate directions `(v, v')` (in particular every `ℕ`-valued ray
`n : X → ℕ`, `n' = n ∘ e⁻¹`) from `coeff 1` and `coeff 2` of the 1-variable trace-one Picard
ratio `h(z) = (g(z)² · g(β z) / g((1 + β) z))^m` along ONLY the basis rays `Pi.single i 1` and
pair rays `Pi.single i 1 + Pi.single j 1`! -/
theorem coeff_two_taylorAtZero_map_eq_of_traceOneRatioPow_alongBasis
    {X X' : Type*} [Fintype X] [Fintype X'] [DecidableEq X] [DecidableEq X']
    (σ : ℂ ≃+* ℂ) (e : X ≃ X') (m : ℕ) (hm : m ≠ 0)
    {g : (X → ℂ) → ℂ} {g' : (X' → ℂ) → ℂ}
    (hg : AnalyticAt ℂ g 0) (hg' : AnalyticAt ℂ g' 0)
    (hg0 : g 0 = 1) (hg'0 : g' 0 = 1)
    (a : X → ℂ) (a' : X' → ℂ)
    {β : X → ℂ} {β' : X' → ℂ}
    (hβ : ∀ i, σ (β i) = β' (e i))
    (hβ_ne : ∀ i j, β i + β j ≠ 1)
    (h_deg1_single : ∀ i : X,
      σ (PowerSeries.coeff 1 (New.taylorAtZero fun z : ℂ ↦
        (g (z • (a * Pi.single i 1)) ^ 2 * g (z • (a * (β * Pi.single i 1))) /
          g (z • (a * ((fun r ↦ 1 + β r) * Pi.single i 1)))) ^ m)) =
      PowerSeries.coeff 1 (New.taylorAtZero fun z : ℂ ↦
        (g' (z • (a' * Pi.single (e i) 1)) ^ 2 * g' (z • (a' * (β' * Pi.single (e i) 1))) /
          g' (z • (a' * ((fun r ↦ 1 + β' r) * Pi.single (e i) 1)))) ^ m))
    (h_deg2_single : ∀ i : X,
      σ (PowerSeries.coeff 2 (New.taylorAtZero fun z : ℂ ↦
        (g (z • (a * Pi.single i 1)) ^ 2 * g (z • (a * (β * Pi.single i 1))) /
          g (z • (a * ((fun r ↦ 1 + β r) * Pi.single i 1)))) ^ m)) =
      PowerSeries.coeff 2 (New.taylorAtZero fun z : ℂ ↦
        (g' (z • (a' * Pi.single (e i) 1)) ^ 2 * g' (z • (a' * (β' * Pi.single (e i) 1))) /
          g' (z • (a' * ((fun r ↦ 1 + β' r) * Pi.single (e i) 1)))) ^ m))
    (h_deg2_pair : ∀ i j : X,
      σ (PowerSeries.coeff 2 (New.taylorAtZero fun z : ℂ ↦
        (g (z • (a * (Pi.single i 1 + Pi.single j 1))) ^ 2 *
            g (z • (a * (β * (Pi.single i 1 + Pi.single j 1)))) /
          g (z • (a * ((fun r ↦ 1 + β r) * (Pi.single i 1 + Pi.single j 1))))) ^ m)) =
      PowerSeries.coeff 2 (New.taylorAtZero fun z : ℂ ↦
        (g' (z • (a' * (Pi.single (e i) 1 + Pi.single (e j) 1))) ^ 2 *
            g' (z • (a' * (β' * (Pi.single (e i) 1 + Pi.single (e j) 1)))) /
          g' (z • (a' * ((fun r ↦ 1 + β' r) * (Pi.single (e i) 1 + Pi.single (e j) 1))))) ^ m))
    (v : X → ℂ) (v' : X' → ℂ) (hv : ∀ i, σ (v i) = v' (e i)) :
    σ (PowerSeries.coeff 2 (New.taylorAtZero fun z : ℂ ↦ g (z • (a * v)))) =
      PowerSeries.coeff 2 (New.taylorAtZero fun z : ℂ ↦ g' (z • (a' * v'))) := by
  obtain ⟨f, hf0, hf_eq⟩ := exists_unit_taylorQuad hg hg0 a
  obtain ⟨f', hf'0, hf'_eq⟩ := exists_unit_taylorQuad hg' hg'0 a'
  rw [← hf_eq v 2 (by omega), ← hf'_eq v' 2 (by omega)]
  refine coeff_two_alongLine_map_eq_of_traceOneRatioPow_alongBasis σ e m hm f f' hf0 hf'0
    hβ hβ_ne ?_ ?_ ?_ v v' hv
  · intro i
    rw [coeff_traceOneRatioPow_eq_taylorAtZero m hg hg0 a β f hf_eq _ 1 (by omega),
      coeff_traceOneRatioPow_eq_taylorAtZero m hg' hg'0 a' β' f' hf'_eq _ 1 (by omega)]
    exact h_deg1_single i
  · intro i
    rw [coeff_traceOneRatioPow_eq_taylorAtZero m hg hg0 a β f hf_eq _ 2 (by omega),
      coeff_traceOneRatioPow_eq_taylorAtZero m hg' hg'0 a' β' f' hf'_eq _ 2 (by omega)]
    exact h_deg2_single i
  · intro i j
    rw [coeff_traceOneRatioPow_eq_taylorAtZero m hg hg0 a β f hf_eq _ 2 (by omega),
      coeff_traceOneRatioPow_eq_taylorAtZero m hg' hg'0 a' β' f' hf'_eq _ 2 (by omega)]
    exact h_deg2_pair i j

/-- **All-order, all-adelic rank-1 vacuum jet conjugation from 0-th order torsion values +
algebraic cubical/Rosati frames:**
combines `frameSeries_map_eq_rename_of_cubical_and_rosati`, `normalizedTranslateFrame_map_eq_rename`,
`rho_finVec_eq_phase_smul_finiteImage`, and `isJetConjugateToPi_finVec_of_finiteImage` to prove
`∀ x : Unit → 𝔸f E, Space.IsJetConjugateToPi σ e s₀ t (V.ϱ (finVec x) V.vacElem) (V'.ϱ (finVec x) (c • V'.vacElem))`
with ZERO higher-derivative conjugation hypotheses! -/
theorem isJetConjugateToPi_finVec_of_zeroOrder_and_cubicalRosati
    {E E' : Type} [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] [WeilData E']
    (V : Space E Unit 1) (V' : Space E' Unit 1) [V'.IsStd]
    {σ : ℂ ≃+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {s₀ : InfinitePlace E → ℂ} {t : InfinitePlace E' → ℂ}
    {β : 𝔸f E →+ 𝔸f E'}
    (hβ_mem : ∀ {u : Unit → 𝔸f E}, u ∈ stdLattice E Unit → β ∘ u ∈ stdLattice E' Unit)
    (h_semi : ∀ {u : Unit → 𝔸f E}, u ∈ stdLattice E Unit →
      σ (stdLattice.semichar u) = stdLattice.semichar (β ∘ u))
    (h_cocycle : ∀ x y : Unit → 𝔸f E,
      σ (stdLattice.selfDualAddChar E (stdLattice.half * star y ⬝ᵥ x)) =
        stdLattice.selfDualAddChar E' (stdLattice.half * star (β ∘ y) ⬝ᵥ (β ∘ x)))
    -- Origin canonical frame `(f, f')` satisfying `N = 2` cubical + single-element Rosati comparison
    (f : (MvPowerSeries (InfinitePlace E × Unit) ℂ)ˣ)
    (f' : (MvPowerSeries (InfinitePlace E' × Unit) ℂ)ˣ)
    (hf0 : MvPowerSeries.constantCoeff f.val = 1)
    (hf'0 : MvPowerSeries.constantCoeff f'.val = 1)
    {g : MvPowerSeries (InfinitePlace E × Unit) ℂ}
    {g' : MvPowerSeries (InfinitePlace E' × Unit) ℂ}
    (h_cub : f.val ^ 4 = g * MvPowerSeries.rescale (fun _ ↦ (2 : ℂ)) f.val)
    (h_cub' : f'.val ^ 4 = g' * MvPowerSeries.rescale (fun _ ↦ (2 : ℂ)) f'.val)
    (hg : g.map (σ : ℂ →+* ℂ) = g'.rename (Prod.map e.symm id))
    {a b : InfinitePlace E × Unit → ℂ} {a' b' : InfinitePlace E' × Unit → ℂ}
    (ha : ∀ i, σ (a i) = a' (Prod.map e id i))
    (hb : ∀ j, σ (b j) = b' (Prod.map e id j))
    (hab : ∀ i j, a i ≠ b j)
    (h_rosati : (rosatiRatio f a b).val.map (σ : ℂ →+* ℂ) =
      (rosatiRatio f' a' b').val.rename (Prod.map id (Prod.map e.symm id)))
    -- Global scalar `c` and per-torsion-point 0-th order value + algebraic cubical/section factorization
    {c : ℂ}
    (h_tor : ∀ γ : Unit → E,
      ∃ (γ' : Unit → E')
        (_ : β ∘ finiteImage γ - finiteImage γ' ∈ stdLattice E' Unit)
        (N : ℕ) (_ : N ≠ 0)
        (B : MvPowerSeries (InfinitePlace E × Unit) ℂ)
        (B' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
        (F : MvPowerSeries (InfinitePlace E × Unit) ℂ)
        (F' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
        (S : MvPowerSeries (InfinitePlace E × Unit) ℂ)
        (S' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
        (val val' : ℂ),
        MvPowerSeries.constantCoeff B = 1 ∧
        MvPowerSeries.constantCoeff B' = 1 ∧
        IsUnit F ∧
        F.map (σ : ℂ →+* ℂ) = F'.rename (Prod.map e.symm id) ∧
        B ^ (N ^ 2) * F = MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) f.val ∧
        B' ^ (N ^ 2) * F' = MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) f'.val ∧
        S.map (σ : ℂ →+* ℂ) = S'.rename (Prod.map e.symm id) ∧
        V.jetSeriesPi s₀ (V.ϱ (finVec (finiteImage γ)) V.vacElem) = val • (B * S) ∧
        V'.jetSeriesPi t (V'.ϱ (finVec (finiteImage γ')) V'.vacElem) = val' • (B' * S') ∧
        σ val = c *
          ((stdLattice.selfDualAddChar E'
            (stdLattice.half * star (β ∘ finiteImage γ - finiteImage γ') ⬝ᵥ finiteImage γ') : ℂ)⁻¹ *
            (stdLattice.semichar (β ∘ finiteImage γ - finiteImage γ'))⁻¹) * val') :
    ∀ x : Unit → 𝔸f E, Space.IsJetConjugateToPi (σ : ℂ →+* ℂ) e s₀ t
      (V.ϱ (finVec x) V.vacElem)
      (V'.ϱ (finVec (β ∘ x)) (c • V'.vacElem)) := by
  let eU : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit := Equiv.prodCongr e (Equiv.refl Unit)
  have hf_eq : f.val.map (σ : ℂ →+* ℂ) = f'.val.rename eU.symm :=
    frameSeries_map_eq_rename_of_cubical_and_rosati σ eU f f' hf0 hf'0 h_cub h_cub' hg ha hb hab
      h_rosati
  refine isJetConjugateToPi_finVec_of_finiteImage V V' hβ_mem h_semi h_cocycle fun γ ↦ ?_
  obtain ⟨γ', hu', N, hN, B, B', F, F', S, S', val, val', hB0, hB'0, hFu, hF, hpow, hpow',
    hS, hJ, hJ', hval⟩ := h_tor γ
  have hB_eq : B.map (σ : ℂ →+* ℂ) = B'.rename eU.symm :=
    normalizedTranslateFrame_map_eq_rename σ eU hf_eq hB0 hB'0 hN hFu hF hpow hpow'
  have h_phase := (rho_finVec_eq_phase_smul_finiteImage V' (β ∘ finiteImage γ) γ' hu').1
  dsimp only [Space.IsJetConjugateToPi]
  rw [hJ, map_smul (V'.ϱ _), h_phase, smul_smul, LinearMap.map_smul, hJ', smul_smul,
    smul_eq_C_mul, smul_eq_C_mul, map_mul (MvPowerSeries.map _), map_mul (MvPowerSeries.rename _),
    map_mul (MvPowerSeries.map _), map_mul (MvPowerSeries.rename _),
    MvPowerSeries.map_C, MvPowerSeries.rename_C, hB_eq, hS]
  change MvPowerSeries.C (σ val) * _ = _
  rw [hval]
  congr 1

end CubicalRosatiJetConjugation

/-!
## §11. General Unitary `mulAlphaUnit` Obstruction & Existential-`W` Arbitrary-Rank Transport

This section proves two complementary structural theorems for the `WeilData` conjugation path
(distinct from and complementing the dedicated `ERH.IntrinsicWeil.not_singleSigmaCMThetaConjugation`
guard in `SingleSigmaFrameObstruction.lean`; the flagship endpoint
`ERH.main_of_thetaModel_cubicalSections` already uses the non-vacuous existential target
`ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation`):

1. **General Unitary `mulAlphaUnit` Obstruction (`not_forall_mulAlphaUnit_isJetConjugateToPi`):**
   For any CM field `E'` and any `W₁ : WeilData E'`, multiplying `W₁.α` by an integral unitary
   finite idele `u : (Ô E')ˣ` (`u * star u = 1`) preserves `j` (hence every Gaussian rate bound),
   `selfDualAddChar`, and `semichar` identically (`WeilData.mulAlphaUnit`). Demanding rank-1
   vacuum jet conjugation with fixed `β` simultaneously for all `W₁.mulAlphaUnit u` forces
   `‖entireTheta (ϱ (finVec (u • y)) vac) 0‖ = ‖entireTheta (ϱ (finVec y) vac) 0‖`
   for all `y` and all integral unitary `u`, contradicting non-constancy of
   `z ↦ exp(-‖z‖²/2) * ‖entireTheta vac (-z)‖` (via Liouville's theorem, strong approximation at a
   split place `v` above `2` via `HasPrimitiveRoot5040.isSplit_of_two_mem`, and the product formula
   `ideleAbs_toAdele`).

2. **Existential-`W` Rank-1-to-Arbitrary-Rank Transport (`exists_isJetConjugationToPi_of_existential_rankOne`)
   & Unitary Fock Bound (`norm_map_smul_vacElem_le_of_torsion_bound_unitary`):**
   Supplying **one** existential `W_raw : WeilData E'` (ZERO `uniformGaussianRate` bound required!)
   matching `hsd` and `hsemi` and one rank-1 `F_raw ∈ (stdSpace E' Unit)[W_raw].finitePart`
   suffices to ascend to EVERY finite rank `n` on `W_raw` (via
   `exists_isJetConjugationToPi_of_rankOne_mulLeft`), transport onto ANY Banaszczyk-bounded
   target `W₁ : WeilData E'` (via `WeilDataChange.exists_of_selfDualAddChar_eq` +
   `Space.IsJetConjugationToPi.comp_weilDataChange`) with unitary `b₁ = D.u` (`b₁ * star b₁ = 1`)
   and exact scale modulus preservation `‖t₁ w‖ = ‖t_raw w‖`, and derive the exact Fock vacuum
   bound from rank-1 torsion readings (`norm_map_smul_vacElem_le_of_torsion_bound_unitary`).
-/

section UnitaryObstructionAndExistentialRepair

open New NumberField InfinitePlace Complex Real MvPowerSeries Space WeilData stdLattice

private lemma norm_thetaShift_zero {X : Type} [Fintype X] (z : X → ℂ) (F : (X → ℂ) → ℂ) :
    ‖(fockForm X).thetaShift (-z) F 0‖ =
      Real.exp (-(∑ p : X, ‖z p‖ ^ 2) / 2) * ‖F (-z)‖ := by
  change ‖Complex.exp (-(fockForm X (-z) 0 + fockForm X (-z) (-z) / 2)) * F (0 + -z)‖ = _
  rw [zero_add, fockForm_apply, fockForm_apply, dotProduct_zero, zero_add,
    star_neg, neg_dotProduct, dotProduct_neg, neg_neg, norm_mul, Complex.norm_exp]
  congr 1
  have hfock : star z ⬝ᵥ z = ((∑ p : X, ‖z p‖ ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [hfock, Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re, neg_div]

private lemma norm_entireTheta_rho_finVec_finiteImage_zero {E : Type} [Field E] [CMType E]
    [WeilData E] (V : Space E Unit 1) [V.IsStd] (γ : Unit → E) :
    ‖V.entireTheta (V.ϱ (finVec (finiteImage γ)) V.vacElem) 0‖ =
      Real.exp (-(∑ p : InfinitePlace E × Unit, ‖realImage γ p‖ ^ 2) / 2) *
        ‖V.entireTheta V.vacElem (-realImage γ)‖ := by
  have h1 : V.entireTheta (V.ϱ (finVec (finiteImage γ)) V.vacElem) =
      (fockForm (InfinitePlace E × Unit)).thetaShift (-realImage γ) (V.entireTheta V.vacElem) := by
    rw [entireTheta_translate_finiteImage γ V fockForm_apply]
  rw [h1]
  exact norm_thetaShift_zero (realImage γ) (V.entireTheta V.vacElem)

private lemma exists_ne_norm_theta_shift {E : Type} [Field E] [CMType E] [WeilData E]
    (V : Space E Unit 1) :
    let φ : (InfinitePlace E × Unit → ℂ) → ℝ := fun z ↦
      Real.exp (-(∑ p : InfinitePlace E × Unit, ‖z p‖ ^ 2) / 2) *
        ‖V.entireTheta V.vacElem (-z)‖
    (∃ z₀, φ z₀ ≠ 0) ∧ (∃ z₁ z₂, φ z₁ ≠ φ z₂) := by
  intro φ
  have h_ne0 : ∃ z₀, φ z₀ ≠ 0 := by
    have hθ : V.entireTheta V.vacElem ≠ 0 := V.entireTheta_vacElem_ne_zero
    obtain ⟨w, hw⟩ : ∃ w, V.entireTheta V.vacElem w ≠ 0 := by
      by_contra h_all
      push Not at h_all
      exact hθ (funext h_all)
    refine ⟨-w, mul_ne_zero (Real.exp_ne_zero _) (norm_ne_zero_iff.2 (by simpa using hw))⟩
  refine ⟨h_ne0, ?_⟩
  by_contra h_const
  push Not at h_const
  obtain ⟨z₀, hz₀⟩ := h_ne0
  set M : ℝ := φ 0
  have hM_eq (z : InfinitePlace E × Unit → ℂ) : φ z = M := h_const z 0
  have hM_pos : 0 < M := lt_of_le_of_ne (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    ((hM_eq z₀ ▸ hz₀).symm)
  let w₀ : InfinitePlace E × Unit → ℂ := fun _ ↦ 1
  let c : ℝ := ∑ p : InfinitePlace E × Unit, ‖w₀ p‖ ^ 2
  have hc_pos : 0 < c := by
    have h_card : 0 < Fintype.card (InfinitePlace E × Unit) := Fintype.card_pos
    have hc_eq : c = (Fintype.card (InfinitePlace E × Unit) : ℝ) := by
      simp [c, w₀]
    rw [hc_eq]
    exact Nat.cast_pos.2 h_card
  let g : ℂ → ℂ := fun t ↦ V.entireTheta V.vacElem (-(t • w₀))
  have hg_norm (t : ℂ) : ‖g t‖ = M * Real.exp (c * ‖t‖ ^ 2 / 2) := by
    have hφ := hM_eq (t • w₀)
    have hsum : ∑ p : InfinitePlace E × Unit, ‖(t • w₀) p‖ ^ 2 = c * ‖t‖ ^ 2 := by
      have h1 : ∑ p : InfinitePlace E × Unit, ‖t * w₀ p‖ ^ 2 =
          ‖t‖ ^ 2 * ∑ p : InfinitePlace E × Unit, ‖w₀ p‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [norm_mul, mul_pow]
      change ∑ p : InfinitePlace E × Unit, ‖t * w₀ p‖ ^ 2 = c * ‖t‖ ^ 2
      rw [h1, mul_comm]
    have h1 : Real.exp (-(c * ‖t‖ ^ 2) / 2) * ‖g t‖ = M := by
      change Real.exp (-(∑ p : InfinitePlace E × Unit, ‖(t • w₀) p‖ ^ 2) / 2) * ‖g t‖ = M at hφ
      rwa [hsum] at hφ
    calc ‖g t‖
        = Real.exp (c * ‖t‖ ^ 2 / 2) * (Real.exp (-(c * ‖t‖ ^ 2) / 2) * ‖g t‖) := by
            rw [← mul_assoc, ← Real.exp_add]
            have h0 : c * ‖t‖ ^ 2 / 2 + -(c * ‖t‖ ^ 2) / 2 = 0 := by ring
            rw [h0, Real.exp_zero, one_mul]
      _ = Real.exp (c * ‖t‖ ^ 2 / 2) * M := by rw [h1]
      _ = M * Real.exp (c * ‖t‖ ^ 2 / 2) := mul_comm _ _
  have hg_ne (t : ℂ) : g t ≠ 0 := by
    rw [← norm_ne_zero_iff, hg_norm]
    exact mul_ne_zero hM_pos.ne' (Real.exp_ne_zero _)
  have hg_diff : Differentiable ℂ g := by
    have hθ_diff : Differentiable ℂ (V.entireTheta V.vacElem) :=
      V.differentiable_entireTheta rfl V.projReal_vacElem
    have hline : Differentiable ℂ (fun t : ℂ ↦ -(t • w₀)) :=
      (differentiable_pi.2 fun p ↦ differentiable_id.mul_const (w₀ p)).neg
    exact hθ_diff.comp hline
  have hh_diff : Differentiable ℂ (fun t : ℂ ↦ (g t)⁻¹) :=
    hg_diff.inv hg_ne
  have hh_bdd : Bornology.IsBounded (Set.range fun t : ℂ ↦ (g t)⁻¹) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨M⁻¹, ?_⟩
    rintro _ ⟨t, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_inv, hg_norm, mul_inv]
    have hexp : (Real.exp (c * ‖t‖ ^ 2 / 2))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (Real.exp_pos _)]
      exact Real.one_le_exp (by positivity)
    calc M⁻¹ * (Real.exp (c * ‖t‖ ^ 2 / 2))⁻¹
        ≤ M⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp (inv_nonneg.2 hM_pos.le)
      _ = M⁻¹ := mul_one _
  have h_eq : (g 1)⁻¹ = (g 0)⁻¹ :=
    hh_diff.apply_eq_apply_of_bounded hh_bdd 1 0
  have h_norm_eq := congrArg (fun z : ℂ ↦ ‖z‖) h_eq
  rw [norm_inv, norm_inv, hg_norm 1, hg_norm 0] at h_norm_eq
  simp only [norm_one, mul_one, norm_zero, sq, mul_zero, zero_div, Real.exp_zero] at h_norm_eq
  have h_exp1 : Real.exp (c / 2) = 1 :=
    mul_left_cancel₀ hM_pos.ne' (by simpa using inv_injective h_norm_eq)
  have h_c0 : c / 2 = 0 := (Real.exp_eq_one_iff (x := c / 2)).1 h_exp1
  linarith

private lemma exists_splitPlace_and_other {E : Type} [Field E] [NumberField E] [IsCMField E]
    [StablyUnramified E] :
    ∃ v w₀ : FinPlace E, v.IsSplit ∧ w₀ ≠ v ∧ w₀ ≠ star v := by
  have h_not_unit (m : ℕ) (hm : 2 ≤ m) : ¬ IsUnit (m : 𝓞 E) := by
    intro hu
    have hnorm := Int.isUnit_iff.1 (hu.map (Algebra.norm ℤ))
    have hmn : Algebra.norm ℤ (m : 𝓞 E) = (m : ℤ) ^ Module.finrank ℚ E := by
      have := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 E) (m : ℤ)
      rw [NumberField.RingOfIntegers.rank E] at this
      simpa using this
    rw [hmn] at hnorm
    have hpos : 0 < Module.finrank ℚ E := Module.finrank_pos
    have hge : (2 : ℤ) ≤ (m : ℤ) ^ Module.finrank ℚ E := by
      calc (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
        _ = (m : ℤ) ^ 1 := (pow_one _).symm
        _ ≤ (m : ℤ) ^ Module.finrank ℚ E := pow_le_pow_right₀ (by omega) hpos
    rcases hnorm with h1 | h1 <;> omega
  obtain ⟨P2, hP2_max, h2_le⟩ := Ideal.exists_le_maximal (Ideal.span {(2 : 𝓞 E)})
    (mt Ideal.span_singleton_eq_top.1 (h_not_unit 2 le_rfl))
  obtain ⟨P3, hP3_max, h3_le⟩ := Ideal.exists_le_maximal (Ideal.span {(3 : 𝓞 E)})
    (mt Ideal.span_singleton_eq_top.1 (h_not_unit 3 (by decide)))
  have h2_mem : (2 : 𝓞 E) ∈ P2 := h2_le (Ideal.subset_span rfl)
  have h3_mem : (3 : 𝓞 E) ∈ P3 := h3_le (Ideal.subset_span rfl)
  have hP2_ne : P2 ≠ ⊥ := fun h0 ↦ by
    rw [h0, Ideal.mem_bot] at h2_mem
    exact (by norm_num : (2 : 𝓞 E) ≠ 0) h2_mem
  have hP3_ne : P3 ≠ ⊥ := fun h0 ↦ by
    rw [h0, Ideal.mem_bot] at h3_mem
    exact (by norm_num : (3 : 𝓞 E) ≠ 0) h3_mem
  let v : FinPlace E := ⟨P2, hP2_max.isPrime, hP2_ne⟩
  let w₀ : FinPlace E := ⟨P3, hP3_max.isPrime, hP3_ne⟩
  have hv_split : v.IsSplit := StablyUnramified.isSplit_of_two_mem h2_mem
  have h2_star : (2 : 𝓞 E) ∈ (star v).asIdeal := by
    change star (2 : 𝓞 E) ∈ v.asIdeal
    simpa using h2_mem
  have h_ne (u : FinPlace E) (h2u : (2 : 𝓞 E) ∈ u.asIdeal) : w₀ ≠ u := by
    intro heq
    rw [← heq] at h2u
    have h1 : (1 : 𝓞 E) ∈ w₀.asIdeal := by
      have hsub := w₀.asIdeal.sub_mem h3_mem h2u
      rwa [show (3 : 𝓞 E) - 2 = 1 by norm_num] at hsub
    exact w₀.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  exact ⟨v, w₀, hv_split, h_ne v h2_mem, h_ne (star v) h2_star⟩

private lemma exists_unitary_intFinAdele_of_split {E : Type} [Field E] [NumberField E]
    [IsCMField E] {v : FinPlace E} (hv : v.IsSplit) (a : (LocField v)ˣ)
    (ha_val : Valued.v a.val = 1) :
    ∃ u : (Ô E)ˣ,
      u.val.val * star u.val.val = 1 ∧
      u.val.val v = a.val ∧
      ∀ w : FinPlace E, w ≠ v → w ≠ star v → u.val.val w = 1 := by
  classical
  let b : LocField (star v) := conjLoc rfl a⁻¹.val
  let u_raw : 𝔸f E := 1 + singleAdele v (a.val - 1) + singleAdele (star v) (b - 1)
  have hu_at_v : u_raw v = a.val := by
    change (1 : LocField v) + RestrictedProduct.single LocInt v (a.val - 1) v +
      RestrictedProduct.single LocInt (star v) (b - 1) v = a.val
    rw [RestrictedProduct.single_eq_same, RestrictedProduct.single_eq_of_ne (h := hv.symm)]
    ring
  have hu_at_sv : u_raw (star v) = b := by
    change (1 : LocField (star v)) + RestrictedProduct.single LocInt v (a.val - 1) (star v) +
      RestrictedProduct.single LocInt (star v) (b - 1) (star v) = b
    rw [RestrictedProduct.single_eq_of_ne (h := hv), RestrictedProduct.single_eq_same]
    ring
  have hu_off (w : FinPlace E) (hw1 : w ≠ v) (hw2 : w ≠ star v) : u_raw w = 1 := by
    change (1 : LocField w) + RestrictedProduct.single LocInt v (a.val - 1) w +
      RestrictedProduct.single LocInt (star v) (b - 1) w = 1
    rw [RestrictedProduct.single_eq_of_ne (h := hw1), RestrictedProduct.single_eq_of_ne (h := hw2)]
    ring
  have hstar_u_v : (star u_raw) v = a⁻¹.val := by
    have h1 : evalAt v (star u_raw) = conjLoc (star_star v) (evalAt (star v) u_raw) :=
      evalAt_star_eq_conjLoc (star_star v) u_raw
    change evalAt v (star u_raw) = a⁻¹.val
    rw [h1]
    change conjLoc (star_star v) (u_raw (star v)) = a⁻¹.val
    rw [hu_at_sv]
    have h_st : star (star (singleAdele v a⁻¹.val)) = singleAdele v a⁻¹.val := star_star _
    have h_eval := congrArg (fun x : 𝔸f E ↦ evalAt v x) h_st
    rw [evalAt_star_eq_conjLoc (star_star v), evalAt_star_eq_conjLoc rfl] at h_eval
    change conjLoc (star_star v) (conjLoc rfl (RestrictedProduct.single LocInt v a⁻¹.val v)) =
      RestrictedProduct.single LocInt v a⁻¹.val v at h_eval
    rwa [RestrictedProduct.single_eq_same] at h_eval
  have hstar_u_sv : (star u_raw) (star v) = conjLoc rfl a.val := by
    have h1 : evalAt (star v) (star u_raw) = conjLoc rfl (evalAt v u_raw) :=
      evalAt_star_eq_conjLoc rfl u_raw
    change evalAt (star v) (star u_raw) = _
    rw [h1]
    change conjLoc rfl (u_raw v) = _
    rw [hu_at_v]
  have hstar_u_off (w : FinPlace E) (hw1 : w ≠ v) (hw2 : w ≠ star v) : (star u_raw) w = 1 := by
    have h1 : evalAt w (star u_raw) = conjLoc (star_star w) (evalAt (star w) u_raw) :=
      evalAt_star_eq_conjLoc (star_star w) u_raw
    change evalAt w (star u_raw) = 1
    rw [h1]
    have hsw1 : star w ≠ v := fun h ↦ hw2 (by rw [← h, star_star])
    have hsw2 : star w ≠ star v := fun h ↦ hw1 (star_involutive.injective h)
    change conjLoc (star_star w) (u_raw (star w)) = 1
    rw [hu_off (star w) hsw1 hsw2, map_one]
  have hu_mul_star : u_raw * star u_raw = 1 := by
    ext1 w
    change u_raw w * (star u_raw) w = 1
    by_cases hw1 : w = v
    · subst hw1; rw [hu_at_v, hstar_u_v, a.mul_inv]
    · by_cases hw2 : w = star v
      · subst hw2; rw [hu_at_sv, hstar_u_sv, ← map_mul, a.inv_mul, map_one]
      · rw [hu_off w hw1 hw2, hstar_u_off w hw1 hw2, mul_one]
  have hu_star_mul : star u_raw * u_raw = 1 := by rwa [mul_comm]
  have hb_val : Valued.v b = 1 := by
    have ha_inv_val : Valued.v a⁻¹.val = 1 := by
      have hmul : Valued.v a.val * Valued.v a⁻¹.val = 1 := by
        rw [← map_mul, a.mul_inv, map_one]
      rw [ha_val, one_mul] at hmul
      exact hmul
    rw [v_conjLoc rfl, ha_inv_val]
  have hu_mem : u_raw ∈ Ô E := by
    rw [mem_Ô]
    intro w
    by_cases hw1 : w = v
    · subst hw1; rw [hu_at_v, ha_val]
    · by_cases hw2 : w = star v
      · subst hw2; rw [hu_at_sv, hb_val]
      · rw [hu_off w hw1 hw2, map_one]
  let u : (Ô E)ˣ :=
    ⟨⟨u_raw, hu_mem⟩, ⟨star u_raw, star_mem_Ô hu_mem⟩, Subtype.ext hu_mul_star, Subtype.ext hu_star_mul⟩
  exact ⟨u, hu_mul_star, hu_at_v, hu_off⟩

private lemma locField_norm_le_iff_v_le {E : Type} [Field E] [NumberField E] (w : FinPlace E)
    (x y : LocField w) : ‖x‖ ≤ ‖y‖ ↔ Valued.v x ≤ Valued.v y := by
  have hq : 1 < (w.q : NNReal) := Nat.one_lt_cast.2 w.one_lt_q
  simp only [FinitePlace.norm_def, NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono hq).le_iff_le

private lemma locField_norm_lt_iff_v_lt {E : Type} [Field E] [NumberField E] (w : FinPlace E)
    (x y : LocField w) : ‖x‖ < ‖y‖ ↔ Valued.v x < Valued.v y := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, locField_norm_le_iff_v_le, locField_norm_le_iff_v_le]

private lemma exists_unitary_change_ne_theta_norm {E : Type} [Field E] [CMType E] [W₁ : WeilData E]
    (V₁ : Space E Unit 1) [V₁.IsStd] :
    ∃ (u : (Ô E)ˣ) (γ₁ γ₂ γ₃ : Unit → E),
      u.val.val * star u.val.val = 1 ∧
      u.val.val • finiteImage γ₃ - finiteImage γ₃ ∈ stdLattice E Unit ∧
      V₁.entireTheta (V₁.ϱ (finVec (finiteImage γ₃)) V₁.vacElem) 0 ≠ 0 ∧
      u.val.val • finiteImage γ₁ - finiteImage γ₂ ∈ stdLattice E Unit ∧
      ‖V₁.entireTheta (V₁.ϱ (finVec (finiteImage γ₁)) V₁.vacElem) 0‖ ≠
        ‖V₁.entireTheta (V₁.ϱ (finVec (finiteImage γ₂)) V₁.vacElem) 0‖ := by
  classical
  let φ : (InfinitePlace E × Unit → ℂ) → ℝ := fun z ↦
    Real.exp (-(∑ p : InfinitePlace E × Unit, ‖z p‖ ^ 2) / 2) *
      ‖V₁.entireTheta V₁.vacElem (-z)‖
  have hφ_cont : Continuous φ := by
    have hθ_cont : Continuous (V₁.entireTheta V₁.vacElem) :=
      (V₁.differentiable_entireTheta rfl V₁.projReal_vacElem).continuous
    have hsum_cont : Continuous (fun z : InfinitePlace E × Unit → ℂ ↦
        ∑ p : InfinitePlace E × Unit, ‖z p‖ ^ 2) := by
      fun_prop
    exact (Real.continuous_exp.comp (hsum_cont.neg.div_const 2)).mul
      (continuous_norm.comp (hθ_cont.comp continuous_neg))
  obtain ⟨⟨z₀, hz₀⟩, ⟨z₁, z₂, hz₁₂⟩⟩ := exists_ne_norm_theta_shift V₁
  obtain ⟨v, w₀, hv_split, hw₀_v, hw₀_sv⟩ := exists_splitPlace_and_other (E := E)
  let toRealImg : (InfinitePlace E → ℂ) → (InfinitePlace E × Unit → ℂ) :=
    fun z p ↦ z p.1 / (scaleIdele E).val.1 p.1
  have h_toRealImg_cont : Continuous toRealImg :=
    continuous_pi fun p ↦ (continuous_apply p.1).div_const _
  have h_toRealImg_eq (r : E) : toRealImg (fun w ↦ Φ w r) = realImage (fun _ : Unit ↦ r) := by
    ext ⟨w, _⟩
    simp [toRealImg, realImage, realCoord, toAdele]
  have h_scale_ne (w : InfinitePlace E) : (scaleIdele E).val.1 w ≠ 0 := by
    have hmul : (scaleIdele E).val.1 w * (scaleIdele E)⁻¹.val.1 w = 1 :=
      congrFun (congrArg Prod.fst (scaleIdele E).mul_inv) w
    exact left_ne_zero_of_mul_eq_one hmul
  let fromRealImg : (InfinitePlace E × Unit → ℂ) → (InfinitePlace E → ℂ) :=
    fun z w ↦ (scaleIdele E).val.1 w * z (w, ())
  have h_to_from (z : InfinitePlace E × Unit → ℂ) : toRealImg (fromRealImg z) = z := by
    ext ⟨w, _⟩
    simp [toRealImg, fromRealImg, h_scale_ne w]
  let αÔ : Set (𝔸f E) := (fun y : 𝔸f E ↦ (WeilData.α : (𝔸f E)ˣ).val * y) '' (Ô E : Set (𝔸f E))
  have hαÔ_open : IsOpen αÔ := by
    have h_eq : αÔ = (fun y : 𝔸f E ↦ (WeilData.α : (𝔸f E)ˣ)⁻¹.val * y) ⁻¹' (Ô E : Set (𝔸f E)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        change (WeilData.α : (𝔸f E)ˣ)⁻¹.val * ((WeilData.α : (𝔸f E)ˣ).val * x) ∈ Ô E
        rw [← mul_assoc, Units.inv_mul, one_mul]
        exact hx
      · intro hy
        refine ⟨(WeilData.α : (𝔸f E)ˣ)⁻¹.val * y, hy, ?_⟩
        dsimp only
        rw [← mul_assoc, Units.mul_inv, one_mul]
    rw [h_eq]
    exact isOpen_Ô.preimage (continuous_const.mul continuous_id)
  have hαÔ_mem_iff (y : 𝔸f E) : y ∈ αÔ ↔ (WeilData.α : (𝔸f E)ˣ)⁻¹.val * y ∈ Ô E := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [← mul_assoc, Units.inv_mul, one_mul]
    · intro hy
      refine ⟨(WeilData.α : (𝔸f E)ˣ)⁻¹.val * y, hy, ?_⟩
      dsimp only
      rw [← mul_assoc, Units.mul_inv, one_mul]
  have h_sa (s_pl : FinPlace E) {U : Set (InfinitePlace E → ℂ)} (hU_open : IsOpen U)
      (hU_ne : U.Nonempty) :
      ∃ r : E, (fun w ↦ Φ w r) ∈ U ∧
        ∀ w : FinPlace E, w ≠ s_pl →
          Valued.v ((finiteImage (fun _ : Unit ↦ r) ()) w) ≤ 1 := by
    obtain ⟨zU, hzU⟩ := hU_ne
    have hO : IsOpen (U ×ˢ αÔ) := hU_open.prod hαÔ_open
    have hO_ne : (U ×ˢ αÔ).Nonempty := ⟨(zU, 0), hzU, ⟨0, (Ô E).zero_mem, mul_zero _⟩⟩
    obtain ⟨⟨r, a⟩, hr_U, hr_α⟩ :=
      (strong_approximation (S := ({s_pl} : Set (FinPlace E))) (Set.singleton_nonempty s_pl)).exists_mem_open
        hO hO_ne
    refine ⟨r, ?_, fun w hw ↦ ?_⟩
    · have h1 : (toAdele r + Exchange.idemAdele {s_pl} * a).1 = fun w ↦ Φ w r := by
        ext w; simp [Exchange.idemAdele, toAdele]
      rwa [h1] at hr_U
    · have h_mem : (WeilData.α : (𝔸f E)ˣ)⁻¹.val * (toAdele r + Exchange.idemAdele {s_pl} * a).2 ∈ Ô E :=
        (hαÔ_mem_iff _).1 hr_α
      have h_eq : ((toAdele r + Exchange.idemAdele {s_pl} * a).2) w = algebraMap E (𝔸f E) r w := by
        change algebraMap E (𝔸f E) r w + (idem ({s_pl} : Set (FinPlace E)) : 𝔸f E) w * a.2 w = _
        have hid : (idem ({s_pl} : Set (FinPlace E)) : 𝔸f E) w = 0 := by
          change (if w ∈ ({s_pl} : Set (FinPlace E)) then 1 else 0) = 0
          simp [hw]
        rw [hid, zero_mul, add_zero]
      have h_val := mem_Ô.1 h_mem w
      change Valued.v (((WeilData.α : (𝔸f E)ˣ)⁻¹.val w) * ((toAdele r + Exchange.idemAdele {s_pl} * a).2 w)) ≤ 1
        at h_val
      rw [h_eq] at h_val
      exact h_val
  have hU3_open : IsOpen {z : InfinitePlace E → ℂ | φ (toRealImg z) ≠ 0} :=
    isOpen_ne.preimage (hφ_cont.comp h_toRealImg_cont)
  have hU3_ne : {z : InfinitePlace E → ℂ | φ (toRealImg z) ≠ 0}.Nonempty :=
    ⟨fromRealImg z₀, by show φ (toRealImg (fromRealImg z₀)) ≠ 0; rw [h_to_from]; exact hz₀⟩
  obtain ⟨r₃, hr₃_nz, hr₃_int⟩ := h_sa w₀ hU3_open hU3_ne
  let ψ : (InfinitePlace E → ℂ) → ℝ := fun z ↦ φ (toRealImg z)
  have hψ_cont : Continuous ψ := hφ_cont.comp h_toRealImg_cont
  let y₁ : InfinitePlace E → ℂ := fromRealImg z₁
  let y₂ : InfinitePlace E → ℂ := fromRealImg z₂
  have hy₁₂ : ψ y₁ ≠ ψ y₂ := by
    change φ (toRealImg (fromRealImg z₁)) ≠ φ (toRealImg (fromRealImg z₂))
    rw [h_to_from, h_to_from]
    exact hz₁₂
  let δ : ℝ := |ψ y₁ - ψ y₂| / 2
  have hδ_pos : 0 < δ := half_pos (abs_sub_pos.2 hy₁₂)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.continuousAt_iff.1 (hψ_cont.continuousAt (x := y₁)) δ hδ_pos
  obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := Metric.continuousAt_iff.1 (hψ_cont.continuousAt (x := y₂)) δ hδ_pos
  let ρ : ℝ := min ρ₁ ρ₂
  have hρ_pos : 0 < ρ := lt_min hρ₁_pos hρ₂_pos
  obtain ⟨r₁, hr₁_ball, hr₁_int⟩ :=
    h_sa v Metric.isOpen_ball (Metric.nonempty_ball.2 (half_pos hρ_pos) : (Metric.ball y₁ (ρ / 2)).Nonempty)
  obtain ⟨r₂, hr₂_ball, hr₂_int⟩ :=
    h_sa v Metric.isOpen_ball (Metric.nonempty_ball.2 (half_pos hρ_pos) : (Metric.ball y₂ (ρ / 2)).Nonempty)
  let M_fin : ℝ := max (‖algebraMap E (𝔸f E) r₁ v‖) (‖algebraMap E (𝔸f E) r₂ v‖) + 1
  have hM_fin_pos : 0 < M_fin := by positivity
  have h_fin_α_finite : (Function.mulSupport fun w : FinPlace E ↦ ‖(WeilData.α : (𝔸f E)ˣ).val w‖).Finite := by
    refine (finite_setOf_valued_val_ne_one (WeilData.α : (𝔸f E)ˣ)).subset ?_
    intro w hw
    simp only [Function.mem_mulSupport] at hw
    intro hv1
    exact hw (by rw [FinitePlace.norm_def, hv1, map_one, NNReal.coe_one])
  let C_α : ℝ := ∏ᶠ w : FinPlace E, ‖(WeilData.α : (𝔸f E)ˣ).val w‖
  have hC_α_pos : 0 < C_α := by
    rw [show C_α = ∏ w ∈ h_fin_α_finite.toFinset, ‖(WeilData.α : (𝔸f E)ˣ).val w‖ from
      finprod_eq_prod_of_mulSupport_subset _ fun w hw ↦ h_fin_α_finite.mem_toFinset.2 hw]
    refine Finset.prod_pos fun w _ ↦ ?_
    have hmul : (WeilData.α : (𝔸f E)ˣ).val w * (WeilData.α : (𝔸f E)ˣ)⁻¹.val w = 1 := by
      change ((WeilData.α : (𝔸f E)ˣ).val * (WeilData.α : (𝔸f E)ˣ)⁻¹.val) w = 1
      rw [Units.mul_inv]; rfl
    exact norm_pos_iff.2 (left_ne_zero_of_mul_eq_one hmul)
  have hα_v_pos : 0 < ‖(WeilData.α : (𝔸f E)ˣ).val v‖ := by
    have hmul : (WeilData.α : (𝔸f E)ˣ).val v * (WeilData.α : (𝔸f E)ˣ)⁻¹.val v = 1 := by
      change ((WeilData.α : (𝔸f E)ˣ).val * (WeilData.α : (𝔸f E)ˣ)⁻¹.val) v = 1
      rw [Units.mul_inv]; rfl
    exact norm_pos_iff.2 (left_ne_zero_of_mul_eq_one hmul)
  let B_prod : ℝ := (C_α / ‖(WeilData.α : (𝔸f E)ˣ).val v‖) * M_fin
  have hB_prod_pos : 0 < B_prod := mul_pos (div_pos hC_α_pos hα_v_pos) hM_fin_pos
  let g_inf : ℕ := Fintype.card (InfinitePlace E)
  have hg_pos : 0 < g_inf := Fintype.card_pos
  let ε : ℝ := min (ρ / 2) (min (1 / 2) ((B_prod + 1)⁻¹))
  have hε_pos : 0 < ε := lt_min (half_pos hρ_pos) (lt_min (by norm_num) (inv_pos.2 (by linarith)))
  have hε_le_half : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_inv : ε ≤ (B_prod + 1)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  let z_tiny : InfinitePlace E → ℂ := fun _ ↦ ((ε / 2 : ℝ) : ℂ)
  obtain ⟨r₀, hr₀_ball, hr₀_int⟩ :=
    h_sa v Metric.isOpen_ball (Metric.nonempty_ball.2 (show 0 < ε / 4 by linarith) :
      (Metric.ball z_tiny (ε / 4)).Nonempty)
  have hr₀_dist (w : InfinitePlace E) : ‖Φ w r₀ - ((ε / 2 : ℝ) : ℂ)‖ < ε / 4 := by
    have h1 : dist (fun w' ↦ Φ w' r₀) z_tiny < ε / 4 := Metric.mem_ball.1 hr₀_ball
    rw [← Complex.dist_eq]
    exact (dist_le_pi_dist _ _ w).trans_lt h1
  have hr₀_norm_lt (w : InfinitePlace E) : ‖Φ w r₀‖ < ε := by
    have h1 := norm_add_le (Φ w r₀ - ((ε / 2 : ℝ) : ℂ)) ((ε / 2 : ℝ) : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
    linarith [hr₀_dist w]
  have hr₀_ne : r₀ ≠ 0 := by
    intro h0
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace E))
    have h1 := hr₀_dist w
    rw [h0, map_zero, zero_sub, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)] at h1
    linarith
  have hr₀_v_gt : max (‖algebraMap E (𝔸f E) r₁ v‖) (‖algebraMap E (𝔸f E) r₂ v‖) <
      ‖algebraMap E (𝔸f E) r₀ v‖ := by
    let r₀u : Eˣ := Units.mk0 r₀ hr₀_ne
    have hpf : (∏ w : InfinitePlace E, ‖Φ w r₀‖ ^ 2) *
        (∏ᶠ w : FinPlace E, ‖algebraMap E (𝔸f E) r₀ w‖) = 1 := by
      simpa [ideleAbs_apply, r₀u, toAdele] using ideleAbs_toAdele r₀u
    have h_inf_lt : (∏ w : InfinitePlace E, ‖Φ w r₀‖ ^ 2) < B_prod⁻¹ := by
      have h_each : ∏ w : InfinitePlace E, ‖Φ w r₀‖ ^ 2 ≤ ε ^ (2 * g_inf) := by
        calc ∏ w : InfinitePlace E, ‖Φ w r₀‖ ^ 2
            ≤ ∏ _w : InfinitePlace E, ε ^ 2 := by
                gcongr with w _
                exact (hr₀_norm_lt w).le
          _ = (ε ^ 2) ^ g_inf := by simp [g_inf]
          _ = ε ^ (2 * g_inf) := by rw [← pow_mul]
      have h_pow_le : ε ^ (2 * g_inf) ≤ ε := by
        have h1 : 1 ≤ 2 * g_inf := by omega
        calc ε ^ (2 * g_inf) ≤ ε ^ 1 := pow_le_pow_of_le_one hε_pos.le (by linarith) h1
          _ = ε := pow_one ε
      have h_lt : (B_prod + 1)⁻¹ < B_prod⁻¹ :=
        inv_strictAnti₀ hB_prod_pos (by linarith)
      exact h_each.trans_lt (h_pow_le.trans_lt (hε_le_inv.trans_lt h_lt))
    have h_fin_r₀_finite : (Function.mulSupport fun w : FinPlace E ↦ ‖algebraMap E (𝔸f E) r₀ w‖).Finite := by
      refine (finite_setOf_valued_val_ne_one (principalIdele r₀u)).subset ?_
      intro w hw
      simp only [Function.mem_mulSupport] at hw
      intro hv1
      change Valued.v (algebraMap E (𝔸f E) r₀ w) = 1 at hv1
      exact hw (by rw [FinitePlace.norm_def, hv1, map_one, NNReal.coe_one])
    have h_le_off (w : FinPlace E) (hw : w ≠ v) :
        ‖algebraMap E (𝔸f E) r₀ w‖ ≤ ‖(WeilData.α : (𝔸f E)ˣ).val w‖ := by
      have h1 := hr₀_int w hw
      have h2 : Valued.v ((WeilData.α : (𝔸f E)ˣ)⁻¹.val w) * Valued.v (algebraMap E (𝔸f E) r₀ w) ≤ 1 := by
        simpa [finiteImage, map_mul] using h1
      have h_mul_α : Valued.v ((WeilData.α : (𝔸f E)ˣ).val w) *
          Valued.v ((WeilData.α : (𝔸f E)ˣ)⁻¹.val w) = 1 := by
        rw [← map_mul]
        change Valued.v (((WeilData.α : (𝔸f E)ˣ).val * (WeilData.α : (𝔸f E)ˣ)⁻¹.val) w) = 1
        rw [Units.mul_inv]; exact map_one _
      have hval_le : Valued.v (algebraMap E (𝔸f E) r₀ w) ≤ Valued.v ((WeilData.α : (𝔸f E)ˣ).val w) := by
        have h3 := mul_le_mul_of_nonneg_left h2 (zero_le : (0 : _) ≤ Valued.v ((WeilData.α : (𝔸f E)ˣ).val w))
        rw [← mul_assoc, h_mul_α, one_mul, mul_one] at h3
        exact h3
      exact (locField_norm_le_iff_v_le w _ _).2 hval_le
    let S_fin : Finset (FinPlace E) :=
      insert v (h_fin_r₀_finite.toFinset ∪ h_fin_α_finite.toFinset)
    have h_prod_r₀ : (∏ᶠ w : FinPlace E, ‖algebraMap E (𝔸f E) r₀ w‖) =
        ∏ w ∈ S_fin, ‖algebraMap E (𝔸f E) r₀ w‖ :=
      finprod_eq_prod_of_mulSupport_subset _ fun w hw ↦
        Finset.mem_insert_of_mem (Finset.mem_union_left _ (h_fin_r₀_finite.mem_toFinset.2 hw))
    have h_prod_α : C_α = ∏ w ∈ S_fin, ‖(WeilData.α : (𝔸f E)ˣ).val w‖ :=
      finprod_eq_prod_of_mulSupport_subset _ fun w hw ↦
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (h_fin_α_finite.mem_toFinset.2 hw))
    have h_fin_le : (∏ᶠ w : FinPlace E, ‖algebraMap E (𝔸f E) r₀ w‖) ≤
        ‖algebraMap E (𝔸f E) r₀ v‖ * (C_α / ‖(WeilData.α : (𝔸f E)ˣ).val v‖) := by
      rw [h_prod_r₀, h_prod_α, ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self v _),
        ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self v _),
        mul_div_cancel_left₀ _ hα_v_pos.ne']
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      gcongr with w hw
      exact h_le_off w (Finset.ne_of_mem_erase hw)
    have h_fin_gt : B_prod < ∏ᶠ w : FinPlace E, ‖algebraMap E (𝔸f E) r₀ w‖ := by
      have h_inf_pos : 0 < ∏ w : InfinitePlace E, ‖Φ w r₀‖ ^ 2 :=
        Finset.prod_pos fun w _ ↦ sq_pos_of_pos (norm_pos_iff.2 ((map_ne_zero (Φ w)).2 hr₀_ne))
      have h1 : (∏ w : InfinitePlace E, ‖Φ w r₀‖ ^ 2) * B_prod <
          (∏ w : InfinitePlace E, ‖Φ w r₀‖ ^ 2) *
            (∏ᶠ w : FinPlace E, ‖algebraMap E (𝔸f E) r₀ w‖) := by
        rw [hpf]
        calc (∏ w : InfinitePlace E, ‖Φ w r₀‖ ^ 2) * B_prod
            < B_prod⁻¹ * B_prod := mul_lt_mul_of_pos_right h_inf_lt hB_prod_pos
          _ = 1 := inv_mul_cancel₀ hB_prod_pos.ne'
      exact lt_of_mul_lt_mul_left h1 h_inf_pos.le
    have h_lt_M : M_fin < ‖algebraMap E (𝔸f E) r₀ v‖ := by
      have h1 : (C_α / ‖(WeilData.α : (𝔸f E)ˣ).val v‖) * M_fin <
          (C_α / ‖(WeilData.α : (𝔸f E)ˣ).val v‖) * ‖algebraMap E (𝔸f E) r₀ v‖ := by
        calc (C_α / ‖(WeilData.α : (𝔸f E)ˣ).val v‖) * M_fin
            = B_prod := rfl
          _ < ∏ᶠ w : FinPlace E, ‖algebraMap E (𝔸f E) r₀ w‖ := h_fin_gt
          _ ≤ ‖algebraMap E (𝔸f E) r₀ v‖ * (C_α / ‖(WeilData.α : (𝔸f E)ˣ).val v‖) := h_fin_le
          _ = (C_α / ‖(WeilData.α : (𝔸f E)ˣ).val v‖) * ‖algebraMap E (𝔸f E) r₀ v‖ := mul_comm _ _
      exact lt_of_mul_lt_mul_left h1 (div_pos hC_α_pos hα_v_pos).le
    linarith
  let γ₁ : Unit → E := fun _ ↦ r₁ + r₀
  let γ₂ : Unit → E := fun _ ↦ r₂ + r₀
  let γ₃ : Unit → E := fun _ ↦ r₃
  have hv_lt₁ : Valued.v (algebraMap E (𝔸f E) r₁ v) < Valued.v (algebraMap E (𝔸f E) r₀ v) :=
    (locField_norm_lt_iff_v_lt v _ _).1 ((le_max_left _ _).trans_lt hr₀_v_gt)
  have hv_lt₂ : Valued.v (algebraMap E (𝔸f E) r₂ v) < Valued.v (algebraMap E (𝔸f E) r₀ v) :=
    (locField_norm_lt_iff_v_lt v _ _).1 ((le_max_right _ _).trans_lt hr₀_v_gt)
  have hv_eq₁ : Valued.v (algebraMap E (𝔸f E) (r₁ + r₀) v) = Valued.v (algebraMap E (𝔸f E) r₀ v) := by
    rw [map_add]
    change Valued.v (algebraMap E (𝔸f E) r₁ v + algebraMap E (𝔸f E) r₀ v) = _
    rw [add_comm]
    exact Valuation.map_add_eq_of_lt_left _ hv_lt₁
  have hv_eq₂ : Valued.v (algebraMap E (𝔸f E) (r₂ + r₀) v) = Valued.v (algebraMap E (𝔸f E) r₀ v) := by
    rw [map_add]
    change Valued.v (algebraMap E (𝔸f E) r₂ v + algebraMap E (𝔸f E) r₀ v) = _
    rw [add_comm]
    exact Valuation.map_add_eq_of_lt_left _ hv_lt₂
  have hγ₁_v_ne : algebraMap E (𝔸f E) (r₁ + r₀) v ≠ 0 := by
    intro h0
    have hv0 : Valued.v (algebraMap E (𝔸f E) r₀ v) = 0 := by
      rw [← hv_eq₁, h0, map_zero]
    have h0' : algebraMap E (𝔸f E) r₀ v = 0 := (Valuation.zero_iff _).1 hv0
    exact hr₀_ne ((algebraMap E (LocField v)).injective h0')
  have hγ₂_v_ne : algebraMap E (𝔸f E) (r₂ + r₀) v ≠ 0 := by
    intro h0
    have hv0 : Valued.v (algebraMap E (𝔸f E) r₀ v) = 0 := by
      rw [← hv_eq₂, h0, map_zero]
    have h0' : algebraMap E (𝔸f E) r₀ v = 0 := (Valuation.zero_iff _).1 hv0
    exact hr₀_ne ((algebraMap E (LocField v)).injective h0')
  let a_loc : (LocField v)ˣ :=
    Units.mk0 (algebraMap E (𝔸f E) (r₂ + r₀) v / algebraMap E (𝔸f E) (r₁ + r₀) v)
      (div_ne_zero hγ₂_v_ne hγ₁_v_ne)
  have ha_val : Valued.v a_loc.val = 1 := by
    change Valued.v (algebraMap E (𝔸f E) (r₂ + r₀) v / algebraMap E (𝔸f E) (r₁ + r₀) v) = 1
    rw [map_div₀, hv_eq₁, hv_eq₂, div_self]
    exact (Valuation.ne_zero_iff _).2 fun h0 ↦ hr₀_ne ((algebraMap E (LocField v)).injective h0)
  obtain ⟨u, hu_unitary, hu_v, hu_off⟩ := exists_unitary_intFinAdele_of_split hv_split a_loc ha_val
  refine ⟨u, γ₁, γ₂, γ₃, hu_unitary, ?_, ?_, ?_, ?_⟩
  · intro _
    rw [mem_Ô]
    intro w
    change Valued.v (u.val.val w * (finiteImage γ₃ () w) - finiteImage γ₃ () w) ≤ 1
    by_cases hw1 : w = v
    · rw [hw1]
      have h3 : Valued.v (finiteImage γ₃ () v) ≤ 1 := hr₃_int v hw₀_v.symm
      have hu1 : Valued.v (u.val.val v) ≤ 1 := mem_Ô.1 u.val.2 v
      have hmul_le : Valued.v (u.val.val v * finiteImage γ₃ () v) ≤ 1 := by
        rw [map_mul]
        exact (mul_le_mul_of_nonneg_left h3 zero_le).trans (by rwa [mul_one])
      exact (Valuation.map_sub _ _ _).trans (max_le hmul_le h3)
    · by_cases hw2 : w = star v
      · rw [hw2]
        have h3 : Valued.v (finiteImage γ₃ () (star v)) ≤ 1 := hr₃_int (star v) hw₀_sv.symm
        have hu1 : Valued.v (u.val.val (star v)) ≤ 1 := mem_Ô.1 u.val.2 (star v)
        have hmul_le : Valued.v (u.val.val (star v) * finiteImage γ₃ () (star v)) ≤ 1 := by
          rw [map_mul]
          exact (mul_le_mul_of_nonneg_left h3 zero_le).trans (by rwa [mul_one])
        exact (Valuation.map_sub _ _ _).trans (max_le hmul_le h3)
      · rw [hu_off w hw1 hw2, one_mul, sub_self, map_zero]; exact zero_le
  · rw [← norm_ne_zero_iff, norm_entireTheta_rho_finVec_finiteImage_zero]
    simpa [φ, h_toRealImg_eq] using hr₃_nz
  · intro _
    rw [mem_Ô]
    intro w
    change Valued.v (u.val.val w * (finiteImage γ₁ () w) - finiteImage γ₂ () w) ≤ 1
    by_cases hw : w = v
    · rw [hw]
      have h_cancel : u.val.val v * (finiteImage γ₁ () v) - finiteImage γ₂ () v = 0 := by
        rw [hu_v]
        change (algebraMap E (𝔸f E) (r₂ + r₀) v / algebraMap E (𝔸f E) (r₁ + r₀) v) *
            ((WeilData.α : (𝔸f E)ˣ)⁻¹.val v * algebraMap E (𝔸f E) (r₁ + r₀) v) -
          (WeilData.α : (𝔸f E)ˣ)⁻¹.val v * algebraMap E (𝔸f E) (r₂ + r₀) v = 0
        field_simp [hγ₁_v_ne]
        ring
      rw [h_cancel, map_zero]; exact zero_le
    · have h1 : Valued.v (finiteImage γ₁ () w) ≤ 1 := by
        have hadd : finiteImage γ₁ () w = finiteImage (fun _ : Unit ↦ r₁) () w +
            finiteImage (fun _ : Unit ↦ r₀) () w := by
          simp [γ₁, finiteImage, map_add, mul_add]
        rw [hadd]
        exact (Valuation.map_add _ _ _).trans (max_le (hr₁_int w hw) (hr₀_int w hw))
      have h2 : Valued.v (finiteImage γ₂ () w) ≤ 1 := by
        have hadd : finiteImage γ₂ () w = finiteImage (fun _ : Unit ↦ r₂) () w +
            finiteImage (fun _ : Unit ↦ r₀) () w := by
          simp [γ₂, finiteImage, map_add, mul_add]
        rw [hadd]
        exact (Valuation.map_add _ _ _).trans (max_le (hr₂_int w hw) (hr₀_int w hw))
      have hu1 : Valued.v (u.val.val w) ≤ 1 := mem_Ô.1 u.val.2 w
      have hmul_le : Valued.v (u.val.val w * finiteImage γ₁ () w) ≤ 1 := by
        rw [map_mul]
        exact (mul_le_mul_of_nonneg_left h1 zero_le).trans (by rwa [mul_one])
      exact (Valuation.map_sub _ _ _).trans (max_le hmul_le h2)
  · rw [norm_entireTheta_rho_finVec_finiteImage_zero, norm_entireTheta_rho_finVec_finiteImage_zero]
    change φ (realImage (fun _ : Unit ↦ r₁ + r₀)) ≠ φ (realImage (fun _ : Unit ↦ r₂ + r₀))
    rw [← h_toRealImg_eq (r₁ + r₀), ← h_toRealImg_eq (r₂ + r₀)]
    change ψ (fun w ↦ Φ w (r₁ + r₀)) ≠ ψ (fun w ↦ Φ w (r₂ + r₀))
    have hd₁ : dist (fun w ↦ Φ w (r₁ + r₀)) y₁ < ρ₁ := by
      have h_tr : dist (fun w ↦ Φ w (r₁ + r₀)) y₁ ≤
          dist (fun w ↦ Φ w r₁) y₁ + ‖fun w ↦ Φ w r₀‖ := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : (fun w ↦ Φ w (r₁ + r₀)) - y₁ = ((fun w ↦ Φ w r₁) - y₁) + (fun w ↦ Φ w r₀) := by
          ext w; simp [map_add]; ring
        rw [hsub]
        exact norm_add_le _ _
      have hr₀_pi : ‖fun w ↦ Φ w r₀‖ < ρ / 2 := by
        rw [pi_norm_lt_iff (half_pos hρ_pos)]
        intro w
        exact (hr₀_norm_lt w).trans_le (min_le_left _ _)
      have hr₁_d : dist (fun w ↦ Φ w r₁) y₁ < ρ / 2 := Metric.mem_ball.1 hr₁_ball
      have hρ_le : ρ ≤ ρ₁ := min_le_left _ _
      linarith [h_tr, hr₀_pi, hr₁_d, hρ_le]
    have hd₂ : dist (fun w ↦ Φ w (r₂ + r₀)) y₂ < ρ₂ := by
      have h_tr : dist (fun w ↦ Φ w (r₂ + r₀)) y₂ ≤
          dist (fun w ↦ Φ w r₂) y₂ + ‖fun w ↦ Φ w r₀‖ := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : (fun w ↦ Φ w (r₂ + r₀)) - y₂ = ((fun w ↦ Φ w r₂) - y₂) + (fun w ↦ Φ w r₀) := by
          ext w; simp [map_add]; ring
        rw [hsub]
        exact norm_add_le _ _
      have hr₀_pi : ‖fun w ↦ Φ w r₀‖ < ρ / 2 := by
        rw [pi_norm_lt_iff (half_pos hρ_pos)]
        intro w
        exact (hr₀_norm_lt w).trans_le (min_le_left _ _)
      have hr₂_d : dist (fun w ↦ Φ w r₂) y₂ < ρ / 2 := Metric.mem_ball.1 hr₂_ball
      have hρ_le : ρ ≤ ρ₂ := min_le_right _ _
      linarith [h_tr, hr₀_pi, hr₂_d, hρ_le]
    have hψ₁ : |ψ (fun w ↦ Φ w (r₁ + r₀)) - ψ y₁| < δ := by
      simpa [Real.dist_eq] using hρ₁ hd₁
    have hψ₂ : |ψ (fun w ↦ Φ w (r₂ + r₀)) - ψ y₂| < δ := by
      simpa [Real.dist_eq] using hρ₂ hd₂
    intro heq
    have h_tri : |ψ y₁ - ψ y₂| ≤
        |ψ (fun w ↦ Φ w (r₁ + r₀)) - ψ y₁| + |ψ (fun w ↦ Φ w (r₂ + r₀)) - ψ y₂| := by
      rw [← heq]
      have h1 : ψ y₁ - ψ y₂ = -(ψ (fun w ↦ Φ w (r₁ + r₀)) - ψ y₁) + (ψ (fun w ↦ Φ w (r₁ + r₀)) - ψ y₂) := by
        ring
      rw [h1]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    have hδ_eq : δ = |ψ y₁ - ψ y₂| / 2 := rfl
    linarith [h_tri, hψ₁, hψ₂, hδ_eq]

theorem not_forall_mulAlphaUnit_isJetConjugateToPi
    {E₀ E' : Type} [Field E₀] [CMType E₀] [WeilData E₀]
    [Field E'] [CMType E'] [W₁ : WeilData E']
    {σ : ℂ ≃+* ℂ} {e : InfinitePlace E₀ ≃ InfinitePlace E'}
    {s₀ : InfinitePlace E₀ → ℂ} {β : 𝔸f E₀ →+ 𝔸f E'}
    (hβ_surj : Function.Surjective β)
    (hβ_lat_surj : ∀ y : Unit → 𝔸f E', y ∈ stdLattice E' Unit →
      ∃ x : Unit → 𝔸f E₀, x ∈ stdLattice E₀ Unit ∧ β ∘ x = y)
    (h_semi : ∀ {y : Unit → 𝔸f E₀}, y ∈ stdLattice E₀ Unit →
      σ (stdLattice.semichar (E := E₀) y) = @stdLattice.semichar E' Unit _ _ W₁ _ (β ∘ y))
    (h_all : ∀ (u : (Ô E')ˣ), u.val.val * star u.val.val = 1 →
      let W_u : WeilData E' := W₁.mulAlphaUnit u
      ∃ (t : InfinitePlace E' → ℂ)
        (F : @𝒮 E' _ _ W_u Unit _ _ 1 (stdSpace E' Unit)),
        (∀ w, t w ≠ 0) ∧
        F ∈ @Space.finitePart E' _ _ W_u Unit _ _ 1 (stdSpace E' Unit) ∧
        ∀ x : Unit → 𝔸f E₀,
          @Space.IsJetConjugateToPi E₀ _ _ _ Unit _ _ 1 (stdSpace E₀ Unit)
            E' _ _ W_u (stdSpace E' Unit) (σ : ℂ →+* ℂ) e s₀ t
            ((stdSpace E₀ Unit).ϱ (finVec x) (stdSpace E₀ Unit).vacElem)
            (@Space.ϱ E' _ _ W_u Unit _ _ 1 (stdSpace E' Unit)
              (@finVec E' _ _ W_u Unit (β ∘ x)) F)) :
    False := by
  let V₀ := stdSpace E₀ Unit
  let V₁ := stdSpace E' Unit
  obtain ⟨u, γ₁, γ₂, γ₃, hu_unitary, hγ₃_lat, hγ₃_nz, hγ₁₂_lat, hγ₁₂_ne⟩ :=
    exists_unitary_change_ne_theta_norm (W₁ := W₁) V₁
  have h_extract (u' : (Ô E')ˣ) (hu' : u'.val.val * star u'.val.val = 1) :
      ∃ (c' : ℂ) (t' : InfinitePlace E' → ℂ),
        c' ≠ 0 ∧ (∀ w, t' w ≠ 0) ∧
        ∀ x : Unit → 𝔸f E₀,
          (V₀.jetSeriesPi s₀ (V₀.ϱ (finVec x) V₀.vacElem)).map (σ : ℂ →+* ℂ) =
            (V₁.jetSeriesPi t' (V₁.ϱ (finVec (u'.val.val • (β ∘ x))) (c' • V₁.vacElem))).rename
              (Prod.map e.symm id) := by
    let u_unit : unitary (𝔸f E') := ⟨u'.val.val, Unitary.mem_iff.2 ⟨by rwa [mul_comm], hu'⟩⟩
    have hF'_ex :
        ∃ (t' : InfinitePlace E' → ℂ) (F' : 𝒮 V₁),
          (∀ w, t' w ≠ 0) ∧ F' ∈ V₁.finitePart ∧
          ∀ x : Unit → 𝔸f E₀,
            (V₀.jetSeriesPi s₀ (V₀.ϱ (finVec x) V₀.vacElem)).map (σ : ℂ →+* ℂ) =
              (V₁.jetSeriesPi t' (V₁.ϱ (finVec (u'.val.val • (β ∘ x))) F')).rename
                (Prod.map e.symm id) := by
      obtain ⟨t', F_u, ht', hF_u_mem, hJ_u⟩ := h_all u' hu'
      let W_u : WeilData E' := W₁.mulAlphaUnit u'
      let V_u : Space E' Unit 1 := stdSpace E' Unit
      let D : WeilDataChange W₁ W_u 1 :=
        { j_eq := by change W₁.j * (1 : E') * star (1 : E') = W₁.j; simp
          u := u_unit
          alpha_eq := by
            change W₁.α.val * u'.val.val = algebraMap E' (𝔸f E') 1 * (u'.val.val * W₁.α.val)
            rw [map_one, one_mul, mul_comm]
          selfDualAddChar_eq := fun z ↦ by
            rw [WeilData.mulAlphaUnit_selfDualAddChar, hu', one_mul]
          semichar_eq := fun z _ ↦ by
            rw [WeilData.mulAlphaUnit_semichar]
            exact (@stdLattice.semichar_smul_unitary E' Unit _ _ W₁ _ u_unit (fun _ ↦ z)).symm }
      obtain ⟨c₀, -, hjet_eq⟩ := @WeilDataChange.exists_jetSeriesPi_eq E' _ _ W₁ W_u 1 D
        Unit _ _ 1 V₁ V_u inferInstance inferInstance
      refine ⟨t', c₀ • D.modelMap V₁ V_u F_u, ht',
        (@Space.finitePart E' _ _ W₁ Unit _ _ 1 V₁).smul_mem c₀ (D.map_mem_finitePart V₁ V_u hF_u_mem),
        fun x ↦ ?_⟩
      have h1 := hJ_u x
      dsimp only [Space.IsJetConjugateToPi] at h1
      rw [h1, hjet_eq t', D.map_finVec]
      have hphase : (fun w ↦ D.phase w * t' w) = t' := by
        ext w; simp [WeilDataChange.phase]
      rw [hphase]
      have h_smul_lhs :
          (@Space.jetSeriesPi E' _ _ W₁ Unit _ _ 1 V₁ t'
            (@Space.ϱ E' _ _ W₁ Unit _ _ 1 V₁ (@finVec E' _ _ W₁ Unit (u'.val.val • (β ∘ x)))
              (c₀ • D.modelMap V₁ V_u F_u))) =
          c₀ • (@Space.jetSeriesPi E' _ _ W₁ Unit _ _ 1 V₁ t'
            (@Space.ϱ E' _ _ W₁ Unit _ _ 1 V₁ (@finVec E' _ _ W₁ Unit (u'.val.val • (β ∘ x)))
              (D.modelMap V₁ V_u F_u))) := by
        rw [map_smul, map_smul]
      rw [h_smul_lhs]
    obtain ⟨t', F', ht', hF'_mem, hJ'⟩ := hF'_ex
    have h_fix (z : Unit → 𝔸f E') (hz : z ∈ stdLattice E' Unit) :
        V₁.finHeisenbergOp z F' = F' := by
      have hz' : u'⁻¹.val.val • z ∈ stdLattice E' Unit :=
        smul_mem_stdLattice u'⁻¹.val.2 hz
      obtain ⟨y, hy, hβy⟩ := hβ_lat_surj (u'⁻¹.val.val • z) hz'
      have hu'y : u'.val.val • (β ∘ y) = z := by
        rw [hβy, smul_smul, ← Subring.coe_mul, Units.mul_inv, Subring.coe_one, one_smul]
      have h_lhs : V₀.ϱ (finVec y) V₀.vacElem =
          ((stdLattice.semichar (E := E₀) y : ℂ)⁻¹) • V₀.vacElem := by
        have hfix0 := V₀.finHeisenbergOp_vacElem hy
        change (stdLattice.semichar (E := E₀) y : ℂ) • V₀.ϱ (finVec y) V₀.vacElem = V₀.vacElem at hfix0
        have hne : (stdLattice.semichar (E := E₀) y : ℂ) ≠ 0 := by
          have : ‖(stdLattice.semichar (E := E₀) y : ℂ)‖ = 1 := Circle.norm_coe _
          exact norm_ne_zero_iff.1 (by simp [this])
        have hmul := congrArg (((stdLattice.semichar (E := E₀) y : ℂ)⁻¹) • ·) hfix0
        simpa [smul_smul, inv_mul_cancel₀ hne] using hmul
      have h_j0 := hJ' 0
      have h_jy := hJ' y
      have hβ0 : β ∘ (0 : Unit → 𝔸f E₀) = 0 := funext fun _ ↦ map_zero β
      rw [hβ0, smul_zero] at h_j0
      have h_zero_rho : V₀.ϱ (finVec (0 : Unit → 𝔸f E₀)) V₀.vacElem = V₀.vacElem := by
        simp
      have h_zero_rho₁ : V₁.ϱ (finVec (0 : Unit → 𝔸f E')) F' = F' := by
        simp
      rw [h_zero_rho, h_zero_rho₁] at h_j0
      rw [h_lhs, map_smul, smul_eq_C_mul, map_mul, MvPowerSeries.map_C, h_j0, hu'y] at h_jy
      have h_semi_z : σ (stdLattice.semichar (E := E₀) y) = stdLattice.semichar (E := E') z := by
        rw [h_semi hy, ← hu'y]
        exact (@stdLattice.semichar_smul_unitary E' Unit _ _ W₁ _ u_unit (β ∘ y)).symm
      have h_smul_eq :
          (V₁.jetSeriesPi t' (V₁.finHeisenbergOp z F' - F')).rename (Prod.map e.symm id) = 0 := by
        have h_inv_eq :
            MvPowerSeries.C (stdLattice.semichar (E := E') z : ℂ) *
              (V₁.jetSeriesPi t' (V₁.ϱ (finVec z) F')).rename (Prod.map e.symm id) =
              (V₁.jetSeriesPi t' F').rename (Prod.map e.symm id) := by
          have h2 := congrArg (MvPowerSeries.C (stdLattice.semichar (E := E') z : ℂ) * ·) h_jy.symm
          rw [map_inv₀] at h2
          change MvPowerSeries.C (stdLattice.semichar (E := E') z : ℂ) * _ =
            MvPowerSeries.C (stdLattice.semichar (E := E') z : ℂ) *
              (MvPowerSeries.C (σ (stdLattice.semichar (E := E₀) y))⁻¹ * _) at h2
          rw [h_semi_z, ← mul_assoc, ← map_mul] at h2
          have hne : (stdLattice.semichar (E := E') z : ℂ) ≠ 0 := by
            have : ‖(stdLattice.semichar (E := E') z : ℂ)‖ = 1 := Circle.norm_coe _
            exact norm_ne_zero_iff.1 (by simp [this])
          simpa [mul_inv_cancel₀ hne] using h2
        rw [map_sub, map_sub]
        change (V₁.jetSeriesPi t' ((stdLattice.semichar (E := E') z : ℂ) • V₁.ϱ (finVec z) F')).rename
            (Prod.map e.symm id) - _ = 0
        rw [map_smul, smul_eq_C_mul, map_mul, MvPowerSeries.rename_C, h_inv_eq, sub_self]
      have h_js_zero : V₁.jetSeriesPi t' (V₁.finHeisenbergOp z F' - F') = 0 := by
        ext α
        let g : InfinitePlace E' × Unit ≃ InfinitePlace E₀ × Unit :=
          (Equiv.prodCongr e (Equiv.refl Unit)).symm
        have hα := congrArg (MvPowerSeries.coeff (α.mapDomain g)) h_smul_eq
        have hren : MvPowerSeries.coeff (α.mapDomain g)
            (MvPowerSeries.rename (⇑g) (V₁.jetSeriesPi t' (V₁.finHeisenbergOp z F' - F'))) =
            MvPowerSeries.coeff α (V₁.jetSeriesPi t' (V₁.finHeisenbergOp z F' - F')) := by
          rw [MvPowerSeries.coeff_rename]
          rw [Finset.sum_eq_single α]
          · intro β hβ hne
            have hmem : β.mapDomain g = α.mapDomain g := by
              simpa [Set.Finite.mem_toFinset] using hβ
            exact absurd ((Finsupp.mapDomain_injective g.injective) hmem) hne
          · intro hnot
            exact absurd (by simp [Set.Finite.mem_toFinset]) hnot
        change MvPowerSeries.coeff (α.mapDomain g)
            (MvPowerSeries.rename (⇑g) (V₁.jetSeriesPi t' (V₁.finHeisenbergOp z F' - F'))) =
            MvPowerSeries.coeff (α.mapDomain g) 0 at hα
        rw [hren, map_zero] at hα
        exact hα
      have h_one_zero : V₁.jetSeries 1 (V₁.finHeisenbergOp z F' - F') = 0 := by
        ext α
        have hα := congrArg (MvPowerSeries.coeff α) h_js_zero
        rw [V₁.jetSeriesPi_eq_rescale_jetSeries_one, MvPowerSeries.coeff_rescale, map_zero] at hα
        have hprod_ne : (α.prod fun p k ↦ t' p.1 ^ k) ≠ 0 :=
          Finsupp.prod_ne_zero_iff.2 fun p _ ↦ pow_ne_zero _ (ht' p.1)
        exact (mul_eq_zero.1 hα).resolve_left hprod_ne
      have h_sub_zero : V₁.finHeisenbergOp z F' - F' = 0 :=
        Space.eq_zero_of_jetSeries_eq_zero
          (V₁.finitePart.sub_mem (V₁.finHeisenbergOp_mem_finitePart z hF'_mem) hF'_mem)
          one_ne_zero h_one_zero
      exact sub_eq_zero.1 h_sub_zero
    obtain ⟨c', hc'⟩ := by
      simpa [Prod.mk_one_one] using
        exists_eq_smul_omega_vacElem (g := 1) hF'_mem (by simpa using h_fix)
    have hc'_ne : c' ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hc'
      obtain ⟨⟨z_nz, hz_nz⟩, -⟩ := exists_ne_norm_theta_shift V₀
      have h_scale_ne₀ (w : InfinitePlace E₀) : (scaleIdele E₀).val.1 w ≠ 0 := by
        have hmul : (scaleIdele E₀).val.1 w * (scaleIdele E₀)⁻¹.val.1 w = 1 :=
          congrFun (congrArg Prod.fst (scaleIdele E₀).mul_inv) w
        exact left_ne_zero_of_mul_eq_one hmul
      have h_cont : Continuous (fun z : InfinitePlace E₀ × Unit → ℂ ↦ V₀.entireTheta V₀.vacElem (-z)) :=
        (V₀.differentiable_entireTheta rfl V₀.projReal_vacElem).continuous.comp continuous_neg
      have h_open : IsOpen {z : InfinitePlace E₀ → ℂ |
          V₀.entireTheta V₀.vacElem (-(fun p : InfinitePlace E₀ × Unit ↦
            z p.1 / (scaleIdele E₀).val.1 p.1)) ≠ 0} :=
        isOpen_ne.preimage (h_cont.comp (continuous_pi fun p ↦ (continuous_apply p.1).div_const _))
      have h_ne_set : {z : InfinitePlace E₀ → ℂ |
          V₀.entireTheta V₀.vacElem (-(fun p : InfinitePlace E₀ × Unit ↦
            z p.1 / (scaleIdele E₀).val.1 p.1)) ≠ 0}.Nonempty := by
        refine ⟨fun w ↦ (scaleIdele E₀).val.1 w * z_nz (w, ()), ?_⟩
        change V₀.entireTheta V₀.vacElem (-(fun p : InfinitePlace E₀ × Unit ↦
            ((scaleIdele E₀).val.1 p.1 * z_nz (p.1, ())) / (scaleIdele E₀).val.1 p.1)) ≠ 0
        have h_eq : (fun p : InfinitePlace E₀ × Unit ↦
            ((scaleIdele E₀).val.1 p.1 * z_nz (p.1, ())) / (scaleIdele E₀).val.1 p.1) = z_nz := by
          ext ⟨w, _⟩
          simp [h_scale_ne₀ w]
        rw [h_eq]
        exact fun hzero ↦ hz_nz (by simp [hzero])
      obtain ⟨r_nz, hr_nz⟩ := denseRange_Φ.exists_mem_open h_open h_ne_set
      have h_val_ne : V₀.entireTheta (V₀.ϱ (finVec (finiteImage (fun _ : Unit ↦ r_nz))) V₀.vacElem) 0 ≠ 0 := by
        rw [← norm_ne_zero_iff, norm_entireTheta_rho_finVec_finiteImage_zero]
        refine mul_ne_zero (Real.exp_ne_zero _) (norm_ne_zero_iff.2 ?_)
        have hri : realImage (fun _ : Unit ↦ r_nz) = fun p : InfinitePlace E₀ × Unit ↦
            Φ p.1 r_nz / (scaleIdele E₀).val.1 p.1 := by
          ext ⟨w, _⟩; simp [realImage, realCoord, toAdele]
        rw [hri]
        exact hr_nz
      have h_const := congrArg MvPowerSeries.constantCoeff (hJ' (finiteImage (fun _ : Unit ↦ r_nz)))
      rw [hc', map_zero, map_zero, map_zero, MvPowerSeries.constantCoeff_map,
        Space.constantCoeff_jetSeriesPi,
        Space.projReal_eq_self_of_mem_finitePart
          (Space.rho_finVec_mem_finitePart _ Space.vacElem_mem_finitePart)] at h_const
      have h_th : V₀.θ (V₀.ϱ (finVec (finiteImage (fun _ : Unit ↦ r_nz))) V₀.vacElem) =
          V₀.entireTheta (V₀.ϱ (finVec (finiteImage (fun _ : Unit ↦ r_nz))) V₀.vacElem) 0 := by
        simp [Space.entireTheta, Fock.realVac]
      rw [h_th] at h_const
      exact h_val_ne ((map_eq_zero (σ : ℂ →+* ℂ)).1 h_const)
    exact ⟨c', t', hc'_ne, ht', fun x ↦ by simpa [hc'] using hJ' x⟩
  obtain ⟨c₁, t₁, hc₁_ne, -, hJ₁⟩ := h_extract 1 (by simp)
  obtain ⟨c₂, t₂, hc₂_ne, -, hJ₂⟩ := h_extract u hu_unitary
  have h_pt (y : Unit → 𝔸f E') :
      c₁ * V₁.entireTheta (V₁.ϱ (finVec y) V₁.vacElem) 0 =
        c₂ * V₁.entireTheta (V₁.ϱ (finVec (u.val.val • y)) V₁.vacElem) 0 := by
    obtain ⟨x, hx⟩ : ∃ x : Unit → 𝔸f E₀, β ∘ x = y := by
      choose f hf using hβ_surj
      exact ⟨fun i ↦ f (y i), funext fun i ↦ hf (y i)⟩
    have h_eq := (hJ₁ x).symm.trans (hJ₂ x)
    have h_c0 := congrArg MvPowerSeries.constantCoeff h_eq
    rw [hx, Units.val_one, Subring.coe_one, one_smul] at h_c0
    simp only [MvPowerSeries.constantCoeff_rename, Space.constantCoeff_jetSeriesPi,
      map_smul (V₁.ϱ _), map_smul (V₁.projReal), map_smul V₁.θ,
      Space.projReal_eq_self_of_mem_finitePart
        (Space.rho_finVec_mem_finitePart _ Space.vacElem_mem_finitePart)] at h_c0
    simpa [Space.entireTheta, Fock.realVac] using h_c0
  have h_norm_add_lat (y z : Unit → 𝔸f E') (hz : z - y ∈ stdLattice E' Unit) :
      ‖V₁.entireTheta (V₁.ϱ (finVec z) V₁.vacElem) 0‖ =
        ‖V₁.entireTheta (V₁.ϱ (finVec y) V₁.vacElem) 0‖ := by
    have h_rel := rho_finVec_add_stdLattice_vacElem V₁ y (z - y) hz
    rw [add_sub_cancel] at h_rel
    rw [h_rel, ← entireThetaHom_apply, map_smul, entireThetaHom_apply, Pi.smul_apply, smul_eq_mul,
      norm_mul, norm_mul, norm_inv, norm_inv]
    have h1 : ‖stdLattice.selfDualAddChar E' (stdLattice.half * star (z - y) ⬝ᵥ y)‖ = 1 :=
      Circle.norm_coe _
    have h2 : ‖stdLattice.semichar (E := E') (z - y)‖ = 1 :=
      Circle.norm_coe _
    rw [h1, h2, inv_one, mul_one, one_mul]
  have hc_norm_eq : ‖c₁‖ = ‖c₂‖ := by
    have h3 := congrArg (fun z : ℂ ↦ ‖z‖) (h_pt (finiteImage γ₃))
    rw [norm_mul, norm_mul, h_norm_add_lat (finiteImage γ₃) (u.val.val • finiteImage γ₃) hγ₃_lat] at h3
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 hγ₃_nz) h3
  have h12 := congrArg (fun z : ℂ ↦ ‖z‖) (h_pt (finiteImage γ₁))
  rw [norm_mul, norm_mul, hc_norm_eq,
    h_norm_add_lat (finiteImage γ₂) (u.val.val • finiteImage γ₁) hγ₁₂_lat] at h12
  exact hγ₁₂_ne (mul_left_cancel₀ (norm_ne_zero_iff.2 hc₂_ne) h12)

/-- **Same-frame all-rank labelled jet ascent (`EF-PLAN-002 · C-CONJ-JETS`):**
Ascends rank-1 vacuum-translate jet conjugation on a SINGLE existentially chosen target
`W_raw : WeilData E'` (ZERO `WeilDataChange`, ZERO `D.u` twist, ZERO `D.phase` shift, ZERO
`uniformGaussianRate`) to EVERY finite rank `n` (`[V.IsStd]`) on the EXACT SAME `W_raw` and
exact same scale `t_raw`, with `L V.vacElem ≠ 0` and `β = adeleMap φE`. -/
theorem exists_allRank_isJetConjugationToPi_of_rankOne
    {E E' : Type} [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] (W_raw : WeilData E')
    (φE : E ≃+* E') {σ : ℂ ≃+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {s₀ : InfinitePlace E → ℂ} (hs₀ : ∀ τ : InfinitePlace E, s₀ τ ≠ 0)
    {t_raw : InfinitePlace E' → ℂ} (ht_raw : ∀ w : InfinitePlace E', t_raw w ≠ 0)
    (hsd_raw : ∀ z : 𝔸f E,
      σ (stdLattice.selfDualAddChar E z) =
        @stdLattice.selfDualAddChar E' _ _ W_raw (adeleMap φE.toRingHom z))
    (hsemi_raw : ∀ z : 𝔸f E, z ∈ Ô E →
      σ (stdLattice.semichar (E := E) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar E' Unit _ _ W_raw _ (fun _ : Unit ↦ adeleMap φE.toRingHom z))
    {F_raw : @𝒮 E' _ _ W_raw Unit _ _ 1 (stdSpace E' Unit)}
    (hF_raw_mem : F_raw ∈ @Space.finitePart E' _ _ W_raw Unit _ _ 1 (stdSpace E' Unit))
    (hJ_raw : ∀ x : Unit → 𝔸f E,
      @Space.IsJetConjugateToPi E _ _ _ Unit _ _ 1 (stdSpace E Unit)
        E' _ _ W_raw (stdSpace E' Unit) (σ : ℂ →+* ℂ) e s₀ t_raw
        ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
        (@Space.ϱ E' _ _ W_raw Unit _ _ 1 (stdSpace E' Unit)
          (@finVec E' _ _ W_raw Unit (adeleMap φE.toRingHom ∘ x)) F_raw)) :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
      (V : Space E n ε) [V.IsStd],
      ∃ (V_raw : Space E' n ε) (_ : V_raw.IsStd)
        (L_raw : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] @𝒮 E' _ _ W_raw n _ _ ε V_raw),
        L_raw V.vacElem ≠ 0 ∧
        @Space.IsJetConjugationToPi E E' _ _ _ _ _ W_raw n _ _ ε V V_raw (σ : ℂ →+* ℂ) e s₀ t_raw
          (adeleMap φE.toRingHom).toAddMonoidHom L_raw := by
  intro n _ _ ε V hV_std
  let V_raw0 : Space E' Unit 1 := stdSpace E' Unit
  have h_span0 : (stdSpace E Unit).finitePart ≤
      Submodule.span ℂ (Set.range fun x : Unit → 𝔸f E ↦
        (stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem) := by
    unfold Space.finitePart
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, rfl⟩
    change stdLattice.semichar x • (stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem ∈ _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  have h_semi_raw_unit {x : Unit → 𝔸f E} (hx : x ∈ stdLattice E Unit) :
      σ (stdLattice.semichar (E := E) x) =
        @stdLattice.semichar E' Unit _ _ W_raw _ (adeleMap φE.toRingHom ∘ x) := by
    have hx_eq : x = fun _ : Unit ↦ x () := funext fun _ ↦ rfl
    rw [hx_eq]
    exact hsemi_raw (x ()) (hx ())
  have h_cocycle_raw (x y : Unit → 𝔸f E) :
      σ (stdLattice.selfDualAddChar E (stdLattice.half * star y ⬝ᵥ x)) =
        @stdLattice.selfDualAddChar E' _ _ W_raw
          (stdLattice.half * star (adeleMap φE.toRingHom ∘ y) ⬝ᵥ (adeleMap φE.toRingHom ∘ x)) := by
    rw [hsd_raw]
    congr 1
    have h_half : adeleMap φE.toRingHom (stdLattice.half : 𝔸f E) = (stdLattice.half : 𝔸f E') := by
      have h2 : (2 : 𝔸f E') * adeleMap φE.toRingHom (stdLattice.half : 𝔸f E) = 1 := by
        simpa [map_mul, map_ofNat, map_one] using
          congrArg (adeleMap φE.toRingHom) (stdLattice.two_mul_half (E := E))
      calc adeleMap φE.toRingHom (stdLattice.half : 𝔸f E)
          = (stdLattice.half : 𝔸f E') * ((2 : 𝔸f E') * adeleMap φE.toRingHom (stdLattice.half : 𝔸f E)) := by
              rw [← mul_assoc, mul_comm (stdLattice.half : 𝔸f E'), stdLattice.two_mul_half, one_mul]
        _ = (stdLattice.half : 𝔸f E') := by rw [h2, mul_one]
    simp only [dotProduct, Fintype.sum_unique, Pi.star_apply, map_mul, h_half,
      adeleMap_star φE.toRingHom, Function.comp_apply]
  obtain ⟨L₀, hL₀_jc, -⟩ :=
    @exists_isJetConjugationToPi_of_translates E E' Unit _ _ _ _ _ W_raw _ _
      (stdSpace E Unit) V_raw0 (σ := σ) (e := e) (s₀ := s₀) (t := t_raw)
      (β := (adeleMap φE.toRingHom).toAddMonoidHom) ht_raw
      (fun hx ↦ h_semi_raw_unit hx) h_cocycle_raw (F := (stdSpace E Unit).vacElem)
      h_span0 (F' := F_raw) hF_raw_mem hJ_raw
  have hL₀_vac_ne : L₀ (stdSpace E Unit).vacElem ≠ 0 := by
    intro h0
    have h_js0 := hL₀_jc.isJetConjugate _ Space.vacElem_mem_finitePart
    dsimp only [Space.IsJetConjugateToPi] at h_js0
    rw [h0, map_zero, map_zero] at h_js0
    have h_src0 : (stdSpace E Unit).jetSeriesPi s₀ (stdSpace E Unit).vacElem = 0 := by
      ext α
      have hα := congrArg (MvPowerSeries.coeff α) h_js0
      rw [MvPowerSeries.coeff_map, map_zero] at hα
      exact (map_eq_zero (σ : ℂ →+* ℂ)).1 hα
    have h_one0 : (stdSpace E Unit).jetSeries 1 (stdSpace E Unit).vacElem = 0 := by
      ext α
      have hα := congrArg (MvPowerSeries.coeff α) h_src0
      rw [(stdSpace E Unit).jetSeriesPi_eq_rescale_jetSeries_one, MvPowerSeries.coeff_rescale,
        map_zero] at hα
      exact (mul_eq_zero.1 hα).resolve_left
        (Finsupp.prod_ne_zero_iff.2 fun p _ ↦ pow_ne_zero _ (hs₀ p.1))
    have h_vac0 : (stdSpace E Unit).vacElem = 0 :=
      Space.eq_zero_of_jetSeries_eq_zero Space.vacElem_mem_finitePart one_ne_zero h_one0
    have h_di := (stdSpace E Unit).dataInner_vacElem_vacElem
    rw [h_vac0] at h_di
    simp at h_di
  have h_mulLeft_one :
      (AddMonoidHom.mulLeft (1 : 𝔸f E')).comp (adeleMap φE.toRingHom).toAddMonoidHom =
        (adeleMap φE.toRingHom).toAddMonoidHom := by
    ext z; simp
  have hL₀_jc' : @Space.IsJetConjugationToPi E E' _ _ _ _ _ W_raw Unit _ _ 1
      (stdSpace E Unit) V_raw0 (σ : ℂ →+* ℂ) e s₀ t_raw
      ((AddMonoidHom.mulLeft (1 : 𝔸f E')).comp (adeleMap φE.toRingHom).toAddMonoidHom) L₀ := by
    rwa [h_mulLeft_one]
  obtain rfl : ε = 1 := hV_std.signs_eq_one
  let V_raw : Space E' n 1 := stdSpace E' n
  obtain ⟨L_raw, hL_raw_jc, hL_raw_vac, -⟩ :=
    @exists_isJetConjugationToPi_of_rankOne_mulLeft E E' _ _ _ _ _ W_raw
      σ φE e s₀ t_raw ht_raw (1 : 𝔸f E') (by simpa using hsd_raw) L₀ hL₀_jc' hL₀_vac_ne
      n _ _ 1 V hV_std V_raw inferInstance
  exact ⟨V_raw, inferInstance, L_raw, hL_raw_vac, by rwa [h_mulLeft_one] at hL_raw_jc⟩

theorem exists_isJetConjugationToPi_of_existential_rankOne
    {E E' : Type} [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] [W₁ : WeilData E'] (W_raw : WeilData E')
    (φE : E ≃+* E') {σ : ℂ ≃+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {s₀ : InfinitePlace E → ℂ} (hs₀ : ∀ τ : InfinitePlace E, s₀ τ ≠ 0)
    {t_raw : InfinitePlace E' → ℂ} (ht_raw : ∀ w : InfinitePlace E', t_raw w ≠ 0)
    (hsd₁ : ∀ z : 𝔸f E,
      σ (stdLattice.selfDualAddChar E z) =
        @stdLattice.selfDualAddChar E' _ _ W₁ (adeleMap φE.toRingHom z))
    (hsd_raw : ∀ z : 𝔸f E,
      σ (stdLattice.selfDualAddChar E z) =
        @stdLattice.selfDualAddChar E' _ _ W_raw (adeleMap φE.toRingHom z))
    (hsemi₁ : ∀ z : 𝔸f E, z ∈ Ô E →
      σ (stdLattice.semichar (E := E) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar E' Unit _ _ W₁ _ (fun _ : Unit ↦ adeleMap φE.toRingHom z))
    (hsemi_raw : ∀ z : 𝔸f E, z ∈ Ô E →
      σ (stdLattice.semichar (E := E) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar E' Unit _ _ W_raw _ (fun _ : Unit ↦ adeleMap φE.toRingHom z))
    {F_raw : @𝒮 E' _ _ W_raw Unit _ _ 1 (stdSpace E' Unit)}
    (hF_raw_mem : F_raw ∈ @Space.finitePart E' _ _ W_raw Unit _ _ 1 (stdSpace E' Unit))
    (hJ_raw : ∀ x : Unit → 𝔸f E,
      @Space.IsJetConjugateToPi E _ _ _ Unit _ _ 1 (stdSpace E Unit)
        E' _ _ W_raw (stdSpace E' Unit) (σ : ℂ →+* ℂ) e s₀ t_raw
        ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
        (@Space.ϱ E' _ _ W_raw Unit _ _ 1 (stdSpace E' Unit)
          (@finVec E' _ _ W_raw Unit (adeleMap φE.toRingHom ∘ x)) F_raw)) :
    ∃ (r : E'ˣ) (D : WeilDataChange W₁ W_raw r),
      let t₁ : InfinitePlace E' → ℂ := fun w ↦ D.phase w * t_raw w
      (∀ w : InfinitePlace E', ‖t₁ w‖ = ‖t_raw w‖) ∧
      (∀ w : InfinitePlace E', t₁ w ≠ 0) ∧
      ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
        (V : Space E n ε) [V.IsStd],
        ∃ (V₁ : Space E' n ε) (_ : V₁.IsStd)
          (L₁ : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] @𝒮 E' _ _ W₁ n _ _ ε V₁),
          L₁ V.vacElem ≠ 0 ∧
          @Space.IsJetConjugationToPi E E' _ _ _ _ _ W₁ n _ _ ε V V₁ (σ : ℂ →+* ℂ) e s₀ t₁
            ((AddMonoidHom.mulLeft D.u.val).comp (adeleMap φE.toRingHom).toAddMonoidHom) L₁ := by
  have hφ_surj (z' : 𝔸f E') : adeleMap φE.toRingHom (adeleMap φE.symm.toRingHom z') = z' := by
    rw [adeleMap_adeleMap]
    simp
  have hsd_eq : @stdLattice.selfDualAddChar E' _ _ W₁ = @stdLattice.selfDualAddChar E' _ _ W_raw := by
    refine DFunLike.ext _ _ fun z' ↦ ?_
    rw [← hφ_surj z', ← hsd₁, ← hsd_raw]
  have hsemi_eq (z' : 𝔸f E') (hz' : z' ∈ Ô E') :
      @stdLattice.semichar E' Unit _ _ W₁ _ (fun _ ↦ z') =
        @stdLattice.semichar E' Unit _ _ W_raw _ (fun _ ↦ z') := by
    have hz : adeleMap φE.symm.toRingHom z' ∈ Ô E := (adeleMap_mem_Ô φE.symm.toRingHom).2 hz'
    rw [← hφ_surj z', ← hsemi₁ _ hz, ← hsemi_raw _ hz]
  obtain ⟨r, ⟨D⟩⟩ := WeilDataChange.exists_of_selfDualAddChar_eq W₁ W_raw hsd_eq hsemi_eq
  refine ⟨r, D, fun w ↦ by simp [D.norm_phase],
    fun w ↦ mul_ne_zero (D.phase_ne_zero w) (ht_raw w), fun {n} _ _ {ε} V hV_std ↦ ?_⟩
  obtain ⟨V_raw, hV_raw_std, L_raw, hL_raw_vac, hL_raw_jc⟩ :=
    exists_allRank_isJetConjugationToPi_of_rankOne W_raw φE hs₀ ht_raw hsd_raw hsemi_raw
      hF_raw_mem hJ_raw V
  have h_mulLeft_one :
      (AddMonoidHom.mulLeft (1 : 𝔸f E')).comp (adeleMap φE.toRingHom).toAddMonoidHom =
        (adeleMap φE.toRingHom).toAddMonoidHom := by
    ext z; simp
  obtain rfl : ε = 1 := hV_std.signs_eq_one
  let V₁ : Space E' n 1 := stdSpace E' n
  obtain ⟨c, -, -, -, hvac₁, -, hL₁_jc⟩ :=
    @Space.IsJetConjugationToPi.comp_weilDataChange E E' n _ _ _ _ _ W₁ W_raw r D
      _ _ 1 V V₁ V_raw inferInstance hV_raw_std (σ : ℂ →+* ℂ) φE e s₀ t_raw (1 : 𝔸f E') L_raw
      (by rwa [h_mulLeft_one]) (fun w ↦ by simp)
  refine ⟨V₁, inferInstance, (c • D.modelMap V₁ V_raw).toLinearMap ∘ₛₗ L_raw,
    hvac₁ hL_raw_vac, ?_⟩
  simpa only [mul_one] using hL₁_jc

/-- **All-rank principal (`D.u = 1`) labelled-jet transport (`EF-PLAN-002 · C-CONJ-JETS`):**
Given a principal `WeilDataChange W₁ W₂ r` with `D.u = 1` (e.g., `ofPrincipalRescaling` onto a
Banaszczyk-bounded normalized frame `W₁`), ascends rank-1 labelled jet conjugation on `W₂` at scale
`t₂` to EVERY finite rank `n` (`[V.IsStd]`) on `W₁` at the norm-preserving phased scale
`w ↦ D.phase w * t₂ w`, keeping `β = adeleMap φE` UNCHANGED (zero unitary `D.u` twist!). -/
theorem exists_allRank_isJetConjugationToPi_of_u_eq_one
    {E E' : Type} [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] {W₁ W₂ : WeilData E'} {r : E'ˣ}
    (D : WeilDataChange W₁ W₂ r) (hu : D.u = 1)
    (φE : E ≃+* E') {σ : ℂ ≃+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {s₀ : InfinitePlace E → ℂ} (hs₀ : ∀ τ : InfinitePlace E, s₀ τ ≠ 0)
    {t₂ : InfinitePlace E' → ℂ} (ht₂ : ∀ w : InfinitePlace E', t₂ w ≠ 0)
    (hsd₂ : ∀ z : 𝔸f E,
      σ (stdLattice.selfDualAddChar E z) =
        @stdLattice.selfDualAddChar E' _ _ W₂ (adeleMap φE.toRingHom z))
    (hsemi₂ : ∀ z : 𝔸f E, z ∈ Ô E →
      σ (stdLattice.semichar (E := E) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar E' Unit _ _ W₂ _ (fun _ : Unit ↦ adeleMap φE.toRingHom z))
    {F₂ : @𝒮 E' _ _ W₂ Unit _ _ 1 (stdSpace E' Unit)}
    (hF₂_mem : F₂ ∈ @Space.finitePart E' _ _ W₂ Unit _ _ 1 (stdSpace E' Unit))
    (hJ₂ : ∀ x : Unit → 𝔸f E,
      @Space.IsJetConjugateToPi E _ _ _ Unit _ _ 1 (stdSpace E Unit)
        E' _ _ W₂ (stdSpace E' Unit) (σ : ℂ →+* ℂ) e s₀ t₂
        ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
        (@Space.ϱ E' _ _ W₂ Unit _ _ 1 (stdSpace E' Unit)
          (@finVec E' _ _ W₂ Unit (adeleMap φE.toRingHom ∘ x)) F₂)) :
    let t₁ : InfinitePlace E' → ℂ := fun w ↦ D.phase w * t₂ w
    (∀ w : InfinitePlace E', ‖t₁ w‖ = ‖t₂ w‖) ∧
    (∀ w : InfinitePlace E', t₁ w ≠ 0) ∧
    ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
      (V : Space E n ε) [V.IsStd],
      ∃ (V₁ : Space E' n ε) (_ : V₁.IsStd)
        (L₁ : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] @𝒮 E' _ _ W₁ n _ _ ε V₁),
        L₁ V.vacElem ≠ 0 ∧
        @Space.IsJetConjugationToPi E E' _ _ _ _ _ W₁ n _ _ ε V V₁ (σ : ℂ →+* ℂ) e s₀ t₁
          (adeleMap φE.toRingHom).toAddMonoidHom L₁ := by
  refine ⟨fun w ↦ by simp [D.norm_phase],
    fun w ↦ mul_ne_zero (D.phase_ne_zero w) (ht₂ w), fun {n} _ _ {ε} V hV_std ↦ ?_⟩
  obtain ⟨V₂, hV₂_std, L₂, hL₂_vac, hL₂_jc⟩ :=
    exists_allRank_isJetConjugationToPi_of_rankOne W₂ φE hs₀ ht₂ hsd₂ hsemi₂ hF₂_mem hJ₂ V
  have h_mulLeft_one :
      (AddMonoidHom.mulLeft (1 : 𝔸f E')).comp (adeleMap φE.toRingHom).toAddMonoidHom =
        (adeleMap φE.toRingHom).toAddMonoidHom := by
    ext z; simp
  obtain rfl : ε = 1 := hV_std.signs_eq_one
  let V₁ : Space E' n 1 := stdSpace E' n
  obtain ⟨c, -, -, -, hvac₁, -, hL₁_jc⟩ :=
    @Space.IsJetConjugationToPi.comp_weilDataChange E E' n _ _ _ _ _ W₁ W₂ r D
      _ _ 1 V V₁ V₂ inferInstance hV₂_std (σ : ℂ →+* ℂ) φE e s₀ t₂ (1 : 𝔸f E') L₂
      (by rwa [h_mulLeft_one]) (fun w ↦ by simp)
  refine ⟨V₁, inferInstance, (c • D.modelMap V₁ V₂).toLinearMap ∘ₛₗ L₂, hvac₁ hL₂_vac, ?_⟩
  simpa only [hu, OneMemClass.coe_one, mul_one, h_mulLeft_one] using hL₁_jc

private lemma mvPowerSeries_rename_rescale_comp {X Y R : Type*} [Fintype X] [DecidableEq Y]
    [CommSemiring R] (f : X → Y) (g : Y → R) (p : MvPowerSeries X R) :
    (p.rescale (fun x ↦ g (f x))).rename f = (p.rename f).rescale g := by
  ext α
  rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_rename, MvPowerSeries.coeff_rename,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [MvPowerSeries.coeff_rescale]
  have hd_eq : d.mapDomain f = α := by simpa using hd
  rw [← hd_eq, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]

private lemma mvPowerSeries_map_rescale {X R S : Type*} [Fintype X] [CommSemiring R]
    [CommSemiring S] (σ : R →+* S) (c : X → R) (p : MvPowerSeries X R) :
    (p.rescale c).map σ = (p.map σ).rescale (fun x ↦ σ (c x)) := by
  ext α
  simp [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rescale, map_mul, map_prod, map_pow]

/-- **Per-place diagonal axis-rescaling covariance of `Space.IsJetConjugateToPi`:**
multiplying the source per-place scale `s₀` by `c : InfinitePlace E → ℂ` and the target scale `t` by
`w ↦ σ (c (e.symm w))` preserves `Space.IsJetConjugateToPi` identically. -/
theorem isJetConjugateToPi_mul_scale
    {E E' : Type} [Field E] [CMType E] [WeilData E] [Field E'] [CMType E'] [WeilData E']
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    {V : Space E n ε} {V' : Space E' n ε}
    {σ : ℂ →+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {s₀ : InfinitePlace E → ℂ} {t : InfinitePlace E' → ℂ}
    {f : 𝒮 V} {f' : 𝒮 V'}
    (h : Space.IsJetConjugateToPi σ e s₀ t f f')
    (c : InfinitePlace E → ℂ) :
    Space.IsJetConjugateToPi σ e (fun τ ↦ c τ * s₀ τ) (fun w ↦ σ (c (e.symm w)) * t w) f f' := by
  change (V.jetSeriesPi (fun τ ↦ c τ * s₀ τ) f).map σ =
    (V'.jetSeriesPi (fun w ↦ σ (c (e.symm w)) * t w) f').rename (Prod.map e.symm id)
  rw [V.jetSeriesPi_mul_eq_rescale c s₀ f,
    V'.jetSeriesPi_mul_eq_rescale (fun w ↦ σ (c (e.symm w))) t f',
    mvPowerSeries_map_rescale]
  have hcomp := mvPowerSeries_rename_rescale_comp (Prod.map e.symm (id : n → n))
    (fun q : InfinitePlace E × n ↦ σ (c q.1)) (V'.jetSeriesPi t f')
  exact (congrArg (MvPowerSeries.rescale fun x : InfinitePlace E × n ↦ σ (c x.1)) h).trans hcomp.symm

/-- **Per-place diagonal axis-rescaling covariance of all-rank `Space.IsJetConjugationToPi`.** -/
theorem isJetConjugationToPi_mul_scale
    {E E' : Type} [Field E] [CMType E] [WeilData E] [Field E'] [CMType E'] [WeilData E']
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    {V : Space E n ε} {V' : Space E' n ε}
    {σ : ℂ →+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {s₀ : InfinitePlace E → ℂ} {t : InfinitePlace E' → ℂ}
    {β : 𝔸f E →+ 𝔸f E'} {L : 𝒮 V →ₛₗ[σ] 𝒮 V'}
    (h : V.IsJetConjugationToPi V' σ e s₀ t β L)
    (c : InfinitePlace E → ℂ) :
    V.IsJetConjugationToPi V' σ e (fun τ ↦ c τ * s₀ τ) (fun w ↦ σ (c (e.symm w)) * t w) β L where
  scalesTranslations := h.scalesTranslations
  isJetConjugate f hf := isJetConjugateToPi_mul_scale (h.isJetConjugate f hf) c

private lemma mvPowerSeries_coeff_rename_equiv {X Y R : Type*} [CommSemiring R]
    (g : X ≃ Y) (p : MvPowerSeries X R) (α : Y →₀ ℕ) :
    MvPowerSeries.coeff α (p.rename g) = MvPowerSeries.coeff (α.mapDomain g.symm) p := by
  rw [MvPowerSeries.coeff_rename]
  rw [Finset.sum_eq_single (α.mapDomain g.symm)]
  · intro β hβ hne
    have hmem : β.mapDomain g = α := by simpa [Set.Finite.mem_toFinset] using hβ
    have hinv : β = α.mapDomain g.symm := by
      rw [← hmem, ← Finsupp.mapDomain_comp]
      simp
    exact absurd hinv hne
  · intro hnot
    refine absurd ?_ hnot
    simp [Set.Finite.mem_toFinset, ← Finsupp.mapDomain_comp]

private lemma isJetConjugateToPi_iff_coeff
    {E E' : Type} [Field E] [CMType E] [WeilData E] [Field E'] [CMType E'] [WeilData E']
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    {V : Space E n ε} {V' : Space E' n ε}
    {σ : ℂ →+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {s₀ : InfinitePlace E → ℂ} {t : InfinitePlace E' → ℂ}
    {f : 𝒮 V} {f' : 𝒮 V'} :
    Space.IsJetConjugateToPi σ e s₀ t f f' ↔
      ∀ α : (InfinitePlace E × n) →₀ ℕ,
        σ (MvPowerSeries.coeff α (V.jetSeriesPi s₀ f)) =
          MvPowerSeries.coeff (α.mapDomain (e.prodCongr (Equiv.refl n))) (V'.jetSeriesPi t f') := by
  let g : InfinitePlace E' × n ≃ InfinitePlace E × n := e.symm.prodCongr (Equiv.refl n)
  have hg_symm : g.symm = e.prodCongr (Equiv.refl n) := rfl
  constructor
  · intro h α
    have hα := congrArg (MvPowerSeries.coeff α) h
    change σ (MvPowerSeries.coeff α (V.jetSeriesPi s₀ f)) =
      MvPowerSeries.coeff α ((V'.jetSeriesPi t f').rename g) at hα
    rw [mvPowerSeries_coeff_rename_equiv, hg_symm] at hα
    exact hα
  · intro h
    ext α
    change σ (MvPowerSeries.coeff α (V.jetSeriesPi s₀ f)) =
      MvPowerSeries.coeff α ((V'.jetSeriesPi t f').rename g)
    rw [mvPowerSeries_coeff_rename_equiv, hg_symm]
    exact h α

/-- Reflexivity of `Space.IsJetConjugateToPi`. -/
theorem isJetConjugateToPi_refl
    {E : Type} [Field E] [CMType E] [WeilData E]
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    {V : Space E n ε} (s₀ : InfinitePlace E → ℂ) (f : 𝒮 V) :
    Space.IsJetConjugateToPi (RingHom.id ℂ) (Equiv.refl (InfinitePlace E)) s₀ s₀ f f := by
  rw [isJetConjugateToPi_iff_coeff]
  intro α
  simp

/-- Inversion of `Space.IsJetConjugateToPi` along `σ : ℂ ≃+* ℂ`. -/
theorem isJetConjugateToPi_symm
    {E E' : Type} [Field E] [CMType E] [WeilData E] [Field E'] [CMType E'] [WeilData E']
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    {V : Space E n ε} {V' : Space E' n ε}
    {σ : ℂ ≃+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {s₀ : InfinitePlace E → ℂ} {t : InfinitePlace E' → ℂ}
    {f : 𝒮 V} {f' : 𝒮 V'}
    (h : Space.IsJetConjugateToPi (σ : ℂ →+* ℂ) e s₀ t f f') :
    Space.IsJetConjugateToPi (σ.symm : ℂ →+* ℂ) e.symm t s₀ f' f := by
  rw [isJetConjugateToPi_iff_coeff] at h ⊢
  intro β
  have hβ := congrArg σ.symm (h (β.mapDomain (e.symm.prodCongr (Equiv.refl n))))
  have hcomp :
      (β.mapDomain (e.symm.prodCongr (Equiv.refl n))).mapDomain (e.prodCongr (Equiv.refl n)) = β := by
    rw [← Finsupp.mapDomain_comp]
    have hid : (e.prodCongr (Equiv.refl n)) ∘ (e.symm.prodCongr (Equiv.refl n)) = id := by
      ext ⟨w, i⟩ <;> simp
    rw [hid, Finsupp.mapDomain_id]
  rw [hcomp] at hβ
  simpa using hβ.symm

/-- Exact symmetry equivalence of `Space.IsJetConjugateToPi` along `σ : ℂ ≃+* ℂ`. -/
theorem isJetConjugateToPi_symm_iff
    {E E' : Type} [Field E] [CMType E] [WeilData E] [Field E'] [CMType E'] [WeilData E']
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    {V : Space E n ε} {V' : Space E' n ε}
    {σ : ℂ ≃+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {s₀ : InfinitePlace E → ℂ} {t : InfinitePlace E' → ℂ}
    {f : 𝒮 V} {f' : 𝒮 V'} :
    Space.IsJetConjugateToPi (σ : ℂ →+* ℂ) e s₀ t f f' ↔
      Space.IsJetConjugateToPi (σ.symm : ℂ →+* ℂ) e.symm t s₀ f' f :=
  ⟨isJetConjugateToPi_symm, fun h ↦ by simpa using isJetConjugateToPi_symm h⟩

/-- Transitivity (composition) of `Space.IsJetConjugateToPi`. -/
theorem isJetConjugateToPi_trans
    {E₀ E₁ E₂ : Type} [Field E₀] [CMType E₀] [WeilData E₀]
    [Field E₁] [CMType E₁] [WeilData E₁] [Field E₂] [CMType E₂] [WeilData E₂]
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    {V₀ : Space E₀ n ε} {V₁ : Space E₁ n ε} {V₂ : Space E₂ n ε}
    {σ₁ σ₂ : ℂ →+* ℂ}
    {e₁ : InfinitePlace E₀ ≃ InfinitePlace E₁} {e₂ : InfinitePlace E₁ ≃ InfinitePlace E₂}
    {s₀ : InfinitePlace E₀ → ℂ} {t₁ : InfinitePlace E₁ → ℂ} {t₂ : InfinitePlace E₂ → ℂ}
    {f₀ : 𝒮 V₀} {f₁ : 𝒮 V₁} {f₂ : 𝒮 V₂}
    (h₁ : Space.IsJetConjugateToPi σ₁ e₁ s₀ t₁ f₀ f₁)
    (h₂ : Space.IsJetConjugateToPi σ₂ e₂ t₁ t₂ f₁ f₂) :
    Space.IsJetConjugateToPi (σ₂.comp σ₁) (e₁.trans e₂) s₀ t₂ f₀ f₂ := by
  rw [isJetConjugateToPi_iff_coeff] at h₁ h₂ ⊢
  intro α
  change σ₂ (σ₁ (MvPowerSeries.coeff α (V₀.jetSeriesPi s₀ f₀))) = _
  rw [h₁ α, h₂ (α.mapDomain (e₁.prodCongr (Equiv.refl n))), ← Finsupp.mapDomain_comp]
  rfl

/-- Scalar-multiplication covariance of `Space.IsJetConjugateToPi`. -/
theorem isJetConjugateToPi_smul_left
    {E E' : Type} [Field E] [CMType E] [WeilData E] [Field E'] [CMType E'] [WeilData E']
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    {V : Space E n ε} {V' : Space E' n ε}
    {σ : ℂ →+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {s₀ : InfinitePlace E → ℂ} {t : InfinitePlace E' → ℂ}
    {f : 𝒮 V} {f' : 𝒮 V'}
    (h : Space.IsJetConjugateToPi σ e s₀ t f f') (c : ℂ) :
    Space.IsJetConjugateToPi σ e s₀ t (c • f) (σ c • f') := by
  rw [isJetConjugateToPi_iff_coeff] at h ⊢
  intro α
  simp only [LinearMap.map_smul, smul_eq_mul, map_mul, h α]

/-- Cancelling a nonzero scalar on the left of `Space.IsJetConjugateToPi`. -/
theorem isJetConjugateToPi_smul_left_cancel
    {E E' : Type} [Field E] [CMType E] [WeilData E] [Field E'] [CMType E'] [WeilData E']
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    {V : Space E n ε} {V' : Space E' n ε}
    {σ : ℂ ≃+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {s₀ : InfinitePlace E → ℂ} {t : InfinitePlace E' → ℂ}
    {f : 𝒮 V} {f' : 𝒮 V'} {c : ℂ} (hc : c ≠ 0)
    (h : Space.IsJetConjugateToPi (σ : ℂ →+* ℂ) e s₀ t (c • f) f') :
    Space.IsJetConjugateToPi (σ : ℂ →+* ℂ) e s₀ t f ((σ c)⁻¹ • f') := by
  have h' := isJetConjugateToPi_smul_left h c⁻¹
  have hinv : (σ : ℂ →+* ℂ) c⁻¹ = (σ c)⁻¹ := map_inv₀ σ c
  simpa [smul_smul, inv_mul_cancel₀ hc, hinv] using h'

/-- **Composition (transitivity) of all-rank `Space.IsJetConjugationToPi`:**
composes `L₁ : 𝒮 V₀ →ₛₗ[σ₁] 𝒮 V₁` and `L₂ : 𝒮 V₁ →ₛₗ[σ₂] 𝒮 V₂` whenever `β₁` preserves `stdLattice`. -/
theorem isJetConjugationToPi_trans
    {E₀ E₁ E₂ : Type} [Field E₀] [CMType E₀] [WeilData E₀]
    [Field E₁] [CMType E₁] [WeilData E₁] [Field E₂] [CMType E₂] [WeilData E₂]
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    {V₀ : Space E₀ n ε} {V₁ : Space E₁ n ε} {V₂ : Space E₂ n ε}
    {σ₁ σ₂ σ₁₂ : ℂ →+* ℂ} [RingHomCompTriple σ₁ σ₂ σ₁₂]
    {e₁ : InfinitePlace E₀ ≃ InfinitePlace E₁} {e₂ : InfinitePlace E₁ ≃ InfinitePlace E₂}
    {s₀ : InfinitePlace E₀ → ℂ} {t₁ : InfinitePlace E₁ → ℂ} {t₂ : InfinitePlace E₂ → ℂ}
    {β₁ : 𝔸f E₀ →+ 𝔸f E₁} {β₂ : 𝔸f E₁ →+ 𝔸f E₂}
    {L₁ : 𝒮 V₀ →ₛₗ[σ₁] 𝒮 V₁} {L₂ : 𝒮 V₁ →ₛₗ[σ₂] 𝒮 V₂}
    (hβ₁ : ∀ x : n → 𝔸f E₀, x ∈ stdLattice E₀ n → β₁ ∘ x ∈ stdLattice E₁ n)
    (h₁ : V₀.IsJetConjugationToPi V₁ σ₁ e₁ s₀ t₁ β₁ L₁)
    (h₂ : V₁.IsJetConjugationToPi V₂ σ₂ e₂ t₁ t₂ β₂ L₂) :
    V₀.IsJetConjugationToPi V₂ σ₁₂ (e₁.trans e₂) s₀ t₂ (β₂.comp β₁) (L₂.comp L₁) where
  scalesTranslations :=
    { map_semichar := fun {x} hx ↦ by
        change σ₁₂ (stdLattice.semichar x) = stdLattice.semichar (β₂ ∘ (β₁ ∘ x))
        rw [← RingHomCompTriple.comp_apply (σ₁₂ := σ₁) (σ₂₃ := σ₂) (σ₁₃ := σ₁₂),
          h₁.scalesTranslations.map_semichar hx,
          h₂.scalesTranslations.map_semichar (hβ₁ x hx)]
      map_mem := fun hf ↦ h₂.scalesTranslations.map_mem (h₁.scalesTranslations.map_mem hf)
      map_rho := fun hf x ↦ by
        change L₂ (L₁ (V₀.ϱ (finVec x) _)) = V₂.ϱ (finVec (β₂ ∘ (β₁ ∘ x))) (L₂ (L₁ _))
        rw [h₁.scalesTranslations.map_rho hf x,
          h₂.scalesTranslations.map_rho (h₁.scalesTranslations.map_mem hf) (β₁ ∘ x)] }
  isJetConjugate f hf := by
    change Space.IsJetConjugateToPi σ₁₂ (e₁.trans e₂) s₀ t₂ f (L₂ (L₁ f))
    have hσ : σ₁₂ = σ₂.comp σ₁ :=
      (RingHomCompTriple.comp_eq (σ₁₂ := σ₁) (σ₂₃ := σ₂) (σ₁₃ := σ₁₂)).symm
    rw [hσ]
    exact isJetConjugateToPi_trans (h₁.isJetConjugate f hf)
      (h₂.isJetConjugate (L₁ f) (h₁.scalesTranslations.map_mem hf))

/-- **Rank-1 target vacuum rigidity:** any `F' ∈ (stdSpace E' Unit).finitePart` intertwining
all finite-adelic translates of `(stdSpace E Unit).vacElem` via `IsJetConjugateToPi` at nonzero
per-place scales `(s₀, t')` with matching compact-lattice semicharacters is automatically a nonzero
complex scalar multiple `c • (stdSpace E' Unit).vacElem`. -/
theorem exists_ne_zero_eq_smul_vacElem_of_isJetConjugateToPi_finVec
    {E E' : Type} [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] (W' : WeilData E')
    (φE : E ≃+* E') {σ : ℂ ≃+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {s₀ : InfinitePlace E → ℂ} (hs₀ : ∀ τ : InfinitePlace E, s₀ τ ≠ 0)
    {t' : InfinitePlace E' → ℂ} (ht' : ∀ w : InfinitePlace E', t' w ≠ 0)
    (hsemi : ∀ z : 𝔸f E, z ∈ Ô E →
      σ (stdLattice.semichar (E := E) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar E' Unit _ _ W' _ (fun _ : Unit ↦ adeleMap φE.toRingHom z))
    {F' : @𝒮 E' _ _ W' Unit _ _ 1 (stdSpace E' Unit)}
    (hF'_mem : F' ∈ @Space.finitePart E' _ _ W' Unit _ _ 1 (stdSpace E' Unit))
    (hJ : ∀ x : Unit → 𝔸f E,
      @Space.IsJetConjugateToPi E _ _ _ Unit _ _ 1 (stdSpace E Unit)
        E' _ _ W' (stdSpace E' Unit) (σ : ℂ →+* ℂ) e s₀ t'
        ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
        (@Space.ϱ E' _ _ W' Unit _ _ 1 (stdSpace E' Unit)
          (@finVec E' _ _ W' Unit (adeleMap φE.toRingHom ∘ x)) F')) :
    ∃ c : ℂ, c ≠ 0 ∧ F' = c • @Space.vacElem E' _ _ W' Unit _ _ 1 (stdSpace E' Unit) := by
  let : WeilData E' := W'
  let V₀ : Space E Unit 1 := stdSpace E Unit
  let V₁ : Space E' Unit 1 := stdSpace E' Unit
  have hφ_surj (z' : 𝔸f E') : adeleMap φE.toRingHom (adeleMap φE.symm.toRingHom z') = z' := by
    rw [adeleMap_adeleMap]
    simp
  have h_fix (z : Unit → 𝔸f E') (hz : z ∈ stdLattice E' Unit) :
      V₁.finHeisenbergOp z F' = F' := by
    let y : Unit → 𝔸f E := fun i ↦ adeleMap φE.symm.toRingHom (z i)
    have hy : y ∈ stdLattice E Unit := fun i ↦ (adeleMap_mem_Ô φE.symm.toRingHom).2 (hz i)
    have hφy : adeleMap φE.toRingHom ∘ y = z := funext fun i ↦ hφ_surj (z i)
    have h_lhs : V₀.ϱ (finVec y) V₀.vacElem =
        ((stdLattice.semichar (E := E) y : ℂ)⁻¹) • V₀.vacElem := by
      have hfix0 := V₀.finHeisenbergOp_vacElem hy
      change (stdLattice.semichar (E := E) y : ℂ) • V₀.ϱ (finVec y) V₀.vacElem = V₀.vacElem at hfix0
      have hne : (stdLattice.semichar (E := E) y : ℂ) ≠ 0 := by
        have : ‖(stdLattice.semichar (E := E) y : ℂ)‖ = 1 := Circle.norm_coe _
        exact norm_ne_zero_iff.1 (by simp [this])
      have hmul := congrArg (((stdLattice.semichar (E := E) y : ℂ)⁻¹) • ·) hfix0
      simpa [smul_smul, inv_mul_cancel₀ hne] using hmul
    have h_j0 : Space.IsJetConjugateToPi (σ : ℂ →+* ℂ) e s₀ t' V₀.vacElem F' := by
      have h0 := hJ 0
      have hφ0 : adeleMap φE.toRingHom ∘ (0 : Unit → 𝔸f E) = 0 := funext fun _ ↦ map_zero _
      rw [hφ0] at h0
      simpa using h0
    have h_jy : Space.IsJetConjugateToPi (σ : ℂ →+* ℂ) e s₀ t'
        (((stdLattice.semichar (E := E) y : ℂ)⁻¹) • V₀.vacElem) (V₁.ϱ (finVec z) F') := by
      have hy' := hJ y
      rwa [h_lhs, hφy] at hy'
    have h_semi_z : σ (stdLattice.semichar (E := E) y) = stdLattice.semichar (E := E') z := by
      have hy_eq : y = fun _ : Unit ↦ y () := funext fun _ ↦ rfl
      have hz_eq : z = fun _ : Unit ↦ adeleMap φE.toRingHom (y ()) := funext fun _ ↦ (congrFun hφy _).symm
      rw [hy_eq, hz_eq]
      exact hsemi (y ()) (hy ())
    have h_js_zero : V₁.jetSeriesPi t' (V₁.finHeisenbergOp z F' - F') = 0 := by
      rw [isJetConjugateToPi_iff_coeff] at h_j0 h_jy
      ext β
      let α : (InfinitePlace E × Unit) →₀ ℕ := β.mapDomain (e.symm.prodCongr (Equiv.refl Unit))
      have hαβ : α.mapDomain (e.prodCongr (Equiv.refl Unit)) = β := by
        dsimp only [α]
        rw [← Finsupp.mapDomain_comp]
        have hid : (e.prodCongr (Equiv.refl Unit)) ∘ (e.symm.prodCongr (Equiv.refl Unit)) = id := by
          ext ⟨w, i⟩; simp
        rw [hid, Finsupp.mapDomain_id]
      have h0α := h_j0 α
      have hyα := h_jy α
      rw [hαβ] at h0α hyα
      simp only [LinearMap.map_smul, smul_eq_mul, map_mul, map_inv₀, h0α] at hyα
      have h_semi_z' : (σ : ℂ →+* ℂ) (stdLattice.semichar (E := E) y) = stdLattice.semichar (E := E') z :=
        h_semi_z
      rw [h_semi_z'] at hyα
      have hne : (stdLattice.semichar (E := E') z : ℂ) ≠ 0 := by
        have : ‖(stdLattice.semichar (E := E') z : ℂ)‖ = 1 := Circle.norm_coe _
        exact norm_ne_zero_iff.1 (by simp [this])
      rw [map_sub, map_sub, MvPowerSeries.coeff_zero]
      change MvPowerSeries.coeff β (V₁.jetSeriesPi t' ((stdLattice.semichar (E := E') z : ℂ) •
        V₁.ϱ (finVec z) F')) - MvPowerSeries.coeff β (V₁.jetSeriesPi t' F') = 0
      simp only [LinearMap.map_smul, smul_eq_mul]
      rw [← hyα, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, sub_self]
    have h_one_zero : V₁.jetSeries 1 (V₁.finHeisenbergOp z F' - F') = 0 := by
      ext α
      have hα := congrArg (MvPowerSeries.coeff α) h_js_zero
      rw [V₁.jetSeriesPi_eq_rescale_jetSeries_one, MvPowerSeries.coeff_rescale, map_zero] at hα
      exact (mul_eq_zero.1 hα).resolve_left
        (Finsupp.prod_ne_zero_iff.2 fun p _ ↦ pow_ne_zero _ (ht' p.1))
    exact sub_eq_zero.1 (Space.eq_zero_of_jetSeries_eq_zero
      (V₁.finitePart.sub_mem (V₁.finHeisenbergOp_mem_finitePart z hF'_mem) hF'_mem)
      one_ne_zero h_one_zero)
  obtain ⟨c, hc⟩ := by
    simpa [Prod.mk_one_one] using
      exists_eq_smul_omega_vacElem (g := 1) hF'_mem (by simpa using h_fix)
  refine ⟨c, ?_, hc⟩
  intro hc0
  rw [hc0, zero_smul] at hc
  have h_j0 : Space.IsJetConjugateToPi (σ : ℂ →+* ℂ) e s₀ t' V₀.vacElem (0 : 𝒮 V₁) := by
    have h0 := hJ 0
    have hφ0 : adeleMap φE.toRingHom ∘ (0 : Unit → 𝔸f E) = 0 := funext fun _ ↦ map_zero _
    rw [hφ0, hc] at h0
    simpa using h0
  rw [isJetConjugateToPi_iff_coeff] at h_j0
  have h_src0 : V₀.jetSeriesPi s₀ V₀.vacElem = 0 := by
    ext α
    have hα := h_j0 α
    rw [map_zero, map_zero] at hα
    exact (map_eq_zero (σ : ℂ →+* ℂ)).1 hα
  have h_one0 : V₀.jetSeries 1 V₀.vacElem = 0 := by
    ext α
    have hα := congrArg (MvPowerSeries.coeff α) h_src0
    rw [V₀.jetSeriesPi_eq_rescale_jetSeries_one, MvPowerSeries.coeff_rescale, map_zero] at hα
    exact (mul_eq_zero.1 hα).resolve_left
      (Finsupp.prod_ne_zero_iff.2 fun p _ ↦ pow_ne_zero _ (hs₀ p.1))
  have h_vac0 : V₀.vacElem = 0 :=
    Space.eq_zero_of_jetSeries_eq_zero Space.vacElem_mem_finitePart one_ne_zero h_one0
  have h_di := (stdSpace E Unit).dataInner_vacElem_vacElem
  change (stdSpace E Unit).vacElem = 0 at h_vac0
  rw [h_vac0] at h_di
  simp at h_di

/-- **Direct two-target rank-1 labelled-jet conjugation (`EF-PLAN-002 · C-CONJ-JETS`):**
Given ONE common source `(E, W, s₀)` and TWO target frames `(E₁, W₁, φ₁, σ₁, e₁, t₁, F₁)` and
`(E₂, W₂, φ₂, σ₂, e₂, t₂, F₂)` (e.g., two normalized bounded Weil data `V₀` at `id` and `V₁` at
`σ` along a polarized comparison map), directly produces:
1. additive-character conjugation from `W₁` under `σ₂ * σ₁.symm` to `W₂`;
2. all-rank compact-lattice semicharacter conjugation from `W₁` under `σ₂ * σ₁.symm` to `W₂`;
3. direct rank-1 vacuum-translate `IsJetConjugateToPi` from `(E₁, W₁)` at `t₁` to `(E₂, W₂)` at
   `t₂` via a nonzero complex scalar `c • vacElem`! -/
theorem exists_rankOne_isJetConjugateToPi_between_targets
    {E E₁ E₂ : Type} [Field E] [CMType E] [WeilData E]
    [Field E₁] [CMType E₁] (W₁ : WeilData E₁)
    [Field E₂] [CMType E₂] (W₂ : WeilData E₂)
    (φ₁ : E ≃+* E₁) (φ₂ : E ≃+* E₂)
    {σ₁ σ₂ : ℂ ≃+* ℂ}
    {e₁ : InfinitePlace E ≃ InfinitePlace E₁} {e₂ : InfinitePlace E ≃ InfinitePlace E₂}
    {s₀ : InfinitePlace E → ℂ} (hs₀ : ∀ τ : InfinitePlace E, s₀ τ ≠ 0)
    {t₁ : InfinitePlace E₁ → ℂ} (ht₁ : ∀ w : InfinitePlace E₁, t₁ w ≠ 0)
    {t₂ : InfinitePlace E₂ → ℂ} (ht₂ : ∀ w : InfinitePlace E₂, t₂ w ≠ 0)
    (hsd₁ : ∀ z : 𝔸f E,
      σ₁ (stdLattice.selfDualAddChar E z) =
        @stdLattice.selfDualAddChar E₁ _ _ W₁ (adeleMap φ₁.toRingHom z))
    (hsemi₁ : ∀ z : 𝔸f E, z ∈ Ô E →
      σ₁ (stdLattice.semichar (E := E) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar E₁ Unit _ _ W₁ _ (fun _ : Unit ↦ adeleMap φ₁.toRingHom z))
    {F₁ : @𝒮 E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit)}
    (hF₁_mem : F₁ ∈ @Space.finitePart E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit))
    (hJ₁ : ∀ x : Unit → 𝔸f E,
      @Space.IsJetConjugateToPi E _ _ _ Unit _ _ 1 (stdSpace E Unit)
        E₁ _ _ W₁ (stdSpace E₁ Unit) (σ₁ : ℂ →+* ℂ) e₁ s₀ t₁
        ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
        (@Space.ϱ E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit)
          (@finVec E₁ _ _ W₁ Unit (adeleMap φ₁.toRingHom ∘ x)) F₁))
    (hsd₂ : ∀ z : 𝔸f E,
      σ₂ (stdLattice.selfDualAddChar E z) =
        @stdLattice.selfDualAddChar E₂ _ _ W₂ (adeleMap φ₂.toRingHom z))
    (hsemi₂ : ∀ z : 𝔸f E, z ∈ Ô E →
      σ₂ (stdLattice.semichar (E := E) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar E₂ Unit _ _ W₂ _ (fun _ : Unit ↦ adeleMap φ₂.toRingHom z))
    {F₂ : @𝒮 E₂ _ _ W₂ Unit _ _ 1 (stdSpace E₂ Unit)}
    (hF₂_mem : F₂ ∈ @Space.finitePart E₂ _ _ W₂ Unit _ _ 1 (stdSpace E₂ Unit))
    (hJ₂ : ∀ x : Unit → 𝔸f E,
      @Space.IsJetConjugateToPi E _ _ _ Unit _ _ 1 (stdSpace E Unit)
        E₂ _ _ W₂ (stdSpace E₂ Unit) (σ₂ : ℂ →+* ℂ) e₂ s₀ t₂
        ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
        (@Space.ϱ E₂ _ _ W₂ Unit _ _ 1 (stdSpace E₂ Unit)
          (@finVec E₂ _ _ W₂ Unit (adeleMap φ₂.toRingHom ∘ x)) F₂)) :
    let σ₁₂ : ℂ ≃+* ℂ := σ₂ * σ₁.symm
    let φ₁₂ : E₁ ≃+* E₂ := φ₁.symm.trans φ₂
    let e₁₂ : InfinitePlace E₁ ≃ InfinitePlace E₂ := e₁.symm.trans e₂
    (∀ z : 𝔸f E₁,
      σ₁₂ (@stdLattice.selfDualAddChar E₁ _ _ W₁ z) =
        @stdLattice.selfDualAddChar E₂ _ _ W₂ (adeleMap φ₁₂.toRingHom z)) ∧
    (∀ {n : Type} [Fintype n] (x : n → 𝔸f E₁), x ∈ stdLattice E₁ n →
      σ₁₂ (@stdLattice.semichar E₁ n _ _ W₁ _ x) =
        @stdLattice.semichar E₂ n _ _ W₂ _ (adeleMap φ₁₂.toRingHom ∘ x)) ∧
    ∃ c : ℂ, c ≠ 0 ∧
      ∀ x : Unit → 𝔸f E₁,
        @Space.IsJetConjugateToPi E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit)
          E₂ _ _ W₂ (stdSpace E₂ Unit) (σ₁₂ : ℂ →+* ℂ) e₁₂ t₁ t₂
          (@Space.ϱ E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit)
            (@finVec E₁ _ _ W₁ Unit x) (@Space.vacElem E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit)))
          (@Space.ϱ E₂ _ _ W₂ Unit _ _ 1 (stdSpace E₂ Unit)
            (@finVec E₂ _ _ W₂ Unit (adeleMap φ₁₂.toRingHom ∘ x))
            (c • @Space.vacElem E₂ _ _ W₂ Unit _ _ 1 (stdSpace E₂ Unit))) := by
  let σ₁₂ : ℂ ≃+* ℂ := σ₂ * σ₁.symm
  let φ₁₂ : E₁ ≃+* E₂ := φ₁.symm.trans φ₂
  let e₁₂ : InfinitePlace E₁ ≃ InfinitePlace E₂ := e₁.symm.trans e₂
  have hφ₁_surj (z : 𝔸f E₁) : adeleMap φ₁.toRingHom (adeleMap φ₁.symm.toRingHom z) = z := by
    rw [adeleMap_adeleMap]; simp
  have hφ₁₂_apply (z : 𝔸f E₁) :
      adeleMap φ₁₂.toRingHom z = adeleMap φ₂.toRingHom (adeleMap φ₁.symm.toRingHom z) := by
    simp [φ₁₂]
  have hsd₁₂ (z : 𝔸f E₁) :
      σ₁₂ (@stdLattice.selfDualAddChar E₁ _ _ W₁ z) =
        @stdLattice.selfDualAddChar E₂ _ _ W₂ (adeleMap φ₁₂.toRingHom z) := by
    calc σ₁₂ (@stdLattice.selfDualAddChar E₁ _ _ W₁ z)
        = σ₂ (σ₁.symm (@stdLattice.selfDualAddChar E₁ _ _ W₁
            (adeleMap φ₁.toRingHom (adeleMap φ₁.symm.toRingHom z)))) := by
          rw [hφ₁_surj z]; rfl
      _ = σ₂ (stdLattice.selfDualAddChar E (adeleMap φ₁.symm.toRingHom z)) := by
          rw [← hsd₁, RingEquiv.symm_apply_apply]
      _ = @stdLattice.selfDualAddChar E₂ _ _ W₂ (adeleMap φ₁₂.toRingHom z) := by
          rw [hsd₂, hφ₁₂_apply]
  have hsemi₁₂_unit (z : 𝔸f E₁) (hz : z ∈ Ô E₁) :
      σ₁₂ (@stdLattice.semichar E₁ Unit _ _ W₁ _ (fun _ : Unit ↦ z)) =
        @stdLattice.semichar E₂ Unit _ _ W₂ _ (fun _ : Unit ↦ adeleMap φ₁₂.toRingHom z) := by
    have hz₀ : adeleMap φ₁.symm.toRingHom z ∈ Ô E := (adeleMap_mem_Ô φ₁.symm.toRingHom).2 hz
    calc σ₁₂ (@stdLattice.semichar E₁ Unit _ _ W₁ _ (fun _ : Unit ↦ z))
        = σ₂ (σ₁.symm (@stdLattice.semichar E₁ Unit _ _ W₁ _
            (fun _ : Unit ↦ adeleMap φ₁.toRingHom (adeleMap φ₁.symm.toRingHom z)))) := by
          rw [hφ₁_surj z]; rfl
      _ = σ₂ (stdLattice.semichar (E := E) (fun _ : Unit ↦ adeleMap φ₁.symm.toRingHom z)) := by
          rw [← hsemi₁ _ hz₀, RingEquiv.symm_apply_apply]
      _ = @stdLattice.semichar E₂ Unit _ _ W₂ _ (fun _ : Unit ↦ adeleMap φ₁₂.toRingHom z) := by
          rw [hsemi₂ _ hz₀, hφ₁₂_apply]
  have hsemi₁₂ {n : Type} [Fintype n] (x : n → 𝔸f E₁) (hx : x ∈ stdLattice E₁ n) :
      σ₁₂ (@stdLattice.semichar E₁ n _ _ W₁ _ x) =
        @stdLattice.semichar E₂ n _ _ W₂ _ (adeleMap φ₁₂.toRingHom ∘ x) := by
    have h_prod₁ (y : n → 𝔸f E₁) :
        @stdLattice.semichar E₁ n _ _ W₁ _ y =
          ∏ i : n, @stdLattice.semichar E₁ Unit _ _ W₁ _ (fun _ ↦ y i) := by
      let : WeilData E₁ := W₁
      simp only [stdLattice.semichar, dotProduct, Fintype.sum_unique, Pi.star_apply,
        Finset.mul_sum, AddChar.map_sum_eq_prod]
    have h_prod₂ (y : n → 𝔸f E₂) :
        @stdLattice.semichar E₂ n _ _ W₂ _ y =
          ∏ i : n, @stdLattice.semichar E₂ Unit _ _ W₂ _ (fun _ ↦ y i) := by
      let : WeilData E₂ := W₂
      simp only [stdLattice.semichar, dotProduct, Fintype.sum_unique, Pi.star_apply,
        Finset.mul_sum, AddChar.map_sum_eq_prod]
    rw [h_prod₁ x, h_prod₂ (adeleMap φ₁₂.toRingHom ∘ x), map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ hsemi₁₂_unit (x i) (hx i)
  obtain ⟨c₁, hc₁_ne, hF₁_eq⟩ :=
    exists_ne_zero_eq_smul_vacElem_of_isJetConjugateToPi_finVec W₁ φ₁ hs₀ ht₁ hsemi₁ hF₁_mem hJ₁
  obtain ⟨c₂, hc₂_ne, hF₂_eq⟩ :=
    exists_ne_zero_eq_smul_vacElem_of_isJetConjugateToPi_finVec W₂ φ₂ hs₀ ht₂ hsemi₂ hF₂_mem hJ₂
  let c : ℂ := (σ₁₂ c₁)⁻¹ * c₂
  have hc_ne : c ≠ 0 := mul_ne_zero (inv_ne_zero ((map_ne_zero σ₁₂).2 hc₁_ne)) hc₂_ne
  refine ⟨hsd₁₂, hsemi₁₂, c, hc_ne, fun x ↦ ?_⟩
  let y : Unit → 𝔸f E := fun i ↦ adeleMap φ₁.symm.toRingHom (x i)
  have hφ₁y : adeleMap φ₁.toRingHom ∘ y = x := funext fun i ↦ hφ₁_surj (x i)
  have hφ₂y : adeleMap φ₂.toRingHom ∘ y = adeleMap φ₁₂.toRingHom ∘ x :=
    funext fun i ↦ (hφ₁₂_apply (x i)).symm
  have h1 := isJetConjugateToPi_symm (hJ₁ y)
  have h2 := hJ₂ y
  have h12 := isJetConjugateToPi_trans h1 h2
  have hσ_comp : ((σ₂ : ℂ →+* ℂ).comp (σ₁.symm : ℂ →+* ℂ)) = (σ₁₂ : ℂ →+* ℂ) := rfl
  rw [hσ_comp, hφ₁y, hφ₂y, hF₁_eq, hF₂_eq, map_smul, map_smul] at h12
  have h12' := isJetConjugateToPi_smul_left_cancel hc₁_ne h12
  rw [smul_smul] at h12'
  rw [map_smul]
  exact h12'

/-- **Direct two-target all-rank `Space.IsJetConjugationToPi` (`EF-PLAN-002 · C-CONJ-JETS`):**
Ascends `exists_rankOne_isJetConjugateToPi_between_targets` to ALL finite ranks `n` (`[V₁.IsStd]`),
producing a direct semilinear intertwiner `L₁₂ : 𝒮 V₁ →ₛₗ[σ₂ * σ₁.symm] 𝒮 V₂` with `L₁₂ V₁.vacElem ≠ 0`
at `(e₁.symm.trans e₂, t₁, t₂, adeleMap (φ₁.symm.trans φ₂))`. -/
theorem exists_allRank_isJetConjugationToPi_between_targets
    {E E₁ E₂ : Type} [Field E] [CMType E] [WeilData E]
    [Field E₁] [CMType E₁] (W₁ : WeilData E₁)
    [Field E₂] [CMType E₂] (W₂ : WeilData E₂)
    (φ₁ : E ≃+* E₁) (φ₂ : E ≃+* E₂)
    {σ₁ σ₂ : ℂ ≃+* ℂ}
    {e₁ : InfinitePlace E ≃ InfinitePlace E₁} {e₂ : InfinitePlace E ≃ InfinitePlace E₂}
    {s₀ : InfinitePlace E → ℂ} (hs₀ : ∀ τ : InfinitePlace E, s₀ τ ≠ 0)
    {t₁ : InfinitePlace E₁ → ℂ} (ht₁ : ∀ w : InfinitePlace E₁, t₁ w ≠ 0)
    {t₂ : InfinitePlace E₂ → ℂ} (ht₂ : ∀ w : InfinitePlace E₂, t₂ w ≠ 0)
    (hsd₁ : ∀ z : 𝔸f E,
      σ₁ (stdLattice.selfDualAddChar E z) =
        @stdLattice.selfDualAddChar E₁ _ _ W₁ (adeleMap φ₁.toRingHom z))
    (hsemi₁ : ∀ z : 𝔸f E, z ∈ Ô E →
      σ₁ (stdLattice.semichar (E := E) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar E₁ Unit _ _ W₁ _ (fun _ : Unit ↦ adeleMap φ₁.toRingHom z))
    {F₁ : @𝒮 E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit)}
    (hF₁_mem : F₁ ∈ @Space.finitePart E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit))
    (hJ₁ : ∀ x : Unit → 𝔸f E,
      @Space.IsJetConjugateToPi E _ _ _ Unit _ _ 1 (stdSpace E Unit)
        E₁ _ _ W₁ (stdSpace E₁ Unit) (σ₁ : ℂ →+* ℂ) e₁ s₀ t₁
        ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
        (@Space.ϱ E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit)
          (@finVec E₁ _ _ W₁ Unit (adeleMap φ₁.toRingHom ∘ x)) F₁))
    (hsd₂ : ∀ z : 𝔸f E,
      σ₂ (stdLattice.selfDualAddChar E z) =
        @stdLattice.selfDualAddChar E₂ _ _ W₂ (adeleMap φ₂.toRingHom z))
    (hsemi₂ : ∀ z : 𝔸f E, z ∈ Ô E →
      σ₂ (stdLattice.semichar (E := E) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar E₂ Unit _ _ W₂ _ (fun _ : Unit ↦ adeleMap φ₂.toRingHom z))
    {F₂ : @𝒮 E₂ _ _ W₂ Unit _ _ 1 (stdSpace E₂ Unit)}
    (hF₂_mem : F₂ ∈ @Space.finitePart E₂ _ _ W₂ Unit _ _ 1 (stdSpace E₂ Unit))
    (hJ₂ : ∀ x : Unit → 𝔸f E,
      @Space.IsJetConjugateToPi E _ _ _ Unit _ _ 1 (stdSpace E Unit)
        E₂ _ _ W₂ (stdSpace E₂ Unit) (σ₂ : ℂ →+* ℂ) e₂ s₀ t₂
        ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
        (@Space.ϱ E₂ _ _ W₂ Unit _ _ 1 (stdSpace E₂ Unit)
          (@finVec E₂ _ _ W₂ Unit (adeleMap φ₂.toRingHom ∘ x)) F₂)) :
    let σ₁₂ : ℂ ≃+* ℂ := σ₂ * σ₁.symm
    let φ₁₂ : E₁ ≃+* E₂ := φ₁.symm.trans φ₂
    let e₁₂ : InfinitePlace E₁ ≃ InfinitePlace E₂ := e₁.symm.trans e₂
    (∀ z : 𝔸f E₁,
      σ₁₂ (@stdLattice.selfDualAddChar E₁ _ _ W₁ z) =
        @stdLattice.selfDualAddChar E₂ _ _ W₂ (adeleMap φ₁₂.toRingHom z)) ∧
    (∀ {n : Type} [Fintype n] (x : n → 𝔸f E₁), x ∈ stdLattice E₁ n →
      σ₁₂ (@stdLattice.semichar E₁ n _ _ W₁ _ x) =
        @stdLattice.semichar E₂ n _ _ W₂ _ (adeleMap φ₁₂.toRingHom ∘ x)) ∧
    ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
      (V₁ : Space E₁ n ε) [V₁.IsStd],
      ∃ (V₂ : Space E₂ n ε) (_ : V₂.IsStd)
        (L₁₂ : @𝒮 E₁ _ _ W₁ n _ _ ε V₁ →ₛₗ[(σ₁₂ : ℂ →+* ℂ)] @𝒮 E₂ _ _ W₂ n _ _ ε V₂),
        L₁₂ (@Space.vacElem E₁ _ _ W₁ n _ _ ε V₁) ≠ 0 ∧
        @Space.IsJetConjugationToPi E₁ E₂ _ _ W₁ _ _ W₂ n _ _ ε V₁ V₂
          (σ₁₂ : ℂ →+* ℂ) e₁₂ t₁ t₂ (adeleMap φ₁₂.toRingHom).toAddMonoidHom L₁₂ := by
  obtain ⟨hsd₁₂, hsemi₁₂, c, _, hJ₁₂⟩ :=
    exists_rankOne_isJetConjugateToPi_between_targets W₁ W₂ φ₁ φ₂ hs₀ ht₁ ht₂
      hsd₁ hsemi₁ hF₁_mem hJ₁ hsd₂ hsemi₂ hF₂_mem hJ₂
  let : WeilData E₁ := W₁
  refine ⟨hsd₁₂, hsemi₁₂, ?_⟩
  exact exists_allRank_isJetConjugationToPi_of_rankOne W₂ (φ₁.symm.trans φ₂) ht₁ ht₂ hsd₁₂
    (fun z hz ↦ hsemi₁₂ (fun _ : Unit ↦ z) (fun _ ↦ hz))
    ((@Space.finitePart E₂ _ _ W₂ Unit _ _ 1 (stdSpace E₂ Unit)).smul_mem c
      (@Space.vacElem_mem_finitePart E₂ _ _ W₂ Unit _ _ 1 (stdSpace E₂ Unit)))
    hJ₁₂

/-- **Unitary-multiplier (`u : unitary (𝔸f E')`) Fock vacuum bound from rank-1 torsion-reading
bound `M₁`:**
Directly pairs with `exists_isJetConjugationToPi_of_existential_rankOne` so that ANY existential
`W_raw : WeilData E'` (with ZERO `b₀ ∈ (𝔸f P.F)ˣ` bottom-field descent and ZERO `uniformGaussianRate`)
transports to a Banaszczyk-bounded `W₁ : WeilData E'` with unitary `D.u : unitary (𝔸f E')` and
satisfies the exact `ERH.HasOneSidedConjugateDatumAt` Fock-norm allowance on `W₁`. -/
theorem norm_map_smul_vacElem_le_of_torsion_bound_unitary
    {E E' : Type} [Field E] [CMType E] [WeilData E] [Field E'] [CMType E'] [WeilData E']
    (φE : E ≃+* E') {σ σ₁ : ℂ ≃+* ℂ} (hσ₁_norm : ∀ z : ℂ, ‖σ z‖ = ‖σ₁ z‖)
    (e : NumberField.InfinitePlace E ≃ NumberField.InfinitePlace E')
    (u : unitary (𝔸f E')) {a : ℂ} {M₁ : ℝ} (hM₁_nn : 0 ≤ M₁)
    (h_torsion : ∀ γ : Unit → E,
      ‖σ (ratShift γ (a • entireTheta (stdSpace E Unit).vacElem) 0)‖ ≤ M₁)
    {a_rate : ℝ} (ha_rate : 0 < a_rate)
    (hw_rate : ∀ w : NumberField.InfinitePlace E', a_rate ≤ Real.pi * (Φ w (WeilData.j : E')).im)
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space E n ε) [hV_std : V.IsStd] (V' : Space E' n ε) [V'.IsStd]
    {s₀ : NumberField.InfinitePlace E → ℂ} {t : NumberField.InfinitePlace E' → ℂ}
    {Λ : 𝒮 V →ₛₗ[(σ₁ : ℂ →+* ℂ)] 𝒮 V'}
    (hΛ : V.IsJetConjugationToPi V' (σ₁ : ℂ →+* ℂ) e s₀ t
      ((AddMonoidHom.mulLeft u.val).comp (adeleMap φE.toRingHom).toAddMonoidHom) Λ)
    (x : n → 𝔸f E) (g : Gf E n) (y : n → 𝔸 E') :
    ‖Λ (V.ϱ (finVec x) (V.ω (1, g) (a ^ Fintype.card n • V.vacElem))) y‖ ≤
      M₁ ^ Fintype.card n *
        Real.exp (((Core.numInfPlaces E : ℝ) * Fintype.card n + 1 / 2) *
          Real.log (1 / (1 - Real.exp (-a_rate / 4)))) := by
  obtain rfl : ε = 1 := hV_std.signs_eq_one
  let φAf : 𝔸f E ≃+* 𝔸f E' :=
    { toFun := adeleMap φE.toRingHom
      invFun := adeleMap φE.symm.toRingHom
      left_inv := fun z ↦ by rw [adeleMap_adeleMap]; simp
      right_inv := fun z ↦ by rw [adeleMap_adeleMap]; simp
      map_mul' := map_mul (adeleMap φE.toRingHom)
      map_add' := map_add (adeleMap φE.toRingHom) }
  have hφ_int (z : 𝔸f E) : φAf z ∈ Ô E' ↔ z ∈ Ô E := adeleMap_mem_Ô (f := φE.toRingHom)
  have hφ_star (z : 𝔸f E) : φAf (star z) = star (φAf z) := adeleMap_star (f := φE.toRingHom) z
  let β : 𝔸f E →+ 𝔸f E' := (AddMonoidHom.mulLeft u.val).comp (adeleMap φE.toRingHom).toAddMonoidHom
  have h_inv_mul : (u⁻¹ : unitary (𝔸f E')).val * u.val = 1 :=
    congrArg Subtype.val (inv_mul_cancel u)
  have h_mul_inv : u.val * (u⁻¹ : unitary (𝔸f E')).val = 1 :=
    congrArg Subtype.val (mul_inv_cancel u)
  have h_comp_eq :
      (AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp β = φAf.toAddMonoidHom := by
    refine AddMonoidHom.ext fun z ↦ ?_
    change (u⁻¹ : unitary (𝔸f E')).val * (u.val * φAf z) = φAf z
    rw [← mul_assoc, h_inv_mul, one_mul]
  let gfMap : Gf E n → Gf E' n := fun h ↦
    ⟨⟨h.val.val.map φAf, h.val.inv.map φAf,
      by rw [← Matrix.map_mul, h.val.val_inv]; exact Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij],
      by rw [← Matrix.map_mul, h.val.inv_val]; exact Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]⟩, by
      have hh := h.2
      change (h.val.val.map φAf).conjTranspose * (1 : Matrix n n (𝔸f E')) * (h.val.val.map φAf) = 1
      have h_ct : (h.val.val.map φAf).conjTranspose = h.val.val.conjTranspose.map φAf := by
        ext i j; simp [Matrix.conjTranspose_apply, hφ_star]
      rw [h_ct, Matrix.mul_one, ← Matrix.map_mul]
      have hh1 : h.val.val.conjTranspose * h.val.val = 1 := by
        have h' : h.val.val.conjTranspose * 1 * h.val.val = 1 := hh
        simpa [Matrix.mul_one] using h'
      rw [hh1]
      exact Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]⟩
  have hM : ∀ v : n → 𝔸f E', ‖Λ (a ^ Fintype.card n • V.vacElem) (finVec v)‖ ≤ M₁ ^ Fintype.card n := by
    intro v
    let x' : n → 𝔸f E := fun i ↦ φAf.symm ((u⁻¹ : unitary (𝔸f E')).val * v i)
    have hβx' : β ∘ x' = v := by
      funext i
      change u.val * φAf (φAf.symm ((u⁻¹ : unitary (𝔸f E')).val * v i)) = v i
      rw [φAf.apply_symm_apply, ← mul_assoc, h_mul_inv, one_mul]
    rw [← hβx', ← hΛ.map_apply_finVec (V.finitePart.smul_mem _ Space.vacElem_mem_finitePart) x']
    change ‖σ₁ ((a ^ Fintype.card n • V.vacElem) (finVec x'))‖ ≤ M₁ ^ Fintype.card n
    rw [← hσ₁_norm]
    have h_prod : (a ^ Fintype.card n • V.vacElem) (finVec x') =
        ∏ i : n, a * (stdSpace E Unit).vacElem (finVec fun _ : Unit ↦ x' i) := by
      simp [vacElem_apply_eq_prod_lineTheta, hV_std.point_eq_one,
        finVec, signedSpace, vecAtPoint, Finset.prod_mul_distrib]
    rw [h_prod, map_prod, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
    gcongr with i _
    have h_mem1 : a • (stdSpace E Unit).vacElem ∈ (stdSpace E Unit).finitePart :=
      (stdSpace E Unit).finitePart.smul_mem a Space.vacElem_mem_finitePart
    obtain ⟨γ, hγ⟩ :=
      ((stdSpace E Unit).range_apply_finVec_eq_range_ratShift_entireTheta h_mem1).le
        ⟨fun _ : Unit ↦ x' i, rfl⟩
    have h_eq : a * (stdSpace E Unit).vacElem (finVec fun _ : Unit ↦ x' i) =
        ratShift γ (a • entireTheta (stdSpace E Unit).vacElem) 0 := by
      calc a * (stdSpace E Unit).vacElem (finVec fun _ : Unit ↦ x' i)
          = (a • (stdSpace E Unit).vacElem) (finVec fun _ : Unit ↦ x' i) := by simp
        _ = ratShift γ (entireTheta (a • (stdSpace E Unit).vacElem)) 0 := hγ.symm
        _ = ratShift γ (a • entireTheta (stdSpace E Unit).vacElem) 0 := by
              rw [← entireThetaHom_apply, map_smul, entireThetaHom_apply]
    rw [h_eq]
    exact h_torsion γ
  have h_sq :=
    hΛ.scalesTranslations.norm_map_smul_vac_sq_le u
      (fun z hz i ↦ by rw [h_comp_eq]; exact (hφ_int (z i)).2 (hz i))
      (fun z hz ↦ ⟨fun i ↦ φAf.symm (z i), fun i ↦ (hφ_int _).1 (by simpa using hz i),
        funext fun i ↦ by rw [h_comp_eq]; exact φAf.apply_symm_apply (z i)⟩)
      (fun z hz i ↦ (hφ_int (z i)).1 <| by
        have h := hz i
        change ((AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp β) (z i) ∈ Ô E' at h
        rwa [h_comp_eq] at h)
      (φ := gfMap)
      (fun h z ↦ funext fun i ↦ by
        change u.val * φAf (∑ j : n, h.val.val i j * z j) =
          ∑ j : n, φAf (h.val.val i j) * (u.val * φAf (z j))
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul]; ring)
      (a ^ Fintype.card n) hM ha_rate hw_rate x g y
  have h_card : Fintype.card (NumberField.InfinitePlace E') = Core.numInfPlaces E := by
    rw [Core.numInfPlaces, Fintype.card_congr e.symm]
  have h_base_pos : 0 < 1 - Real.exp (-a_rate / 4) := by
    have : Real.exp (-a_rate / 4) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have h_exp_sq :
      (M₁ ^ Fintype.card n *
        Real.exp (((Core.numInfPlaces E : ℝ) * Fintype.card n + 1 / 2) *
          Real.log (1 / (1 - Real.exp (-a_rate / 4))))) ^ 2 =
      (M₁ ^ Fintype.card n) ^ 2 *
        (1 / (1 - Real.exp (-a_rate / 4)) ^
          (2 * (Fintype.card (NumberField.InfinitePlace E') * Fintype.card n) + 1)) := by
    rw [mul_pow, ← Real.exp_nat_mul, h_card]
    congr 1
    have h_div_pos : 0 < 1 / (1 - Real.exp (-a_rate / 4)) := one_div_pos.2 h_base_pos
    have h_exp_eq :
        (2 : ℕ) * (((Core.numInfPlaces E : ℝ) * Fintype.card n + 1 / 2) *
          Real.log (1 / (1 - Real.exp (-a_rate / 4)))) =
        ((2 * (Core.numInfPlaces E * Fintype.card n) + 1 : ℕ) : ℝ) *
          Real.log (1 / (1 - Real.exp (-a_rate / 4))) := by
      push_cast; ring
    rw [h_exp_eq, Real.exp_nat_mul, Real.exp_log h_div_pos, _root_.one_div_pow]
  refine le_of_sq_le_sq ?_ (mul_nonneg (pow_nonneg hM₁_nn _) (Real.exp_nonneg _))
  rwa [h_exp_sq]

end UnitaryObstructionAndExistentialRepair

end ERH.PhysicalTransport

end
