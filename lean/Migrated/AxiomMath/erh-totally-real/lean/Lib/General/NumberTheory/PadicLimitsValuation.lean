import Lib.GaloisRep.Main.SelmerModules
import Lib.General.Geometry.GaloisCovers
import Lib.General.NumberTheory.CoefficientRings

/-!
# Algebraicity from ℓ-adic bounds, roots of unity as limits, and the ℓ-adic valuation

This file proves three groups of facts. `New.isAlgebraic_of_norm_complexToCp_le` shows that a
complex number that stays ℓ-adically bounded under all isomorphisms ℂ ≅ ℚ̄_ℓ, for one prime ℓ, is
algebraic. The second section approximates the roots of unity ζ in ℂ_p with ζ^{q_p} = ζ by images of
integers of K = ℚ(√−d); the third collects properties of the ℓ-adic valuation and of coefficient
rings.

* `quadInt d` is the ring of integers of K inside ℂ, and a `PadicPlace p` fixes a map ιₚ : ℂ → ℂ_p.
* `primeNorm d p` is the number q_p, equal to p² if the Legendre symbol `chiK d p` = (p/d) is −1 and
  to p otherwise.
* v = `New.ellVal` is the normalised valuation on ℚ̄_ℓ = `PadicAlgCl ℓ`, truncated to 0 on elements
  of norm at least 1, so that its values lie in [0, ∞].
* O denotes a ring in `New.CoeffRing ℓ`: the ring of integers of a finite Galois extension of ℚ_ℓ
  inside ℚ̄_ℓ. `ThePrime ℓ` says that ℓ is prime.

## Main definitions and results

* `New.mem_normPairClosure_of_pow_eq`: an element `ζ` of `ℂ_p` of norm 1 with `ζ ^ q_p = ζ` is a
  limit of images of integers `α` of `K`, in such a way that the image of `α ᾱ` tends to
  `ζ ^ (p + 1)`.
* `New.CoeffRing.normLength`, `New.CoeffRing.normLength_addVal`: the rescaling of lengths of
  O-modules that sends the additive valuation of x to v(x), so that they become comparable for
  different O.
* `New.CoeffRing.eventually_exists_isPrimitiveRoot`: all large O hold a primitive k-th root of
  unity.

## Relation to the literature

Known result: Teichmüller representatives as limits of powers. Source: Serre, Local Fields, Chapter
II.
-/

/-!
## An ℓ-adic criterion for algebraicity of complex numbers

A transcendental number can be sent to any transcendental element of `PadicAlgCl ℓ` by
`New.exists_ringEquiv_extend`, and these elements have unbounded norm.
-/

/-- Let `ℓ` be a prime. If the `ℓ`-adic norms of the images of `x : ℂ` under all field isomorphisms
`ι` from `ℂ` onto the algebraic closure of `ℚ_ℓ` have a common bound `c`, then `x` is algebraic over
`ℚ`. The norm is taken in `ℂ_[ℓ]`: `complexToCp ι` is `ι` followed by the isometric embedding into
`ℂ_[ℓ]`. -/
lemma New.isAlgebraic_of_norm_complexToCp_le {ℓ : ℕ} [Fact ℓ.Prime] {x : ℂ} {c : ℝ}
    (h_bound : ∀ ι : ℂ ≃+* PadicAlgCl ℓ, ‖complexToCp (p := ℓ) ι x‖ ≤ c) : IsAlgebraic ℚ x := by
  by_contra hx
  -- The elements algebraic over `ℚ` are countable, so the others are dense; take one of norm `> c`.
  obtain ⟨y, hy, hcy⟩ : ∃ y : PadicAlgCl ℓ, ¬IsAlgebraic ℚ y ∧ c < ‖y‖ :=
    ((Algebraic.countable ℚ (PadicAlgCl ℓ)).dense_compl ℚ_[ℓ]).exists_mem_open
      (isOpen_Ioi.preimage continuous_norm) (NormedField.exists_lt_norm _ c)
  -- Evaluation at `x` and at `y` embed the countable ring `ℚ[X]` in two algebraically closed fields
  -- of the same uncountable cardinality; an isomorphism `ι` matching them sends `x` to `y`.
  have : Countable (Polynomial ℚ) := (Polynomial.basisMonomials ℚ).repr.injective.countable
  rw [isAlgebraic_iff_not_injective, not_not] at hx hy
  obtain ⟨ι, hι⟩ : ∃ ι : ℂ ≃+* PadicAlgCl ℓ, ∀ P : Polynomial ℚ,
      ι (Polynomial.aeval x P) = Polynomial.aeval y P :=
    exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl _ _ hx hy
  exact hcy.not_ge (by simpa [show ι x = y by simpa using hι .X] using h_bound ι)

/-- If a complex number `u` has `p`-adic norm at most `1` at every prime `p` and every `p`-adic
place `ιₚ : ℂ →+* ℂ_[p]`, then `u` is an algebraic integer (`IsIntegral ℤ u`). -/
theorem New.isIntegral_of_forall_padicPlace_norm_le_one {u : ℂ}
    (hu : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ u‖ ≤ 1) : IsIntegral ℤ u := by
  have hu_alg : IsAlgebraic ℚ u :=
    New.isAlgebraic_of_norm_complexToCp_le (ℓ := 2) (c := 1) fun ι ↦ by
      let _ : PadicPlace 2 := ⟨complexToCp (p := 2) ι⟩
      exact hu 2
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {u}
  have _ : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hu_alg.isIntegral
  have _ : NumberField L := {}
  let uL : L := ⟨u, IntermediateField.mem_adjoin_simple_self ℚ u⟩
  have h_val_le : ∀ v : FinPlace L, v.valuation L uL ≤ 1 := by
    intro v
    obtain ⟨p, -, -, hp_mem : (p : NumberField.RingOfIntegers L) ∈ v.asIdeal, hp : p.Prime, -⟩ :=
      v.asIdeal.exists_prime_and_absNorm_eq_pow
    have _ : Fact p.Prime := ⟨hp⟩
    let liftΩ : L →ₐ[ℚ] New.Ω := IsAlgClosed.lift
    let _ : Algebra L New.Ω := liftΩ.toRingHom.toAlgebra
    obtain ⟨θ, hθ⟩ : ∃ θ : New.Ω →+* PadicAlgCl p, (intQpBar p).comap θ = placeOver v :=
      exists_comap_intQpBar_eq (v.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.mpr hp_mem)
    have h_place : placeOfEmb (θ.comp (algebraMap L New.Ω)) = v :=
      (isPlaceOver_placeOfEmb θ).unique (by simpa [hθ] using v.isPlaceOver_placeOver)
    let φ : L →+* PadicAlgCl p := θ.comp (algebraMap L New.Ω)
    have _ : Countable L :=
      (Module.finBasis ℚ L).equivFun.toEquiv.countable_iff.2 inferInstance
    obtain ⟨ι, hι⟩ : ∃ ι : ℂ ≃+* PadicAlgCl p, ∀ x : L, ι (L.val x) = φ x :=
      exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl L.val.toRingHom φ L.val.injective
        φ.injective
    let _ : PadicPlace p := ⟨complexToCp (p := p) ι⟩
    have h_norm : ‖φ uL‖ ≤ 1 := by
      have h1 : ‖complexToCp (p := p) ι u‖ ≤ 1 := hu p
      have h2 : ‖complexToCp (p := p) ι u‖ = ‖ι u‖ := norm_algebraMap' ℂ_[p] (ι u)
      simpa [h2, ← hι uL, uL] using h1
    have h_equiv := isEquiv_placeOfEmb (σ := φ)
    rw [← h_place]
    have h_val_φ : (NormedField.valuation (K := PadicAlgCl p)) (φ uL) ≤ 1 := by
      exact NNReal.coe_le_coe.1 (by simpa using h_norm)
    simpa [φ] using (h_equiv uL 1).1 (by simpa [Valuation.comap_apply] using h_val_φ)
  have huL_mem : uL ∈ (∅ : Set (FinPlace L)).integer L := fun v _ ↦ h_val_le v
  rw [IsDedekindDomain.integer_empty (NumberField.RingOfIntegers L) L] at huL_mem
  obtain ⟨a, ha⟩ := Algebra.mem_bot.1 huL_mem
  have ha_int : IsIntegral ℤ uL := ha ▸ a.2
  simpa [uL] using ha_int.map L.val.toRingHom.toIntAlgHom

/-- If an element `u` of a number field `F ⊆ ℂ` has `‖ιₚ u‖ = 1` at every prime `p` and every
`p`-adic place `ιₚ : ℂ →+* ℂ_[p]`, then `u` is a unit of `𝓞 F`. -/
theorem New.isUnit_ringOfIntegers_of_forall_padicPlace_norm_eq_one
    {F : IntermediateField ℚ ℂ} [NumberField F] {u : F}
    (hu : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (u : ℂ)‖ = 1) :
    ∃ u₀ : (NumberField.RingOfIntegers F)ˣ, (u₀.val : F) = u := by
  have hu_ne_C : (u : ℂ) ≠ 0 := by
    intro h0
    obtain ⟨ι, -⟩ := exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl
      (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl 2))
      (algebraMap ℚ ℂ).injective (algebraMap ℚ (PadicAlgCl 2)).injective
    let _ : PadicPlace 2 := ⟨complexToCp (p := 2) ι⟩
    have h1 := hu 2
    simp [h0] at h1
  have hu_ne : u ≠ 0 := fun h0 ↦ hu_ne_C (by simp [h0])
  have hu_int_C : IsIntegral ℤ (u : ℂ) :=
    New.isIntegral_of_forall_padicPlace_norm_le_one fun p _ _ ↦ (hu p).le
  have hu_inv_int_C : IsIntegral ℤ ((u⁻¹ : F) : ℂ) :=
    New.isIntegral_of_forall_padicPlace_norm_le_one fun p _ _ ↦ by
      simp [map_inv₀, hu p]
  have hu_int : IsIntegral ℤ u :=
    (isIntegral_algHom_iff F.val.toRingHom.toIntAlgHom F.val.injective).1 hu_int_C
  have hu_inv_int : IsIntegral ℤ u⁻¹ :=
    (isIntegral_algHom_iff F.val.toRingHom.toIntAlgHom F.val.injective).1 hu_inv_int_C
  let u₁ : NumberField.RingOfIntegers F := ⟨u, hu_int⟩
  let u₂ : NumberField.RingOfIntegers F := ⟨u⁻¹, hu_inv_int⟩
  refine ⟨⟨u₁, u₂, Subtype.ext (mul_inv_cancel₀ hu_ne), Subtype.ext (inv_mul_cancel₀ hu_ne)⟩, rfl⟩

/-- Product-formula zero logarithmic mean: if an element `u` of a number field `F ⊆ ℂ` has
`‖ιₚ u‖ = 1` at every prime `p` and every `p`-adic place `ιₚ : ℂ →+* ℂ_[p]`, then the sum of
`Real.log ‖η u‖` over all complex embeddings `η : F →ₐ[ℚ] ℂ` is `0`. -/
theorem New.sum_log_norm_eq_zero_of_forall_padicPlace_norm_eq_one
    {F : IntermediateField ℚ ℂ} [NumberField F] {u : F}
    (hu : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (u : ℂ)‖ = 1) :
    ∑ η : F →ₐ[ℚ] ℂ, Real.log ‖η u‖ = 0 := by
  obtain ⟨u₀, hu₀⟩ := New.isUnit_ringOfIntegers_of_forall_padicPlace_norm_eq_one hu
  have hu_ne : u ≠ 0 := by
    rw [← hu₀]
    exact_mod_cast u₀.ne_zero
  have h_norm_int_unit : IsUnit (Algebra.norm ℤ u₀.val) :=
    u₀.isUnit.map (Algebra.norm ℤ)
  have h_abs_norm_int : |(Algebra.norm ℤ u₀.val : ℝ)| = 1 := by
    rcases Int.isUnit_iff.1 h_norm_int_unit with h | h <;> simp [h]
  have h_prod : ∏ η : F →ₐ[ℚ] ℂ, ‖η u‖ = 1 := by
    have h1 := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ u)
    rw [norm_prod] at h1
    have h_coe : Algebra.norm ℚ u = (Algebra.norm ℤ u₀.val : ℚ) := by
      rw [← hu₀]
      exact (Algebra.coe_norm_int u₀.val).symm
    have h2 : ‖algebraMap ℚ ℂ (Algebra.norm ℚ u)‖ = 1 := by
      rw [h_coe]
      simpa using h_abs_norm_int
    exact h1.symm.trans h2
  rw [← Real.log_prod (fun η _ ↦ norm_ne_zero_iff.2 ((map_ne_zero η).2 hu_ne)), h_prod,
    Real.log_one]

/-- Every algebraic integer in `ℂ` has `p`-adic norm at most `1` under every `p`-adic place
`ιₚ : ℂ →+* ℂ_[p]`. -/
lemma New.norm_iota_le_one_of_isIntegral {x : ℂ} (hx : IsIntegral ℤ x) (p : ℕ) [Fact p.Prime]
    [PadicPlace p] : ‖ιₚ x‖ ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨P, hP_monic, hP_eval⟩ := hx
  have h_eval : Polynomial.aeval (ιₚ x) P = 0 := by
    have h1 := congrArg ιₚ hP_eval
    rw [map_zero, Polynomial.hom_eval₂] at h1
    rw [Polynomial.aeval_def]
    convert h1 using 2
    exact Subsingleton.elim _ _
  set n : ℕ := P.natDegree
  have h_sum : (ιₚ x) ^ n + ∑ k ∈ Finset.range n, (P.coeff k : ℂ_[p]) * (ιₚ x) ^ k = 0 := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_comm] at h_eval
    simpa [n, hP_monic.leadingCoeff] using h_eval
  have h_eq : (ιₚ x) ^ n = -∑ k ∈ Finset.range n, (P.coeff k : ℂ_[p]) * (ιₚ x) ^ k :=
    eq_neg_of_add_eq_zero_left h_sum
  have h_norm_int (m : ℤ) : ‖(m : ℂ_[p])‖ ≤ 1 := by
    have h_alg : (m : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (m : ℚ_[p]) := by simp
    rw [h_alg, norm_algebraMap']
    exact PadicInt.norm_le_one (m : ℤ_[p])
  have h_term_lt (k : ℕ) (hk : k ∈ Finset.range n) :
      ‖(P.coeff k : ℂ_[p]) * (ιₚ x) ^ k‖ < ‖ιₚ x‖ ^ n := by
    rw [norm_mul, norm_pow]
    have hkn : k < n := Finset.mem_range.1 hk
    calc ‖(P.coeff k : ℂ_[p])‖ * ‖ιₚ x‖ ^ k
        ≤ 1 * ‖ιₚ x‖ ^ k := mul_le_mul_of_nonneg_right (h_norm_int _) (pow_nonneg (norm_nonneg _) _)
      _ = ‖ιₚ x‖ ^ k := one_mul _
      _ < ‖ιₚ x‖ ^ n := pow_lt_pow_right₀ hlt hkn
  have h_sum_lt : ‖∑ k ∈ Finset.range n, (P.coeff k : ℂ_[p]) * (ιₚ x) ^ k‖ < ‖ιₚ x‖ ^ n := by
    rcases Finset.eq_empty_or_nonempty (Finset.range n) with h_em | h_ne
    · rw [h_em, Finset.sum_empty, norm_zero]
      exact pow_pos (zero_lt_one.trans hlt) n
    · obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image (Finset.range n)
        (fun k ↦ ‖(P.coeff k : ℂ_[p]) * (ιₚ x) ^ k‖) h_ne
      exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hk_max).trans_lt
        (h_term_lt k hk_mem)
  have h_pow_eq : ‖ιₚ x‖ ^ n = ‖∑ k ∈ Finset.range n, (P.coeff k : ℂ_[p]) * (ιₚ x) ^ k‖ := by
    rw [← norm_pow, h_eq, norm_neg]
  exact h_sum_lt.ne h_pow_eq.symm

/-- **Principalization of a finitely generated fractional ideal containing `1` over a finite number
field `L' ⊆ ℂ`:** given a finite set `U : Finset ℂ` of algebraic numbers with `1 ∈ U`, there exist
a number field `L' : IntermediateField ℚ ℂ` and a nonzero `β : L'` such that:
1. `∀ u ∈ U`, `‖ιₚ (u / β)‖ ≤ 1` at every `(p, ιₚ)` (every `u ∈ U` lies in `(β)`);
2. `∃ f : ℂ → ℂ`, `(∀ u ∈ U, ∀ p [PadicPlace p], ‖ιₚ (f u)‖ ≤ 1)` and `(β : ℂ) = ∑ u ∈ U, f u * u`
   (`β` is an integral linear combination of `U`);
3. `∑ η : L' →ₐ[ℚ] ℂ, Real.log ‖η β‖ ≤ 0` (since `1 ∈ (β)`, `β⁻¹ ∈ 𝓞 L'` has `|Norm(β⁻¹)| ≥ 1`). -/
theorem New.exists_principal_fractionalIdeal_gen_of_finset (U : Finset ℂ) (h1 : (1 : ℂ) ∈ U)
    (hU : ∀ u ∈ U, IsAlgebraic ℚ u) :
    ∃ (L' : IntermediateField ℚ ℂ) (_ : NumberField L') (β : L'),
      β ≠ 0 ∧
      (∀ u ∈ U, ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (u / (β : ℂ))‖ ≤ 1) ∧
      (∃ f : ℂ → ℂ,
        (∀ u ∈ U, ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (f u)‖ ≤ 1) ∧
        (β : ℂ) = ∑ u ∈ U, f u * u) ∧
      ∑ η : L' →ₐ[ℚ] ℂ, Real.log ‖η β‖ ≤ 0 := by
  classical
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (U : Set ℂ)
  have _ : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin fun u hu ↦
    (hU u (Finset.mem_coe.1 hu)).isIntegral
  have _ : NumberField L := {}
  let toL : ∀ u ∈ U, L := fun u hu ↦ ⟨u, IntermediateField.subset_adjoin ℚ (U : Set ℂ) hu⟩
  let UL : Finset L := U.attach.image fun x ↦ toL x.1 x.2
  obtain ⟨⟨d, hd_nzd⟩, hd_int⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (NumberField.RingOfIntegers L)) UL
  have hd_ne : d ≠ 0 := nonZeroDivisors.ne_zero hd_nzd
  have h_mul_int (u : ℂ) (hu : u ∈ U) :
      ∃ a : NumberField.RingOfIntegers L, (a : L) = (d : L) * toL u hu := by
    have hmem : toL u hu ∈ UL := Finset.mem_image.2 ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩
    obtain ⟨a, ha⟩ := hd_int (toL u hu) hmem
    refine ⟨a, ?_⟩
    simpa [Algebra.smul_def] using ha
  choose a_int ha_int using h_mul_int
  let S_gen : Finset (NumberField.RingOfIntegers L) := U.attach.image fun x ↦ a_int x.1 x.2
  let I : Ideal (NumberField.RingOfIntegers L) := Ideal.span (S_gen : Set (NumberField.RingOfIntegers L))
  have hd_mem_I : d ∈ I := by
    have ha1 : a_int 1 h1 = d := NumberField.RingOfIntegers.ext (by
      rw [ha_int 1 h1]
      change (d : L) * (1 : L) = (d : L)
      rw [mul_one])
    rw [← ha1]
    exact Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨1, h1⟩, Finset.mem_attach _ _, rfl⟩))
  have hI_ne : I ≠ ⊥ := fun hbot ↦ hd_ne (Ideal.mem_bot.1 (hbot ▸ hd_mem_I))
  obtain ⟨h, hh_ne, y, hy_eq⟩ := New.exists_ideal_pow_eq_span_singleton I
  have hy_ne : y ≠ 0 := by
    intro h0
    have hpow : I ^ h = ⊥ := by simpa [h0] using hy_eq
    exact hI_ne (pow_eq_zero_iff hh_ne |>.1 hpow)
  obtain ⟨b, hb_pow⟩ := IsAlgClosed.exists_pow_nat_eq ((y : L) : ℂ) (Nat.pos_of_ne_zero hh_ne)
  have hb_int_C : IsIntegral ℤ b := by
    have hy_int_C : IsIntegral ℤ ((y : L) : ℂ) := y.2.map L.val.toRingHom.toIntAlgHom
    obtain ⟨Q, hQ_monic, hQ_eval⟩ := hy_int_C
    refine ⟨Q.comp (Polynomial.X ^ h),
      hQ_monic.comp (Polynomial.monic_X_pow h) (by simp [hh_ne]), ?_⟩
    rw [← Polynomial.aeval_def, Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, hb_pow,
      Polynomial.aeval_def]
    exact hQ_eval
  let Lb : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {b}
  have _ : FiniteDimensional ℚ Lb :=
    IntermediateField.adjoin.finiteDimensional (hb_int_C.tower_top (A := ℚ))
  let L' : IntermediateField ℚ ℂ := L ⊔ Lb
  have _ : NumberField L' := { to_finiteDimensional := IntermediateField.finiteDimensional_sup L Lb }
  have hLL' : L ≤ L' := le_sup_left
  let incl : L →ₐ[ℚ] L' := IntermediateField.inclusion hLL'
  let inclInt : NumberField.RingOfIntegers L →+* NumberField.RingOfIntegers L' :=
    NumberField.RingOfIntegers.mapRingHom incl.toRingHom
  have hb_mem_L' : b ∈ L' := (le_sup_right : Lb ≤ L') (IntermediateField.mem_adjoin_simple_self ℚ b)
  let bL' : L' := ⟨b, hb_mem_L'⟩
  have hbL'_int : IsIntegral ℤ bL' :=
    (isIntegral_algHom_iff L'.val.toRingHom.toIntAlgHom L'.val.injective).1 hb_int_C
  let b_int : NumberField.RingOfIntegers L' := ⟨bL', hbL'_int⟩
  have hb_int_pow : b_int ^ h = inclInt y := by
    apply Subtype.ext
    apply Subtype.ext
    change b ^ h = ((y : L) : ℂ)
    exact hb_pow
  have hb_ne_zero : b_int ≠ 0 := fun h0 ↦ by
    have : inclInt y = 0 := by rw [← hb_int_pow, h0, zero_pow hh_ne]
    have hy0 : (y : L) = 0 := incl.injective (congrArg Subtype.val this)
    exact hy_ne (Subtype.ext hy0)
  let I' : Ideal (NumberField.RingOfIntegers L') := Ideal.map inclInt I
  have hI'_pow : I' ^ h = Ideal.span {b_int} ^ h := by
    rw [← Ideal.map_pow, hy_eq, Ideal.map_span, Set.image_singleton, ← hb_int_pow,
      Ideal.span_singleton_pow]
  have hI'_ne : I' ≠ ⊥ := fun hbot ↦ by
    have h0 : Ideal.span {b_int} ^ h = ⊥ := by
      rw [← hI'_pow, hbot, ← Ideal.zero_eq_bot, zero_pow hh_ne]
    exact hb_ne_zero (Ideal.span_singleton_eq_bot.1 (pow_eq_zero_iff hh_ne |>.1 h0))
  have hb_span_ne : Ideal.span ({b_int} : Set (NumberField.RingOfIntegers L')) ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.2 hb_ne_zero
  have hI'_eq : I' = Ideal.span {b_int} := by
    have h_nf : UniqueFactorizationMonoid.normalizedFactors I' =
        UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b_int}) := by
      have h_pow_nf :
          h • UniqueFactorizationMonoid.normalizedFactors I' =
            h • UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b_int}) := by
        rw [← UniqueFactorizationMonoid.normalizedFactors_pow,
          ← UniqueFactorizationMonoid.normalizedFactors_pow, hI'_pow]
      ext q
      have hcnt := congrArg (Multiset.count q) h_pow_nf
      simp only [Multiset.count_nsmul] at hcnt
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hh_ne) hcnt
    rw [← Ideal.prod_normalizedFactors_eq_self hI'_ne,
      ← Ideal.prod_normalizedFactors_eq_self hb_span_ne, h_nf]
  let d' : NumberField.RingOfIntegers L' := inclInt d
  have hd'_ne : (d' : L') ≠ 0 := by
    intro h0
    exact hd_ne (Subtype.ext (incl.injective h0))
  let β : L' := (b_int : L') / (d' : L')
  have hβ_ne : β ≠ 0 := div_ne_zero (by exact_mod_cast hb_ne_zero) hd'_ne
  refine ⟨L', inferInstance, β, hβ_ne, ?_, ?_, ?_⟩
  · intro u hu p _ _
    have ha_mem_I : a_int u hu ∈ I :=
      Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩))
    have ha_mem_span : inclInt (a_int u hu) ∈ Ideal.span {b_int} :=
      hI'_eq ▸ Ideal.mem_map_of_mem inclInt ha_mem_I
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 ha_mem_span
    have hq_eq : u / (β : ℂ) = ((q : L') : ℂ) := by
      have h1 : (inclInt (a_int u hu) : L') = (d' : L') * incl (toL u hu) := by
        change incl (a_int u hu : L) = incl (d : L) * incl (toL u hu)
        rw [← map_mul, ha_int u hu]
      have h2 : (inclInt (a_int u hu) : L') = (b_int : L') * (q : L') := by
        have := congrArg ((↑) : NumberField.RingOfIntegers L' → L') hq
        simpa using this
      have h3 : incl (toL u hu) = β * (q : L') := by
        apply mul_left_cancel₀ hd'_ne
        rw [← h1, h2]
        dsimp only [β]
        field_simp [hd'_ne]
      have h4 := congrArg L'.val h3
      have h_u : L'.val (incl (toL u hu)) = u := rfl
      rw [h_u, map_mul] at h4
      have hβC_ne : (β : ℂ) ≠ 0 := fun h0 ↦ hβ_ne (L'.val.injective (by simpa using h0))
      rw [h4]
      exact mul_div_cancel_left₀ _ hβC_ne
    rw [hq_eq]
    exact New.norm_iota_le_one_of_isIntegral (q.2.map L'.val.toRingHom.toIntAlgHom) p
  · have hb_mem_I' : b_int ∈ I' := hI'_eq ▸ Ideal.subset_span (Set.mem_singleton b_int)
    have hI'_span : I' = Ideal.span ((S_gen.image inclInt : Finset (NumberField.RingOfIntegers L')) :
        Set (NumberField.RingOfIntegers L')) := by
      simp [I', I, Ideal.map_span, Finset.coe_image]
    rw [hI'_span] at hb_mem_I'
    have hb_mem_span : b_int ∈ Submodule.span (NumberField.RingOfIntegers L')
        ((U.attach.image fun x ↦ inclInt (a_int x.1 x.2) :
          Finset (NumberField.RingOfIntegers L')) : Set (NumberField.RingOfIntegers L')) := by
      simpa [S_gen, Finset.image_image] using hb_mem_I'
    rw [Submodule.mem_span_finset] at hb_mem_span
    obtain ⟨g, -, hg_sum⟩ := hb_mem_span
    -- Pull `g` back to `U` by assigning each `u ∈ U` to its image if unique, or sum over fibers.
    let f : ℂ → ℂ := fun u ↦
      if hu : u ∈ U then
        if h_eq : ∀ v (hv : v ∈ U), inclInt (a_int v hv) = inclInt (a_int u hu) → v = u then
          ((g (inclInt (a_int u hu)) : L') : ℂ)
        else 0
      else 0
    have h_inj_a : ∀ (x y : {u // u ∈ U}),
        inclInt (a_int x.1 x.2) = inclInt (a_int y.1 y.2) → x = y := by
      intro x y hxy
      have h1 : (d' : L') * incl (toL x.1 x.2) = (d' : L') * incl (toL y.1 y.2) := by
        have hx : (inclInt (a_int x.1 x.2) : L') = (d' : L') * incl (toL x.1 x.2) := by
          change incl (a_int x.1 x.2 : L) = incl (d : L) * incl (toL x.1 x.2)
          rw [← map_mul, ha_int x.1 x.2]
        have hy : (inclInt (a_int y.1 y.2) : L') = (d' : L') * incl (toL y.1 y.2) := by
          change incl (a_int y.1 y.2 : L) = incl (d : L) * incl (toL y.1 y.2)
          rw [← map_mul, ha_int y.1 y.2]
        rw [← hx, ← hy, hxy]
      have h2 := incl.injective (mul_left_cancel₀ hd'_ne h1)
      exact Subtype.ext (congrArg L.val h2)
    refine ⟨f, fun u hu p _ _ ↦ ?_, ?_⟩
    · have huniq : ∀ v (hv : v ∈ U), inclInt (a_int v hv) = inclInt (a_int u hu) → v = u :=
        fun v hv hvu ↦ congrArg Subtype.val (h_inj_a ⟨v, hv⟩ ⟨u, hu⟩ hvu)
      simp only [f, dite_eq_left hu, dite_eq_left huniq]
      exact New.norm_iota_le_one_of_isIntegral
        ((g (inclInt (a_int u hu))).2.map L'.val.toRingHom.toIntAlgHom) p
    · have h_sum_b : b_int =
          ∑ x ∈ U.attach, g (inclInt (a_int x.1 x.2)) * inclInt (a_int x.1 x.2) := by
        rw [← hg_sum, Finset.sum_image (fun x _ y _ hxy ↦ h_inj_a x y hxy)]
        rfl
      have h_sum_L' : (b_int : L') =
          (d' : L') * ∑ x ∈ U.attach, (g (inclInt (a_int x.1 x.2)) : L') * incl (toL x.1 x.2) := by
        have h1 := congrArg ((↑) : NumberField.RingOfIntegers L' → L') h_sum_b
        simp only [map_sum, map_mul, Finset.mul_sum] at h1 ⊢
        rw [h1]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hx : (inclInt (a_int x.1 x.2) : L') = (d' : L') * incl (toL x.1 x.2) := by
          change incl (a_int x.1 x.2 : L) = incl (d : L) * incl (toL x.1 x.2)
          rw [← map_mul, ha_int x.1 x.2]
        change (g (inclInt (a_int x.1 x.2)) : L') * (inclInt (a_int x.1 x.2) : L') = _
        rw [hx]
        ring
      have h_β_L' : β = ∑ x ∈ U.attach, (g (inclInt (a_int x.1 x.2)) : L') * incl (toL x.1 x.2) := by
        dsimp only [β]
        rw [h_sum_L', mul_div_cancel_left₀ _ hd'_ne]
      have h_β_C := congrArg L'.val h_β_L'
      simp only [map_sum, map_mul] at h_β_C
      change L'.val β = _
      rw [h_β_C, ← Finset.sum_attach U (fun u ↦ f u * u)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have huniq : ∀ v (hv : v ∈ U), inclInt (a_int v hv) = inclInt (a_int x.1 x.2) → v = x.1 :=
        fun v hv hvu ↦ congrArg Subtype.val (h_inj_a ⟨v, hv⟩ x hvu)
      simp only [f, dite_eq_left x.2, dite_eq_left huniq]
      rfl
  · have hd'_mem_span : d' ∈ Ideal.span {b_int} := hI'_eq ▸ Ideal.mem_map_of_mem inclInt hd_mem_I
    obtain ⟨q₁, hq₁⟩ := Ideal.mem_span_singleton.1 hd'_mem_span
    have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ by
      have : (d' : L') = 0 := by rw [hq₁, h0, mul_zero]; rfl
      exact hd'_ne this
    have hβ_inv : β⁻¹ = (q₁ : L') := by
      have h1 : (d' : L') = (b_int : L') * (q₁ : L') := by
        have := congrArg ((↑) : NumberField.RingOfIntegers L' → L') hq₁
        simpa using this
      dsimp only [β]
      rw [inv_div, h1, mul_div_cancel_left₀ _ (by exact_mod_cast hb_ne_zero)]
    have h_norm_ne : Algebra.norm ℤ q₁ ≠ 0 := by
      intro h0
      have hq0 : Algebra.norm ℚ (q₁ : L') = 0 := by
        rw [← Algebra.coe_norm_int q₁, h0, Int.cast_zero]
      exact hq₁_ne (NumberField.RingOfIntegers.ext (Algebra.norm_eq_zero_iff.1 hq0))
    have h_abs_ge_one : (1 : ℝ) ≤ |(Algebra.norm ℤ q₁ : ℝ)| := by
      have h_int : (1 : ℤ) ≤ |Algebra.norm ℤ q₁| := Int.one_le_abs h_norm_ne
      exact_mod_cast h_int
    have h_prod_inv : ∏ η : L' →ₐ[ℚ] ℂ, ‖η β⁻¹‖ = |(Algebra.norm ℤ q₁ : ℝ)| := by
      have h1 := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ β⁻¹)
      rw [norm_prod] at h1
      have h_coe : Algebra.norm ℚ β⁻¹ = (Algebra.norm ℤ q₁ : ℚ) := by
        rw [hβ_inv]
        exact (Algebra.coe_norm_int q₁).symm
      rw [← h1, h_coe]
      simp
    have h_prod_le : ∏ η : L' →ₐ[ℚ] ℂ, ‖η β‖ ≤ 1 := by
      have h_inv_eq : (∏ η : L' →ₐ[ℚ] ℂ, ‖η β‖)⁻¹ = ∏ η : L' →ₐ[ℚ] ℂ, ‖η β⁻¹‖ := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun η _ ↦ by rw [map_inv₀, norm_inv]
      have h_pos : 0 < ∏ η : L' →ₐ[ℚ] ℂ, ‖η β‖ :=
        Finset.prod_pos fun η _ ↦ norm_pos_iff.2 ((map_ne_zero η).2 hβ_ne)
      rw [← inv_le_inv₀ one_pos h_pos, inv_one, h_inv_eq, h_prod_inv]
      exact h_abs_ge_one
    rw [← Real.log_prod (fun η _ ↦ norm_ne_zero_iff.2 ((map_ne_zero η).2 hβ_ne))]
    exact Real.log_nonpos (Finset.prod_nonneg fun η _ ↦ norm_nonneg _) h_prod_le

namespace New

/-!
## Roots of unity as limits of integers of `K`

Proof idea: lift the residue of `ζ` to an integer `a` of `K` and take the powers `a ^ q_p ^ n`.
-/

section TeichmullerLimits

open NumberField Complex IsLocalRing PadicInt QuadField AddChar ComplexConjugate
variable {p : ℕ} [hp : Fact p.Prime]

/-- The residue field of the valuation ring of `ℂ_[p]` has characteristic `p`, since `‖p‖ < 1`. -/
instance : CharP (ResidueField (valRingCp p)) p := by
  refine (CharP.charP_iff_prime_eq_zero hp.out).2 (residue_eq_iff_valuation_sub_lt_one.2 ?_)
  change ‖(p : valRingCp p).val - 0‖₊ < 1
  simpa [← NNReal.coe_lt_coe] using norm_p_lt_one

/-- If `‖u - 1‖ < 1` in `ℂ_p` and `p ∣ q`, then `u ^ q ^ n` tends to `1` as `n → ∞`. -/
lemma tendsto_pow_pow_of_norm_sub_one_lt {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) {q : ℕ} (hq : p ∣ q) :
    Filter.Tendsto (fun n : ℕ ↦ u ^ q ^ n) Filter.atTop (nhds 1) := by
  -- `k ↦ u ^ k` extends to a continuous character `κ` of `ℤ_p`, the one attached to `u - 1`,
  -- and `q ^ n → 0` in `ℤ_p`. The correspondence needs a bounded action of `ℤ_p` on `ℂ_p`.
  let alg : Algebra ℤ_[p] ℂ_[p] := .compHom _ Coe.ringHom
  let _ : SMul ℤ_[p] ℂ_[p] := alg.toSMul
  have : IsBoundedSMul ℤ_[p] ℂ_[p] :=
    ⟨fun a ↦ dist_smul_pair a.val, fun a b ↦ dist_pair_smul a.val b.val⟩
  let κ : {κ : AddChar ℤ_[p] ℂ_[p] // Continuous κ} :=
    (continuousAddCharEquiv_of_norm_mul p ℂ_[p]).symm ⟨u - 1, hu⟩
  have hκ (k : ℕ) : κ.val k = u ^ k := by simpa [κ] using κ.val.map_nsmul_eq_pow k 1
  -- by continuity, `κ (q ^ n) → κ 0 = 1`, as `q ^ n → 0`
  simpa [Function.comp_def, ← hκ] using (κ.prop.tendsto 0).comp
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_natCast_lt_one_iff.mpr hq))

/-- If `x` and `y` in the valuation ring of `ℂ_p` have the same residue, `‖y‖ = 1`, `p ∣ q` and
`y ^ q ^ n = y` for all `n`, then `x ^ q ^ n` tends to `y`. -/
lemma tendsto_pow_pow_of_residue_eq {q : ℕ} (hq : p ∣ q) {x y : valRingCp p}
    (hxy : residue (valRingCp p) x = residue (valRingCp p) y) (hy : ‖y.val‖ = 1)
    (hy_fixed : ∀ n : ℕ, y.val ^ q ^ n = y.val) :
    Filter.Tendsto (fun n : ℕ ↦ x.val ^ q ^ n) Filter.atTop (nhds y.val) := by
  have hy_ne : y.val ≠ 0 := norm_pos_iff.1 (one_pos.trans_eq hy.symm)
  have h_sub : ‖x.val - y.val‖ < 1 := residue_eq_iff_valuation_sub_lt_one.1 hxy
  have h_div : ‖x.val / y.val - 1‖ < 1 := by simpa [div_sub_one hy_ne, hy] using h_sub
  simpa [div_pow, hy_fixed, hy_ne] using
    (tendsto_pow_pow_of_norm_sub_one_lt h_div hq).mul_const y.val

variable (d : ℕ) [PrimeSevenModEight d]

lemma I_mul_sqrt_mem_quadInt : I * √d ∈ quadInt d := ⟨sqrtNegDInt d, by simp [two_mul]⟩

/-- Let `p` be a prime, `d` a prime congruent to 7 modulo 8, and let `φ` map the integers of
`K = ℚ(√-d)` to a field of characteristic `p`. An element `z` with `z ^ q_p = z`, where
`q_p = primeNorm d p` is `p ^ 2` if the Legendre symbol `chiK d p = (p/d)` is `-1` and `p`
otherwise, is the image of an integer whose conjugate has the image `z ^ p`. -/
lemma QuadField.exists_map_eq_and_map_star_eq_pow {k : Type*} [Field k] [CharP k p]
    (φ : 𝓞 (QuadField d) →+* k) (z : k) (hz_pow : z ^ primeNorm d p = z) :
    ∃ a : 𝓞 (QuadField d), φ a = z ∧ φ (star a) = z ^ p := by
  -- The fixed points of Frobenius lie in the prime field, so they are images of integers.
  have prime_field (x : k) (hx : frobenius k p x = x) : ∃ n : ℤ, n = x :=
    (mem_bot_iff_intCast p k).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2 hx)
  rw [← frobenius_def]
  obtain h_not_inert | h_inert := em' (chiK d p = -1)
  · -- `q_p = p`: Frobenius fixes `z`, so a rational integer will do.
    obtain ⟨n, rfl⟩ := prime_field z (by simpa [h_not_inert, frobenius_def] using hz_pow)
    exact ⟨n, by simp⟩
  -- `q_p = p²`: Frobenius applied twice fixes `z`, and it acts as conjugation on `e = φ betaK`,
  -- where `betaK = (1 + √-d) / 2`. We write `z = m + n e` with `m`, `n` fixed by Frobenius and take
  -- `a = m + n betaK`.
  have hp_ne_two : p ≠ 2 := fun h_two ↦ by simp [h_two, chiK_two] at h_inert
  have hz : frobenius k p (frobenius k p z) = z := by
    simpa [h_inert, frobenius_def, sq, pow_mul] using hz_pow
  have he : frobenius k p (φ (betaK d)) = 1 - φ (betaK d) := by
    rw [frobenius_def, ← pow_one p, eq_comm, eq_map_betaK_pow_iff hp_ne_two, h_inert,
      show φ (sqrtNegDInt d) = 2 * φ (betaK d) - 1 by simp [map_ofNat]]
    ring
  -- `2 e - 1`, a square root of `-d`, has the `(p - 1)`-st power `-1`, so it is not `0`.
  have hδ_ne : 2 * φ (betaK d) - 1 ≠ 0 := fun h_zero ↦ by
    simpa [h_inert, h_zero, map_ofNat, Nat.sub_ne_zero_of_lt hp.out.one_lt]
      using chiK_eq_pow_of_sq_eq_neg hp_ne_two (map_sqrtNegDInt_sq φ)
  -- Frobenius negates both `z - z ^ p` and `2 e - 1`, so it fixes their quotient `n`.
  have hδ_frob : frobenius k p (2 * φ (betaK d) - 1) = -(2 * φ (betaK d) - 1) := by
    rw [map_sub, map_mul, map_one, he, map_ofNat]
    ring
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = (z - frobenius k p z) / (2 * φ (betaK d) - 1) :=
    prime_field _ (by rw [map_div₀, map_sub, hz, hδ_frob, div_neg, ← neg_div, neg_sub])
  rw [eq_div_iff hδ_ne] at hn
  -- Frobenius sends `z - n e` to `z ^ p - n (1 - e)`, and `z - z ^ p = n (2 e - 1)`.
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = z - n * φ (betaK d) := prime_field _ <| by
    rw [map_sub, map_mul, map_intCast, he]
    linear_combination hn
  -- Frobenius sends `z` to `z - n (2 e - 1)`, which is `m + n (1 - e)`, the image of `star a`.
  have h_frob_z : frobenius k p z = m + n * (1 - φ (betaK d)) := by linear_combination hn - hm
  exact ⟨m + n * betaK d, by simp [hm], by simp [h_frob_z, star_add, star_mul']⟩

variable [PadicPlace p]

omit [PrimeSevenModEight d] in
lemma map_I_mul_sqrt_sq : ιₚ (I * √d) ^ 2 = -d := by
  simpa using congrArg (fun w : QuadField d ↦ ιₚ (w : ℂ)) (sqrtNegD_sq d)

/-- The closure in `ℂ_p²` of the set of images under `ιₚ` of the pairs `(α, α ᾱ)`, with `α` an
integer of `K = ℚ(√-d)`. -/
noncomputable def normPairClosure : Set (ℂ_[p] × ℂ_[p]) := closure {(ιₚ a, ιₚ (a * conj a)) | a ∈ quadInt d}

/-- If `ζ` is an element of `ℂ_p` of norm `1` with `ζ ^ q_p = ζ`, where `q_p = primeNorm d p`
(`p ^ 2` if `chiK d p = -1`, else `p`), then `(ζ, ζ ^ (p + 1))` lies in `normPairClosure d`: it is a
limit of images under `ιₚ` of pairs `(α, α ᾱ)` with `α` an integer of `K = ℚ(√-d)`. -/
lemma mem_normPairClosure_of_pow_eq {ζ : ℂ_[p]} (hζ_norm : ‖ζ‖ = 1)
    (hζ_pow : ζ ^ primeNorm d p = ζ) : (ζ, ζ ^ (p + 1)) ∈ normPairClosure d := by
  -- Lift the residue of `ζ` to an integer `a` of `K` whose conjugate lifts that of `ζ ^ p`.
  -- With `q = q_p`, the powers `a ^ q ^ n` tend to `ζ` and their conjugates to `ζ ^ p`.
  let φ : 𝓞 (QuadField d) →+* valRingCp p :=
    ((ιₚ.domRestrict (QuadField d)).comp (algebraMap _ _)).codRestrict (valRingCp p)
      (norm_ringOfIntegers_le (ιₚ.domRestrict (QuadField d)))
  let z : valRingCp p := ⟨ζ, hζ_norm.le⟩
  obtain ⟨a, ha, ha_star⟩ : ∃ a : 𝓞 (QuadField d),
      residue (valRingCp p) (φ a) = residue (valRingCp p) z ∧
      residue (valRingCp p) (φ (star a)) = residue (valRingCp p) z ^ p :=
    exists_map_eq_and_map_star_eq_pow d ((residue (valRingCp p)).comp φ) _
      (by rw [← map_pow]; exact congrArg _ (Subtype.ext hζ_pow))
  set q : ℕ := primeNorm d p
  have hq : p ∣ q := by simp [q, apply_ite]
  have hζ_fixed (n : ℕ) : ζ ^ q ^ n = ζ := by
    simpa using Function.iterate_fixed (f := fun w : ℂ_[p] ↦ w ^ q) hζ_pow n
  have lim_a : Filter.Tendsto (fun n : ℕ ↦ (φ a).val ^ q ^ n) Filter.atTop (nhds ζ) :=
    tendsto_pow_pow_of_residue_eq hq ha hζ_norm hζ_fixed
  have lim_star : Filter.Tendsto (fun n : ℕ ↦ (φ (star a)).val ^ q ^ n) .atTop (nhds (ζ ^ p)) :=
    tendsto_pow_pow_of_residue_eq (y := z ^ p) hq ha_star (by simp [z, hζ_norm])
      (by simp [z, pow_right_comm _ p, hζ_fixed])
  -- The approximating integers are `b n = a ^ q ^ n`.
  let b : ℕ → ℂ := fun n ↦ ((a ^ q ^ n : 𝓞 (QuadField d)) : QuadField d)
  refine mem_closure_iff_seq_limit.2
    ⟨fun n ↦ (ιₚ (b n), ιₚ (b n * conj (b n))), fun n ↦ ⟨b n, ⟨a ^ q ^ n, rfl⟩, rfl⟩, ?_⟩
  simpa [b, φ, RingHom.codRestrict, pow_succ'] using lim_a.prodMk_nhds (lim_a.mul lim_star)

end TeichmullerLimits

/-!
## The normalised ℓ-adic valuation and normalised lengths

We have v(x) = −log_ℓ |x| for |x| ≤ 1, with v(ℓ) = 1 and v(0) = ∞, and v(x) = 0 for |x| ≥ 1.
By this truncation, v is in general only subadditive on products (`New.ellVal_mul_le`). Each O is an
instance of `New.PadicIntegerRing`; in particular O/x is finite for x ≠ 0.
-/

section Valuation

open IsDiscreteValuationRing Real ENNReal NeZero

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ} {x y : PadicAlgCl ℓ} {c : NNReal}

/-! ### The valuation on ℚ̄_ℓ -/

/-- For `x`, `y` in ℚ̄_ℓ with `‖y‖ ≤ 1` and a real `c ≥ 0`, the inequality v(x) ≤ c + v(y) means
`ℓ ^ (-c) * ‖y‖ ≤ ‖x‖`, where v = `ellVal` is the normalised valuation. -/
lemma ellVal_le_add_iff (hy : ‖y‖ ≤ 1) :
    ellVal x ≤ c + ellVal y ↔ ℓ ^ (-c.toReal) * ‖y‖ ≤ ‖x‖ := by
  have hℓ : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  -- the cases `y = 0` and `x = 0` are immediate
  obtain rfl | hy_ne := eq_or_ne y 0
  · simp [ellVal]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy_ne
  obtain rfl | hx_ne := eq_or_ne x 0
  · simpa [ellVal, hy_ne] using (by positivity : 0 < (ℓ : ℝ) ^ (-c.toReal) * ‖y‖)
  -- away from `0`, take logarithms in base `ℓ`
  have hy_log : 0 ≤ -logb ℓ ‖y‖ := neg_nonneg.2 (logb_nonpos hℓ hy_pos.le hy)
  have h_val : ellVal x ≤ c + ellVal y ↔ -logb ℓ ‖x‖ ≤ c.toReal + -logb ℓ ‖y‖ := by
    simp [ellVal, hx_ne, hy_ne, ofReal_le_iff_le_toReal, toReal_add, toReal_ofReal hy_log]
  rw [h_val, ← le_div_iff₀ hy_pos, ← le_logb_iff_rpow_le hℓ (by positivity),
    logb_div (by simpa) hy_pos.ne']
  grind

/-- For `c ≥ 0`, the inequality v(x) ≤ c means `ℓ ^ (-c) ≤ ‖x‖`, where v = `ellVal`. -/
lemma ellVal_le_iff : ellVal x ≤ c ↔ ℓ ^ (-c.toReal) ≤ ‖x‖ := by
  simpa [ellVal] using ellVal_le_add_iff norm_one.le

/-- For `x`, `y` in `intQpBar ℓ`, the valuation ring of ℚ̄_ℓ, `x` divides `y` exactly if
v(x) ≤ v(y), where v = `ellVal` is the normalised valuation. -/
lemma Selmer.dvd_iff_ellVal_le {x y : intQpBar ℓ} : x ∣ y ↔ ellVal x.val ≤ ellVal y.val :=
  calc x ∣ y ↔ ‖y.val‖ ≤ ‖x.val‖ := (Valuation.integer.integers _).dvd_iff_le
    _ ↔ _ := by simpa using (ellVal_le_add_iff (x := x.val) (c := 0) y.prop).symm

/-- The valuation v = `ellVal` is antitone in the norm: if `‖y‖ ≤ ‖x‖`, then v(x) ≤ v(y). -/
lemma ellVal_le_ellVal (h_le : ‖y‖ ≤ ‖x‖) : ellVal x ≤ ellVal y := by
  obtain rfl | hy_ne := eq_or_ne y 0
  · simp [ellVal]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy_ne
  rw [ellVal, ellVal, ite_eq_right (hy_pos.trans_le h_le).ne', ite_eq_right hy_pos.ne']
  gcongr
  exact mod_cast (Fact.out : ℓ.Prime).one_lt

/-- The normalised valuation v = `ellVal` on ℚ̄_ℓ (v(x) is the positive part of −log_ℓ ‖x‖, and v(0)
= ∞) is subadditive on products: v(xy) ≤ v(x) + v(y). -/
lemma ellVal_mul_le : ellVal (x * y) ≤ ellVal x + ellVal y := by
  -- if a factor is `0`, the right side is `∞`
  obtain hx | hx := eq_or_ne ‖x‖ 0
  · simp [ellVal, hx]
  obtain hy | hy := eq_or_ne ‖y‖ 0
  · simp [ellVal, hy]
  -- for nonzero arguments this is subadditivity of the positive part, applied to logarithms
  rw [ellVal, ellVal, ellVal, norm_mul, ite_eq_right hx, ite_eq_right hy,
    ite_eq_right (mul_ne_zero hx hy), logb_mul hx hy, neg_add]
  exact ofReal_add_le

@[simp]
lemma ellVal_pow (k : ℕ) : ellVal (x ^ k) = k * ellVal x := by
  obtain rfl | hk := eq_or_ne k 0
  · simp [ellVal]
  obtain rfl | hx_ne := eq_or_ne x 0
  · simp [ellVal, hk]
  · simp [← mul_neg, ellVal, logb_pow, hx_ne]

/-- The normalised valuation of a nonzero natural number `n` in ℚ̄_ℓ is its ℓ-adic valuation. -/
lemma ellVal_natCast {n : ℕ} (hn : n ≠ 0) : ellVal (ℓ := ℓ) n = padicValNat ℓ n := by
  have h_norm : ‖(n : PadicAlgCl ℓ)‖ = ‖(n : ℚ_[ℓ])‖ := mod_cast PadicAlgCl.norm_extends ℓ n
  simp [hn, h_norm, Padic.norm_eq_zpow_neg_valuation, ellVal, logb_pow, Fact.out, NeZero.ne,
    Nat.padicValNat_def]

@[simp]
lemma ellVal_ell : ellVal (ℓ : PadicAlgCl ℓ) = 1 := by
  simp [norm_p_eq_inv, ellVal, NeZero.ne, Fact.out]

namespace CoeffRing

/-! ### Coefficient rings: units, lengths, roots of unity and finite quotients -/

lemma isUnit_iff_norm_eq_one (x : ↑O) : IsUnit x ↔ ‖x.val‖ = 1 := by
  simp [isUnit_iff_dvd_one, dvd_iff_norm_le, le_antisymm_iff]

variable (O) in
/-- A chosen uniformiser of the discrete valuation ring `O`. -/
protected noncomputable def uniformizer : ↑O := (exists_irreducible O).choose

variable (O) in
lemma irreducible_uniformizer : Irreducible O.uniformizer := (exists_irreducible O).choose_spec

/-- Normalised length: the additive map sending n to n·v(ϖ) and ∞ to ∞, where ϖ is the chosen
uniformiser `O.uniformizer` and v(ℓ) = 1. The value does not depend on the choice of ϖ
(`normLength_natCast_of_irreducible`). -/
noncomputable def normLength : ℕ∞ →+ ℝ≥0∞ :=
  AddMonoidHom.ENatMap
    { toFun n := n * (-logb ℓ ‖O.uniformizer.val‖).toNNReal
      map_zero' := by simp
      map_add' := by simp [add_mul] }

lemma normLength_top : O.normLength ⊤ = ∞ := rfl

/-- The normalised length of `n` is `-n log_ℓ ‖ϖ‖`, with `ϖ` the chosen uniformiser of `O`. -/
lemma normLength_natCast (n : ℕ) :
    O.normLength n = n * ENNReal.ofReal (-logb ℓ ‖O.uniformizer.val‖) := rfl

/-- Let `O` be a coefficient ring, the ring of integers of a finite Galois extension of ℚ_ℓ inside
ℚ̄_ℓ, with chosen uniformiser ϖ. For x ∈ O, let `addVal O x` be the number of factors of ϖ in x, and
let the normalised length `normLength` send n to n·v(ϖ) (and ∞ to ∞). Then the normalised length of
`addVal O x` equals v(x), where v = `ellVal` equals −log_ℓ|·| on elements of ℚ̄_ℓ of norm ≤ 1,
normalised by v(ℓ) = 1. -/
@[simp]
lemma normLength_addVal (x : ↑O) : O.normLength (addVal O x) = ellVal x.val := by
  have hϖ : Irreducible O.uniformizer := O.irreducible_uniformizer
  obtain rfl | hx := eq_or_ne x 0
  · simp [ellVal, normLength_top]
  -- `x = u * ϖ ^ n` with `‖u‖ = 1`, and both sides are `n` times the valuation of `ϖ`
  obtain ⟨n, u, rfl⟩ := eq_unit_mul_pow_irreducible hx hϖ
  have hu_norm : ‖(u : ↑O).val‖ = 1 := (isUnit_iff_norm_eq_one _).1 u.isUnit
  have h_ellVal : ellVal (u * O.uniformizer ^ n : ↑O).val =
      n * ENNReal.ofReal (-logb ℓ ‖O.uniformizer.val‖) := by
    simp [← mul_neg, hϖ.ne_zero, hu_norm, ellVal, logb_pow]
  rw [addVal_def' u hϖ n, h_ellVal, normLength_natCast]

/-- The normalised length of `n` is `n v(ϖ)` for every uniformiser `ϖ` of `O`, where v = `ellVal`
is the normalised valuation on ℚ̄_ℓ. -/
lemma normLength_natCast_of_irreducible {ϖ : ↑O} (hϖ : Irreducible ϖ) (n : ℕ) :
    O.normLength n = n * ellVal ϖ.val := by
  rw [← hϖ.addVal_pow n, normLength_addVal, SubmonoidClass.coe_pow, ellVal_pow]

@[simp]
lemma normLength_natCast_mul (k : ℕ) (g : ℕ∞) : O.normLength (k * g) = k * O.normLength g := by
  simp [← nsmul_eq_mul]

@[gcongr]
lemma normLength_mono : Monotone O.normLength := fun a b hab ↦ by
  obtain ⟨c, rfl⟩ := le_iff_exists_add.1 hab
  simp

/-- For `k ≠ 0`, all coefficient rings `O` (rings of integers of finite Galois extensions of ℚ_ℓ
inside ℚ̄_ℓ) that are sufficiently large with respect to inclusion contain a primitive `k`-th root
of unity. -/
lemma eventually_exists_isPrimitiveRoot (k : ℕ) [NeZero k] :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∃ ζ : ↑O, IsPrimitiveRoot ζ k := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl ℓ) k
  -- a root of unity has norm `1`, so it lies in all large enough `O`
  filter_upwards [eventually_mem (hζ.isOfFinOrder (NeZero.ne k)).norm_eq_one.le] with O hO
  exact ⟨⟨ζ, hO⟩, .coe_submonoidClass_iff.1 hζ⟩

/-- A coefficient ring is an ℓ-adic integer ring; its quotients by nonzero ideals are finite, as
these ideals are open and the ring is compact. -/
noncomputable instance : PadicIntegerRing O ℓ where
  finiteQuotient hI := AddSubgroup.quotient_finite_of_isOpen _ (isOpen_iff.mpr hI)

end CoeffRing

end Valuation

end New
