import New.Reduction.Lattices.TwistedLattice

/-!
# Model-field sufficient source construction and global-lattice index consumer

Formalisation of Section 2 of the independent audit of the global determinant consumer
(`GoldbachResearch` PR `#1401`, `tools/crux/codex5/global-volume-consumer-audit.md`, roadmap §10.10),
complementing `TwistedLattice.avgOverPrimesAbove_div_ramificationIdx` and
`TwistedLattice.indexLe_of_modelField_extension` with zero duplication.

## Main definitions and results

1. **Multi-prime global sufficient source over a fixed model field `K₀` without principal-ideal
   assumption** (`ModelField.localSufficientSource`, `ModelField.globalSufficientSource`,
   `ModelField.exists_clearingExponent_of_fg`, `ModelField.ann_smul_le_globalSufficientSource`,
   `ModelField.mem_localSufficientSource_iff_dvd`):
   for any finite set of primes `U`, a finitely generated `𝓞 K₀`-lattice `M` inside a
   `K₀`-vector space `V₀`, and at each prime `w ∣ l` (`l ∈ U`) a finite stack of linear maps
   `A_w : V₀ →ₗ[K₀] (Fin (r w) → K₀)`, intersecting `M` with the local preimages
   `{x ∈ M | ∀ j, A_w x j ∈ O_w}` over all `l ∈ U` and `w ∈ finPlacesAbove K₀ l` yields a unique
   global lattice `S ≤ M` containing `(D_ann : 𝓞 K₀) • M` (`D_ann = ∏ l ∈ U, l ^ sup b ≠ 0`),
   requiring no principal generator for any global ideal.
2. **Multi-prime CRT primary decomposition, quotient cardinality, and relative-ramification tower
   invariance** (`ModelField.normalizedLength`, `ModelField.log_prod_q_pow_div_finrank_eq`,
   `ModelField.placesOfNat`, `ModelField.expOfNat`, `ModelField.primaryPart`,
   `ModelField.card_quotient_eq_prod_q_pow_length`, `ModelField.log_card_quotient_div_finrank_eq`,
   `ModelField.normalizedLength_baseChange_eq`, `ModelField.log_pow_finrank_div_finrank_eq`):
   for any nonzero `D_ann : ℕ` and any finite-length `𝓞 K₀`-module `Q` annihilated by
   `(D_ann : 𝓞 K₀)`,
   `log (#Q) / [K₀ : ℚ] = ∑_{l ∈ D_ann.primeFactors} avgOverPrimesAbove K₀ l λ · log l`
   where `λ_w = ℓ_w / e_w`, and scaling `ℓ_v = e(v/w) * ℓ_w` in any finite extension `L / K₀`
   preserves `λ_v = λ_w` and the normalized index identically.
3. **Orientation-profile charge and its exact independent-sign mean**
   (`ModelField.orientationCharge`, `ModelField.avg_orientationCharge`):
   `mean C_Ω = B_N - s D_N / 2 + (h + 1/2) (|A| a / k_*) - h f / 2`.
4. **End-to-end multi-prime global-lattice `TwistedLattice.IndexLe` consumer with unrounded
   uniformiser norms** (`ModelField.indexLe_of_sufficientSource`,
   `ModelField.indexLe_of_sufficientSource_translates`,
   `ModelField.indexLe_of_globalSufficientSource_translates`):
   connects any global `𝓞 K₀`-lattice `S ≤ M` containing `(D_ann : 𝓞 K₀) • M` (`D_ann ≠ 0`,
   combining exceptional primes `p < x₁` and terminal prime `N` simultaneously, with no separate
   off-support hypothesis needed) directly to `TwistedLattice.IndexLe` via `Localization.AtPrime`,
   `ColengthDvd.of_relLength_le`, and `ColengthDvd.span_extend`, with exact unrounded exponents
   `λ_w = ℓ_w / e_w` (zero ceiling loss).
-/

noncomputable section

namespace New.ModelField

open Finset Module Real Submodule NumberField Ideal IsDedekindDomain
open scoped Pointwise

/-! ### 1. Global sufficient source over a fixed model field `K₀` -/

section GlobalLattice

variable {K₀ : Type} [Field K₀] [NumberField K₀] {V₀ : Type*} [AddCommGroup V₀] [Module K₀ V₀]
  [Module (𝓞 K₀) V₀] [IsScalarTower (𝓞 K₀) K₀ V₀]

private lemma ringOfIntegers_mem_valuationSubring (w : FinPlace K₀) (a : 𝓞 K₀) :
    (a : K₀) ∈ (w.valuation K₀).valuationSubring := by
  change w.valuation K₀ (algebraMap (𝓞 K₀) K₀ a) ≤ 1
  exact w.valuation_le_one a

/-- Local sufficient source at a finite place `w` of the model field `K₀` (PR `#1401`
`global-volume-consumer-audit.md` §2): the `𝓞 K₀`-submodule of `x ∈ M` whose coordinate image
`A_w x` lies in the local valuation ring `O_w^{r_w}`. -/
def localSufficientSource (w : FinPlace K₀) {r : ℕ} (A_w : V₀ →ₗ[K₀] Fin r → K₀)
    (M : Submodule (𝓞 K₀) V₀) : Submodule (𝓞 K₀) V₀ where
  carrier := {x : V₀ | x ∈ M ∧ ∀ j : Fin r, A_w x j ∈ (w.valuation K₀).valuationSubring}
  zero_mem' := ⟨M.zero_mem, fun j ↦ by simp⟩
  add_mem' := fun {x y} hx hy ↦ ⟨M.add_mem hx.1 hy.1, fun j ↦ by
    simpa using add_mem (hx.2 j) (hy.2 j)⟩
  smul_mem' := fun a {x} hx ↦ ⟨M.smul_mem a hx.1, fun j ↦ by
    have h_smul : A_w (a • x) j = (a : K₀) * A_w x j := by
      rw [← algebraMap_smul K₀ a x, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [h_smul]
    exact mul_mem (ringOfIntegers_mem_valuationSubring w a) (hx.2 j)⟩

lemma mem_localSufficientSource {w : FinPlace K₀} {r : ℕ} {A_w : V₀ →ₗ[K₀] Fin r → K₀}
    {M : Submodule (𝓞 K₀) V₀} {x : V₀} :
    x ∈ localSufficientSource w A_w M ↔
      x ∈ M ∧ ∀ j : Fin r, A_w x j ∈ (w.valuation K₀).valuationSubring :=
  Iff.rfl

/-- **Multi-prime global sufficient source over the model field `K₀` (PR `#1401` §2 lines 72–76):**
for any finite set of primes `U` (e.g. exceptional primes `p < x₁` together with the terminal
prime `N`), the unique global lattice `S ≤ M` obtained by intersecting `M` with the local
preimages `localSufficientSource w (A w) M` over all `l ∈ U` and `w ∈ finPlacesAbove K₀ l` (using
no principal generator for any global ideal). -/
def globalSufficientSource (U : Finset ℕ) {r : FinPlace K₀ → ℕ}
    (A : ∀ w : FinPlace K₀, V₀ →ₗ[K₀] Fin (r w) → K₀)
    (M : Submodule (𝓞 K₀) V₀) : Submodule (𝓞 K₀) V₀ :=
  M ⊓ ⨅ l ∈ U, ⨅ w ∈ finPlacesAbove K₀ l, localSufficientSource w (A w) M

lemma globalSufficientSource_le (U : Finset ℕ) {r : FinPlace K₀ → ℕ}
    (A : ∀ w : FinPlace K₀, V₀ →ₗ[K₀] Fin (r w) → K₀) (M : Submodule (𝓞 K₀) V₀) :
    globalSufficientSource U A M ≤ M :=
  inf_le_left

/-- For every finite set of primes `U`, finitely generated `𝓞 K₀`-lattice `M`, and finite stacks
`A_w` at `w ∣ l` (`l ∈ U`), there exist clearing exponents `b w : ℕ` making `l ^ b w * A_w x`
`w`-integral for all `x ∈ M` (PR `#1401` §2 lines 64–73). -/
lemma exists_clearingExponent_of_fg {U : Finset ℕ} (hU : ∀ l ∈ U, l.Prime) {r : FinPlace K₀ → ℕ}
    (A : ∀ w : FinPlace K₀, V₀ →ₗ[K₀] Fin (r w) → K₀) {M : Submodule (𝓞 K₀) V₀} (hM : M.FG) :
    ∃ b : FinPlace K₀ → ℕ, ∀ l ∈ U, ∀ w ∈ finPlacesAbove K₀ l, ∀ x ∈ M, ∀ j : Fin (r w),
      (l : K₀) ^ b w * A w x j ∈ (w.valuation K₀).valuationSubring := by
  classical
  obtain ⟨m, Φ, hΦ⟩ := fg_iff_exists_fin_generating_family.1 hM
  have h_one (l : ℕ) (hl : l.Prime) (w : FinPlace K₀) (hw : w ∈ finPlacesAbove K₀ l) (c : K₀) :
      ∃ k : ℕ, (l : K₀) ^ k * c ∈ (w.valuation K₀).valuationSubring := by
    have : Fact l.Prime := ⟨hl⟩
    have hl_mem : (l : 𝓞 K₀) ∈ w.asIdeal := (mem_finPlacesAbove_iff hl).1 hw
    have hl_ne : (l : 𝓞 K₀) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
    have hl_val : w.valuation K₀ (l : K₀) ≤ WithZero.exp (-1 : ℤ) := by
      change w.valuation K₀ (algebraMap (𝓞 K₀) K₀ (l : 𝓞 K₀)) ≤ WithZero.exp (-1 : ℤ)
      rw [HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity w hl_ne]
      have h_pos : 1 ≤ multiplicity w.asIdeal (Ideal.span {(l : 𝓞 K₀)}) := by
        rw [← ramificationIdx_eq_multiplicity_natCast hl_mem]
        exact w.asIdeal.ramificationIdx_pos ℤ
      exact WithZero.exp_le_exp.2 (by omega)
    rcases eq_or_ne (w.valuation K₀ c) 0 with hc0 | hc_ne
    · refine ⟨0, ?_⟩
      change w.valuation K₀ ((l : K₀) ^ 0 * c) ≤ 1
      simp [hc0]
    · obtain ⟨z₀, hz₀⟩ := WithZero.ne_zero_iff_exists.1 hc_ne
      set z : ℤ := Multiplicative.toAdd z₀
      have hz : WithZero.exp z = w.valuation K₀ c := hz₀
      refine ⟨z.natAbs, ?_⟩
      change w.valuation K₀ ((l : K₀) ^ z.natAbs * c) ≤ 1
      rw [map_mul, map_pow, ← hz]
      calc w.valuation K₀ (l : K₀) ^ z.natAbs * WithZero.exp z
          ≤ WithZero.exp (-1 : ℤ) ^ z.natAbs * WithZero.exp z :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left' hl_val _) bot_le
        _ = WithZero.exp (-(z.natAbs : ℤ) + z) := by
            rw [← WithZero.exp_nsmul, ← WithZero.exp_add]; simp
        _ ≤ WithZero.exp (0 : ℤ) := WithZero.exp_le_exp.2 (by omega)
        _ = 1 := rfl
  have h_each (w : FinPlace K₀) :
      ∃ k : ℕ, ∀ l ∈ U, w ∈ finPlacesAbove K₀ l → ∀ i : Fin m, ∀ j : Fin (r w),
        (l : K₀) ^ k * A w (Φ i) j ∈ (w.valuation K₀).valuationSubring := by
    by_cases h_ex : ∃ l ∈ U, w ∈ finPlacesAbove K₀ l
    · obtain ⟨l₀, hl₀U, hw₀⟩ := h_ex
      have hl₀ : l₀.Prime := hU l₀ hl₀U
      choose k hk using fun (p : Fin m × Fin (r w)) ↦ h_one l₀ hl₀ w hw₀ (A w (Φ p.1) p.2)
      refine ⟨Finset.univ.sup k, fun l hlU hw i j ↦ ?_⟩
      have hl_eq : l = l₀ :=
        (absNorm_comap_of_mem_finPlacesAbove (hU l hlU) hw).symm.trans
          (absNorm_comap_of_mem_finPlacesAbove hl₀ hw₀)
      subst hl_eq
      have hle : k (i, j) ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ (i, j))
      have hpow : (l : K₀) ^ Finset.univ.sup k * A w (Φ i) j =
          (((l : 𝓞 K₀) ^ (Finset.univ.sup k - k (i, j)) : 𝓞 K₀) : K₀) *
            ((l : K₀) ^ k (i, j) * A w (Φ i) j) := by
        rw [← mul_assoc]
        congr 1
        simp only [map_pow, map_natCast, ← pow_add, Nat.sub_add_cancel hle]
      rw [hpow]
      exact mul_mem
        (ringOfIntegers_mem_valuationSubring w ((l : 𝓞 K₀) ^ (Finset.univ.sup k - k (i, j))))
        (hk (i, j))
    · exact ⟨0, fun l hlU hw ↦ absurd ⟨l, hlU, hw⟩ h_ex⟩
  choose b hb using h_each
  refine ⟨b, fun l hlU w hw x hx j ↦ ?_⟩
  rw [← hΦ] at hx
  refine Submodule.span_induction
    (p := fun y _ ↦ (l : K₀) ^ b w * A w y j ∈ (w.valuation K₀).valuationSubring)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    exact hb w l hlU hw i j
  · simp
  · intro u v _ _ hu hv
    rw [map_add, Pi.add_apply, mul_add]
    exact add_mem hu hv
  · intro a u _ hu
    have h_eq : (l : K₀) ^ b w * A w (a • u) j =
        (a : K₀) * ((l : K₀) ^ b w * A w u j) := by
      rw [← algebraMap_smul K₀ a u, map_smul, Pi.smul_apply, smul_eq_mul]
      change (l : K₀) ^ b w * ((a : K₀) * A w u j) = (a : K₀) * ((l : K₀) ^ b w * A w u j)
      ring
    rw [h_eq]
    exact mul_mem (ringOfIntegers_mem_valuationSubring w a) hu

/-- Exact finite-module kernel characterisation of `localSufficientSource w A_w M` (PR `#1401` §2
lines 64–70): once `N ^ b_w` clears the `w`-denominators of `A_w` on `M`, `x ∈ M` lies in
`localSufficientSource w A_w M` iff `N ^ b_w • A_w x` is divisible by `N ^ b_w` in `O_w^{r_w}`. -/
lemma mem_localSufficientSource_iff_dvd {N : ℕ} [hN : Fact N.Prime] {w : FinPlace K₀} {r : ℕ}
    {A_w : V₀ →ₗ[K₀] Fin r → K₀} {M : Submodule (𝓞 K₀) V₀} {b_w : ℕ}
    (hb : ∀ x ∈ M, ∀ j : Fin r, (N : K₀) ^ b_w * A_w x j ∈ (w.valuation K₀).valuationSubring)
    {x : V₀} (hx : x ∈ M) :
    x ∈ localSufficientSource w A_w M ↔
      ∀ j : Fin r, ((N : (w.valuation K₀).valuationSubring) ^ b_w) ∣
        (⟨(N : K₀) ^ b_w * A_w x j, hb x hx j⟩ : (w.valuation K₀).valuationSubring) := by
  have hN_ne : (N : K₀) ^ b_w ≠ 0 := pow_ne_zero b_w (Nat.cast_ne_zero.2 hN.out.ne_zero)
  rw [mem_localSufficientSource, and_iff_right hx]
  refine forall_congr' fun j ↦ ⟨fun hj ↦ ⟨⟨A_w x j, hj⟩, Subtype.ext (by simp)⟩, ?_⟩
  rintro ⟨⟨y, hy⟩, h_eq⟩
  have h_val : (N : K₀) ^ b_w * A_w x j = (N : K₀) ^ b_w * y := by
    simpa using congrArg Subtype.val h_eq
  have h_eq' : A_w x j = y := mul_left_cancel₀ hN_ne h_val
  exact h_eq' ▸ hy

/-- For `D_ann = ∏ l ∈ U, l ^ (sup_{w ∣ l} b_w)`, `D_ann ≠ 0` and `(D_ann : 𝓞 K₀) • M` lies inside
`globalSufficientSource U A M` (PR `#1401` §2 lines 72–78, multi-prime form). -/
lemma ann_smul_le_globalSufficientSource {U : Finset ℕ} (hU : ∀ l ∈ U, l.Prime)
    {r : FinPlace K₀ → ℕ} {A : ∀ w : FinPlace K₀, V₀ →ₗ[K₀] Fin (r w) → K₀}
    {M : Submodule (𝓞 K₀) V₀} {b : FinPlace K₀ → ℕ}
    (hb : ∀ l ∈ U, ∀ w ∈ finPlacesAbove K₀ l, ∀ x ∈ M, ∀ j : Fin (r w),
      (l : K₀) ^ b w * A w x j ∈ (w.valuation K₀).valuationSubring) :
    let D_ann : ℕ := ∏ l ∈ U, l ^ (finPlacesAbove K₀ l).sup b
    D_ann ≠ 0 ∧ (D_ann : 𝓞 K₀) • M ≤ globalSufficientSource U A M := by
  classical
  intro D_ann
  refine ⟨Finset.prod_ne_zero_iff.2 fun l hl ↦ pow_ne_zero _ (hU l hl).ne_zero, ?_⟩
  rintro _ ⟨x, hxM, rfl⟩
  refine ⟨M.smul_mem (D_ann : 𝓞 K₀) hxM, ?_⟩
  simp only [SetLike.mem_coe, Submodule.mem_iInf]
  intro l hlU w hw
  refine ⟨M.smul_mem (D_ann : 𝓞 K₀) hxM, fun j ↦ ?_⟩
  set B_l : ℕ := (finPlacesAbove K₀ l).sup b
  have hle : b w ≤ B_l := Finset.le_sup hw
  set rest : ℕ := (∏ l' ∈ U.erase l, l' ^ (finPlacesAbove K₀ l').sup b) * l ^ (B_l - b w)
  have hD_eq : D_ann = rest * l ^ b w := by
    dsimp only [D_ann, rest, B_l]
    rw [← Finset.mul_prod_erase U _ hlU, mul_assoc, ← pow_add, Nat.sub_add_cancel hle, mul_comm]
  have h_eq : A w ((D_ann : 𝓞 K₀) • x) j =
      ((rest : 𝓞 K₀) : K₀) * ((l : K₀) ^ b w * A w x j) := by
    rw [← algebraMap_smul K₀ (D_ann : 𝓞 K₀) x, map_smul, Pi.smul_apply, smul_eq_mul,
      ← mul_assoc]
    congr 1
    simp only [hD_eq, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, map_natCast]
  change A w ((D_ann : 𝓞 K₀) • x) j ∈ (w.valuation K₀).valuationSubring
  rw [h_eq]
  exact mul_mem (ringOfIntegers_mem_valuationSubring w (rest : 𝓞 K₀)) (hb l hlU w hw x hxM j)

end GlobalLattice

/-! ### 2. Normalized index formula, CRT primary decomposition, and extension invariance -/

section NormalizedIndex

/-- The ramification-normalized DVR length `λ_w = ℓ_w / e_w` at a finite place `w` of `K₀`
(PR `#1401` `global-volume-consumer-audit.md` §2 lines 84–88). -/
def normalizedLength (K₀ : Type) [Field K₀] [NumberField K₀] (ℓ : FinPlace K₀ → ℕ)
    (w : FinPlace K₀) : ℝ :=
  (ℓ w : ℝ) / (w.asIdeal.ramificationIdx ℤ : ℝ)

/-- **Logarithmic cardinality identity for a product of local residue powers (PR `#1401` §2
lines 79–88):**
`log (∏_{w ∣ N} (w.q ^ ℓ_w)) / [K₀ : ℚ] = avgOverPrimesAbove K₀ N λ · log N`. -/
theorem log_prod_q_pow_div_finrank_eq (K₀ : Type) [Field K₀] [NumberField K₀]
    {N : ℕ} [hN : Fact N.Prime] (ℓ : FinPlace K₀ → ℕ) :
    Real.log ((∏ w ∈ finPlacesAbove K₀ N, w.q ^ ℓ w : ℕ) : ℝ) / Module.finrank ℚ K₀ =
      avgOverPrimesAbove K₀ N (normalizedLength K₀ ℓ) * Real.log N := by
  have h_avg := TwistedLattice.avgOverPrimesAbove_div_ramificationIdx K₀ N (fun w ↦ (ℓ w : ℝ))
  change _ = avgOverPrimesAbove K₀ N (fun w ↦ (ℓ w : ℝ) / (w.asIdeal.ramificationIdx ℤ : ℝ)) *
    Real.log N
  rw [h_avg, Finset.sum_mul, Nat.cast_prod,
    Real.log_prod fun w hw ↦ by
      have hw_mem : (N : 𝓞 K₀) ∈ w.asIdeal := (mem_finPlacesAbove_iff hN.out).1 hw
      have hq_pos : 0 < w.q := by rw [w.q_eq_pow_inertiaDeg hw_mem]; exact pow_pos hN.out.pos _
      exact Nat.cast_ne_zero (R := ℝ).2 (pow_ne_zero (ℓ w) hq_pos.ne'),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw_mem : (N : 𝓞 K₀) ∈ w.asIdeal := (mem_finPlacesAbove_iff hN.out).1 hw
  rw [Nat.cast_pow, Real.log_pow, w.q_eq_pow_inertiaDeg hw_mem, Nat.cast_pow, Real.log_pow]
  ring

/-- **Global normalized-index base-change identity (PR `#1401` §2 line 122):**
`log (m ^ [L : K₀]) / [L : ℚ] = log m / [K₀ : ℚ]`. -/
theorem log_pow_finrank_div_finrank_eq {K₀ L : Type} [Field K₀] [NumberField K₀] [Field L]
    [NumberField L] [Algebra K₀ L] (m : ℕ) :
    Real.log (((m ^ Module.finrank K₀ L : ℕ) : ℝ)) / Module.finrank ℚ L =
      Real.log (m : ℝ) / Module.finrank ℚ K₀ := by
  have hKL_ne : (Module.finrank K₀ L : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Module.finrank_pos (R := K₀) (M := L)).ne'
  have h_deg : (Module.finrank ℚ L : ℝ) = Module.finrank ℚ K₀ * Module.finrank K₀ L := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ K₀ L).symm
  rw [Nat.cast_pow, Real.log_pow, h_deg]
  field_simp [hKL_ne]

/-- **DVR length scaling invariance under finite extension `L / K₀` (PR `#1401` §2 lines 112–123):**
for any place `v ∣ N` of `L` lying over `w ∣ N` of `K₀`, if the extended DVR length scales by the
integer relative ramification index `ℓ_v = e(v/w) * ℓ_w`, then the ramification-normalized length
`λ_v = ℓ_v / e_v = ℓ_w / e_w = λ_w` is unchanged, and the normalized index sum over `L` equals
that over `K₀`. -/
theorem normalizedLength_baseChange_eq {K₀ L : Type} [Field K₀] [NumberField K₀] [Field L]
    [NumberField L] [Algebra K₀ L] {N : ℕ} [hN : Fact N.Prime] (ℓ : FinPlace K₀ → ℕ) :
    let ℓ_L : FinPlace L → ℕ := fun v ↦
      v.asIdeal.ramificationIdx (𝓞 K₀) * ℓ (FinPlace.comap (algebraMap K₀ L) v)
    (∀ v ∈ finPlacesAbove L N,
        normalizedLength L ℓ_L v = normalizedLength K₀ ℓ (FinPlace.comap (algebraMap K₀ L) v)) ∧
      ∑ v ∈ finPlacesAbove L N,
          ((v.asIdeal.inertiaDeg ℤ : ℝ) / Module.finrank ℚ L) * (ℓ_L v : ℝ) * Real.log N =
        ∑ w ∈ finPlacesAbove K₀ N,
          ((w.asIdeal.inertiaDeg ℤ : ℝ) / Module.finrank ℚ K₀) * (ℓ w : ℝ) * Real.log N := by
  intro ℓ_L
  have h_pt (v : FinPlace L) (hv : v ∈ finPlacesAbove L N) :
      normalizedLength L ℓ_L v = normalizedLength K₀ ℓ (FinPlace.comap (algebraMap K₀ L) v) := by
    let w : FinPlace K₀ := FinPlace.comap (algebraMap K₀ L) v
    have hv_mem : (N : 𝓞 L) ∈ v.asIdeal := (mem_finPlacesAbove_iff hN.out).1 hv
    have hw_mem : (N : 𝓞 K₀) ∈ w.asIdeal := by
      have : algebraMap (𝓞 K₀) (𝓞 L) (N : 𝓞 K₀) ∈ v.asIdeal := by simpa using hv_mem
      exact this
    have : v.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
    have h_mul : v.asIdeal.ramificationIdx ℤ =
        v.asIdeal.ramificationIdx (𝓞 K₀) * w.asIdeal.ramificationIdx ℤ := by
      have h_map : Ideal.map (algebraMap (𝓞 K₀) (𝓞 L)) (Ideal.span {(N : 𝓞 K₀)}) =
          Ideal.span {(N : 𝓞 L)} := by simp [Ideal.map_span]
      have h_fin_L : FiniteMultiplicity v.asIdeal (Ideal.span {(N : 𝓞 L)}) :=
        FiniteMultiplicity.of_prime_left v.prime (by simp [hN.out.ne_zero])
      have h_fin_K : FiniteMultiplicity w.asIdeal (Ideal.span {(N : 𝓞 K₀)}) :=
        FiniteMultiplicity.of_prime_left w.prime (by simp [hN.out.ne_zero])
      have h_em : emultiplicity v.asIdeal
            (Ideal.map (algebraMap (𝓞 K₀) (𝓞 L)) (Ideal.span {(N : 𝓞 K₀)})) =
          w.asIdeal.ramificationIdx' v.asIdeal *
            emultiplicity w.asIdeal (Ideal.span {(N : 𝓞 K₀)}) :=
        IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
          (by simp [hN.out.ne_zero]) w.irreducible v.irreducible v.ne_bot
      rw [h_map, h_fin_L.emultiplicity_eq_multiplicity, h_fin_K.emultiplicity_eq_multiplicity,
        Ideal.ramificationIdx'_eq_ramificationIdx w.asIdeal v.asIdeal w.ne_bot] at h_em
      rw [ramificationIdx_eq_multiplicity_natCast hv_mem,
        ramificationIdx_eq_multiplicity_natCast hw_mem]
      exact_mod_cast h_em
    have he_rel_ne : (v.asIdeal.ramificationIdx (𝓞 K₀) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (v.asIdeal.ramificationIdx_pos (𝓞 K₀)).ne'
    have he_w_ne : (w.asIdeal.ramificationIdx ℤ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (w.asIdeal.ramificationIdx_pos ℤ).ne'
    simp only [normalizedLength, ℓ_L, h_mul, Nat.cast_mul, w]
    field_simp [he_rel_ne, he_w_ne]
  refine ⟨h_pt, ?_⟩
  rw [← Finset.sum_mul, ← Finset.sum_mul,
    ← TwistedLattice.avgOverPrimesAbove_div_ramificationIdx L N (fun v ↦ (ℓ_L v : ℝ)),
    ← TwistedLattice.avgOverPrimesAbove_div_ramificationIdx K₀ N (fun w ↦ (ℓ w : ℝ))]
  have h_eq : avgOverPrimesAbove L N (normalizedLength L ℓ_L) =
      avgOverPrimesAbove L N (fun v ↦ normalizedLength K₀ ℓ (FinPlace.comap (algebraMap K₀ L) v)) :=
    Finset.sum_congr rfl fun v hv ↦ by rw [h_pt v hv]
  change avgOverPrimesAbove L N (normalizedLength L ℓ_L) * Real.log N =
    avgOverPrimesAbove K₀ N (normalizedLength K₀ ℓ) * Real.log N
  rw [h_eq, avgOverPrimesAbove_comap (algebraMap K₀ L) N (normalizedLength K₀ ℓ)]

/-! #### Multi-prime primary decomposition and cardinality formula via CRT -/

/-- All finite places of `K₀` dividing the rational integer `D : ℕ`. -/
def placesOfNat (K₀ : Type) [Field K₀] [NumberField K₀] (D : ℕ) : Finset (FinPlace K₀) :=
  letI := Classical.decEq (FinPlace K₀)
  D.primeFactors.biUnion (finPlacesAbove K₀)

lemma mem_placesOfNat_iff {K₀ : Type} [Field K₀] [NumberField K₀] {D : ℕ} {w : FinPlace K₀} :
    w ∈ placesOfNat K₀ D ↔ ∃ l ∈ D.primeFactors, w ∈ finPlacesAbove K₀ l := by
  classical
  simp [placesOfNat]

/-- The `w`-adic valuation exponent of `(D : 𝓞 K₀)` at a finite place `w` of `K₀`:
`v_p(D) * e(w / p)` where `p` is the rational prime below `w`. -/
def expOfNat {K₀ : Type} [Field K₀] [NumberField K₀] (D : ℕ) (w : FinPlace K₀) : ℕ :=
  D.factorization (Ideal.absNorm (w.asIdeal.comap (algebraMap ℤ (𝓞 K₀)))) *
    w.asIdeal.ramificationIdx ℤ

/-- The `w`-primary part of an `𝓞 K₀`-module `Q` of exponent `m`: elements annihilated by
`w ^ m`. -/
def primaryPart {K₀ : Type} [Field K₀] [NumberField K₀] (w : FinPlace K₀) (m : ℕ)
    (Q : Type*) [AddCommGroup Q] [Module (𝓞 K₀) Q] : Submodule (𝓞 K₀) Q where
  carrier := {q : Q | ∀ a ∈ w.asIdeal ^ m, a • q = 0}
  zero_mem' := fun _ _ ↦ smul_zero _
  add_mem' := fun {x y} hx hy a ha ↦ by rw [smul_add, hx a ha, hy a ha, add_zero]
  smul_mem' := fun r {x} hx a ha ↦ by rw [smul_comm, hx a ha, smul_zero]

private lemma pairwiseDisjoint_finPlacesAbove (K₀ : Type) [Field K₀] [NumberField K₀]
    (D : ℕ) :
    (D.primeFactors : Set ℕ).PairwiseDisjoint (finPlacesAbove K₀) := by
  intro l₁ hl₁ l₂ hl₂ hne
  change Disjoint (finPlacesAbove K₀ l₁) (finPlacesAbove K₀ l₂)
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  have h1 := absNorm_comap_of_mem_finPlacesAbove (Nat.prime_of_mem_primeFactors hl₁) hw₁
  have h2 := absNorm_comap_of_mem_finPlacesAbove (Nat.prime_of_mem_primeFactors hl₂) hw₂
  exact hne (h1.symm.trans h2)

private lemma span_natCast_eq_prod_pow_ramificationIdx (K₀ : Type) [Field K₀] [NumberField K₀]
    {N : ℕ} [hN : Fact N.Prime] :
    Ideal.span {(N : 𝓞 K₀)} =
      ∏ w ∈ finPlacesAbove K₀ N, w.asIdeal ^ w.asIdeal.ramificationIdx ℤ := by
  classical
  have hN_ne : Ideal.span {(N : 𝓞 K₀)} ≠ ⊥ := by simp [hN.out.ne_zero]
  have h_fac := Ideal.prod_normalizedFactors_eq_self hN_ne
  let I : Ideal (𝓞 K₀) := Ideal.span {(N : 𝓞 K₀)}
  have h_pow_eq (w : FinPlace K₀) (hw : w ∈ finPlacesAbove K₀ N) :
      (UniqueFactorizationMonoid.normalizedFactors I).count w.asIdeal =
        w.asIdeal.ramificationIdx ℤ := by
    have hw_mem : (N : 𝓞 K₀) ∈ w.asIdeal := (mem_finPlacesAbove_iff hN.out).1 hw
    rw [ramificationIdx_eq_multiplicity_natCast hw_mem]
    have h_fin : FiniteMultiplicity w.asIdeal I := FiniteMultiplicity.of_prime_left w.prime hN_ne
    have h_em := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors
      w.irreducible hN_ne
    change emultiplicity w.asIdeal I = _ at h_em
    rw [h_fin.emultiplicity_eq_multiplicity] at h_em
    have h_norm : normalize w.asIdeal = w.asIdeal := by simp
    rw [h_norm] at h_em
    exact (Nat.cast_injective (R := ℕ∞) h_em).symm
  have h_sub : (UniqueFactorizationMonoid.normalizedFactors I).toFinset ⊆
      (finPlacesAbove K₀ N).image HeightOneSpectrum.asIdeal := by
    intro P hP
    rw [Multiset.mem_toFinset] at hP
    have hP_prime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    have hP_dvd : P ∣ I := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
    have hP_ne : P ≠ ⊥ := hP_prime.ne_zero
    have hP_isPrime : P.IsPrime := Ideal.isPrime_of_prime hP_prime
    let w : FinPlace K₀ := ⟨P, hP_isPrime, hP_ne⟩
    refine Finset.mem_image.2 ⟨w, (mem_finPlacesAbove_iff hN.out).2 ?_, rfl⟩
    exact Ideal.dvd_span_singleton.1 hP_dvd
  calc I = (UniqueFactorizationMonoid.normalizedFactors I).prod := h_fac.symm
    _ = ∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset,
          P ^ (UniqueFactorizationMonoid.normalizedFactors I).count P := by
        simpa using (Finset.prod_multiset_count (UniqueFactorizationMonoid.normalizedFactors I))
    _ = ∏ P ∈ (finPlacesAbove K₀ N).image HeightOneSpectrum.asIdeal,
          P ^ (UniqueFactorizationMonoid.normalizedFactors I).count P := by
        refine Finset.prod_subset h_sub fun P _ hP_not ↦ ?_
        rw [Multiset.mem_toFinset] at hP_not
        rw [Multiset.count_eq_zero.2 hP_not, pow_zero]
    _ = ∏ w ∈ finPlacesAbove K₀ N,
          w.asIdeal ^ (UniqueFactorizationMonoid.normalizedFactors I).count w.asIdeal := by
        rw [Finset.prod_image fun w₁ _ w₂ _ h ↦ HeightOneSpectrum.ext h]
    _ = ∏ w ∈ finPlacesAbove K₀ N, w.asIdeal ^ w.asIdeal.ramificationIdx ℤ :=
        Finset.prod_congr rfl fun w hw ↦ by rw [h_pow_eq w hw]

private lemma span_natCast_eq_prod_placesOfNat (K₀ : Type) [Field K₀] [NumberField K₀]
    {D : ℕ} (hD : D ≠ 0) :
    Ideal.span {(D : 𝓞 K₀)} =
      ∏ w ∈ placesOfNat K₀ D, w.asIdeal ^ expOfNat D w := by
  classical
  have hD_prod : (D : 𝓞 K₀) = ∏ l ∈ D.primeFactors, (l : 𝓞 K₀) ^ D.factorization l := by
    have h := Nat.prod_factorization_pow_eq_self hD
    have h_eq : (∏ l ∈ D.primeFactors, l ^ D.factorization l) = D := by
      simpa [Finsupp.prod, Nat.support_factorization] using h
    exact_mod_cast h_eq.symm
  have h_span_prod : ∀ (s : Finset ℕ) (f : ℕ → 𝓞 K₀),
      Ideal.span {∏ l ∈ s, f l} = ∏ l ∈ s, Ideal.span {f l} := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih, Ideal.span_singleton_mul_span_singleton]
  have h_bi : placesOfNat K₀ D = D.primeFactors.biUnion (finPlacesAbove K₀) := by
    ext w; simp [mem_placesOfNat_iff]
  rw [h_bi, Finset.prod_biUnion (pairwiseDisjoint_finPlacesAbove K₀ D), hD_prod, h_span_prod]
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  have : Fact l.Prime := ⟨Nat.prime_of_mem_primeFactors hl⟩
  rw [← Ideal.span_singleton_pow, span_natCast_eq_prod_pow_ramificationIdx K₀, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun w hw ↦ ?_
  rw [← pow_mul, expOfNat, absNorm_comap_of_mem_finPlacesAbove (Nat.prime_of_mem_primeFactors hl) hw,
    mul_comm]

private lemma card_primaryPart_eq_q_pow_length {K₀ : Type} [Field K₀] [NumberField K₀]
    (w : FinPlace K₀) (k : ℕ) {X : Type*} [AddCommGroup X] [Module (𝓞 K₀) X]
    (h_ann : ∀ a ∈ w.asIdeal ^ k, ∀ x : X, a • x = 0)
    (hX : Module.length (𝓞 K₀) X < ⊤) :
    Nat.card X = w.q ^ (Module.length (𝓞 K₀) X).lift hX := by
  induction length_ne_top_iff.1 hX.ne with
  | of_subsingleton => simp [Nat.card_unique]
  | @of_simple_quotient M _ _ K h_simple hK ih =>
    obtain ⟨I, hI_max, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 h_simple
    have hw_le : w.asIdeal ^ k ≤ I := by
      intro a ha
      have h0 : e (a • e.symm (Ideal.Quotient.mk I 1)) = 0 := by
        have h_zero : a • e.symm (Ideal.Quotient.mk I 1) = 0 := by
          obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective K (e.symm (Ideal.Quotient.mk I 1))
          rw [← hm, ← Submodule.Quotient.mk_smul, h_ann a ha m, Submodule.Quotient.mk_zero]
        rw [h_zero, map_zero]
      rw [map_smul, LinearEquiv.apply_symm_apply, Algebra.smul_def] at h0
      simpa [Ideal.Quotient.eq_zero_iff_mem] using h0
    have hw_le_I : w.asIdeal ≤ I := hI_max.isPrime.le_of_pow_le hw_le
    have hI_eq : I = w.asIdeal := (w.isMaximal.eq_of_le hI_max.ne_top hw_le_I).symm
    have h_card : Nat.card (M ⧸ K) = w.q := by
      rw [Nat.card_congr e.toEquiv, hI_eq, FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have h_length : Module.length (𝓞 K₀) M = Module.length (𝓞 K₀) K + 1 := by
      rw [length_eq_add_of_exact K.subtype K.mkQ K.injective_subtype K.mkQ_surjective
        (LinearMap.exact_subtype_mkQ K), length_eq_one (𝓞 K₀) (M ⧸ K)]
    have h_ann_K : ∀ a ∈ w.asIdeal ^ k, ∀ x : K, a • x = 0 :=
      fun a ha x ↦ Subtype.ext (h_ann a ha x.1)
    rw [K.card_eq_card_quotient_mul_card, h_card,
      ih h_ann_K (length_ne_top_iff.2 hK).lt_top]
    simp [h_length, pow_succ, mul_comm]

/-- **Multi-prime CRT primary decomposition and cardinality formula (PR `#1401` §2 lines 76–88):**
for any nonzero `D : ℕ` and any finite-length `𝓞 K₀`-module `Q` annihilated by `(D : 𝓞 K₀)`:
1. `Q` decomposes as the product of its `w`-primary parts over `w ∈ placesOfNat K₀ D`,
2. `Nat.card Q = ∏ w ∈ placesOfNat K₀ D, w.q ^ (length (𝓞 K₀) (primaryPart w (expOfNat D w) Q)).toNat`. -/
theorem card_quotient_eq_prod_q_pow_length {K₀ : Type} [Field K₀] [NumberField K₀]
    {D : ℕ} (hD : D ≠ 0) {Q : Type*} [AddCommGroup Q] [Module (𝓞 K₀) Q]
    (h_ann : ∀ q : Q, (D : 𝓞 K₀) • q = 0)
    (hQ : Module.length (𝓞 K₀) Q < ⊤) :
    Nat.card Q =
      ∏ w ∈ placesOfNat K₀ D,
        w.q ^ (Module.length (𝓞 K₀) (primaryPart w (expOfNat D w) Q)).toNat := by
  classical
  let J : FinPlace K₀ → Ideal (𝓞 K₀) := fun w ↦ w.asIdeal ^ expOfNat D w
  have h_cop (w₁ w₂ : FinPlace K₀) (hne : w₁ ≠ w₂) : IsCoprime (J w₁) (J w₂) := by
    refine IsCoprime.pow ?_
    rw [Ideal.isCoprime_iff_sup_eq]
    exact w₁.isMaximal.coprime_of_ne w₂.isMaximal (fun h ↦ hne (HeightOneSpectrum.ext h))
  have h_prod_J : ∏ w ∈ placesOfNat K₀ D, J w = Ideal.span {(D : 𝓞 K₀)} :=
    (span_natCast_eq_prod_placesOfNat K₀ hD).symm
  have h_prod_other (w : FinPlace K₀) (hw : w ∈ placesOfNat K₀ D) :
      IsCoprime (J w) (∏ w' ∈ (placesOfNat K₀ D).erase w, J w') :=
    IsCoprime.prod_right fun w' hw' ↦ h_cop w w' (Finset.ne_of_mem_erase hw').symm
  have h_idem (w : FinPlace K₀) (hw : w ∈ placesOfNat K₀ D) :
      ∃ e : 𝓞 K₀, (1 - e) ∈ J w ∧ e ∈ ∏ w' ∈ (placesOfNat K₀ D).erase w, J w' := by
    have hsup := Ideal.isCoprime_iff_sup_eq.1 (h_prod_other w hw)
    have h1 : (1 : 𝓞 K₀) ∈ J w ⊔ ∏ w' ∈ (placesOfNat K₀ D).erase w, J w' := by
      rw [hsup]; exact Submodule.mem_top
    obtain ⟨u, hu, e, he, hue⟩ := Submodule.mem_sup.1 h1
    exact ⟨e, by rwa [show 1 - e = u by linear_combination -hue], he⟩
  choose e he_one he_other using fun w : {w // w ∈ placesOfNat K₀ D} ↦ h_idem w.1 w.2
  have h_mem_prim (w : {w // w ∈ placesOfNat K₀ D}) (q : Q) :
      e w • q ∈ primaryPart w.1 (expOfNat D w.1) Q := by
    intro a ha
    rw [smul_smul]
    have h_mem_prod : a * e w ∈ ∏ w' ∈ placesOfNat K₀ D, J w' := by
      rw [← Finset.mul_prod_erase (placesOfNat K₀ D) J w.2]
      exact Ideal.mul_mem_mul ha (he_other w)
    rw [h_prod_J, Ideal.mem_span_singleton] at h_mem_prod
    obtain ⟨c, hc⟩ := h_mem_prod
    rw [hc, mul_comm, mul_smul, h_ann q, smul_zero]
  have h_sum_one : (1 : 𝓞 K₀) - ∑ w : {w // w ∈ placesOfNat K₀ D}, e w ∈
      ∏ w' ∈ placesOfNat K₀ D, J w' := by
    have h_eq_inf : ∏ w' ∈ placesOfNat K₀ D, J w' = ⨅ w' ∈ placesOfNat K₀ D, J w' :=
      Ideal.prod_eq_iInf_of_pairwise_isCoprime fun w₁ _ w₂ _ hne ↦ h_cop w₁ w₂ hne
    rw [h_eq_inf, Submodule.mem_iInf]
    intro w₀
    rw [Submodule.mem_iInf]
    intro hw₀
    let w₀' : {w // w ∈ placesOfNat K₀ D} := ⟨w₀, hw₀⟩
    have h_split : (1 : 𝓞 K₀) - ∑ w : {w // w ∈ placesOfNat K₀ D}, e w =
        (1 - e w₀') - ∑ w ∈ Finset.univ.erase w₀', e w := by
      rw [← Finset.add_sum_erase Finset.univ e (Finset.mem_univ w₀')]
      ring
    rw [h_split]
    refine (J w₀).sub_mem (he_one w₀') (Submodule.sum_mem (J w₀) fun w hw ↦ ?_)
    have hne : w₀ ≠ w.1 := fun h ↦ Finset.ne_of_mem_erase hw (Subtype.ext h.symm)
    have h_le : ∏ w' ∈ (placesOfNat K₀ D).erase w.1, J w' ≤ J w₀ :=
      Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_erase.2 ⟨hne, hw₀⟩))
    exact h_le (he_other w)
  let φ : Q →ₗ[𝓞 K₀] (∀ w : {w // w ∈ placesOfNat K₀ D}, primaryPart w.1 (expOfNat D w.1) Q) :=
    { toFun q w := ⟨e w • q, h_mem_prim w q⟩
      map_add' q₁ q₂ := funext fun w ↦ Subtype.ext (smul_add _ _ _)
      map_smul' r q := funext fun w ↦ Subtype.ext (smul_comm _ _ _) }
  let ψ : (∀ w : {w // w ∈ placesOfNat K₀ D}, primaryPart w.1 (expOfNat D w.1) Q) →ₗ[𝓞 K₀] Q :=
    { toFun f := ∑ w : {w // w ∈ placesOfNat K₀ D}, (f w : Q)
      map_add' f₁ f₂ := Finset.sum_add_distrib
      map_smul' r f := by simp [Finset.smul_sum] }
  have h_left : ∀ q : Q, ψ (φ q) = q := by
    intro q
    have h_diff : ((1 : 𝓞 K₀) - ∑ w : {w // w ∈ placesOfNat K₀ D}, e w) • q = 0 := by
      rw [h_prod_J, Ideal.mem_span_singleton] at h_sum_one
      obtain ⟨c, hc⟩ := h_sum_one
      rw [hc, mul_comm, mul_smul, h_ann q, smul_zero]
    rw [sub_smul, one_smul, Finset.sum_smul, sub_eq_zero] at h_diff
    exact h_diff.symm
  have h_right : ∀ f, φ (ψ f) = f := by
    intro f
    ext w₀
    change e w₀ • ∑ w : {w // w ∈ placesOfNat K₀ D}, (f w : Q) = (f w₀ : Q)
    rw [Finset.smul_sum, Finset.sum_eq_single w₀]
    · have h0 : (1 - e w₀) • (f w₀ : Q) = 0 := (f w₀).2 _ (he_one w₀)
      rw [sub_smul, one_smul, sub_eq_zero] at h0
      exact h0.symm
    · intro w _ hne
      have hne' : w.1 ≠ w₀.1 := fun h ↦ hne (Subtype.ext h)
      have h_le : ∏ w' ∈ (placesOfNat K₀ D).erase w₀.1, J w' ≤ J w.1 :=
        Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_erase.2 ⟨hne', w.2⟩))
      exact (f w).2 _ (h_le (he_other w₀))
    · intro h; exact absurd (Finset.mem_univ w₀) h
  let equiv : Q ≃ₗ[𝓞 K₀] (∀ w : {w // w ∈ placesOfNat K₀ D}, primaryPart w.1 (expOfNat D w.1) Q) :=
    LinearEquiv.ofLinearMap φ ψ (LinearMap.ext h_right) (LinearMap.ext h_left)
  have h_card_eq : Nat.card Q =
      ∏ w : {w // w ∈ placesOfNat K₀ D}, Nat.card (primaryPart w.1 (expOfNat D w.1) Q) := by
    rw [Nat.card_congr equiv.toEquiv, Nat.card_pi]
  rw [h_card_eq, ← Finset.prod_coe_sort (placesOfNat K₀ D)]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hw_lt : Module.length (𝓞 K₀) (primaryPart w.1 (expOfNat D w.1) Q) < ⊤ :=
    (Module.length_le_of_injective (primaryPart w.1 (expOfNat D w.1) Q).subtype
      (primaryPart w.1 (expOfNat D w.1) Q).injective_subtype).trans_lt hQ
  have h_lift : (Module.length (𝓞 K₀) (primaryPart w.1 (expOfNat D w.1) Q)).lift hw_lt =
      (Module.length (𝓞 K₀) (primaryPart w.1 (expOfNat D w.1) Q)).toNat := by
    have h1 : (((Module.length (𝓞 K₀) (primaryPart w.1 (expOfNat D w.1) Q)).lift hw_lt : ℕ) : ℕ∞) =
        Module.length (𝓞 K₀) (primaryPart w.1 (expOfNat D w.1) Q) := ENat.natCast_lift _ hw_lt
    have h2 : (((Module.length (𝓞 K₀) (primaryPart w.1 (expOfNat D w.1) Q)).toNat : ℕ) : ℕ∞) =
        Module.length (𝓞 K₀) (primaryPart w.1 (expOfNat D w.1) Q) := ENat.natCast_toNat hw_lt.ne
    exact Nat.cast_injective (R := ℕ∞) (h1.trans h2.symm)
  rw [← h_lift]
  exact card_primaryPart_eq_q_pow_length w.1 (expOfNat D w.1)
    (fun a ha (x : primaryPart w.1 (expOfNat D w.1) Q) ↦ Subtype.ext (show a • x.1 = (0 : Q) from x.2 a ha)) hw_lt

/-- **Multi-prime normalized index formula for any finite-length `𝓞 K₀`-quotient killed by
`(D : 𝓞 K₀)` (PR `#1401` §2 lines 79–88):**
`log (#Q) / [K₀ : ℚ] = ∑ l ∈ D.primeFactors, avgOverPrimesAbove K₀ l λ · log l`,
where `λ_w = length_{𝓞 K₀}(Q_w) / e_w`. -/
theorem log_card_quotient_div_finrank_eq {K₀ : Type} [Field K₀] [NumberField K₀]
    {D : ℕ} (hD : D ≠ 0) {Q : Type*} [AddCommGroup Q] [Module (𝓞 K₀) Q]
    (h_ann : ∀ q : Q, (D : 𝓞 K₀) • q = 0)
    (hQ : Module.length (𝓞 K₀) Q < ⊤) :
    Real.log (Nat.card Q : ℝ) / Module.finrank ℚ K₀ =
      ∑ l ∈ D.primeFactors,
        avgOverPrimesAbove K₀ l
          (normalizedLength K₀ fun w ↦
            (Module.length (𝓞 K₀) (primaryPart w (expOfNat D w) Q)).toNat) *
          Real.log l := by
  classical
  let ℓ : FinPlace K₀ → ℕ := fun w ↦ (Module.length (𝓞 K₀) (primaryPart w (expOfNat D w) Q)).toNat
  have h_bi : placesOfNat K₀ D = D.primeFactors.biUnion (finPlacesAbove K₀) := by
    ext w; simp [mem_placesOfNat_iff]
  rw [card_quotient_eq_prod_q_pow_length hD h_ann hQ, h_bi,
    Finset.prod_biUnion (pairwiseDisjoint_finPlacesAbove K₀ D), Nat.cast_prod,
    Real.log_prod fun l hl ↦ ?_, Finset.sum_div]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    have : Fact l.Prime := ⟨Nat.prime_of_mem_primeFactors hl⟩
    exact log_prod_q_pow_div_finrank_eq K₀ ℓ
  · have hl_prime : l.Prime := Nat.prime_of_mem_primeFactors hl
    have : Fact l.Prime := ⟨hl_prime⟩
    refine Nat.cast_ne_zero (R := ℝ).2 (Finset.prod_ne_zero_iff.2 fun w hw ↦ ?_)
    have hw_mem : (l : 𝓞 K₀) ∈ w.asIdeal := (mem_finPlacesAbove_iff hl_prime).1 hw
    have hq_pos : 0 < w.q := by rw [w.q_eq_pow_inertiaDeg hw_mem]; exact pow_pos hl_prime.pos _
    exact pow_ne_zero _ hq_pos.ne'

end NormalizedIndex

/-! ### 3. Orientation-profile charge `C_Ω` and exact independent-sign mean -/

section OrientationCharge

/-- The local orientation-profile charge `C_Ω` at a prime `w ∣ N` (PR `#1401`
`global-volume-consumer-audit.md` §2 lines 97–99):
`C_Ω = B_N - D_N |Ω| + (h + 1_{r ∈ Ω}) |A| a / k_* - h f / 2`. -/
def orientationCharge {ι : Type*} [DecidableEq ι]
    (B_N D_N h_val cardA a_val k_star f_val : ℝ) (r : ι) (Ω : Finset ι) : ℝ :=
  B_N - D_N * #Ω + (h_val + if r ∈ Ω then 1 else 0) * (cardA * a_val / k_star) -
    h_val * f_val / 2

private lemma two_mul_card_powerset_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι) :
    2 * ((Finset.univ : Finset ι).powerset.filter fun Ω ↦ x ∈ Ω).card = 2 ^ Fintype.card ι := by
  let P : Finset (Finset ι) := (Finset.univ : Finset ι).powerset
  let A : Finset (Finset ι) := P.filter fun Ω ↦ x ∈ Ω
  let B : Finset (Finset ι) := P.filter fun Ω ↦ x ∉ Ω
  have h_bij : A.card = B.card := by
    refine Finset.card_bij (fun Ω _ ↦ Ω.erase x) ?_ ?_ ?_
    · intro Ω _
      simp [B, P]
    · intro Ω₁ hΩ₁ Ω₂ hΩ₂ h_eq
      have hx₁ : x ∈ Ω₁ := (Finset.mem_filter.1 hΩ₁).2
      have hx₂ : x ∈ Ω₂ := (Finset.mem_filter.1 hΩ₂).2
      rw [← Finset.insert_erase hx₁, ← Finset.insert_erase hx₂, h_eq]
    · intro Ω hΩ
      have hx : x ∉ Ω := (Finset.mem_filter.1 hΩ).2
      refine ⟨insert x Ω, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _),
        Finset.mem_insert_self x Ω⟩, Finset.erase_insert hx⟩
  have h_add : A.card + B.card = P.card :=
    Finset.card_filter_add_card_filter_not (s := P) (fun Ω ↦ x ∈ Ω)
  have hP : P.card = 2 ^ Fintype.card ι := by simp [P]
  change 2 * A.card = 2 ^ Fintype.card ι
  omega

/-- **Exact independent-sign orientation mean (PR `#1401` §2 lines 105–108):**
averaging `C_Ω` over all `2^s` sign orientations `Ω ⊆ univ` (`s = Fintype.card ι`) yields
`mean C_Ω = B_N - s D_N / 2 + (h + 1/2) (|A| a / k_*) - h f / 2`. -/
theorem avg_orientationCharge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B_N D_N h_val cardA a_val k_star f_val : ℝ) (r : ι) :
    (∑ Ω ∈ (Finset.univ : Finset ι).powerset,
        orientationCharge B_N D_N h_val cardA a_val k_star f_val r Ω) /
      (2 : ℝ) ^ Fintype.card ι =
      B_N - Fintype.card ι * D_N / 2 + (h_val + 1 / 2) * (cardA * a_val / k_star) -
        h_val * f_val / 2 := by
  let P : Finset (Finset ι) := (Finset.univ : Finset ι).powerset
  have h2_ne : ((2 : ℝ) ^ Fintype.card ι) ≠ 0 := by positivity
  have hP_card : (#P : ℝ) = (2 : ℝ) ^ Fintype.card ι := by simp [P]
  have h_ind (x : ι) :
      ∑ Ω ∈ P, (if x ∈ Ω then (1 : ℝ) else 0) = (2 : ℝ) ^ Fintype.card ι / 2 := by
    rw [Finset.sum_boole]
    have h := congrArg (Nat.cast (R := ℝ)) (two_mul_card_powerset_mem x)
    push_cast at h
    linarith
  have h_sum_card : ∑ Ω ∈ P, (#Ω : ℝ) = Fintype.card ι * ((2 : ℝ) ^ Fintype.card ι / 2) := by
    have h_each (Ω : Finset ι) : (#Ω : ℝ) = ∑ x : ι, if x ∈ Ω then (1 : ℝ) else 0 := by
      simp
    simp_rw [h_each]
    rw [Finset.sum_comm]
    simp [h_ind]
  have h_expand :
      ∑ Ω ∈ P, orientationCharge B_N D_N h_val cardA a_val k_star f_val r Ω =
        (#P : ℝ) * (B_N + h_val * (cardA * a_val / k_star) - h_val * f_val / 2) -
          D_N * (∑ Ω ∈ P, (#Ω : ℝ)) +
          (cardA * a_val / k_star) * (∑ Ω ∈ P, if r ∈ Ω then (1 : ℝ) else 0) := by
    have h_pt (Ω : Finset ι) :
        orientationCharge B_N D_N h_val cardA a_val k_star f_val r Ω =
          (B_N + h_val * (cardA * a_val / k_star) - h_val * f_val / 2) -
            D_N * (#Ω : ℝ) +
            (cardA * a_val / k_star) * (if r ∈ Ω then (1 : ℝ) else 0) := by
      unfold orientationCharge; ring
    simp_rw [h_pt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  rw [show (Finset.univ : Finset ι).powerset = P from rfl, h_expand, hP_card, h_sum_card, h_ind r]
  field_simp [h2_ne]
  ring

end OrientationCharge

/-! ### 4. Model-field sufficient-source `TwistedLattice.IndexLe` & extension invariance -/

section TwistedLatticeConsumer

variable {V T U_src : Type} [AddCommGroup V] [Module ℂ V] [One T]
  [AddCommGroup U_src] [Module ℂ U_src]

/-- **Model-field sufficient-source `IndexLe` criterion (PR `#1401` §2 lines 110–138):**
fix a model field `K₀ ⊆ ℂ` (`[NumberField K₀]`), a nonnegative profile `e : FinPlace K₀ → ℝ`
with `∑_{l ∈ U} ⟨e⟩_l log l ≤ δ`, a global source subset `M_global ⊆ U_src`, and at each
`ι : PrimePadicIso` a sufficient source submodule `S ι` inside an `𝒪_ι`-module `M ι` containing
`M_global` such that `ColengthDvd (M ι) (S ι) (z ι)` with `l ^ (-e (ι.placeBelow K₀)) ≤ ‖ι (z ι)‖`.
Then for any linear map `A : U_src →ₗ[ℂ] V` carrying `S ι` into `L.integralVectors ι` (so `S`
passes all allowed twists at every prolongation), every finite family `y` in `A '' M_global` has
`L.IndexLe y δ` witnessed over `K₀`. -/
theorem indexLe_of_sufficientSource (L : TwistedLattice V T)
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    {e : FinPlace K₀ → ℝ} {δ : ℝ}
    (he_nonneg : ∀ v : FinPlace K₀, 0 ≤ e v)
    (he_sum : ∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) →
      ∑ l ∈ U, avgOverPrimesAbove K₀ l e * Real.log l ≤ δ)
    {M_global : Set U_src} (A : U_src →ₗ[ℂ] V)
    (h_local : ∀ ι : PrimePadicIso,
      ∃ (M S : Submodule ι.integers U_src) (z : ι.integers),
        M_global ⊆ M ∧
        ((ι.prime : ℕ) : ℝ) ^ (-e (ι.placeBelow K₀)) ≤ ‖ι.iso (z : ℂ)‖ ∧
        ColengthDvd M S z ∧
        ∀ φ ∈ S, A φ ∈ L.integralVectors ι)
    {n : ℕ} {y : Fin n → V} (hy : ∀ i : Fin n, y i ∈ A '' M_global) :
    L.IndexLe y δ := by
  refine ⟨K₀, inferInstance, e, he_nonneg, he_sum, fun ι ↦ ?_⟩
  obtain ⟨M, S, z, hM_sub, hz_norm, h_col, hS_int⟩ := h_local ι
  let A_int : U_src →ₗ[ι.integers] V := A.restrictScalars ι.integers
  have h_source : ColengthDvd M ((L.integralVectors ι).comap A_int) z :=
    h_col.trans (ColengthDvd.of_le (z := (1 : ι.integers)) fun φ hφ ↦ hS_int φ hφ) |>
      fun h ↦ by simpa using h
  have h_target : ColengthDvd (M.map A_int) (L.integralVectors ι) z :=
    h_source.map A_int le_sup_left (Submodule.map_comap_le A_int _)
  have hy_mem (i : Fin n) : y i ∈ M.map A_int := by
    obtain ⟨φ, hφ_glob, hφ_eq⟩ := hy i
    exact ⟨φ, hM_sub hφ_glob, hφ_eq⟩
  obtain ⟨u, hu_dvd, hu_mem⟩ := h_target n y hy_mem
  have hu_norm : ‖ι.iso (z : ℂ)‖ ≤ ‖ι.iso (u.det : ℂ)‖ := by
    obtain ⟨c, hc⟩ := hu_dvd
    have h_eq : (z : ℂ) = (u.det : ℂ) * (c : ℂ) := congrArg Subtype.val hc
    have hc_le : ‖ι.iso (c : ℂ)‖ ≤ 1 := by
      rw [← ι.norm_place]
      exact c.prop
    calc ‖ι.iso (z : ℂ)‖ = ‖ι.iso (u.det : ℂ)‖ * ‖ι.iso (c : ℂ)‖ := by
          rw [h_eq, map_mul, norm_mul]
      _ ≤ ‖ι.iso (u.det : ℂ)‖ * 1 := mul_le_mul_of_nonneg_left hc_le (norm_nonneg _)
      _ = ‖ι.iso (u.det : ℂ)‖ := mul_one _
  exact ⟨u, hz_norm.trans hu_norm, hu_mem⟩

/-- **Finite translate family over a fixed model-field sufficient source (PR `#1401` §2 lines
125–138):**
for any finite translate set `t : Finset κ` and translate maps `A : κ → U_src →ₗ[ℂ] V` each
carrying the model-field sufficient source `S ι` into `L.integralVectors ι`, every finite family
`y` of translated source forms has `L.IndexLe y (#t * δ)` — uniformly over `K₀` and every finite
extension `L_ext ≥ K₀`. -/
theorem indexLe_of_sufficientSource_translates (L : TwistedLattice V T)
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    {e : FinPlace K₀ → ℝ} {δ : ℝ}
    (he_nonneg : ∀ v : FinPlace K₀, 0 ≤ e v)
    (he_sum : ∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) →
      ∑ l ∈ U, avgOverPrimesAbove K₀ l e * Real.log l ≤ δ)
    {M_global : Set U_src} {κ : Type} (t : Finset κ) (A : κ → U_src →ₗ[ℂ] V)
    (h_local : ∀ s ∈ t, ∀ ι : PrimePadicIso,
      ∃ (M S : Submodule ι.integers U_src) (z : ι.integers),
        M_global ⊆ M ∧
        ((ι.prime : ℕ) : ℝ) ^ (-e (ι.placeBelow K₀)) ≤ ‖ι.iso (z : ℂ)‖ ∧
        ColengthDvd M S z ∧
        ∀ φ ∈ S, A s φ ∈ L.integralVectors ι)
    {n : ℕ} {y : Fin n → V} (hy : ∀ i : Fin n, ∃ s ∈ t, y i ∈ A s '' M_global) :
    L.IndexLe y (#t * δ) :=
  TwistedLattice.indexLe_card_mul t
    (fun s hs _ _ hz ↦ indexLe_of_sufficientSource L K₀ he_nonneg he_sum (A s) (h_local s hs) hz)
    hy

/-! #### End-to-end global-lattice-to-`TwistedLattice.IndexLe` theorem over a model field `K₀ ⊆ ℂ` -/

/-- Restricting scalars along `R → S` can only increase `Module.length`: every strict chain of
`S`-submodules is a strict chain of `R`-submodules. -/
private lemma length_le_of_restrictScalars (R S : Type*) {X : Type*}
    [Ring R] [Ring S] [AddCommGroup X] [Module R X] [Module S X]
    [SMul R S] [IsScalarTower R S X] :
    Module.length S X ≤ Module.length R X := by
  let f : Submodule S X ↪o Submodule R X :=
    { toFun := Submodule.restrictScalars R
      inj' _ _ h := by ext x; exact SetLike.ext_iff.1 h x
      map_rel_iff' := Iff.rfl }
  have h := Order.krullDim_le_of_strictMono f f.strictMono
  unfold Module.length
  exact WithBot.coe_le_coe.1 (by simpa only [WithBot.coe_unbot] using h)

/-- Any finitely generated `𝓞 K₀`-module killed by a nonzero natural number `(D : 𝓞 K₀)` is
finite and hence has finite `𝓞 K₀`-length. -/
private lemma length_lt_top_of_fg_of_nat_smul {K₀ : Type} [Field K₀] [NumberField K₀]
    {D : ℕ} (hD : D ≠ 0) {Q : Type*} [AddCommGroup Q] [Module (𝓞 K₀) Q]
    [Module.Finite (𝓞 K₀) Q] (h_ann : ∀ q : Q, (D : 𝓞 K₀) • q = 0) :
    Module.length (𝓞 K₀) Q < ⊤ := by
  have : Finite (𝓞 K₀ ⧸ Ideal.span {(D : 𝓞 K₀)}) := by
    have h_ne : Ideal.span {(D : 𝓞 K₀)} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Nat.cast_ne_zero.2 hD
    exact Ideal.finiteQuotientOfFreeOfNeBot _ h_ne
  have : Finite Q := by
    obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin (R := 𝓞 K₀) (M := Q)
    let f : (Fin k → 𝓞 K₀ ⧸ Ideal.span {(D : 𝓞 K₀)}) → Q :=
      fun c ↦ ∑ i : Fin k, Quotient.out (c i) • g i
    have hf_surj : Function.Surjective f := by
      intro q
      have hq : q ∈ Submodule.span (𝓞 K₀) (Set.range g) := hg ▸ Submodule.mem_top
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 K₀)).1 hq
      refine ⟨fun i ↦ Ideal.Quotient.mk _ (c i), Finset.sum_congr rfl fun i _ ↦ ?_⟩
      have h_diff : Quotient.out (Ideal.Quotient.mk (Ideal.span {(D : 𝓞 K₀)}) (c i)) - c i ∈
          Ideal.span {(D : 𝓞 K₀)} :=
        Ideal.Quotient.eq.1 (Quotient.out_eq _)
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 h_diff
      have h0 : (Quotient.out (Ideal.Quotient.mk (Ideal.span {(D : 𝓞 K₀)}) (c i)) - c i) •
          g i = 0 := by
        rw [hr, mul_comm, mul_smul, h_ann, smul_zero]
      exact sub_eq_zero.1 (by rwa [sub_smul] at h0)
    exact Finite.of_surjective f hf_surj
  have hfl : IsFiniteLength (𝓞 K₀) Q :=
    isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩
  exact (length_ne_top_iff.2 hfl).lt_top

/-- **End-to-end multi-prime Section 2 model-field global-lattice consumer (PR `#1401`
`global-volume-consumer-audit.md` §2 lines 51–138):**
given a model field `K₀ ⊆ ℂ` (`[NumberField K₀]`), ANY nonzero rational integer `D_ann : ℕ`
(simultaneously covering exceptional primes `p < x₁` and the terminal prime `N`), a finitely
generated `𝓞 K₀`-lattice `M` inside a `ℂ`-vector space `U_src`, and a global sufficient submodule
`S ≤ M` containing `(D_ann : 𝓞 K₀) • M` (e.g. `S = globalSufficientSource U A M`, requiring no
principal-ideal assumption), suppose that for every translate `s ∈ t` (`A_tr s : U_src →ₗ[ℂ] V`)
and every `ι : PrimePadicIso`, `A_tr s` carries `S` into `L.integralVectors ι` (note that at
primes `ι.prime ∤ D_ann`, `(D_ann : ι.integers)` is automatically a unit, so `M` itself maps into
`L.integralVectors ι` with no separate off-support hypothesis needed).

Then every finite family `y` of translated source forms in `⋃ s ∈ t, A_tr s '' M` satisfies:
`L.IndexLe y (#t * (Real.log (Nat.card (M ⧸ S.submoduleOf M)) / finrank ℚ K₀))`
(witnessed over `K₀` with the EXACT unrounded normalized-length profile `λ_w = ℓ_w / e_w` across
all primes `l ∣ D_ann`, and preserved with zero loss under every finite extension `L_ext ≥ K₀`). -/
theorem indexLe_of_globalSufficientSource_translates (L : TwistedLattice V T)
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    [Module (𝓞 K₀) U_src] [IsScalarTower (𝓞 K₀) ℂ U_src]
    {D_ann : ℕ} (hD : D_ann ≠ 0)
    {M S : Submodule (𝓞 K₀) U_src} (hM : M.FG)
    (h_pow : (D_ann : 𝓞 K₀) • M ≤ S)
    {κ : Type} (t : Finset κ) (A_tr : κ → U_src →ₗ[ℂ] V)
    (h_int : ∀ s ∈ t, ∀ ι : PrimePadicIso, ∀ φ ∈ S, A_tr s φ ∈ L.integralVectors ι)
    {n : ℕ} {y : Fin n → V} (hy : ∀ i : Fin n, ∃ s ∈ t, y i ∈ A_tr s '' (M : Set U_src)) :
    L.IndexLe y (#t * (Real.log (Nat.card (M ⧸ S.submoduleOf M) : ℝ) / Module.finrank ℚ K₀)) := by
  classical
  let Q := M ⧸ S.submoduleOf M
  have h_ann : ∀ q : Q, (D_ann : 𝓞 K₀) • q = 0 := fun q ↦ by
    obtain ⟨⟨x, hxM⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact h_pow (Submodule.smul_mem_pointwise_smul x _ M hxM)
  have : Module.Finite (𝓞 K₀) M := Module.Finite.iff_fg.2 hM
  have : Module.Finite (𝓞 K₀) Q := Module.Finite.quotient (𝓞 K₀) (S.submoduleOf M)
  have hQ_lt : Module.length (𝓞 K₀) Q < ⊤ := length_lt_top_of_fg_of_nat_smul hD h_ann
  let ℓ : FinPlace K₀ → ℕ := fun w ↦
    (Module.length (𝓞 K₀) (primaryPart w (expOfNat D_ann w) Q)).toNat
  let e_prof : FinPlace K₀ → ℝ := fun w ↦
    if w ∈ placesOfNat K₀ D_ann then normalizedLength K₀ ℓ w else 0
  have he_nonneg (w : FinPlace K₀) : 0 ≤ e_prof w := by
    dsimp only [e_prof, normalizedLength]
    split_ifs <;> positivity
  have he_sum (U : Finset ℕ) (hU : ∀ l ∈ U, l.Prime) :
      ∑ l ∈ U, avgOverPrimesAbove K₀ l e_prof * Real.log l ≤
        Real.log (Nat.card Q : ℝ) / Module.finrank ℚ K₀ := by
    rw [log_card_quotient_div_finrank_eq hD h_ann hQ_lt]
    have h_term (l : ℕ) (hl : l ∈ U) :
        avgOverPrimesAbove K₀ l e_prof * Real.log l =
          if l ∈ D_ann.primeFactors then
            avgOverPrimesAbove K₀ l (normalizedLength K₀ ℓ) * Real.log l
          else 0 := by
      split_ifs with hlD
      · congr 1
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hw_pl : w ∈ placesOfNat K₀ D_ann := mem_placesOfNat_iff.2 ⟨l, hlD, hw⟩
        simp [e_prof, hw_pl]
      · have h0 : avgOverPrimesAbove K₀ l e_prof = 0 := by
          refine Finset.sum_eq_zero fun w hw ↦ ?_
          have hw_not : w ∉ placesOfNat K₀ D_ann := by
            intro hwD
            obtain ⟨l', hl'D, hw'⟩ := mem_placesOfNat_iff.1 hwD
            have h1 := absNorm_comap_of_mem_finPlacesAbove (hU l hl) hw
            have h2 := absNorm_comap_of_mem_finPlacesAbove (Nat.prime_of_mem_primeFactors hl'D) hw'
            exact hlD ((h1.symm.trans h2) ▸ hl'D)
          simp [e_prof, hw_not]
        simp [h0]
    rw [Finset.sum_congr rfl h_term, ← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ (Finset.mem_filter.1 hl).2) ?_
    intro l hl _
    exact mul_nonneg
      (avgOverPrimesAbove_nonneg K₀ l fun w ↦ by unfold normalizedLength; positivity)
      (Real.log_nonneg (mod_cast (Nat.prime_of_mem_primeFactors hl).one_le))
  refine indexLe_of_sufficientSource_translates L K₀ he_nonneg he_sum t A_tr (fun s hs ι ↦ ?_) hy
  have hp_prime : (ι.prime : ℕ).Prime := ι.prime.prop
  have : Fact (ι.prime : ℕ).Prime := ⟨hp_prime⟩
  by_cases hιD : (ι.prime : ℕ) ∈ D_ann.primeFactors
  · let w : FinPlace K₀ := ι.placeBelow K₀
    have hw_p : w ∈ finPlacesAbove K₀ ι.prime :=
      (mem_finPlacesAbove_iff hp_prime).2 (natCast_mem_placeOfEmb (σ := (ι.emb K₀).toRingHom))
    have hw_pl : w ∈ placesOfNat K₀ D_ann := mem_placesOfNat_iff.2 ⟨ι.prime, hιD, hw_p⟩
    -- Work in the DVR `O_w = Localization.AtPrime w.asIdeal` and lift into `ι.integers`.
    let O_w := Localization.AtPrime w.asIdeal
    have h_int_mem (a : 𝓞 K₀) : ((a : K₀) : ℂ) ∈ ι.integers := by
      rw [Valuation.mem_valuationSubring_iff]
      change (‖ι.place.ιₚ ((a : K₀) : ℂ)‖₊ : NNReal) ≤ 1
      rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm, ι.norm_place]
      exact norm_le_one_of_isIntegral (ι.emb K₀).toRingHom a.prop
    let g_int : 𝓞 K₀ →+* ι.integers :=
      RingHom.codRestrict (K₀.val.toRingHom.comp (algebraMap (𝓞 K₀) K₀)) ι.integers h_int_mem
    have hg_unit (y : w.asIdeal.primeCompl) : IsUnit (g_int y.1) := by
      have hy_not : y.1 ∉ w.asIdeal := y.2
      have hy_norm : ‖ι.place.ιₚ ((y.1 : K₀) : ℂ)‖ = 1 := by
        have hle : ‖ι.place.ιₚ ((y.1 : K₀) : ℂ)‖ ≤ 1 := by
          rw [ι.norm_place]; exact norm_le_one_of_isIntegral (ι.emb K₀).toRingHom y.1.prop
        have hnotlt : ¬‖ι.place.ιₚ ((y.1 : K₀) : ℂ)‖ < 1 := fun hlt ↦ by
          have hlt' : ‖(ι.emb K₀).toRingHom (y.1 : K₀)‖ < 1 := by
            change ‖ι.iso ((y.1 : K₀) : ℂ)‖ < 1
            rwa [← ι.norm_place]
          exact hy_not ((mem_placeOfEmb (σ := (ι.emb K₀).toRingHom) y.1).2 hlt')
        exact le_antisymm hle (not_lt.1 hnotlt)
      have hy_ne : ((y.1 : K₀) : ℂ) ≠ 0 := by
        intro h0; rw [h0, map_zero, norm_zero] at hy_norm; exact zero_ne_one hy_norm
      have hy_inv_mem : ((y.1 : K₀) : ℂ)⁻¹ ∈ ι.integers := by
        rw [Valuation.mem_valuationSubring_iff]
        change (‖ι.place.ιₚ (((y.1 : K₀) : ℂ)⁻¹)‖₊ : NNReal) ≤ 1
        rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm, map_inv₀, norm_inv, hy_norm, inv_one]
      exact ⟨⟨g_int y.1, ⟨((y.1 : K₀) : ℂ)⁻¹, hy_inv_mem⟩, Subtype.ext (mul_inv_cancel₀ hy_ne),
        Subtype.ext (inv_mul_cancel₀ hy_ne)⟩, rfl⟩
    let φ_O : O_w →+* ι.integers := IsLocalization.lift (M := w.asIdeal.primeCompl) hg_unit
    have hφ_comp (a : 𝓞 K₀) : φ_O (algebraMap (𝓞 K₀) O_w a) = g_int a :=
      IsLocalization.lift_eq hg_unit a
    let : Algebra O_w ι.integers := φ_O.toAlgebra
    let : Module O_w U_src := Module.compHom U_src (ι.integers.subtype.comp φ_O)
    have : IsScalarTower O_w ι.integers U_src :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have h_smul_Ow (a : 𝓞 K₀) (x : U_src) : a • x = (algebraMap (𝓞 K₀) O_w a) • x := by
      change a • x = ((φ_O (algebraMap (𝓞 K₀) O_w a) : ι.integers) : ℂ) • x
      rw [hφ_comp]
      change a • x = ((a : K₀) : ℂ) • x
      exact (algebraMap_smul ℂ a x).symm
    let M_w : Submodule O_w U_src := Submodule.span O_w (M : Set U_src)
    let S_w : Submodule O_w U_src := Submodule.span O_w (S : Set U_src)
    have hM_w_fg : M_w.FG := by
      obtain ⟨k, Φ, hΦ⟩ := fg_iff_exists_fin_generating_family.1 hM
      refine ⟨Finset.univ.image Φ, ?_⟩
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      refine le_antisymm
        (Submodule.span_mono fun _ ⟨i, hi⟩ ↦ hΦ ▸ hi ▸ Submodule.subset_span ⟨i, rfl⟩)
        (Submodule.span_le.2 fun x hxM ↦ ?_)
      rw [← hΦ] at hxM
      refine Submodule.span_induction
        (p := fun y _ ↦ y ∈ Submodule.span O_w (Set.range Φ))
        (fun y hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _)
        (fun _ _ _ _ hu hv ↦ Submodule.add_mem _ hu hv) (fun a y _ hy ↦ ?_) hxM
      rw [h_smul_Ow]
      exact Submodule.smul_mem _ (algebraMap (𝓞 K₀) O_w a) hy
    have h_rel_le : relLength M_w S_w ≤ ℓ w := by
      let J : FinPlace K₀ → Ideal (𝓞 K₀) := fun w' ↦ w'.asIdeal ^ expOfNat D_ann w'
      have h_prod_J : ∏ w' ∈ placesOfNat K₀ D_ann, J w' = Ideal.span {(D_ann : 𝓞 K₀)} :=
        (span_natCast_eq_prod_placesOfNat K₀ hD).symm
      have h_cop : IsCoprime (J w) (∏ w' ∈ (placesOfNat K₀ D_ann).erase w, J w') :=
        IsCoprime.prod_right fun w' hw' ↦ IsCoprime.pow <|
          Ideal.isCoprime_iff_sup_eq.2 <| w.isMaximal.coprime_of_ne w'.isMaximal
            (fun h ↦ (Finset.ne_of_mem_erase hw').symm (HeightOneSpectrum.ext h))
      obtain ⟨u, hu, r, hr, hur⟩ := Submodule.mem_sup.1 (by
        rw [Ideal.isCoprime_iff_sup_eq.1 h_cop]; exact Submodule.mem_top : (1 : 𝓞 K₀) ∈ _)
      have h_exp_pos : 0 < expOfNat D_ann w := by
        rw [expOfNat, absNorm_comap_of_mem_finPlacesAbove hp_prime hw_p]
        exact mul_pos
          (Nat.Prime.factorization_pos_of_dvd hp_prime hD (Nat.dvd_of_mem_primeFactors hιD))
          (w.asIdeal.ramificationIdx_pos ℤ)
      have hr_not_w : r ∉ w.asIdeal := by
        intro hrw
        have hu_w : u ∈ w.asIdeal := (Ideal.pow_le_self h_exp_pos.ne') hu
        exact w.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ (by
          rw [← hur]; exact w.asIdeal.add_mem hu_w hrw) isUnit_one)
      have hr_unit : IsUnit (algebraMap (𝓞 K₀) O_w r) :=
        IsLocalization.map_units O_w (⟨r, hr_not_w⟩ : w.asIdeal.primeCompl)
      let : Module (𝓞 K₀) (M_w ⧸ S_w.submoduleOf M_w) :=
        Module.compHom (M_w ⧸ S_w.submoduleOf M_w) (algebraMap (𝓞 K₀) O_w)
      have : IsScalarTower (𝓞 K₀) O_w (M_w ⧸ S_w.submoduleOf M_w) :=
        ⟨fun a b x ↦ by
          rw [Algebra.smul_def, mul_smul]
          rfl⟩
      let g_aux : M →ₗ[𝓞 K₀] (M_w ⧸ S_w.submoduleOf M_w) :=
        { toFun x := Submodule.Quotient.mk ⟨x.1, Submodule.subset_span x.2⟩
          map_add' _ _ := rfl
          map_smul' a x := by
            change Submodule.Quotient.mk (p := S_w.submoduleOf M_w)
                ⟨a • x.1, Submodule.subset_span (M.smul_mem a x.2)⟩ =
              (algebraMap (𝓞 K₀) O_w a) • Submodule.Quotient.mk (p := S_w.submoduleOf M_w)
                ⟨x.1, Submodule.subset_span x.2⟩
            rw [← Submodule.Quotient.mk_smul]
            have h_sub : (⟨a • x.1, Submodule.subset_span (M.smul_mem a x.2)⟩ : M_w) =
                (algebraMap (𝓞 K₀) O_w a) • (⟨x.1, Submodule.subset_span x.2⟩ : M_w) :=
              Subtype.ext (h_smul_Ow a x.1)
            exact congrArg (Submodule.Quotient.mk (p := S_w.submoduleOf M_w)) h_sub }
      have hg_ker : S.submoduleOf M ≤ LinearMap.ker g_aux := fun x hx ↦ by
        rw [LinearMap.mem_ker]
        exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hx)
      let g : Q →ₗ[𝓞 K₀] (M_w ⧸ S_w.submoduleOf M_w) := Submodule.liftQ _ g_aux hg_ker
      let g_prim : primaryPart w (expOfNat D_ann w) Q →ₗ[𝓞 K₀] (M_w ⧸ S_w.submoduleOf M_w) :=
        g.comp (primaryPart w (expOfNat D_ann w) Q).subtype
      have hg_surj : Function.Surjective g_prim := by
        intro q_w
        obtain ⟨⟨y, hyMw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q_w
        have h_clear (z : U_src) (hz : z ∈ M_w) :
            ∃ (s : 𝓞 K₀), s ∉ w.asIdeal ∧ s • z ∈ M := by
          refine Submodule.span_induction
            (p := fun z _ ↦ ∃ s : 𝓞 K₀, s ∉ w.asIdeal ∧ s • z ∈ M) ?_ ?_ ?_ ?_ hz
          · intro x hxM
            exact ⟨1, fun h1 ↦ w.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),
              by simpa⟩
          · exact ⟨1, fun h1 ↦ w.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),
              by simp⟩
          · rintro z₁ z₂ _ _ ⟨s₁, hs₁, hz₁⟩ ⟨s₂, hs₂, hz₂⟩
            refine ⟨s₁ * s₂, w.isPrime.mul_notMem hs₁ hs₂, ?_⟩
            rw [smul_add, mul_comm s₁ s₂, mul_smul, mul_comm s₂ s₁, mul_smul]
            exact M.add_mem (M.smul_mem s₂ hz₁) (M.smul_mem s₁ hz₂)
          · rintro a z _ ⟨s, hs, hz⟩
            obtain ⟨⟨num, ⟨den, hden⟩⟩, h_eq⟩ := IsLocalization.surj w.asIdeal.primeCompl a
            refine ⟨den * s, w.isPrime.mul_notMem hden hs, ?_⟩
            have h_mul : (den * s) • (a • z) = num • (s • z) := by
              rw [h_smul_Ow (den * s), map_mul, mul_smul,
                smul_comm (algebraMap (𝓞 K₀) O_w s) a z, ← mul_smul,
                mul_comm (algebraMap (𝓞 K₀) O_w den) a]
              have h_eq' : a * algebraMap (𝓞 K₀) O_w den = algebraMap (𝓞 K₀) O_w num := h_eq
              rw [h_eq', ← h_smul_Ow num, ← h_smul_Ow s]
            rw [h_mul]
            exact M.smul_mem num hz
        obtain ⟨s, hs_not, hsyM⟩ := h_clear y hyMw
        have hsr_not : s * r ∉ w.asIdeal := w.isPrime.mul_notMem hs_not hr_not_w
        have hsr_cop : IsCoprime (Ideal.span {s * r}) (J w) := by
          have h_cop1 : IsCoprime (Ideal.span {s * r}) w.asIdeal := by
            rw [Ideal.isCoprime_iff_sup_eq]
            by_contra h_ne
            have h_eq := w.isMaximal.eq_of_le h_ne le_sup_right
            exact hsr_not (h_eq ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
          exact h_cop1.pow_right
        obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := Submodule.mem_sup.1 (by
          rw [Ideal.isCoprime_iff_sup_eq.1 hsr_cop]; exact Submodule.mem_top : (1 : 𝓞 K₀) ∈ _)
        obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 hv₁
        let q : Q := (t * r) • Submodule.Quotient.mk (p := S.submoduleOf M) ⟨s • y, hsyM⟩
        have hq_prim : q ∈ primaryPart w (expOfNat D_ann w) Q := by
          intro a ha
          change a • ((t * r) • Submodule.Quotient.mk _) = 0
          rw [smul_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
          have h_mem_prod : a * (t * r) ∈ ∏ w' ∈ placesOfNat K₀ D_ann, J w' := by
            rw [← Finset.mul_prod_erase (placesOfNat K₀ D_ann) J hw_pl]
            have : a * (t * r) = (a * t) * r := by ring
            rw [this]
            exact Ideal.mul_mem_mul ((J w).mul_mem_right t ha) hr
          rw [h_prod_J, Ideal.mem_span_singleton] at h_mem_prod
          obtain ⟨c, hc⟩ := h_mem_prod
          change (a * (t * r)) • (s • y) ∈ S
          rw [hc, mul_comm, mul_smul]
          exact S.smul_mem c (h_pow (Submodule.smul_mem_pointwise_smul _ _ M hsyM))
        refine ⟨⟨q, hq_prim⟩, ?_⟩
        have hg_val : g_prim ⟨q, hq_prim⟩ =
            Submodule.Quotient.mk (p := S_w.submoduleOf M_w) ⟨(t * r) • (s • y), by
              rw [h_smul_Ow]; exact M_w.smul_mem _ (Submodule.subset_span hsyM)⟩ := by
          change g ((t * r) • Submodule.Quotient.mk (p := S.submoduleOf M) ⟨s • y, hsyM⟩) = _
          rw [map_smul]
          change (algebraMap (𝓞 K₀) O_w (t * r)) •
            Submodule.Quotient.mk (p := S_w.submoduleOf M_w) ⟨s • y, _⟩ = _
          rw [← Submodule.Quotient.mk_smul]
          exact congrArg (Submodule.Quotient.mk (p := S_w.submoduleOf M_w))
            (Subtype.ext (h_smul_Ow (t * r) (s • y)).symm)
        rw [hg_val, Submodule.Quotient.eq]
        change (t * r) • (s • y) - y ∈ S_w
        have h_diff_eq : (t * r) • (s • y) - y = (-v₂ : 𝓞 K₀) • y := by
          have h_tr : (t * r) • (s • y) = v₁ • y := by
            rw [smul_smul]; congr 1; rw [ht]; ring
          rw [h_tr, show v₁ • y - y = (v₁ - 1) • y by rw [sub_smul, one_smul]]
          congr 1
          linear_combination hv12
        rw [h_diff_eq]
        have hv2_r : v₂ * r ∈ Ideal.span {(D_ann : 𝓞 K₀)} := by
          rw [← h_prod_J, ← Finset.mul_prod_erase (placesOfNat K₀ D_ann) J hw_pl]
          exact Ideal.mul_mem_mul hv₂ hr
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hv2_r
        have h_pow_w : ∀ z ∈ M_w, (D_ann : 𝓞 K₀) • z ∈ S_w := by
          intro z hz
          refine Submodule.span_induction
            (p := fun z _ ↦ (D_ann : 𝓞 K₀) • z ∈ S_w) ?_ ?_ ?_ ?_ hz
          · intro x hxM
            exact Submodule.subset_span (h_pow (Submodule.smul_mem_pointwise_smul x _ M hxM))
          · simp
          · intro z₁ z₂ _ _ h₁ h₂; rw [smul_add]; exact S_w.add_mem h₁ h₂
          · intro a z _ hz
            rw [h_smul_Ow, smul_comm, ← h_smul_Ow]
            exact S_w.smul_mem a hz
        obtain ⟨u_r, hu_r⟩ := hr_unit
        have h_rw : (-v₂ : 𝓞 K₀) • y =
            (-u_r⁻¹.val * algebraMap (𝓞 K₀) O_w c) • ((D_ann : 𝓞 K₀) • y) := by
          rw [h_smul_Ow (-v₂), h_smul_Ow (D_ann : 𝓞 K₀), smul_smul]
          congr 1
          have h_v2r : algebraMap (𝓞 K₀) O_w v₂ * algebraMap (𝓞 K₀) O_w r =
              algebraMap (𝓞 K₀) O_w (D_ann : 𝓞 K₀) * algebraMap (𝓞 K₀) O_w c := by
            rw [← map_mul, ← map_mul, hc]
          calc algebraMap (𝓞 K₀) O_w (-v₂)
              = -(algebraMap (𝓞 K₀) O_w v₂ * (u_r.val * u_r⁻¹.val)) := by simp
            _ = -((algebraMap (𝓞 K₀) O_w v₂ * algebraMap (𝓞 K₀) O_w r) * u_r⁻¹.val) := by
                  rw [hu_r]; ring
            _ = -((algebraMap (𝓞 K₀) O_w (D_ann : 𝓞 K₀) * algebraMap (𝓞 K₀) O_w c) *
                    u_r⁻¹.val) := by rw [h_v2r]
            _ = -u_r⁻¹.val * algebraMap (𝓞 K₀) O_w c * algebraMap (𝓞 K₀) O_w (D_ann : 𝓞 K₀) := by
                  ring
        rw [h_rw]
        exact S_w.smul_mem _ (h_pow_w y hyMw)
      have h_len_le1 : Module.length O_w (M_w ⧸ S_w.submoduleOf M_w) ≤
          Module.length (𝓞 K₀) (M_w ⧸ S_w.submoduleOf M_w) :=
        length_le_of_restrictScalars (𝓞 K₀) O_w
      have h_len_le2 : Module.length (𝓞 K₀) (M_w ⧸ S_w.submoduleOf M_w) ≤
          Module.length (𝓞 K₀) (primaryPart w (expOfNat D_ann w) Q) :=
        Module.length_le_of_surjective g_prim hg_surj
      have hw_lt : Module.length (𝓞 K₀) (primaryPart w (expOfNat D_ann w) Q) < ⊤ :=
        (Module.length_le_of_injective (primaryPart w (expOfNat D_ann w) Q).subtype
          (primaryPart w (expOfNat D_ann w) Q).injective_subtype).trans_lt hQ_lt
      have h_coe : ((ℓ w : ℕ) : ℕ∞) = Module.length (𝓞 K₀) (primaryPart w (expOfNat D_ann w) Q) :=
        ENat.natCast_toNat hw_lt.ne
      rw [h_coe]
      exact h_len_le1.trans h_len_le2
    -- Pick a uniformiser `ϖ_w` of the DVR `O_w`, apply `ColengthDvd.of_relLength_le` &
    -- `ColengthDvd.span_extend`, and compute `‖ι (φ_O ϖ_w)‖ = p ^ (-1 / e_w)` from
    -- `(p : O_w) * u_p = ϖ_w ^ e_w`.
    have : IsDiscreteValuationRing O_w :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K₀) w.ne_bot O_w
    obtain ⟨ϖ_w, hϖ_irr⟩ := IsDiscreteValuationRing.exists_irreducible O_w
    have h_col_w : ColengthDvd M_w S_w (ϖ_w ^ ℓ w) :=
      ColengthDvd.of_relLength_le hϖ_irr h_rel_le
    have h_col_ι : ColengthDvd (Submodule.span ι.integers (M_w : Set U_src))
        (Submodule.span ι.integers (S_w : Set U_src)) (algebraMap O_w ι.integers (ϖ_w ^ ℓ w)) :=
      h_col_w.span_extend hM_w_fg
    set e_w : ℕ := w.asIdeal.ramificationIdx ℤ
    have he_pos : 0 < e_w := w.asIdeal.ramificationIdx_pos ℤ
    have h_span_p : Ideal.span {((ι.prime : ℕ) : O_w)} = Ideal.span {ϖ_w ^ e_w} := by
      have h_map_p : Ideal.map (algebraMap (𝓞 K₀) O_w) (Ideal.span {((ι.prime : ℕ) : 𝓞 K₀)}) =
          Ideal.span {((ι.prime : ℕ) : O_w)} := by simp [Ideal.map_span]
      have h_map_w : Ideal.map (algebraMap (𝓞 K₀) O_w) w.asIdeal = Ideal.span {ϖ_w} := by
        rw [IsLocalization.AtPrime.map_eq_maximalIdeal w.asIdeal O_w,
          (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ_w).1 hϖ_irr]
      have h_map_other (w' : FinPlace K₀) (hw' : w' ∈ (finPlacesAbove K₀ ι.prime).erase w) :
          Ideal.map (algebraMap (𝓞 K₀) O_w) (w'.asIdeal ^ w'.asIdeal.ramificationIdx ℤ) = ⊤ := by
        have hne : w' ≠ w := Finset.ne_of_mem_erase hw'
        have h_not_le : ¬w'.asIdeal ≤ w.asIdeal := fun hle ↦
          hne (HeightOneSpectrum.ext (w'.isMaximal.eq_of_le w.isMaximal.ne_top hle))
        obtain ⟨x, hx_w', hx_not⟩ := IsConcreteLE.not_le_iff_exists.1 h_not_le
        rw [Ideal.map_pow, Ideal.eq_top_of_isUnit_mem _
          (Ideal.mem_map_of_mem _ hx_w')
          (IsLocalization.map_units O_w (⟨x, hx_not⟩ : w.asIdeal.primeCompl)), top_pow]
      have h_map_prod : Ideal.map (algebraMap (𝓞 K₀) O_w)
            (∏ w' ∈ (finPlacesAbove K₀ ι.prime).erase w, w'.asIdeal ^ w'.asIdeal.ramificationIdx ℤ) =
          ∏ w' ∈ (finPlacesAbove K₀ ι.prime).erase w,
            Ideal.map (algebraMap (𝓞 K₀) O_w) (w'.asIdeal ^ w'.asIdeal.ramificationIdx ℤ) :=
        map_prod (Ideal.mapHom (algebraMap (𝓞 K₀) O_w)) _ _
      rw [← h_map_p, span_natCast_eq_prod_pow_ramificationIdx K₀,
        ← Finset.mul_prod_erase (finPlacesAbove K₀ ι.prime) _ hw_p, Ideal.map_mul, Ideal.map_pow,
        h_map_w, h_map_prod,
        Finset.prod_eq_one (fun w' hw' ↦ (h_map_other w' hw').trans Ideal.one_eq_top.symm),
        mul_one, Ideal.span_singleton_pow]
    obtain ⟨u_p, hu_p⟩ := Ideal.span_singleton_eq_span_singleton.1 h_span_p
    have h_norm_ϖ : ‖ι.iso ((φ_O ϖ_w : ι.integers) : ℂ)‖ =
        ((ι.prime : ℕ) : ℝ) ^ (-(1 : ℝ) / (e_w : ℝ)) := by
      have h_eq_ι : ((ι.prime : ℕ) : ι.integers) * φ_O u_p.val = (φ_O ϖ_w) ^ e_w := by
        rw [← map_natCast φ_O ι.prime, ← map_mul, hu_p, map_pow]
      have hu_unit : IsUnit (φ_O u_p.val) := u_p.isUnit.map φ_O
      have hu_norm : ‖ι.iso ((φ_O u_p.val : ι.integers) : ℂ)‖ = 1 := by
        obtain ⟨v, hv⟩ := hu_unit
        have h1 : ‖ι.iso ((v.val : ι.integers) : ℂ)‖ ≤ 1 := by
          rw [← ι.norm_place]; exact NNReal.coe_le_coe.2 v.val.prop
        have h2 : ‖ι.iso ((v⁻¹.val : ι.integers) : ℂ)‖ ≤ 1 := by
          rw [← ι.norm_place]; exact NNReal.coe_le_coe.2 v⁻¹.val.prop
        have hmul : ‖ι.iso ((v.val : ι.integers) : ℂ)‖ *
            ‖ι.iso ((v⁻¹.val : ι.integers) : ℂ)‖ = 1 := by
          rw [← norm_mul, ← map_mul]
          have : ((v.val : ι.integers) : ℂ) * ((v⁻¹.val : ι.integers) : ℂ) = 1 := by
            exact_mod_cast congrArg Subtype.val v.mul_inv
          rw [this, map_one, norm_one]
        rw [← hv]
        nlinarith [norm_nonneg (ι.iso ((v.val : ι.integers) : ℂ)),
          norm_nonneg (ι.iso ((v⁻¹.val : ι.integers) : ℂ))]
      have h_pow_norm : ‖ι.iso ((φ_O ϖ_w : ι.integers) : ℂ)‖ ^ e_w = ((ι.prime : ℕ) : ℝ)⁻¹ := by
        have h_coe : ((ι.prime : ℕ) : ℂ) * ((φ_O u_p.val : ι.integers) : ℂ) =
            ((φ_O ϖ_w : ι.integers) : ℂ) ^ e_w := by
          exact_mod_cast congrArg Subtype.val h_eq_ι
        have h_n := congrArg (fun z : ℂ ↦ ‖ι.iso z‖) h_coe
        simp only [map_mul, map_pow, norm_mul, norm_pow, hu_norm, mul_one] at h_n
        have h_p_norm : ‖ι.iso ((ι.prime : ℕ) : ℂ)‖ = ((ι.prime : ℕ) : ℝ)⁻¹ := by
          rw [← ι.norm_place, map_natCast, norm_p_eq_inv]
        rw [h_p_norm] at h_n
        exact h_n.symm
      have h_rpow : ‖ι.iso ((φ_O ϖ_w : ι.integers) : ℂ)‖ =
          (‖ι.iso ((φ_O ϖ_w : ι.integers) : ℂ)‖ ^ e_w) ^ ((e_w : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
          mul_inv_cancel₀ (Nat.cast_ne_zero.2 he_pos.ne'), Real.rpow_one]
      rw [h_rpow, h_pow_norm, ← Real.rpow_neg_one, ← Real.rpow_mul (Nat.cast_nonneg _),
        neg_one_mul, neg_div, one_div]
    refine ⟨Submodule.span ι.integers (M_w : Set U_src), Submodule.span ι.integers (S_w : Set U_src),
      algebraMap O_w ι.integers (ϖ_w ^ ℓ w),
      fun φ hφ ↦ Submodule.subset_span (Submodule.subset_span hφ), ?_, h_col_ι, ?_⟩
    · have h_norm : ‖ι.iso ((algebraMap O_w ι.integers (ϖ_w ^ ℓ w) : ι.integers) : ℂ)‖ =
          ((ι.prime : ℕ) : ℝ) ^ (-e_prof w) := by
        have h_coe : ((algebraMap O_w ι.integers (ϖ_w ^ ℓ w) : ι.integers) : ℂ) =
            ((φ_O ϖ_w : ι.integers) : ℂ) ^ ℓ w := by
          change ((φ_O (ϖ_w ^ ℓ w) : ι.integers) : ℂ) = _
          rw [map_pow]; rfl
        rw [h_coe, map_pow, norm_pow, h_norm_ϖ,
          ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1
        simp only [e_prof, hw_pl, ↓reduceIte, normalizedLength, e_w]
        ring
      exact le_of_eq h_norm.symm
    · intro φ hφ
      refine Submodule.span_induction
        (p := fun ψ _ ↦ A_tr s ψ ∈ L.integralVectors ι) ?_ ?_ ?_ ?_ hφ
      · intro ψ hψSw
        refine Submodule.span_induction
          (p := fun ψ _ ↦ A_tr s ψ ∈ L.integralVectors ι) ?_ ?_ ?_ ?_ hψSw
        · exact fun x hxS ↦ h_int s hs ι x hxS
        · simp
        · intro x y _ _ hx hy; rw [map_add]; exact (L.integralVectors ι).add_mem hx hy
        · intro a x _ hx
          have h_smul : A_tr s (a • x) = (φ_O a) • A_tr s x := by
            have : a • x = ((φ_O a : ι.integers) : ℂ) • x := rfl
            rw [this, map_smul]; rfl
          rw [h_smul]
          exact (L.integralVectors ι).smul_mem _ hx
      · simp
      · intro x y _ _ hx hy; rw [map_add]; exact (L.integralVectors ι).add_mem hx hy
      · intro a x _ hx
        have h_smul : A_tr s (a • x) = a • A_tr s x := by
          have : a • x = (a : ℂ) • x := rfl
          rw [this, map_smul]; rfl
        rw [h_smul]
        exact (L.integralVectors ι).smul_mem a hx
  · have hw_not : ι.placeBelow K₀ ∉ placesOfNat K₀ D_ann := by
      intro hwD
      obtain ⟨l', hl'D, hw'⟩ := mem_placesOfNat_iff.1 hwD
      have h1 : Ideal.absNorm ((ι.placeBelow K₀).asIdeal.comap (algebraMap ℤ (𝓞 K₀))) = ι.prime :=
        absNorm_comap_placeOfEmb (ι.emb K₀)
      have h2 := absNorm_comap_of_mem_finPlacesAbove (Nat.prime_of_mem_primeFactors hl'D) hw'
      exact hιD ((h1.symm.trans h2) ▸ hl'D)
    have h_cop : Nat.Coprime (ι.prime : ℕ) D_ann :=
      hp_prime.coprime_iff_not_dvd.2 fun hdvd ↦ hιD (Nat.mem_primeFactors.2 ⟨hp_prime, hdvd, hD⟩)
    have hD_norm : ‖ι.place.ιₚ (D_ann : ℂ)‖ = 1 := by
      rw [map_natCast]
      exact h_cop.norm_natCast_eq_one ℂ_[ι.prime]
    have hD_inv_mem : ((D_ann : ℂ)⁻¹) ∈ ι.integers := by
      rw [Valuation.mem_valuationSubring_iff]
      change (‖ι.place.ιₚ ((D_ann : ℂ)⁻¹)‖₊ : NNReal) ≤ 1
      rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm, map_inv₀, norm_inv, hD_norm, inv_one]
    have hM_int (x : U_src) (hxM : x ∈ M) : A_tr s x ∈ L.integralVectors ι := by
      have hDx : A_tr s ((D_ann : 𝓞 K₀) • x) ∈ L.integralVectors ι :=
        h_int s hs ι _ (h_pow (Submodule.smul_mem_pointwise_smul x _ M hxM))
      have h_smul : A_tr s ((D_ann : 𝓞 K₀) • x) = (D_ann : ℂ) • A_tr s x := by
        rw [← algebraMap_smul ℂ (D_ann : 𝓞 K₀) x, map_smul]; simp
      have h_inv_smul : (⟨(D_ann : ℂ)⁻¹, hD_inv_mem⟩ : ι.integers) •
          ((D_ann : ℂ) • A_tr s x) = A_tr s x := by
        change (D_ann : ℂ)⁻¹ • ((D_ann : ℂ) • A_tr s x) = A_tr s x
        rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hD), one_smul]
      rw [h_smul] at hDx
      rw [← h_inv_smul]
      exact (L.integralVectors ι).smul_mem ⟨(D_ann : ℂ)⁻¹, hD_inv_mem⟩ hDx
    refine ⟨Submodule.span ι.integers (M : Set U_src), Submodule.span ι.integers (M : Set U_src),
      1, Submodule.subset_span, by simp [e_prof, hw_not], ColengthDvd.of_le le_rfl, fun φ hφ ↦ ?_⟩
    refine Submodule.span_induction
      (p := fun ψ _ ↦ A_tr s ψ ∈ L.integralVectors ι) ?_ ?_ ?_ ?_ hφ
    · exact fun x hxM ↦ hM_int x hxM
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact (L.integralVectors ι).add_mem hx hy
    · intro a x _ hx
      have h_smul : A_tr s (a • x) = a • A_tr s x := by
        have : a • x = (a : ℂ) • x := rfl
        rw [this, map_smul]; rfl
      rw [h_smul]
      exact (L.integralVectors ι).smul_mem a hx

end TwistedLatticeConsumer

end New.ModelField

end
