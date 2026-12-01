import New.Derivatives.Vacuum.RankOneMarkedTranslates
import New.UpperBound.Divisibility.ChainDatumExpansion
import New.UpperBound.Divisibility.SetupAtLevel
import New.UpperBound.Kernels.MarkedJetGauge
import New.UpperBound.Objects.CharactersAtLevel

/-!
# N-adic valuation of the lifts between the X_j at the level prime N

This file bounds how many powers of `N` the lifts between the `X_j` lose at the level prime `p = N`.
It first bounds the values of the lift characters at `N` and the loss of the direct datum on the
standard lattices. The lifts with data at `Σ_N` obey the rules of `IsSplitLevel.LiftLaw`. So on
ramified source forms the chain of glued double lifts is a scalar of bounded valuation times the
chain of direct lifts after `Up ^ (m / 2)`. Each direct lift loses at most `f b` powers of `N`. The
main result is that on ramified source forms `φ` with `Up ^ (m / 2) φ` integral for `L_0`, the
composite lift loses at most `2 m f b` powers of `N`.

Notions from other files:
* `Σ_N` is `D.nonInducedPlaces`, the places above `N` conjugate to the induced places;
* `diagN n S` is `diag (1, …, 1, N)` at the places in `S` and `1` at the others, and
  `δ_j = D.diagPointN j` is this matrix on `X_j` for `S` the set `D.piNPlaces` of places dividing
  `π`. It takes the standard lattice to `L_j` at `Σ_N`: if `e` is the last standard basis vector,
  the last vector of the basis of `L_j` is `N e` or `e` at each place, a unit times `π e`. The unit
  is the same for all `j`, and the direct datum and `Up` do not depend on it;
* `ιₚ` is the chosen embedding of `ℂ` into `ℂ_N`, and `D.chainChar ϑ i` is the character of lift
  `i`, from `X_{i-1}` to `X_i`;
* `schrodingerOpAt Ψ v` puts the function `Ψ` of matrices at `Σ_N` on the finite datum `v` of a
  lift;
* `directDatum` is the indicator of the integral matrices whose last column is the last basis vector
  modulo `N`, and `Up` is the operator `upOperator`;
* the data in `k.raises d d' C` give lifts that raise gauges from `d` to `d'` by a factor at most
  `C`.

## Relation to the literature

Denominators at the level prime N are traded for the operator `Up`. Related work: Z. Liu, Test
Schwartz functions at p for theta lifts of Hida families, arXiv 2510.21644, 2025; S. Rallis,
Langlands' functoriality and the Weil representation, 1982.
-/

namespace New.Data

/-! ## Values of the lift characters, and the direct datum on the standard lattices -/

section DirectDatum

open NumberField Finset Parameters Seesaw Ideal Quotient Space Kernel Real Matrix
  IsSplitLevel

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} (D : Data P) (ϑ : D.TameChar) [PadicPlace D.N]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
open scoped Classical in
/-- Let `E` be the CM field, `N` the level prime, `b` the weight and `m` the number of lifts of the
admissible data `D`, and let `ιₚ : ℂ →+* ℂ_[N]` be the chosen embedding. Each infinite place
`τ : D.Φ` of `E` induces through `ιₚ` a prime `D.inducedPlace τ` above `N`; their complex conjugates
form `Σ_N = D.nonInducedPlaces`. Let `χ` be the base change to `E` of the character
`D.chainChar ϑ i` of `U(1)`, the `i`-th character attached to the tame character `ϑ`, with
`i ≤ 2 m`. Let `g` be the matrix of size `n_j` that is `diag (1, …, 1, N)` at the places of `Σ_N` in
`S` and `1` at the other places of `Σ_N`. Then the `N`-adic absolute value of
`χ (det g) |det g| ^ (-k / 2)` is at most the product of one factor `N ^ (2 b)` for each `τ` whose
conjugate induced prime lies in `S`. -/
lemma norm_detCharAt_diagN_le {i : ℕ} (hi : i ≤ 2 * D.m) (k j : ℕ) (S : Finset (FinPlace D.E)) :
    ‖ιₚ (detCharAt (D.chainChar ϑ i).baseChange k
      (diagN (P := D.nonInducedPlaces) (D.InitIndex j) S))‖ ≤
      ∏ τ : D.Φ, if star (D.inducedPlace τ) ∈ S then (D.N : ℝ) ^ (2 * D.b) else 1 := by
  -- For `k = 0` the norm is a product over the infinite places `τ` of
  -- `‖(det g)_τ‖ ^ D.liftWeight i τ`, where `g = diagPoint j S`, `(det g)_τ` is `N⁻¹` or `1`, and
  -- `D.liftWeight i τ ≤ 2 b`.
  have h_place (τ : D.Φ) :
      ‖adeleExtension (ιₚ.comp (Φ τ)) (G.det (s := 1) (1, D.diagPoint j S)).1.2‖ ^
        (D.liftWeight i τ : ℤ) ≤
        if star (D.inducedPlace τ) ∈ S then (D.N : ℝ) ^ (2 * D.b) else 1 := by
    have h_det : adeleExtension (ιₚ.comp (Φ τ)) (G.det (s := 1) (1, D.diagPoint j S)).1.2 =
        ((diagGL fun l : D.X j ↦ if l.isLeft then 1
          else if star (D.inducedPlace τ) ∈ S then .mk0 ↑D.N NeZero.out else 1)⁻¹).1.det := by
      -- `g` is unitary, so `det g` at `τ` is `det g⁻¹` at the conjugate embedding. The rewriting is
      -- up to the definitions of `G` and of the unitary group, hence `erw`.
      erw [G.det_snd, ← star_star (det _), adeleExtension_star, ← det_conjTranspose,
        ← U.inv_val_eq_conjTranspose, RingHom.map_det]
      exact congrArg (fun g : GL (D.X j) ℂ_[D.N] ↦ g⁻¹.1.det) (D.map_adeleExtension_diagPoint j S τ)
    rw [h_det]
    split
    · grw [← D.liftWeight_le_two_mul_b hi τ] <;> simp [norm_p_eq_inv, NeZero.one_le]
    · simp
  -- It suffices to take `k = 0`, where the character is `χ` at the determinant of the finite point.
  -- As `χ` has weight `D.liftWeight i`, its norm there is the product of the factors bounded in
  -- `h_place`.
  grw [norm_detCharAt_diagN_anti (n' := D.InitIndex j) bot_le, ← atPlaces_embedGL (diagN ..)]
  suffices ‖ιₚ ((D.chainChar ϑ i).baseChange.1 (detOn D.nonInducedPlaces (D.diagPoint j S).1))‖ ≤
      ∏ τ : D.Φ, if star (D.inducedPlace τ) ∈ S then (D.N : ℝ) ^ (2 * D.b) else 1 by
    simpa [detCharAt, -atPlaces_embedGL, -prod_ite_mem] using this
  erw [D.hasWeight_liftChar.norm_padic_eq_prod ιₚ _ (unitary _).one_mem.2,
    ← G.detFin_of_mem_supportedOn (s := 1) isConjDisjoint (embedGL_mem_supportedOn _)]
  exact prod_le_prod₀ (by simp) fun τ _ ↦ by simpa using h_place τ

/-- Let `E = D.E` be the CM field and `N` the level prime of the admissible data `D` for `P`, and
let `ιₚ : ℂ →+* ℂ_[N]` be the chosen embedding. Unconditionally for every totally real base field
`kBase`, there is a nonzero integer `δF : 𝓞 P.F` such that `1 ≤ ‖ιₚ (Φ σ (star (algebraMap P.F D.E
δF)) * P.d)‖` for every `σ : D.Φ` and `algebraMap (𝓞 P.F) (𝓞 D.E) δF` lies in every induced prime
`D.inducedPlace σ` above `N`. -/
lemma exists_mem_inducedPlace_one_le_norm :
    ∃ δF : 𝓞 P.F, δF ≠ 0 ∧
      (∀ σ : D.Φ, 1 ≤ ‖ιₚ (Φ σ (star (algebraMap P.F D.E δF)) * P.d)‖) ∧
      ∀ σ : D.Φ, algebraMap (𝓞 P.F) (𝓞 D.E) δF ∈ (D.inducedPlace σ).asIdeal := by
  classical
  let embF (σ : D.Φ) : P.F →+* ℂ := (Φ σ).comp (algebraMap P.F D.E)
  let vF (σ : D.Φ) : FinPlace P.F := placeOfEmb (ιₚ.comp (embF σ))
  have hvF_mem (σ : D.Φ) (x : 𝓞 P.F) :
      x ∈ (vF σ).asIdeal ↔ algebraMap (𝓞 P.F) (𝓞 D.E) x ∈ (D.inducedPlace σ).asIdeal := by
    erw [mem_placeOfEmb, mem_placeOfEmb]
    rfl
  -- Since `N` splits completely in `D.E`, it splits completely in `P.F`, so `Equiv.refl` satisfies
  -- the mod-`1` Frobenius congruence on `P.F →+* ℂ` and `q_placeOfEmb_and_orbit_of_unramified_frob`
  -- forces `vF σ₁ ≠ star (vF σ₂)` (otherwise `embF σ₁ = conj ∘ embF σ₂`, contradicting
  -- `0 < (Φ σ (P.rE D.towerExp)).im`).
  have h_splitF : SplitsCompletely P.F D.N :=
    SplitsCompletely.of_algHom D.N_prime (IsScalarTower.toAlgHom ℚ P.F D.E) D.N_splitsCompletely
  have h_disj (σ₁ σ₂ : D.Φ) : vF σ₁ ≠ star (vF σ₂) := by
    intro h_eq
    have h_star_vF : star (vF σ₂) = placeOfEmb (ιₚ.comp ((starRingEnd ℂ).comp (embF σ₂))) := by
      refine IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x ↦ ?_)
      rw [mem_star_place]
      erw [mem_placeOfEmb, mem_placeOfEmb]
      simp only [RingHom.comp_apply, coe_star_ringOfIntegers]
      rw [show embF σ₂ (star (x : P.F)) = starRingEnd ℂ (embF σ₂ (x : P.F)) from
        map_star_complex (embF σ₂) (x : P.F)]
    have hg (ρ : P.F →+* ℂ) (x : NumberField.RingOfIntegers P.F) :
        ‖ιₚ (ρ x) - ιₚ (ρ x) ^ D.N‖ < 1 := by
      set u : FinPlace P.F := placeOfEmb (ιₚ.comp ρ)
      have hu_N : (D.N : NumberField.RingOfIntegers P.F) ∈ u.asIdeal := natCast_mem_placeOfEmb _
      let _ : Field (NumberField.RingOfIntegers P.F ⧸ u.asIdeal) := Ideal.Quotient.field u.asIdeal
      let _ : Fintype (NumberField.RingOfIntegers P.F ⧸ u.asIdeal) := Fintype.ofFinite _
      have hu_card : Fintype.card (NumberField.RingOfIntegers P.F ⧸ u.asIdeal) = D.N := by
        rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
        exact h_splitF.q_eq hu_N
      have h_mem : x - x ^ D.N ∈ u.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, ← hu_card, FiniteField.pow_card,
          sub_self]
      have h_lt := (mem_placeOfEmb (ιₚ.comp ρ) (x - x ^ D.N)).1 h_mem
      simpa [RingHom.comp_apply, map_sub, map_pow] using h_lt
    have h_unram : (vF σ₁).asIdeal.ramificationIdx ℤ = 1 :=
      h_splitF.ramificationIdx_eq_one (natCast_mem_placeOfEmb _)
    obtain ⟨i, hi⟩ :=
      ((New.q_placeOfEmb_and_orbit_of_unramified_frob (Equiv.refl (P.F →+* ℂ)) hg
        (embF σ₁) h_unram).2 ((starRingEnd ℂ).comp (embF σ₂))).1 (h_eq.trans h_star_vF).symm
    have h_emb_eq : embF σ₁ = (starRingEnd ℂ).comp (embF σ₂) := by simpa using hi.symm
    have h_eq_rF : Φ σ₁ (P.rE D.towerExp) = starRingEnd ℂ (Φ σ₂ (P.rE D.towerExp)) :=
      RingHom.congr_fun h_emb_eq P.rF
    have h_im := congrArg Complex.im h_eq_rF
    have h1 := P.phi_rE_im_pos (s := D.towerExp) σ₁
    have h2 := P.phi_rE_im_pos (s := D.towerExp) σ₂
    simp only [Complex.conj_im] at h_im
    linarith
  -- Chinese Remainder Theorem in `𝓞 P.F` on `S₁ ∪ S₂`, setting `δF ≡ 0 (mod S₁)` and `δF ≡ 1 (mod S₂)`.
  let S₁ : Finset (FinPlace P.F) := Finset.univ.image vF
  let S₂ : Finset (FinPlace P.F) := Finset.univ.image (fun σ ↦ star (vF σ))
  have hS_disj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨σ₁, -, rfl⟩ := Finset.mem_image.1 hw1
    obtain ⟨σ₂, -, h_eq⟩ := Finset.mem_image.1 hw2
    exact h_disj σ₁ σ₂ h_eq.symm
  let S : Finset (FinPlace P.F) := S₁ ∪ S₂
  have h_cop : Pairwise (Function.onFun IsCoprime fun w : S ↦ w.1.asIdeal) := by
    intro w₁ w₂ hne
    exact Ideal.isCoprime_iff_sup_eq.2
      (w₁.1.isMaximal.coprime_of_ne w₂.1.isMaximal fun h ↦
        hne (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext h)))
  obtain ⟨δF, hδF⟩ := Ideal.exists_forall_sub_mem_ideal h_cop (fun w : S ↦
    if w.1 ∈ S₁ then (0 : 𝓞 P.F) else 1)
  have hδF_mem_vF (σ : D.Φ) : δF ∈ (vF σ).asIdeal := by
    have h1 : vF σ ∈ S₁ := Finset.mem_image_of_mem _ (Finset.mem_univ σ)
    have h2 := hδF ⟨vF σ, Finset.mem_union_left _ h1⟩
    simpa [h1] using h2
  have hδF_notMem_star (σ : D.Φ) : δF ∉ (star (vF σ)).asIdeal := by
    intro h_mem
    have h2 : star (vF σ) ∈ S₂ := Finset.mem_image_of_mem _ (Finset.mem_univ σ)
    have h1 : star (vF σ) ∉ S₁ := Finset.disjoint_right.1 hS_disj h2
    have hsub := hδF ⟨star (vF σ), Finset.mem_union_right _ h2⟩
    simp only [h1, ite_false] at hsub
    have h_one : (1 : 𝓞 P.F) ∈ (star (vF σ)).asIdeal := by
      simpa using sub_mem h_mem hsub
    exact (star (vF σ)).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h_one)
  obtain ⟨τ₀⟩ : Nonempty D.Φ := inferInstance
  have hδF_ne : δF ≠ 0 := fun h0 ↦ hδF_notMem_star τ₀ (by simp [h0])
  have h_not_dvd : ¬D.N ∣ P.d := by
    rw [Nat.prime_dvd_prime_iff_eq D.N_prime P.d_prime]
    exact (Nat.cast_lt (α := ℝ).1 D.lt_of_hasLogBound).ne'
  have hd_norm : ‖ιₚ (P.d : ℂ)‖ = 1 := by
    rw [map_natCast]
    exact (D.N_prime.coprime_iff_not_dvd.2 h_not_dvd).norm_natCast_eq_one _
  refine ⟨δF, hδF_ne, fun σ ↦ ?_, fun σ ↦ (hvF_mem σ δF).1 (hδF_mem_vF σ)⟩
  have h_star_notMem : star δF ∉ (vF σ).asIdeal := by
    simpa [mem_star_place] using hδF_notMem_star σ
  have h_norm_star : 1 ≤ ‖ιₚ (Φ σ (star (algebraMap P.F D.E δF)))‖ := by
    have h1 : ¬‖ιₚ (Φ σ (algebraMap P.F D.E (star δF : 𝓞 P.F)))‖ < 1 := by
      intro hlt
      exact h_star_notMem (by erw [mem_placeOfEmb]; exact hlt)
    rw [not_lt] at h1
    have h_st : Φ σ (star (algebraMap P.F D.E (δF : P.F))) =
        Φ σ (algebraMap P.F D.E (star δF : 𝓞 P.F)) := by
      rw [coe_star_ringOfIntegers, map_star_complex (Φ σ)]
      exact (map_star_complex ((Φ σ).comp (algebraMap P.F D.E)) (δF : P.F)).symm
    rwa [h_st]
  rw [map_mul, norm_mul, hd_norm, mul_one]
  exact h_norm_star

/-- Let `x = (x_j)` be a tuple of finite adelic matrices, and let `D.translateDatum x j` be the
Heisenberg translate by `x_j` of the integral vacuum of the hermitian space
`D.homX j = Hom (X_j, X_{j+1})`. Let `𝔪` be a modulus whose places are those of
`Σ_N = D.nonInducedPlaces`, one from each conjugate pair of places above `N`, so that `projOn` is
the projection on the vacuum at all places above `N`. For every integer `δ` of `K`, the projection
lies in `standardData`, the span over the `N`-integral complex numbers of the translates of the
integral vacuum by the points `z` with `δ z` integral above `N`. -/
lemma projOn_translateDatum_mem_standardData (x : D.Translations) (j : ℕ) (δ : 𝓞 D.E)
    {𝔪 : Modulus D.E} (h_places : 𝔪.places = Set.range ((↑) : D.nonInducedPlaces → FinPlace D.E)) :
    (D.homX j).projOn 𝔪.places (D.translateDatum x j).1 ∈
      Parameters.standardData (p := D.N) (D.homX j) δ := by
  -- A translate datum is a Heisenberg translate of the vacuum by definition, hence `erw`.
  erw [projOn_finHeisenbergOp _ (by simp [intVacuum]), boxIndicator_apply]
  split_ifs with h_box
  · rw [one_smul]
    refine Submodule.subset_span ⟨_, fun l w hw ↦ ?_, rfl⟩
    -- Every place above `N` is in the box on which `x j` is integral.
    have hw_box : w ∈ 𝔪.places.conjClosure := by
      simp_all [D.isSplitLevel_nonInducedPlaces.natCast_mem_iff]
    have hx_box : idem 𝔪.places.conjClosure * x j l ∈ Ô D.E := by tauto
    exact mul_mem (w.coe_algebraMap_mem _ _ δ) (idem_mul_mem_Ô.1 hx_box w hw_box)
  · simp

/-- For any prime `p` not dividing `P.q₁ s`, `P.periodFactor s` has `p`-adic norm `1` and matches
`‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖⁻¹` unconditionally for every totally real
base field `kBase`. -/
lemma _root_.New.Parameters.norm_iota_periodFactor_eq_inv_norm_adeleExtension_of_not_dvd_q₁
    {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
    (P : Parameters kBase) (s : ℕ) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp : ¬p ∣ P.q₁ s) (τ : P.Φ s) :
    ‖ιₚ (P.periodFactor s)‖ = ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖⁻¹ := by
  rw [P.norm_iota_periodFactor_eq_one s hp]
  have hv_eq : Valued.v (evalAt (placeOfEmb (weightEmbedding ιₚ τ)) (P.α s).val) = 1 :=
    P.v_alpha_eq_one_of_not_dvd_q₁ (natCast_mem_placeOfEmb _) hp
  have h_le1 : ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖ ≤ 1 :=
    (norm_adeleExtension_le_one_iff _).2 hv_eq.le
  have h_inv_le1 : ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s)⁻¹.val‖ ≤ 1 :=
    (norm_adeleExtension_le_one_iff _).2 (by
      have hmul : evalAt (placeOfEmb (weightEmbedding ιₚ τ)) (P.α s)⁻¹.val *
          evalAt (placeOfEmb (weightEmbedding ιₚ τ)) (P.α s).val = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      have hv_mul : Valued.v (evalAt (placeOfEmb (weightEmbedding ιₚ τ)) (P.α s)⁻¹.val) *
          Valued.v (evalAt (placeOfEmb (weightEmbedding ιₚ τ)) (P.α s).val) = 1 := by
        rw [← map_mul, hmul, map_one]
      rw [hv_eq, mul_one] at hv_mul
      exact hv_mul.le)
  rw [map_units_inv, norm_inv] at h_inv_le1
  have h_pos : 0 < ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖ := by
    rw [norm_pos_iff]
    intro h0
    have h1 := congrArg (adeleExtension (weightEmbedding ιₚ τ)) (P.α s).mul_inv
    rw [map_mul, map_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have h_ge1 : 1 ≤ ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖ :=
    (inv_le_one_iff₀.1 h_inv_le1).resolve_left (not_le.2 h_pos)
  rw [le_antisymm h_le1 h_ge1, inv_one]

omit [PadicPlace D.N] in
/-- For any prime `p ≥ D.x₁`, we have `D.q₁ < D.x₁ ≤ p`, hence `¬p ∣ D.q₁`, so
`P.exists_coprime_tightFrame_of_not_dvd_q₁` produces a `p`-coprime unweighted tight frame
unconditionally for every totally real `kBase` (with zero `HasIntegralVacuum` assumption). -/
lemma exists_coprime_tightFrame_of_x₁_le {p : ℕ} (hp : p.Prime)
    (hx₁ : D.x₁ ≤ p) :
    ∃ b : ℕ, p.Coprime b ∧
      ∃ (I : Type) (_ : Fintype I) (v : I → D.E), IsTightFrame v 1 b := by
  have : Fact p.Prime := ⟨hp⟩
  have hq₁_lt : D.q₁ < p := by
    have h_real : (D.q₁ : ℝ) < p := (D.lt_of_hasLogBound : (D.q₁ : ℝ) < D.x₁).trans_le hx₁
    exact_mod_cast h_real
  exact P.exists_coprime_tightFrame_of_not_dvd_q₁ D.towerExp p
    (Nat.not_dvd_of_pos_of_lt (NeZero.pos _) hq₁_lt)

omit [PadicPlace D.N] in
/-- The level prime `D.N` is coprime to `P.d` (since `D.N ≡ 1 [MOD P.q₂^2]` and `P.d ∣ P.q₂`). -/
lemma N_coprime_d : D.N.Coprime P.d := by
  have hd_dvd : P.d ∣ P.q₂ D.towerExp ^ 2 :=
    ((dvd_mul_left P.d (P.q₁ D.towerExp)).trans P.q₁_mul_d_dvd_q₂).trans (dvd_pow_self _ two_ne_zero)
  have hmod : D.N % P.d = 1 % P.d := D.N_modEq_one_q₂_sq.of_dvd hd_dvd
  exact D.N_prime.coprime_iff_not_dvd.2 fun h ↦ by
    have hEq : D.N = P.d := (Nat.prime_dvd_prime_iff_eq D.N_prime P.d_prime).1 h
    rw [hEq, Nat.mod_self, Nat.mod_eq_of_lt P.d_prime.one_lt] at hmod
    omega

omit [PadicPlace D.N] in
/-- The level prime `D.N` is coprime to `P.markedDiscrClearer` (unconditionally for every totally
real `kBase`, since `P.markedDiscrClearer ∣ P.d * |discr kBase|`, `discrRad kBase ∣ P.q₀ ∣ P.q₁`,
and `D.N ≡ 1 [MOD P.q₂^2]`). -/
lemma N_coprime_markedDiscrClearer : D.N.Coprime P.markedDiscrClearer := by
  refine D.N_prime.coprime_iff_not_dvd.2 fun hN_dvd ↦ ?_
  have hmul : D.N ∣ P.d * (NumberField.discr kBase).natAbs :=
    hN_dvd.trans P.markedDiscrClearer_dvd_d_mul_natAbs_discr
  rcases D.N_prime.dvd_mul.1 hmul with hNd | hNdiscr
  · exact (D.N_prime.coprime_iff_not_dvd.1 D.N_coprime_d) hNd
  · have hN_q0 : D.N ∣ P.q₀ :=
      ((prime_dvd_discrRad_iff kBase D.N_prime).2 (Int.natCast_dvd.2 hNdiscr)).trans
        P.discrRad_dvd_q₀
    have hN_q2 : D.N ∣ P.q₂ D.towerExp ^ 2 :=
      (((hN_q0.trans (P.q₀.dvd_mul_right _)).trans (dvd_mul_right _ P.d)).trans
        P.q₁_mul_d_dvd_q₂).trans (dvd_pow_self _ two_ne_zero)
    have hmod : D.N % D.N = 1 % D.N := D.N_modEq_one_q₂_sq.of_dvd hN_q2
    rw [Nat.mod_self, Nat.mod_eq_of_lt D.N_prime.one_lt] at hmod
    omega

/-- **Rank-one marked-derivative version of `schrodingerOpAt_directDatum_mem_raises`:**
for ANY clearing integer `D_clear` coprime to `D.N` (in particular `D_clear = P.markedDiscrClearer`
via `D.N_coprime_markedDiscrClearer`, or `D_clear = P.d` via `D.N_coprime_d`), rank-1 marked
derivative integrality `IntegralMarkedTranslateDerivatives (stdSpace D.E Unit) D.sourceProfile`
over `P.F` ascends through `RankOneMarkedTranslates.integralMarkedTranslateDerivatives_of_rankOne`
and `MarkedJetGauge.markedDerivativeScale_smul_mem_raises` to give the exact `N ^ (D.f * D.b)`
direct-lift gauge bound on `D.liftKernel ϑ j` (reading `D.periodProfile`, zero `P.d` in `hA1`). -/
lemma schrodingerOpAt_directDatum_mem_raises_of_rankOne {D_clear : ℕ}
    (hD_cop : D.N.Coprime D_clear)
    (hA1 : ∀ (δF : 𝓞 P.F), δF ≠ 0 →
      Parameters.IntegralMarkedTranslateDerivatives (p := D.N) (stdSpace D.E Unit)
        D.sourceProfile (algebraMap (𝓞 P.F) (𝓞 D.E) δF) D_clear)
    (x : D.Translations) {j : ℕ} (hj : j < D.m) :
    schrodingerOpAt (P := D.nonInducedPlaces) directDatum (D.translateDatum x j) ∈
      (D.liftKernel ϑ j).raises (p := D.N) (1 : Gf D.E (D.X j)) (1 : Gf D.E (D.X (j + 1)))
        (D.N ^ (D.f * D.b)) := by
  -- By Fourier expansion modulo `N`, `c = N ^ (2 f n_{j+1} n_j)` times the datum `Θ` is an integral
  -- combination of translates whose poles above `N` are simple and lie at the induced places. These
  -- are cleared by a `δF : 𝓞 P.F` with `1 ≤ ‖ιₚ (Φ τ (star δF) * d)‖`, so `c • Θ` is a standard
  -- datum for `δ = algebraMap (𝓞 P.F) (𝓞 D.E) δF`.
  obtain ⟨δF, hδF_ne, hδ_norm, hδ_mem⟩ := D.exists_mem_inducedPlace_one_le_norm
  let δ : 𝓞 D.E := algebraMap (𝓞 P.F) (𝓞 D.E) δF
  obtain ⟨𝔪, hS, h𝔪⟩ : ∃ 𝔪 : Modulus D.E,
      𝔪.places = Set.range ((↑) : D.nonInducedPlaces → FinPlace D.E) ∧
      (univ.inf fun w : D.nonInducedPlaces ↦ w.1.asIdeal) ≤ 𝔪.ideal :=
    exists_modulus_places_eq (by simp [star_notMem])
  set Θ := schrodingerOpAt (P := D.nonInducedPlaces) directDatum (D.translateDatum x j)
  let c : ℕ := absNorm (span {(D.N : 𝓞 D.E)}) ^ Fintype.card (D.X (j + 1) × D.X j)
  let δ' : 𝓞 D.E := star δ
  have hN_mem : (D.N : 𝓞 D.E) * (1 : ℕ) ∈ 𝔪.ideal := h𝔪 (by simpa using natCast_level_mem)
  have hδ'_mem : δ' ∈ 𝔪.ideal := by
    suffices ∀ w ∈ D.nonInducedPlaces, δ' ∈ w.1 from h𝔪 (by simpa)
    simpa [δ', nonInducedPlaces] using hδ_mem
  -- `Θ` is given by the function `Ψ` modulo `𝔪` that tests the last column at each place.
  let Ψ : (D.X (j + 1) × D.X j → 𝔪.ResidueRing) → ℂ := fun T ↦
    if (fun (a : D.X (j + 1)) (w : D.nonInducedPlaces) ↦ residueEquiv w
      (Rows.modulusResidue 𝔪 (hS.ge ⟨w, rfl⟩) (vecToMatrix T a (.inr ())))) = lastBasisVector
    then 1 else 0
  have hΘ : (D.homX j).schrodingerOp 𝔪.places (𝔪.liftFn Ψ) (D.translateDatum x j).1 = Θ.1 := by
    simp only [Θ, IsSplitLevel.schrodingerOpAt, directDatum, lastColDatum]
    simp [Ψ, liftFn_eq_residueDatum, ← Rows.liftFn_eq_residueDatum hS, hS]
    rfl
  have hΨ (T : D.X (j + 1) × D.X j → 𝔪.ResidueRing) : Ψ T ∈ integralAway 1 := by
    unfold Ψ
    split_ifs
    exacts [one_mem _, zero_mem _]
  have h_translate (z : D.X (j + 1) × D.X j → 𝔸f D.E)
      (hz : z ∈ translations (D.X (j + 1) × D.X j) 1 (star (δ' : 𝔸f D.E))) :
      (D.homX j).finHeisenbergOp z ((D.homX j).projOn 𝔪.places (D.translateDatum x j).1) ∈
        Parameters.standardData (D.homX j) δ :=
    -- `hz` is the integrality condition up to the definition of `translations`, hence `using!`.
    finHeisenbergOp_mem_standardData (fun l w _ ↦ by simpa [δ', one_notMem] using! hz l w)
      (D.projOn_translateDatum_mem_standardData x j δ hS)
  have h_std : (c : ℂ) • Θ.1 ∈ Parameters.standardData (D.homX j) δ := by
    rw [← hΘ]
    exact (isAdmissibleCombination_schrodingerOp_of_reduction _ 𝔪 (B := 0) hN_mem hΨ id rfl
      (d := algebraMap _ _ δ') (by simpa using eq_zero_iff_mem.2 hδ'_mem)).smul_mem (by simp)
      h_translate
  -- Ascend rank-1 marked derivative integrality to `D.homX j` and apply `MarkedJetGauge`.
  have hA1_hom : Parameters.IntegralMarkedTranslateDerivatives (p := D.N) (D.homX j)
      D.sourceProfile δ D_clear :=
    Parameters.integralMarkedTranslateDerivatives_of_rankOne (D.homX j) (hA1 δF hδF_ne)
  obtain weight : (D.chainChar ϑ j.succ).HasWeight (-D.liftWeight j.succ ·)
      (D.liftTamePart (ϑ.pow j.succ) j.succ) := D.hasWeight_liftChar
  have ha : (rankTwist (n := D.X j) (D.chainChar ϑ j.succ)).HasWeight (D.lastEntry (j + 1))
      (D.liftTamePart (ϑ.pow j.succ) j.succ) := by
    convert weight.hasWeight_rankTwist (n := D.X j)
    grind [lastEntry, card_X]
  have hb := weight.hasWeight_rankTwist (n := D.X (j + 1))
  let s_mul (τ : D.Φ) : ℂ :=
    ((D_clear : ℂ) * Φ τ (star (δ : D.E))) / Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F)))
  have hpiM_ne (τ : D.Φ) : Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))) ≠ 0 := by
    rw [map_ne_zero_iff _ (Φ τ).injective, star_ne_zero,
      map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective P.F D.E)]
    exact fun h0 ↦ D.piMBar_ne_zero (NumberField.RingOfIntegers.ext h0)
  have hD_norm : ‖(D_clear : ℂ_[D.N])‖ = 1 := hD_cop.norm_natCast_eq_one _
  have hd_norm : ‖(P.d : ℂ_[D.N])‖ = 1 := D.N_coprime_d.norm_natCast_eq_one _
  have hδ_ge1 (τ : D.Φ) : 1 ≤ ‖ιₚ (Φ τ (star (δ : D.E)))‖ := by
    have h1 := hδ_norm τ
    rw [map_mul, norm_mul, map_natCast, hd_norm, mul_one] at h1
    exact h1
  have hD_ne : (D_clear : ℂ) ≠ 0 := by
    intro h0
    have h0' : (D_clear : ℂ_[D.N]) = 0 := by exact_mod_cast (Nat.cast_eq_zero.1 h0)
    rw [h0', norm_zero] at hD_norm
    norm_num at hD_norm
  have hδ_ne (τ : D.Φ) : Φ τ (star (δ : D.E)) ≠ 0 := by
    intro h0
    have h1 := hδ_ge1 τ
    rw [h0, map_zero, norm_zero] at h1
    linarith
  have hs_ne (τ : D.Φ) : s_mul τ ≠ 0 :=
    div_ne_zero (mul_ne_zero hD_ne (hδ_ne τ)) (hpiM_ne τ)
  let s_prod : ℂ := ∏ τ : D.Φ, s_mul τ ^ boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ
  have hs_prod_ne : s_prod ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun τ _ ↦ pow_ne_zero _ (hs_ne τ)
  have h_scale_eq :
      (fun τ : D.Φ ↦ s_mul τ * D.periodProfile τ) =
        Parameters.markedDerivativeScale D.sourceProfile δ D_clear := by
    funext τ
    change (((D_clear : ℂ) * Φ τ (star (δ : D.E))) /
      Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F)))) *
      (Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))) * D.sourceProfile τ) =
      (D_clear : ℂ) * Φ τ (star (δ : D.E)) * D.sourceProfile τ
    rw [← mul_assoc, div_mul_cancel₀ _ (hpiM_ne τ)]
  have h_marked_raises :
      ((c : ℂ) • Θ) ∈ (thetaKernel (D.isLiftWeight_columnCount j)
        (Parameters.markedDerivativeScale D.sourceProfile δ D_clear) ha hb (D.levelX j)).raises
        (p := D.N) 1 1 1 := by
    have h_one : (thetaKernel (D.isLiftWeight_columnCount j)
        (Parameters.markedDerivativeScale D.sourceProfile δ D_clear) ha hb (D.levelX j)).ω
        (1, 1 * 1 * 1) ((c : ℂ) • Θ) = (c : ℂ) • Θ := by
      simp [Prod.mk_one_one]
    rw [← h_one]
    refine omega_mem_raises_of_schurJet_le_of_stable
      (S := (Parameters.standardData (D.homX j) δ : Set _))
      (fun _ hg _ hx _ hy ↦ pairWeil_mem_standardData ha hb hg hx hy)
      h_std (one_mem _) (one_mem _) (u := 1) (by simp) fun g hg i' i ↦ ?_
    rw [diagonalWeight_one, one_mul, map_schurJet (D.isLiftWeight_columnCount j)]
    let Q : MvPolynomial (D.Φ × D.X (j + 1) × D.X j) (valRingCp D.N) :=
      schur D.columnCount (fun τ ↦ Matrix.of fun (row : D.X (j + 1)) (col : D.X j) ↦
        MvPolynomial.X (τ, row, col)) i' i
    have hj_bd := Parameters.crudeJetIntegralityAtPlace (D.homX j) hA1_hom hg (u := 1)
      (fun _ ↦ by simp) (φ := (valRingCp D.N).subtype) (fun a ↦ a.property) Q
    change ‖jet ℂ_[D.N] (Q.map (valRingCp D.N).subtype) ((MvPowerSeries.rescale 1)
      (((D.homX j).jetSeriesPi (Parameters.markedDerivativeScale D.sourceProfile δ D_clear) g).map
        ιₚ))‖ ≤ 1 at hj_bd
    rw [MvPowerSeries.rescale_one, RingHom.id_apply] at hj_bd
    simpa [Q, map_schur (D.isLiftWeight_columnCount j).1, schurJet] using hj_bd
  rw [← h_scale_eq] at h_marked_raises
  have h_lift_raises : s_prod • ((c : ℂ) • Θ) ∈ (D.liftKernel ϑ j).raises (p := D.N) 1 1 1 :=
    New.smul_mem_raises_thetaKernel_of_mul (D.isLiftWeight_columnCount j) D.periodProfile s_mul
      h_marked_raises
  have hc_ne : (c : ℂ) ≠ 0 := by simp [c, NeZero.ne]
  have h_unsmul : ((c : ℂ)⁻¹ * s_prod⁻¹) • (s_prod • ((c : ℂ) • Θ)) = Θ := by
    rw [smul_smul, smul_smul]
    have h1 : (c : ℂ)⁻¹ * s_prod⁻¹ * s_prod * (c : ℂ) = 1 := by
      field_simp [hc_ne, hs_prod_ne]
    rw [h1, one_smul]
  rw [← h_unsmul]
  refine smul_mem_raises _ h_lift_raises ?_
  have h_prod_le : ‖ιₚ (s_prod⁻¹)‖ ≤ 1 := by
    rw [map_inv₀, norm_inv, inv_le_one_iff₀]
    right
    rw [map_prod, norm_prod]
    calc (1 : ℝ) = ∏ _τ : D.Φ, (1 : ℝ) := by simp
      _ ≤ ∏ τ : D.Φ, ‖ιₚ (s_mul τ ^ boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ)‖ := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun τ _ ↦ ?_
        rw [map_pow, norm_pow]
        refine one_le_pow₀ ?_
        simp only [s_mul, map_div₀, norm_div, map_mul, norm_mul, map_natCast, hD_norm, one_mul]
        exact (one_le_div (norm_pos_iff.2 ((map_ne_zero ιₚ).2 (hpiM_ne τ)))).2
          ((D.norm_iota_phi_star_piMBar_le_one τ).trans (hδ_ge1 τ))
  rw [mul_one, map_mul, norm_mul]
  -- The exponent `2 f n_{j+1} n_j` is at most `2 f n_m² ≤ f b`.
  unfold c
  grw [h_prod_le, mul_one, absNorm_span_natCast, RingOfIntegers.rank,
    finrank_eq_two_mul_card_infinitePlace, ← pow_mul]
  suffices 2 * (D.f : ℝ) * (D.n (j + 1) * D.n j) ≤ D.f * D.b by
    -- `↓card_X` counts the rows and columns before `simp` unfolds their index types.
    simpa [norm_p_eq_inv, ← rpow_natCast, ↓card_X, D.N_prime.one_lt]
  grw [D.n_mono hj, D.n_mono hj.le]
  exact D.le_of_hasLogBound

private lemma integralMarkedTranslateDerivatives_rankOne_of_hasStandardDataIntegrality
    (h_div : P.HasStandardDataIntegrality D.src) (δF : 𝓞 P.F) (hδF_ne : δF ≠ 0) :
    Parameters.IntegralMarkedTranslateDerivatives (p := D.N) (stdSpace D.E Unit)
      D.sourceProfile (algebraMap (𝓞 P.F) (𝓞 D.E) δF) P.markedDiscrClearer := by
  intro z hz α
  let V₁ := stdSpace D.E Unit
  have hmem : V₁.finHeisenbergOp z (Parameters.intVacuum V₁) ∈
      Parameters.standardData (p := D.N) V₁ (algebraMap (𝓞 P.F) (𝓞 D.E) δF) :=
    Submodule.subset_span ⟨z, hz, rfl⟩
  have hq := h_div.norm_jet_rescale_of_F_le_one (p := D.N) hδF_ne hmem
    (MvPolynomial.monomial α (1 : embValRing (p := D.N)))
  have hsc :
      (MvPowerSeries.rescale (fun _ : D.Φ × Unit ↦ (P.markedDiscrClearer : ℂ_[D.N]))
        ((V₁.jetSeriesPi (fun τ ↦ Φ τ (star (algebraMap P.F D.E (δF : P.F))) *
            D.src.val D.towerExp τ) (V₁.finHeisenbergOp z (Parameters.intVacuum V₁))).map ιₚ)) =
      (V₁.jetSeriesPi (Parameters.markedDerivativeScale D.sourceProfile
        (algebraMap (𝓞 P.F) (𝓞 D.E) δF) P.markedDiscrClearer)
        (V₁.finHeisenbergOp z (Parameters.intVacuum V₁))).map ιₚ := by
    have hfun : Parameters.markedDerivativeScale D.sourceProfile
        (algebraMap (𝓞 P.F) (𝓞 D.E) δF) P.markedDiscrClearer =
        fun τ ↦ (P.markedDiscrClearer : ℂ) * (Φ τ (star (algebraMap P.F D.E (δF : P.F))) *
          D.src.val D.towerExp τ) := by
      funext τ
      simp only [Parameters.markedDerivativeScale, Data.sourceProfile, mul_assoc]
      rfl
    rw [hfun, V₁.jetSeriesPi_mul_eq_rescale (fun _ ↦ (P.markedDiscrClearer : ℂ))]
    ext β
    simp [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_map, Finsupp.prod]
  rw [hsc] at hq
  rw [New.map_jet]
  simpa only [MvPolynomial.map_monomial, map_one] using hq

/-- Let `j < m`, and let `D.liftKernel ϑ j` be the theta kernel from `X_j` to `X_{j+1}` for the tame
character `ϑ`. Take the Heisenberg translate `D.translateDatum x j` of the integral vacuum of
`Hom (X_j, X_{j+1})`, and put on it (`schrodingerOpAt`), at the set `Σ_N = D.nonInducedPlaces` of
places above `N`, the function `directDatum`: the indicator of the integral matrices whose last
column is the last basis vector modulo `N`. The kernel of this datum multiplies the `N`-adic gauge
(`weylGauge`, the largest absolute value of a coordinate) by at most `N ^ (f b)`, where `f` is the
number of infinite places of `E` and `b` the weight. Unconditional for every totally real field
`kBase` (routed directly through `schrodingerOpAt_directDatum_mem_raises_of_rankOne`). -/
lemma schrodingerOpAt_directDatum_mem_raises (h_div : P.HasStandardDataIntegrality D.src)
    (x : D.Translations) {j : ℕ} (hj : j < D.m) :
    schrodingerOpAt (P := D.nonInducedPlaces) directDatum (D.translateDatum x j) ∈
      (D.liftKernel ϑ j).raises (p := D.N) (1 : Gf D.E (D.X j)) (1 : Gf D.E (D.X (j + 1)))
        (D.N ^ (D.f * D.b)) :=
  D.schrodingerOpAt_directDatum_mem_raises_of_rankOne ϑ D.N_coprime_markedDiscrClearer
    (D.integralMarkedTranslateDerivatives_rankOne_of_hasStandardDataIntegrality h_div) x hj

end DirectDatum

/-! ## Reduction of all lifts to direct lifts at N -/

section ChainAtLevel

open Finset Real IsSplitLevel SemilocalField

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} (D : Data P) (ϑ : D.TameChar) [PadicPlace D.N]

/-- The character `g ↦ χ (det g) |det g| ^ (-r / 2)` of `GL n` over the product of the completions
at `Σ_N`, for the base change `χ` of the character `chainChar ϑ i` of lift `i`. -/
noncomputable abbrev liftCharAtN {n : Type} [Fintype n] [DecidableEq n] (i r : ℕ) :
    GL n (LocProd D.nonInducedPlaces) →* ℂˣ :=
  detCharAt (D.chainChar ϑ i).baseChange r

/-- Let `φ` be an algebraic form on the definite space `X_j` of rank `n_j = D.n j`, and let `v` be a
vector of the finite part of the Weil representation of `Hom (X_j, X_{j+1})`. For a function `Ψ` of
matrices over `LocProd Σ_N`, the product of the completions at `Σ_N = D.nonInducedPlaces`, write
`θ Ψ` for the theta lift (`D.liftKernel ϑ j`) from `X_j` to `X_{j+1}` by `schrodingerOpAt Ψ v`. Let
`Ψ = liftFn f` be a function `f` of matrices modulo `N`, read on integral matrices and extended by
zero. Let `g`, `k` act on forms by right translation (`smoothFormRep`) through `embedGL`. Then `θ
(T ↦ Ψ (k⁻¹ T g)) φ = (χ_{n_{j+1}} g / χ_{n_j} k) • k (θ Ψ (g⁻¹ φ))`, where
`χ_r = D.liftCharAtN ϑ (j + 1) r` is `χ (det ·) |det ·| ^ (-r / 2)` for the base change `χ` of the
character of this lift. -/
lemma lift_schrodingerOpAt_comp (j : ℕ) (v : (D.homX j).finitePart)
    (f : Matrix (D.X (j + 1)) (D.X j) (D.nonInducedPlaces → ZMod D.N) → ℂ)
    (g : GL (D.X j) (LocProd D.nonInducedPlaces))
    (k : GL (D.X (j + 1)) (LocProd D.nonInducedPlaces)) (φ : D.FormX j) :
    (D.liftKernel ϑ j).lift (schrodingerOpAt (P := D.nonInducedPlaces)
        (fun T : Matrix (D.X (j + 1)) (D.X j) (LocProd D.nonInducedPlaces) ↦
          liftFn f (HMul.hMul (HMul.hMul k⁻¹.val T) g.val)) v) φ =
      (D.liftCharAtN ϑ (j + 1) (D.n (j + 1)) g / D.liftCharAtN ϑ (j + 1) (D.n j) k) •
        smoothFormRep (stdSpace D.E (D.X (j + 1))).embFin _ (embedGL k)
          ((D.liftKernel ϑ j).lift (schrodingerOpAt (liftFn f) v)
            (smoothFormRep (stdSpace D.E (D.X j)).embFin _ (embedGL g)⁻¹ φ)) := by
  have h_datum : schrodingerOpAt (P := D.nonInducedPlaces)
      (fun T : Matrix (D.X (j + 1)) (D.X j) (LocProd D.nonInducedPlaces) ↦
        liftFn f (HMul.hMul (HMul.hMul k⁻¹.val T) g.val)) v =
      (D.liftCharAtN ϑ (j + 1) (D.n (j + 1)) g / D.liftCharAtN ϑ (j + 1) (D.n j) k) •
        (D.liftKernel ϑ j).ω (embedGL g, embedGL k) (schrodingerOpAt (liftFn f) v) := by
    -- The two `↓` lemmas have to apply before `simp` unfolds the characters and the index types.
    simp [liftKernel_ω, pairWeilFinite_schrodingerOpAt, ↓spaceChar_rankTwist, ↓card_X, smul_smul]
  rw [h_datum, ← (D.liftKernel ϑ j).lift_equivariant (embedGL g)]
  simp [Units.smul_def]

/-- Put a function `Ψ` of matrices at `Σ_N`, written in bases of `L_j` and `L_{j+1}`, on a finite
datum. -/
noncomputable def schrodingerOpAtN (j : ℕ)
    (Ψ : Matrix (D.X (j + 1)) (D.X j) (LocProd D.nonInducedPlaces) → ℂ) :
    Module.End ℂ (D.homX j).finitePart :=
  (D.liftKernel ϑ j).ω (D.diagPointN j, D.diagPointN (j + 1)) ∘ₗ schrodingerOpAt Ψ

/-- Complex scalars on forms commute. A shortcut for instance search. -/
local instance smulCommClass_formX (j : ℕ) : SMulCommClass ℂ ℂ (D.FormX j) :=
  ⟨fun a b φ ↦ Subtype.ext (smul_comm a b φ.1)⟩

/-- The lift from `X_j` to `X_{j+1}` by `v` with the function `Ψ` at `Σ_N`, written in bases of
`L_j` and `L_{j+1}`, as a linear map in `Ψ`. -/
noncomputable def liftAtN (j : ℕ) (v : (D.homX j).finitePart) :
    (Matrix (D.X (j + 1)) (D.X j) (LocProd D.nonInducedPlaces) → ℂ) →ₗ[ℂ]
      D.FormX j →ₗ[ℂ] D.FormX (j + 1) :=
  (D.liftKernel ϑ j).lift ∘ₗ (D.liftKernel ϑ j).ω (D.diagPointN j, D.diagPointN (j + 1)) ∘ₗ
    LinearMap.applyₗ v ∘ₗ schrodingerOpAt

/-- `D.liftAtN ϑ j v Ψ φ` is computed in three steps. First translate `φ` on the right
(`smoothFormRep`) by `δ_j⁻¹`. Then apply the lift of the kernel `D.liftKernel ϑ j` by
`schrodingerOpAt Ψ v`. Finally translate on the right by `δ_{j+1} = D.diagPointN (j + 1)`. -/
lemma liftAtN_apply (j : ℕ) (v : (D.homX j).finitePart)
    (Ψ : Matrix (D.X (j + 1)) (D.X j) (LocProd D.nonInducedPlaces) → ℂ) (φ : D.FormX j) :
    D.liftAtN ϑ j v Ψ φ = smoothFormRep (stdSpace D.E (D.X (j + 1))).embFin _ (D.diagPointN (j + 1))
      ((D.liftKernel ϑ j).lift (schrodingerOpAt Ψ v)
        (smoothFormRep (stdSpace D.E (D.X j)).embFin _ (D.diagPointN j)⁻¹ φ)) := by
  simp [← (D.liftKernel ϑ j).lift_equivariant (D.diagPointN j), liftAtN]

/-- The factor by which `Up` moves through the direct lift from `X_j` to `X_{j+1}`: the ratio of the
values of `liftCharAtN` at `diag (1, …, 1, N)` on `X_j` and on `X_{j+1}`. -/
noncomputable def upCommutationFactor (j : ℕ) : ℂˣ :=
  D.liftCharAtN ϑ (j + 1) (D.n (j + 1)) (diagN (D.InitIndex j) D.nonInducedPlaces) /
    D.liftCharAtN ϑ (j + 1) (D.n j) (diagN (D.InitIndex (j + 1)) D.nonInducedPlaces)

/-- Let `v` be in the finite part of the Weil representation of `Hom (X_j, X_{j+1})`, and let
`L Ψ = D.liftAtN ϑ j v Ψ` be the theta lift, for the tame character `ϑ`, from forms on `X_j` to
forms on `X_{j+1}` by `v` with the function `Ψ` of matrices at `Σ_N = D.nonInducedPlaces`. Then the
two rules of `LiftLaw` hold:
* `b ∘ L (liftFn (T ↦ f (b T a))) ∘ a = L (liftFn f)` for integral invertible `a`, `b` and every
  function `f` of matrices modulo `N`;
* `d ∘ L lastRowDatum = γ • L directDatum ∘ d`, where `d = diagNInv = diag (1, …, 1, N⁻¹)`,
  `γ = D.upCommutationFactor ϑ j`, and the two data are the indicators of the integral matrices
  whose last row, respectively last column, is the last basis vector modulo `N`. -/
lemma liftLaw_liftAtN (j : ℕ) (v : (D.homX j).finitePart) :
    LiftLaw (D.formRepAtN j) (D.formRepAtN (j + 1)) (D.liftAtN ϑ j v)
      (D.upCommutationFactor ϑ j) where
  integral_equivariant a b f φ := by
    -- The characters are unramified above `N`, so trivial on integral matrices.
    have h_unr {n : Type} [Fintype n] [DecidableEq n] (r : ℕ) (g : GL n O) :
        D.liftCharAtN ϑ (j + 1) r (inclGL g) = 1 := by
      rw [liftCharAtN, ← D.spaceChar_rankTwist ϑ 0]
      exact detCharAt_inclGL _ (fun w hw ↦
        D.charUnramifiedAt_rankTwist_of_N_mem _ _ _ w (natCast_level_mem _ hw)) ..
    rw [liftAtN_apply, liftAtN_apply, liftFn_comp_mul, ← inv_inv (inclGL b),
      D.lift_schrodingerOpAt_comp]
    simp [conjEmbedGL, h_unr]
  diagNInv_lastRowDatum φ := by
    rw [liftAtN_apply, liftAtN_apply, ← funext lastRowDatum_conj_diagNInv]
    simp only [lastRowDatum, D.lift_schrodingerOpAt_comp]
    simp [upCommutationFactor, conjEmbedGL, Units.smul_def, smul_smul, div_mul_eq_mul_div]

open scoped Classical in
/-- The factor for rewriting the glued datum of `X_{2i} → X_{2i+1} → X_{2i+2}` in bases of `L_{2i}`
and `L_{2i+2}^∨`: the product of the values of `liftCharAtN` at `diag (1, …, 1, N)`, taken on
`X_{2i+2}` at the places of `Σ_N` prime to `π` and on `X_{2i}` at those dividing `π`. -/
noncomputable def gluedFactor (i : ℕ) : ℂˣ :=
  D.liftCharAtN ϑ (2 * i + 2) (D.n (2 * i + 1))
      (diagN (D.InitIndex (2 * i + 2)) (D.nonInducedPlaces \ D.piNPlaces)) *
    D.liftCharAtN ϑ (2 * i + 1) (D.n (2 * i + 1)) (diagN (D.InitIndex (2 * i)) D.piNPlaces)

/-- For `i ≤ ϱ`, where `m = 2 (ϱ + 1)`, each place of `Σ_N` contributes one character value to
`gluedFactor`, so this factor loses at most `2 f b` powers of `N`. -/
lemma norm_gluedFactor_le {i : ℕ} (hi : i ≤ D.ϱ) :
    ‖ιₚ (D.gluedFactor ϑ i)‖ ≤ D.N ^ (2 * D.f * D.b) := by
  classical
  have hm := D.m_eq_two_mul_varrho_add_two
  grw [gluedFactor, Units.val_mul, map_mul, norm_mul, D.norm_detCharAt_diagN_le ϑ (by lia),
    D.norm_detCharAt_diagN_le ϑ (by lia), ← prod_mul_distrib]
  calc _ = ∏ _τ : D.Φ, (D.N : ℝ) ^ (2 * D.b) := prod_congr rfl fun τ _ ↦ by
        by_cases hτ : star (D.inducedPlace τ) ∈ D.piNPlaces <;> simp [nonInducedPlaces, hτ]
    _ ≤ (D.N : ℝ) ^ (2 * D.f * D.b) := by
      rw [mul_right_comm, rpow_mul_natCast (Nat.cast_nonneg _), prod_const, card_univ]

attribute [local irreducible] IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
open scoped Classical in
/-- Let `D.liftKernel ϑ j` be the theta kernel from `X_j` to `X_{j+1}` for the tame character `ϑ`,
and let `v j` be in the finite part of the Weil representation of `Hom (X_j, X_{j+1})`. Let `π` be
the integer of `E` with `π π̄ = N`. The places `D.piNPlaces` dividing `π`, like those of
`Σ_N = D.nonInducedPlaces`, give with their conjugates all places above `N`. Project the `v j` on
the vacuum at these places (`vacuumProjFinPart`), glue `v (2 i)` and `v (2 i + 1)` to one tensor
(`gluedDoubleLiftDatum`), and take the double lift `X_{2i} → X_{2i+1} → X_{2i+2}`: `liftInPairs`
sends a pure tensor to the composite of the two lifts. The result is `gluedFactor`, a product of two
values of the lift characters at matrices `diag (1, …, 1, N)`, times a sum over the vectors `y`
modulo `N` at `Σ_N`, followed by the action of `diagNInv = diag (1, …, 1, N⁻¹)`. The term for `y` is
the lift `liftAtN` by `lastColDatum y`, the indicator of the integral matrices with last column `y`
modulo `N`, followed by the lift by `charDatum y`, the character `ψ_N` of the last row paired with
`y`. -/
lemma liftInPairs_gluedDoubleLiftDatum (v : ∀ j : ℕ, (D.homX j).finitePart) (i : ℕ) :
    TensorChain.liftInPairs (fun j : ℕ ↦ (D.liftKernel ϑ j).lift) i
        (D.gluedDoubleLiftDatum (fun j : ℕ ↦ (D.homX j).vacuumProjFinPart D.piNPlaces (v j)) i) =
      (D.gluedFactor ϑ i : ℂ) • (D.formRepAtN (2 * i + 1 + 1)).ρ diagNInv ∘ₗ
        ∑ y : D.X (2 * i + 1) → D.nonInducedPlaces → ZMod D.N,
          D.liftAtN ϑ (2 * i + 1) (v (2 * i + 1)) (charDatum y) ∘ₗ
          D.liftAtN ϑ (2 * i) (v (2 * i)) (lastColDatum y) := by
  -- Move the two matrices `diagN` out of the data, at the cost of one character value each. The
  -- points `δ_{2i+1}` then cancel between the two lifts.
  let ρ : Representation ℂ (Gf D.E (D.X (2 * i + 1))) (D.FormX (2 * i + 1)) :=
    smoothFormRep (stdSpace D.E (D.X (2 * i + 1))).embFin _
  have h_first (f : Matrix (D.X (2 * i + 1)) (D.X (2 * i)) (D.nonInducedPlaces → ZMod D.N) → ℂ)
      (φ : D.FormX (2 * i)) :
      (D.liftKernel ϑ (2 * i)).lift (schrodingerOpAt (P := D.nonInducedPlaces) (fun T ↦ liftFn f
          (T * (diagN (P := D.nonInducedPlaces) (D.InitIndex (2 * i)) D.piNPlaces).val)) (v _)) φ =
        D.liftCharAtN ϑ (2 * i + 1) (D.n (2 * i + 1)) (diagN (D.InitIndex (2 * i)) D.piNPlaces) •
          ρ (D.diagPointN (2 * i + 1))⁻¹ (D.liftAtN ϑ (2 * i) (v (2 * i)) (liftFn f) φ) := by
    simpa [ρ, liftAtN_apply] using D.lift_schrodingerOpAt_comp ϑ _ _ f (diagN _ D.piNPlaces) 1 φ
  have h_second
      (f : Matrix (D.X (2 * i + 1 + 1)) (D.X (2 * i + 1)) (D.nonInducedPlaces → ZMod D.N) → ℂ)
      (ψ : D.FormX (2 * i + 1)) :
      (D.liftKernel ϑ (2 * i + 1)).lift (schrodingerOpAt (P := D.nonInducedPlaces)
          (fun R ↦ liftFn f ((diagN (P := D.nonInducedPlaces) (D.InitIndex (2 * i + 1 + 1))
            (D.nonInducedPlaces \ D.piNPlaces)).val * R)) (v (2 * i + 1))) ψ =
        D.liftCharAtN ϑ (2 * i + 2) (D.n (2 * i + 1))
            (diagN (D.InitIndex (2 * i + 2)) (D.nonInducedPlaces \ D.piNPlaces)) •
          (D.formRepAtN (2 * i + 1 + 1)).ρ diagNInv (D.liftAtN ϑ (2 * i + 1) (v (2 * i + 1))
            (liftFn f) (ρ (D.diagPointN (2 * i + 1)) ψ)) := by
    -- The matrix `diagN` for all of `Σ_N` is the one moved here times the one of `δ_{2i+2}`.
    simpa [ρ, liftAtN_apply, conjEmbedGL, diagN_eq_sdiff_mul D.piNPlaces] using
      D.lift_schrodingerOpAt_comp ϑ _ _ f 1 (diagN _ (D.nonInducedPlaces \ D.piNPlaces))⁻¹ ψ
  -- The glued datum is a sum over `y` of tensors of the two kinds of data treated above.
  refine LinearMap.ext fun φ ↦ ?_
  rw [gluedDoubleLiftDatum,
    D.isSplitLevel_nonInducedPlaces.doubleLiftGluing_eq_sum_schrodingerOpAt
      D.isSplitLevel_piNPlaces]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_sum,
    TensorChain.liftInPairs_tmul, lastColDatum, charDatum, h_first, h_second]
  simp [ρ.self_inv_apply, gluedFactor, smul_smul, Units.smul_def]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- **All lifts become direct.** Let `m = 2 (ϱ + 1)` be the number of lifts, `f` the number of
infinite places of `E` and `b` the weight of the data `D`. There is a scalar `c` with
`‖ιₚ c‖ ≤ N ^ (m f b)` such that the following holds for all finite data `v j` of
`Hom (X_j, X_{j+1})` and all forms `φ` on `X_0` of level `levelX 0` that are ramified. The composite
`doubleLiftChain` of the `ϱ + 1` double lifts, whose data are glued from the projections of the
`v j` on the vacuum above `N`, sends `φ` to `c` times the image of `Up ^ (ϱ + 1) φ` under the
composite `chain` of the `m` direct lifts. -/
lemma doubleLiftChain_gluedDoubleLiftDatum_eq_smul_chain : ∃ c : ℂ,
    ‖ιₚ c‖ ≤ D.N ^ (D.m * D.f * D.b) ∧
    ∀ (v : ∀ j : ℕ, (D.homX j).finitePart) (φ : D.SourceForm), φ ∈ D.ramifiedSourceForms →
      doubleLiftChain (D.liftKernel ϑ)
          (D.gluedDoubleLiftDatum fun j : ℕ ↦ Space.vacuumProjFinPart (homX j) D.piNPlaces (v j))
            (D.ϱ + 1) φ =
        c • chain (D.liftKernel ϑ) (fun j : ℕ ↦ D.schrodingerOpAtN ϑ j directDatum (v j))
          (2 * (D.ϱ + 1))
          ((upOperator (D.formRepAtN 0) ^ (D.ϱ + 1)) φ) := by
  refine ⟨∏ i ∈ range (D.ϱ + 1), D.gluedFactor ϑ i *
    #(primitiveVectors (P := D.nonInducedPlaces) (N := D.N) (D.X (2 * i + 1))) •
      ∏ l ∈ range (2 * i + 2), (D.upCommutationFactor ϑ l : ℂ), ?_, fun v φ h_ram ↦ ?_⟩
  · -- Only the numbers `gluedFactor` can have negative valuation.
    have h_upCommutationFactor_le (j : ℕ) : ‖ιₚ (D.upCommutationFactor ϑ j)‖ ≤ 1 := by
      simpa [upCommutationFactor, div_le_one₀, field] using
        norm_detCharAt_diagN_anti (D.n_mono j.le_succ)
    have h_gluedFactor_le (i : ℕ) (hi : i ∈ range (D.ϱ + 1)) :
        ‖ιₚ (D.gluedFactor ϑ i)‖ ≤ D.N ^ (2 * D.f * D.b) :=
      D.norm_gluedFactor_le ϑ (mem_range_succ_iff.1 hi)
    have h_exp : (D.m : ℝ) * D.f * D.b = 2 * D.f * D.b * (D.ϱ + 1) := by
      push_cast [D.m_eq_two_mul_varrho_add_two]
      ring
    simp only [map_prod, map_mul, norm_prod, norm_mul, nsmul_eq_mul, map_natCast]
    grw [h_gluedFactor_le _ (by assumption), IsUltrametricDist.norm_natCast_le_one,
      h_upCommutationFactor_le]
    simp [h_exp, ← rpow_mul_natCast]
  · rw [doubleLiftChain, funext (D.liftInPairs_gluedDoubleLiftDatum ϑ v)]
    -- The direct lifts are the lifts `D.liftAtN ϑ j (v j) directDatum` by definition.
    exact compUpTo_gluedLift_eq_smul D.formRepAtN (fun j ↦ D.liftLaw_liftAtN ϑ j (v j))
      (D.mem_ramified_of_mem_ramifiedSourceForms h_ram) (D.ϱ + 1)

end ChainAtLevel

section ValuationAtLevel

open Real Matrix GeneralLinearGroup IsSplitLevel Function

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} (D : Data P) [PadicPlace D.N]

/-- Let `π` be the integer of `E` with `π π̄ = N`, and let `ω` be the Weil action of the finite
unitary groups of `X_j` and `X_{j+1}` on the finite data `v` of the theta kernel
`D.liftKernel ϑ j`. The operator `D.schrodingerOpAtN ϑ j directDatum` puts on `v`, at
`Σ_N = D.nonInducedPlaces`, the indicator of the integral matrices whose last column is the last
basis vector modulo `N`, in bases of the lattices `L_j`, `L_{j+1}` of integral vectors with last
coordinate divisible by `π`. It commutes with `ω (a, b)` for `a`, `b` in the levels `levelX` of
`X_j` and `X_{j+1}`, whose elements have last row congruent to `(0, …, 0, 1)` modulo `π`. -/
lemma omega_schrodingerOpAtN_directDatum (ϑ : D.TameChar) (j : ℕ) (v : (D.homX j).finitePart)
    (a : D.levelX j) (b : D.levelX (j + 1)) :
    (D.liftKernel ϑ j).ω (a, b) (D.schrodingerOpAtN ϑ j directDatum v) =
      D.schrodingerOpAtN ϑ j directDatum ((D.liftKernel ϑ j).ω (a, b) v) := by
  -- In bases of `L_j` and `L_{j+1}`, the parts `part a` and `part b` of `a` and `b` at `Σ_N`
  -- stabilise the standard marked lattices, so they fix the direct datum.
  let part {i : ℕ} (k : D.levelX i) : GL (D.X i) (LocProd D.nonInducedPlaces) :=
    atPlaces D.nonInducedPlaces ((D.diagPointN i)⁻¹ * k.1 * D.diagPointN i)
  have h_fix (S : Matrix (D.X (j + 1)) (D.X j) (LocProd D.nonInducedPlaces)) :
      directDatum ((part b)⁻¹.1 * S * (part a).1) = directDatum S :=
    directDatum_mul_mul_of_mem_mirabolic (D.atPlaces_conj_mem_mirabolic a)
      (D.atPlaces_conj_mem_mirabolic b) S
  -- Move the points `δ_j = diagPointN j` and `δ_{j+1}` into the function; the factor is the same
  -- on both sides. After `simp` the goal is an equation of two operators applied to `v`.
  ext1
  simp [schrodingerOpAtN, liftKernel_ω, directDatum, lastColDatum, pairWeilFinite_schrodingerOpAt,
    smul_left_cancel_iff, -coe_units_inv]
  dsimp [schrodingerOpAt, comp_def]
  -- The integral pair `(a, b)` passes through the operator and acts on its function.
  have h_int {i : ℕ} (k : D.levelX i) : k.1 ∈ stdLevel D.E (D.X i) :=
    levelOf_le_stdLevel (D.mem_levelX.1 k.2).1
  rw [pairWeil_schrodingerOp_of_mem isConjDisjoint (hΨ := isSchwartzBruhat_liftFn_mul ..) (h_int a)
    (h_int b)]
  refine congrArg (Space.schrodingerOp _ _ · _)
    (funext fun x ↦ .trans (congrArg directDatum ?_) (h_fix _))
  have h_left : (b.1.1.1)⁻¹.map (evalPlaces D.nonInducedPlaces) =
      (atPlaces D.nonInducedPlaces b.1).1⁻¹ := by
    rw [← coe_units_inv (atPlaces _ _), ← map_inv, ← coe_units_inv b.1.1]
    rfl
  have h_right : a.1.1.1.map (evalPlaces _) = (atPlaces D.nonInducedPlaces a.1).1 := rfl
  simp [part, h_left, h_right, Matrix.mul_assoc, -val_map_apply]

/-- Rank-one marked-derivative version of `schrodingerOpAtN_directDatum_mem_raises`: for ANY
clearing integer `D_clear` coprime to `D.N` (including `P.markedDiscrClearer`), rank-1 marked
derivative integrality at `D.sourceProfile` raises `N`-adic gauges from `δ_j` to `δ_{j+1}` by at
most `N ^ (f b)`. -/
lemma schrodingerOpAtN_directDatum_mem_raises_of_rankOne {D_clear : ℕ}
    (hD_cop : D.N.Coprime D_clear)
    (hA1 : ∀ (δF : NumberField.RingOfIntegers P.F), δF ≠ 0 →
      Parameters.IntegralMarkedTranslateDerivatives (p := D.N) (stdSpace D.E Unit)
        D.sourceProfile
        (algebraMap (NumberField.RingOfIntegers P.F) (NumberField.RingOfIntegers D.E) δF) D_clear)
    (ϑ : D.TameChar) (x : D.Translations) {j : ℕ} (hj : j < D.m) :
    D.schrodingerOpAtN ϑ j directDatum (D.translateDatum x j) ∈
      (D.liftKernel ϑ j).raises (p := D.N) (D.diagPointN j) (D.diagPointN (j + 1))
        (D.N ^ (D.f * D.b)) := by
  rw [← mul_one (D.diagPointN j), ← mul_one (D.diagPointN (j + 1)), schrodingerOpAtN,
    LinearMap.comp_apply, Kernel.omega_mem_raises_iff]
  exact D.schrodingerOpAt_directDatum_mem_raises_of_rankOne ϑ hD_cop hA1 x hj

/-- **Direct lifts lose little.** For `j < m`, the direct datum at `Σ_N`, in bases of `L_j` and
`L_{j+1}`, on a translate of the integral vacuum raises `N`-adic gauges from
`δ_j = D.diagPointN j` to `δ_{j+1}` by a factor at most `N ^ (f b)`. -/
lemma schrodingerOpAtN_directDatum_mem_raises (h_div : P.HasStandardDataIntegrality D.src)
    (ϑ : D.TameChar) (x : D.Translations) {j : ℕ} (hj : j < D.m) :
    D.schrodingerOpAtN ϑ j directDatum (D.translateDatum x j) ∈
      (D.liftKernel ϑ j).raises (p := D.N) (D.diagPointN j) (D.diagPointN (j + 1))
        (D.N ^ (D.f * D.b)) := by
  rw [← mul_one (D.diagPointN j), ← mul_one (D.diagPointN (j + 1)), schrodingerOpAtN,
    LinearMap.comp_apply, Kernel.omega_mem_raises_iff]
  exact D.schrodingerOpAt_directDatum_mem_raises ϑ h_div x hj

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- **Rank-one marked-derivative `p = D.N` valuation bound (`gaugeLe_compositeLift_at_N_of_rankOne`):**
for ANY clearing integer `D_clear` coprime to `D.N` (in particular `D_clear = P.markedDiscrClearer`
via `gaugeLe_compositeLift_at_N_of_marked`), rank-1 marked derivative integrality at `D.sourceProfile`
gives `GaugeLe (p := D.N) 1 (D.N ^ (2 * D.m * D.f * D.b)) (compositeLift ϑ Ψ φ)` with zero `P.d`
dependence. -/
lemma gaugeLe_compositeLift_at_N_of_rankOne {D_clear : ℕ}
    (hD_cop : D.N.Coprime D_clear)
    (hA1 : ∀ (δF : NumberField.RingOfIntegers P.F), δF ≠ 0 →
      Parameters.IntegralMarkedTranslateDerivatives (p := D.N) (stdSpace D.E Unit)
        D.sourceProfile
        (algebraMap (NumberField.RingOfIntegers P.F) (NumberField.RingOfIntegers D.E) δF) D_clear)
    {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ} (hΨ : IsChainDatum ϑ Ψ)
    {φ : D.SourceForm} (hφ_ramified : φ ∈ D.ramifiedSourceForms)
    (hφ_integral : φ.val ∈ D.upIntegralForms) :
    GaugeLe (p := D.N) 1 (D.N ^ (2 * D.m * D.f * D.b)) (compositeLift ϑ Ψ φ) := by
  let ψ₀ : D.FormX 0 := (upOperator (D.formRepAtN 0) ^ (D.ϱ + 1)) φ
  obtain ⟨h_source, h_integral⟩ : ψ₀ ∈ D.SourceForm ∧ GaugeLe (D.diagPointN 0) 1 ψ₀ := hφ_integral
  let ψ : D.SourceForm := ⟨ψ₀, h_source⟩
  let direct (x : D.Translations) (j : ℕ) : (D.homX j).finitePart :=
    D.schrodingerOpAtN ϑ j directDatum (D.translateDatum x j)
  -- All lifts become direct, at the cost of a scalar `c` and of replacing `φ` by `ψ`.
  obtain ⟨c, hc, h_chain⟩ := D.doubleLiftChain_gluedDoubleLiftDatum_eq_smul_chain ϑ
  have h_term (x : D.Translations) (hx : x ∈ Ψ.support) :
      chainOfTensor ϑ φ (D.gluedVacuum x) =
        c • chain (D.liftKernel ϑ) (direct x) (2 * (D.ϱ + 1)) ψ := by
    rw [← h_chain (D.translateDatum x) φ hφ_ramified,
      funext (D.vacuumProjFinPart_translateDatum ϑ (hΨ.mem_admissibleTranslations hx))]
    exact TensorChain.lift_pure ..
  have h_sum : chainOfTensor ϑ φ (gluedTensor Ψ) =
      c • chainCombination ϑ Ψ direct (2 * (D.ϱ + 1)) ψ := by
    simp +contextual only [gluedTensor, Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, Finset.smul_sum, smul_comm c, h_term]
  have h_compositeLift_eq :
      compositeLift ϑ Ψ φ = D.restrictToY (c • chainCombination ϑ Ψ direct D.m ψ) := by
    rw [compositeLift, h_sum]
    exact restrictToYOfEq_apply (l := 2 * (D.ϱ + 1)) _ fun j ↦ c • chainCombination ϑ Ψ direct j ψ
  -- Each of the `m` direct lifts loses at most `f b`.
  have h_direct : GaugeLe (D.diagPointN D.m) (D.N ^ ∑ _ ∈ Finset.range D.m, D.f * D.b)
      (chainCombination ϑ Ψ direct D.m ψ) :=
    hΨ.isWeakChainDatum.gaugeLe_chain ϑ.coprime.coprime_mul_left
      (fun j ↦ D.schrodingerOpAtN ϑ j directDatum)
      (fun j _ _ a b hb ↦ D.omega_schrodingerOpAtN_directDatum ϑ j _ a ⟨b, hb⟩) D.diagPointN
      (fun x _ _ hj ↦ D.schrodingerOpAtN_directDatum_mem_raises_of_rankOne hD_cop hA1 ϑ x hj)
      h_integral
  -- A bound at `D.diagPointN D.m` gives the same bound for the restriction at `1`: the change of
  -- lattice cancels the normalising division in the restriction map.
  rw [h_compositeLift_eq]
  refine GaugeLe.restrictToY_of_diag D (D.map_adeleExtension_diagPoint _ _) fun g ↦ ?_
  calc _ = ‖ιₚ c‖ * weylGauge _ (D.lastEntry D.m) (g * D.diagPointN D.m)
          ((chainCombination ϑ Ψ direct D.m ψ).1 g) := weylGauge_smul ..
    _ ≤ D.N ^ (D.m * D.f * D.b) * D.N ^ ∑ _ ∈ Finset.range D.m, D.f * D.b := by
      grw [h_direct g, hc]
    _ = D.N ^ (2 * D.m * D.f * D.b) := by
      simp [← rpow_add (Nat.cast_pos.2 D.N_prime.pos), two_mul, add_mul, mul_assoc]

/-- **Native `P.markedDiscrClearer` specialisation of `gaugeLe_compositeLift_at_N_of_rankOne`:**
discharges `D.N.Coprime P.markedDiscrClearer` unconditionally via `D.N_coprime_markedDiscrClearer`,
matching `erh-22`/`erh-23`'s `IntegralMarkedTranslateDerivatives ... P.markedDiscrClearer` directly. -/
lemma gaugeLe_compositeLift_at_N_of_marked
    (hA1 : ∀ (δF : NumberField.RingOfIntegers P.F), δF ≠ 0 →
      Parameters.IntegralMarkedTranslateDerivatives (p := D.N) (stdSpace D.E Unit)
        D.sourceProfile
        (algebraMap (NumberField.RingOfIntegers P.F) (NumberField.RingOfIntegers D.E) δF)
        P.markedDiscrClearer)
    {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ} (hΨ : IsChainDatum ϑ Ψ)
    {φ : D.SourceForm} (hφ_ramified : φ ∈ D.ramifiedSourceForms)
    (hφ_integral : φ.val ∈ D.upIntegralForms) :
    GaugeLe (p := D.N) 1 (D.N ^ (2 * D.m * D.f * D.b)) (compositeLift ϑ Ψ φ) :=
  D.gaugeLe_compositeLift_at_N_of_rankOne D.N_coprime_markedDiscrClearer hA1 hΨ hφ_ramified
    hφ_integral

/-- **The prime `N`, valuation.** Let `m` be the number of lifts, `f` the number of infinite places
of `E`, `b` the weight and `M` the principal level of the data `D`. Let `ϑ` be a twist, a character
of `U(1)` of weight `0` whose tame part is non-trivial exactly on the finite set `ϑ.Q` of places,
and let `q` be the product of their norms. Let `Ψ` be a chain datum for `ϑ`: a finitely supported
function on the tuples of finite adelic matrices by which the integral vacua of the
`Hom (X_j, X_{j+1})` are translated, supported on admissible tuples that vanish at the places prime
to `M q`, with values integral away from `q` (and bounded in size if `ϑ.Q` is empty), whose glued
tensor is fixed by the levels of `X_0, …, X_{m-1}`. Let `φ` be a ramified source form on `X_0` in
`upIntegralForms`: `Up ^ (m / 2) φ`, for the operator `Up = upOperator`, is a source form with
values integral for the lattice `L_0`. The composite lift of `φ` is the chain of double lifts by the
glued tensor of `Ψ`, restricted from `X_m` to `Y_m`. Then at every point `g` its value, moved by
`g⁻¹`, has coordinates of `N`-adic absolute value at most `N ^ (2 m f b)`. -/
lemma gaugeLe_compositeLift_at_N (h_div : P.HasStandardDataIntegrality D.src)
    {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ} (hΨ : IsChainDatum ϑ Ψ)
    {φ : D.SourceForm} (hφ_ramified : φ ∈ D.ramifiedSourceForms)
    (hφ_integral : φ.val ∈ D.upIntegralForms) :
    GaugeLe (p := D.N) 1 (D.N ^ (2 * D.m * D.f * D.b)) (compositeLift ϑ Ψ φ) :=
  D.gaugeLe_compositeLift_at_N_of_marked
    (D.integralMarkedTranslateDerivatives_rankOne_of_hasStandardDataIntegrality h_div)
    hΨ hφ_ramified hφ_integral

end ValuationAtLevel

end New.Data
