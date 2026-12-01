import New.Congruences.LocalLoss.CrystallineCocycles
import New.Reduction.Data.Magnitudes
import New.Reduction.Data.SignedLabelCertificate

/-!
# The defect of the dual of a summand at a place above ℓ

This file bounds, at a place above ℓ, the normalised defect of the Tate dual of a summand whose
class is adapted to the summands of the data `D`. Here `New.Selmer.IsCompletionGroup` identifies Γ
with the Galois group of a completion of E, and `complexEmbeddingOf e g` is the complex embedding of
E read by g in G_ℓ. This file checks that the data satisfy the size conditions of the crystalline
bound, treats the tame case at the primes `D.levelPrime n`, and compares both bounds with the local
loss `New.Selmer.defectBound`.

## Main definitions and results

* `New.Selmer.IsSummandClass`: The lattices `L i` are the summands at a place above `ℓ`, and `F`,
  `K`, `U` are the data of a class `New.Lift.InClass F K U` adapted to them. The summand `L none` is
  the main summand, of rank `r` and with jumps `J g` at `coefficientEmbedding O g`; the summand
  `L (some c)` has the single jump `c < t`.
* `New.Selmer.summand_defect_le_at_place`: let `D` be the data, take the coefficient ring `O`
  sufficiently large, and consider summands consisting of one lattice of rank r, the main summand,
  and further lattices with a single jump each. If a summand lies in a tame or crystalline class
  adapted to the summands, then the defect of its dual is at most [G_ℓ :
  j(Γ)] · rank · `New.Selmer.defectBound` / x, where x = 1 for the main summand and x = D.t
  otherwise.

Notions from other files:
* `New.Lift.GalLattice`: A finite free O-module with a compatible ℤ_ℓ-module structure, together
  with an O-linear representation of the group Γ on it.
* `New.Period.IsPotentiallyCrystalline`: for a representation on T and the crystalline period ring
  B, the elements of B⊗T fixed by all g with j(g) near 1 span B⊗T over B.
* `New.Period.jump`: The multiplicity of the Hodge–Tate jump u at γ: the dimension over ℚ̄_ℓ (zero
  if infinite) of the space `New.Period.hodgeTateMaps`.
* `New.Data.t`: The natural number t = 5r, where r is the rank in the data.
* `New.Selmer.CrystallineSizes`: the size conditions of the crystalline bound on its eight
  parameters.

## Relation to the literature

See `New.Congruences.FirstOrder.RibetElement` for related work. See `Lib.PadicHodge.BlochKato` for
sources.
-/

section OnePlaceDefect

open New Period Lift CoeffRing Module Nat NeZero NumberField Data Finset

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]

/-- The start of the far window at the embedding `σ` that holds the jumps near `∓ w_i`: it is
`D.natB` if the place of `σ` lies in `D.bPlaces` and `D.offWeight` otherwise, plus `i Δ + h₂ - 2 t`
with `Δ = D.gap`, `h₂ = D.halfGap` and `t = D.t`. -/
noncomputable abbrev New.Selmer.farWindowStart {P : Parameters kBase} (D : Data P) (i : ℕ)
    (σ : D.E →+* ℂ) : ℕ :=
  ite (InfinitePlace.mk σ ∈ D.bPlaces)
  (h := Classical.dec (InfinitePlace.mk σ ∈ D.bPlaces)) D.natB D.offWeight +
    (i * D.gap + D.halfGap - 2 * D.t)

/-- Let `w_i = D.liftWeight i` be the `i`-th weight at the place of `σ`, and let `ε = cmSign σ` be
`1` if `σ` is in the CM type and `-1` otherwise. Let each member of `J` be low
(`Δ / 4 ≤ |u| ≤ 2 m Δ` with `Δ = D.gap`) or within `D.t` of `-ε w_i`, and let each member of `U` lie
in `J` or in `[0, t)`, with `t ≤ D.t`. Put `η = h₂² + 1` with `h₂ = D.halfGap`, and let
`S = farWindowStart D i σ`, which equals `w_i - 2 D.t`. Then `U` lies in the union of `[-η, η]` and
`-ε [S, S + 4 D.t]`, and the dual jumps `-u - 1` lie in the union of `[-η, η]` and
`ε [S, S + 4 D.t]`. -/
lemma New.Selmer.fitsWindows_and_image_neg_sub_one {P : Parameters kBase} {D : Data P} {t i : ℕ}
    {σ : D.E →+* ℂ} {J : Multiset ℤ} {U : Finset ℤ} (ht : t ≤ D.t)
    (hJ : ∀ u ∈ J, D.gap ≤ 4 * u.natAbs ∧ u.natAbs ≤ 2 * D.m * D.gap ∨
      |cmSign σ * u + D.liftWeight i (InfinitePlace.mk σ)| ≤ D.t)
    (hU : ∀ u ∈ U, u ∈ J ∨ ∃ c < t, u = (c : ℕ)) :
    FitsWindows (D.halfGap ^ 2 + 1) (-cmSign σ) (farWindowStart D i σ) (4 * D.t) U ∧
      FitsWindows (D.halfGap ^ 2 + 1) (cmSign σ) (farWindowStart D i σ) (4 * D.t)
        (U.image fun u : ℤ ↦ -u - 1) := by
  have ht_pos : 0 < D.t := D.t_odd.pos
  have ht_small : 3 * D.t ≤ D.halfGap := D.nat_le_of_hasLogBound
  have h_low_le : 2 * D.m * D.gap ≤ D.halfGap ^ 2 := D.nat_le_of_hasLogBound
  set S : ℕ := farWindowStart D i σ with hS
  have hw : D.liftWeight i (.mk σ) = S + 2 * D.t := by
    simp only [hS, liftWeight_eq, weight_eq_ite, farWindowStart]
    split_ifs <;> omega
  -- A member of `U` is low, or `∓ u` lies within `D.t` of `w_i = S + 2 D.t`.
  have h_range (u : ℤ) (hu : u ∈ U) :
      u.natAbs ≤ D.halfGap ^ 2 ∨
      ((cmSign σ : ℤ) = 1 ∧ S + D.t ≤ -u ∧ -u ≤ S + 3 * D.t) ∨
      ((cmSign σ : ℤ) = -1 ∧ S + D.t ≤ u ∧ u ≤ S + 3 * D.t) := by
    obtain huJ | ⟨c, hc, rfl⟩ := hU u hu
    · obtain ⟨-, h_low⟩ | h_high := hJ u huJ
      · exact .inl (h_low.trans h_low_le)
      have hσ : (cmSign σ : ℤ) = 1 ∨ (cmSign σ : ℤ) = -1 := Int.isUnit_iff.1 (cmSign σ).isUnit
      rw [hw, abs_le] at h_high
      lia
    · rw [sq]
      have h_sq : D.halfGap ≤ D.halfGap * D.halfGap := D.halfGap.le_mul_self
      omega
  refine ⟨fun u hu ↦ ?_, forall_mem_image.2 fun u hu ↦ ?_⟩
  · specialize h_range u hu
    rw [Units.val_neg]
    omega
  · specialize h_range u hu
    omega

/-- If `2 ≤ h²`, the members `a` of `J` whose dual jump `-a - 1` lies in `[-h² - 1, h² + 1]` are
at most as many as those with `|a| ≤ 2 h²`, both counted with multiplicity. -/
lemma New.Selmer.sum_count_neg_sub_one_le {h : ℕ} (hh : 2 ≤ h ^ 2) (J : Multiset ℤ) :
    ∑ u ∈ Finset.Icc (-1 + -(h : ℤ) ^ 2) ((h : ℤ) ^ 2 + 1), Multiset.count (-u - 1) J ≤
      J.countP (·.natAbs ≤ 2 * h ^ 2) := by
  induction J using Multiset.induction with
  | empty => simp
  | cons a J ih =>
    -- The new member `a` is counted on the left at `u = -a - 1` only.
    have h_iff (u : ℤ) : -u - 1 = a ↔ u = -a - 1 := by omega
    simp only [Multiset.count_cons, Multiset.countP_cons, sum_add_distrib, h_iff, sum_ite_eq',
      mem_Icc]
    lia

/-- A relation between two letters determines the action on roots of unity: if `ζ` in `O` is a
primitive `N`-th root of unity and `g' ζ = (g ζ) ^ n`, then `g' g⁻¹` raises every `N`-th root of
unity to the power `n`. -/
lemma New.Selmer.smul_eq_pow_of_coefficientEmbedding_eq_pow {ℓ N n : ℕ} [ThePrime ℓ] [NeZero N]
    {O : CoeffRing ℓ} {ζ : ↑O} (hζ : IsPrimitiveRoot ζ N) {g g' : Gp ℓ}
    (h_pow : coefficientEmbedding O g' ζ = coefficientEmbedding O g ζ ^ n) :
    ∀ z : PadicAlgCl ℓ, z ^ N = 1 → (g' * g⁻¹) • z = z ^ n := by
  have h_prim : IsPrimitiveRoot (g ζ) N :=
    (IsPrimitiveRoot.coe_submonoidClass_iff.2 hζ).map_of_injective g.injective
  have h_smul : (g' * g⁻¹) • g ζ = g ζ ^ n := by simpa [coefficientEmbedding, ← map_pow] using h_pow
  exact cyclotomicCharMod_eq_iff.mp (cyclotomicCharMod_eq_of_isPrimitiveRoot h_prim h_smul)

/-- Let `𝒥.toGp : Γ → G_ℓ` be an open embedding onto the elements of `G_ℓ = Gal(ℚ̄_ℓ / ℚ_ℓ)` that
fix `e E`. Let `k` be a Kummer chart of `Γ` (a subring `W(𝔽_{ℓ^f})⟦z⟧` of `A_inf` adapted to `Γ`)
that is unramified, with `f = k.f`, and let `ζ` in `O` be a primitive `(ℓ ^ f - 1)`-th root of
unity. If `g ζ = g' ζ`, where `coefficientEmbedding O g` is the embedding `x ↦ g x` of `O ⊆ ℚ̄_ℓ`
into `ℂ_ℓ`, then `g` and `g'` give the same complex embedding of `E`. -/
lemma New.Selmer.complexEmbeddingOf_eq_of_coefficientEmbedding_eq {E : Type} [Field E]
    {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {Γ : Type} [Group Γ] [𝒥 : OverGp Γ ℓ] [TopologicalSpace Γ]
    {e : E →+* PadicAlgCl ℓ} (h_group : IsCompletionGroup e 𝒥.toGp) {k : KummerChart ⟨Γ⟩}
    (h_un : k.IsUnramified) {O : CoeffRing ℓ} {ζ : ↑O} (hζ : IsPrimitiveRoot ζ (ℓ ^ k.f.val - 1))
    {g g' : Gp ℓ} (h_eq : coefficientEmbedding O g ζ = coefficientEmbedding O g' ζ) :
    complexEmbeddingOf e g = complexEmbeddingOf e g' := by
  -- The element `g g'⁻¹` fixes the constants `W(𝔽_{ℓ^f})` of the chart (`FixesLambda`) and the
  -- image `theta k.z = -ℓ` of its variable, so it lies in the image of `Γ`.
  have h_roots : ∀ z : PadicAlgCl ℓ, z ^ (ℓ ^ k.f.val - 1) = 1 → (g * g'⁻¹) • z = z ^ 1 :=
    smul_eq_pow_of_coefficientEmbedding_eq_pow hζ (h_eq.trans (pow_one _).symm)
  have h_const : FixesLambda k.f (g * g'⁻¹) :=
    (fixes_roots_iff_fixesLambda _).mp (by simpa using h_roots)
  have h_z : (g * g'⁻¹) • theta k.z = theta k.z := by
    obtain ⟨hE : k.E = k.z + ℓ, -⟩ := h_un
    rw [← sub_eq_iff_eq_add.mpr hE]
    simp [k.theta_E]
  have h_mem : g * g'⁻¹ ∈ 𝒥.toGp.range := k.chart_isChartOf _ ⟨h_const, h_z⟩
  exact h_group.complexEmbeddingOf_eq_iff.mpr h_mem

/-- If a Frobenius `F` for `ℓ ^ f` (`IsFrob (intQpBar ℓ) (ℓ ^ f) F`) fixes a primitive `N`-th root
of unity `z`, then `z ^ ℓ ^ v` is an `(ℓ ^ f - 1)`-th root of unity. Here `v = N.factorization ℓ` is
the `ℓ`-adic valuation of `N`, so `z ^ ℓ ^ v` has order prime to `ℓ`. -/
lemma New.Selmer.pow_ordProj_pow_sub_one_eq_one {ℓ N : ℕ} [hp : ThePrime ℓ] [NeZero N] {f : ℕ+}
    {F : Gp ℓ} (hF : IsFrob (intQpBar ℓ) (ℓ ^ f.val) F) {z : PadicAlgCl ℓ}
    (hz : IsPrimitiveRoot z N) (h_fix : F z = z) :
    (z ^ ℓ ^ N.factorization ℓ) ^ (ℓ ^ f.val - 1) = 1 := by
  set ξ : PadicAlgCl ℓ := z ^ ℓ ^ N.factorization ℓ with hξ
  have h_prim : IsPrimitiveRoot ξ (N / ℓ ^ N.factorization ℓ) :=
    hz.pow_of_dvd (NeZero.ne _) (ordProj_dvd N ℓ)
  have h_frob : F ξ = ξ ^ ℓ ^ f.val :=
    apply_eq_pow_of_isFrob hF (not_dvd_ordCompl hp.out (NeZero.ne N)) h_prim.pow_eq_one
  have h_mul : ξ ^ (ℓ ^ f.val - 1) * ξ = ξ := by
    rw [pow_sub_one_mul (NeZero.ne _), ← h_frob, hξ, map_pow, h_fix]
  exact (mul_eq_right₀ (pow_ne_zero _ (hz.ne_zero (NeZero.ne N)))).1 h_mul

/-- No three b-places follow one another closely along `z ↦ z ^ ℓ`, for `ℓ ≤ D.k * D.t`. Here
`D.bPlaces` is the sparse set of infinite places of `E = D.E` of weight `D.natB`. Let `j : Γ → G_ℓ`
be an open embedding onto the elements that fix `e E`, let its image contain `F` acting as
`x ↦ x ^ ℓ ^ f` on the residue field of the valuation ring `intQpBar ℓ` of `ℚ̄_ℓ`, and let `ζ` in
`O` be a primitive `(ℓ ^ f - 1)`-th root of unity. Write `g ζ` for `coefficientEmbedding O g ζ`. If
`g₁ ζ = (g₀ ζ) ^ ℓ ^ a` and `g₂ ζ = (g₀ ζ) ^ ℓ ^ (a + b)` with `1 ≤ a, b ≤ ⌊log_ℓ (D.halfGap ^ 3)⌋`,
and the complex embeddings `complexEmbeddingOf e g` of `E` for `g = g₀` and `g = g₂` lie at places
in `D.bPlaces`, then that for `g = g₁` does not. -/
lemma New.Selmer.notMem_bPlaces_of_coefficientEmbedding_eq_pow {P : Parameters kBase} {D : Data P} {ℓ : ℕ}
    [hp : ThePrime ℓ] [PadicIso ℓ] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    {e : D.E →+* PadicAlgCl ℓ} {j : Γ →* Gp ℓ} (hj : IsCompletionGroup e j) {f : ℕ+} {F : Gp ℓ}
    (hF_mem : F ∈ j.range) (hF : IsFrob (intQpBar ℓ) (ℓ ^ f.val) F) (hℓ : ℓ ≤ D.k * D.t)
    {O : CoeffRing ℓ} {ζ : ↑O} (hζ : IsPrimitiveRoot ζ (ℓ ^ f.val - 1)) {a b : ℕ}
    (ha : a ∈ Icc 1 (ℓ.log (D.halfGap ^ 3))) (hb : b ∈ Icc 1 (ℓ.log (D.halfGap ^ 3)))
    {g₀ g₁ g₂ : Gp ℓ} (hg₁ : coefficientEmbedding O g₁ ζ = coefficientEmbedding O g₀ ζ ^ ℓ ^ a)
    (hg₂ : coefficientEmbedding O g₂ ζ = coefficientEmbedding O g₀ ζ ^ ℓ ^ (a + b))
    (h_mem₀ : InfinitePlace.mk (complexEmbeddingOf e g₀) ∈ D.bPlaces)
    (h_mem₂ : InfinitePlace.mk (complexEmbeddingOf e g₂) ∈ D.bPlaces) :
    InfinitePlace.mk (complexEmbeddingOf e g₁) ∉ D.bPlaces := by
  -- By `notMem_bPlaces_of_short_arc` it suffices that `g₂ g₀⁻¹` and `g₂ g₁⁻¹` raise `ξ` to the
  -- powers `ℓ ^ (a + b)` and `ℓ ^ b`, with `a + b < l₀`. Here `ξ` is the prime-to-`ℓ` part of the
  -- `q₁`-th root of unity `P.ζ D.towerExp`.
  let ξ : PadicAlgCl ℓ := e (P.ζ D.towerExp) ^ ℓ ^ (P.q₁ D.towerExp).factorization ℓ
  obtain ⟨-, h_range : ∀ g : Gp ℓ, g ∈ j.range ↔ ∀ x : D.E, g (e x) = e x⟩ := hj
  have hξ : ξ ^ (ℓ ^ f.val - 1) = 1 :=
    pow_ordProj_pow_sub_one_eq_one hF (P.isPrimitiveRoot_zeta.map_of_injective e.injective)
      ((h_range F).1 hF_mem _)
  have h_log : ℓ.log (D.halfGap ^ 3) ≤ D.towerExp * 12 := by
    have h_size : D.halfGap ^ 3 ≤ (2 ^ D.towerExp) ^ 12 := D.nat_le_of_hasLogBound
    simpa [← pow_mul 2] using log_mono .refl hp.out.one_lt h_size
  have hg₂₁ : coefficientEmbedding O g₂ ζ = coefficientEmbedding O g₁ ζ ^ ℓ ^ b := by
    rw [hg₂, hg₁, pow_add, pow_mul]
  obtain ⟨hb_pos, hb_lt, h_short⟩ : 0 < b ∧ b < a + b ∧ a + b ≤ 27 * D.towerExp := by
    rw [mem_Icc] at ha hb
    omega
  exact notMem_bPlaces_of_short_arc h_mem₀ h_mem₂
    (smul_eq_pow_of_coefficientEmbedding_eq_pow hζ hg₂ ξ hξ)
    (smul_eq_pow_of_coefficientEmbedding_eq_pow hζ hg₂₁ ξ hξ) hℓ hb_pos hb_lt
    (h_short.trans_lt (mul_lt_l₀ D.towerExp))

section IntrinsicLetters

open New Selmer Period CoeffRing NumberField Finset

variable {N ℓ : ℕ}

/-- A nonempty marking forces every period of the prime-to-ℓ Frobenius multiplier to be at
least half the horizon. Use the same marked label at the times zero, `f` and `2 * f`. -/
lemma New.Selmer.SignedLabelCertificate.horizon_le_two_mul_period {R f : ℕ}
    {C : Set (ZMod N)ˣ} (hc : SignedLabelCertificate N ℓ R C) (hne : C.Nonempty)
    (hf : 0 < f) (hperiod : (ℓ : ZMod (ordCompl[ℓ] N)) ^ f = 1) : R ≤ 2 * f := by
  obtain ⟨w, hw⟩ := hne
  by_contra! hlt
  exact hc f (f + f) hf (by omega) (by omega)
    ⟨w, hw, w, hw, w, hw, 1, 1, by simp [hperiod], by simp [pow_add, hperiod]⟩

/-- A certificate at the base conductor holds on the full preimage at any multiple of that
conductor. Reducing a hypothetical signed triple gives a signed triple with the same gaps and
signs, including when several of its labels have the same reduction. -/
lemma New.Selmer.SignedLabelCertificate.comap_unitsMap {M R : ℕ}
    (hMN : M ∣ N) {C : Set (ZMod M)ˣ} (sparse : SignedLabelCertificate M ℓ R C) :
    SignedLabelCertificate N ℓ R (ZMod.unitsMap hMN ⁻¹' C) := by
  have hd := Nat.ordCompl_dvd_ordCompl_of_dvd hMN ℓ
  let reduce := ZMod.castHom hd (ZMod (ordCompl[ℓ] M))
  have hcomm (x : (ZMod N)ˣ) :
      reduce (ZMod.unitsMap (Nat.ordCompl_dvd N ℓ) x).val =
        (ZMod.unitsMap (Nat.ordCompl_dvd M ℓ) (ZMod.unitsMap hMN x)).val := by
    exact RingHom.congr_fun (Subsingleton.elim
      (reduce.comp (ZMod.castHom (Nat.ordCompl_dvd N ℓ) _))
      ((ZMod.castHom (Nat.ordCompl_dvd M ℓ) _).comp (ZMod.castHom hMN _))) x.val
  have descend {u v : (ZMod N)ˣ} {ε : ℤˣ} {j : ℕ}
      (h : (ZMod.unitsMap (Nat.ordCompl_dvd N ℓ) (u / v)).val = (ε : ℤ) * ℓ ^ j) :
      (ZMod.unitsMap (Nat.ordCompl_dvd M ℓ) (ZMod.unitsMap hMN u / ZMod.unitsMap hMN v)).val =
        (ε : ℤ) * ℓ ^ j := by
    rw [← map_div, ← hcomm, h, map_mul, map_intCast, map_pow, map_natCast]
  rintro i j hi hij hj ⟨w, hw, v, hv, u, hu, ε, ε', h₁, h₂⟩
  exact sparse i j hi hij hj ⟨_, hw, _, hv, _, hu, ε, ε', descend h₁, descend h₂⟩

/-- The residue Frobenius of a completion fixing a primitive conductor root has a period on
the prime-to-ℓ labels. A single certified label therefore bounds the horizon by twice the
residue degree, even at primes dividing the conductor. -/
lemma New.Selmer.SignedLabelCertificate.horizon_le_two_mul_of_isFrob
    [hp : ThePrime ℓ] [NeZero N] {R : ℕ} {C : Set (ZMod N)ˣ}
    (hc : SignedLabelCertificate N ℓ R C) (hne : C.Nonempty)
    {f : ℕ+} {F : Gp ℓ} (hF : IsFrob (intQpBar ℓ) (ℓ ^ f.val) F)
    {z : PadicAlgCl ℓ} (hz : IsPrimitiveRoot z N) (hfix : F z = z) : R ≤ 2 * f.val := by
  have hprim : IsPrimitiveRoot (z ^ ℓ ^ N.factorization ℓ) (ordCompl[ℓ] N) :=
    hz.pow_of_dvd (pow_ne_zero _ hp.out.ne_zero) (Nat.ordProj_dvd N ℓ)
  have hdvd := hprim.dvd_of_pow_eq_one _ (pow_ordProj_pow_sub_one_eq_one hF hz hfix)
  have hmod : ℓ ^ f.val ≡ 1 [MOD ordCompl[ℓ] N] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.out.one_le)).2 hdvd).symm
  exact hc.horizon_le_two_mul_period hne f.pos (by
    simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod)

variable {E : Type} [Field E] [CMType E] [NeZero N] [hp : ThePrime ℓ] [PadicIso ℓ]

/-- The label of each marked place is taken at its CM-type embedding. A power relation between
two coefficient letters gives the signed ratio of their cyclotomic labels, in reverse order
because the complex reading uses the inverse Galois element. -/
lemma New.Selmer.signedLabelRatio_of_letterPow
    {ξ : E} (hξ : IsPrimitiveRoot ξ N) (hstar : star ξ = ξ⁻¹)
    {ξC : ℂ} (hC : IsPrimitiveRoot ξC N) (e : E →+* PadicAlgCl ℓ)
    {g g' : Gp ℓ} {u v : (ZMod N)ˣ} {j : ℕ}
    (hu : Φ (InfinitePlace.mk (complexEmbeddingOf e g)) ξ = ξC ^ (u : ZMod N).val)
    (hv : Φ (InfinitePlace.mk (complexEmbeddingOf e g')) ξ = ξC ^ (v : ZMod N).val)
    {f : ℕ+} {O : CoeffRing ℓ} {ζ : ↑O} (hζ : IsPrimitiveRoot ζ (ℓ ^ f.val - 1))
    (hroot : (e ξ ^ ℓ ^ N.factorization ℓ) ^ (ℓ ^ f.val - 1) = 1)
    (hpow : coefficientEmbedding O g' ζ = coefficientEmbedding O g ζ ^ ℓ ^ j) :
    (ZMod.unitsMap (Nat.ordCompl_dvd N ℓ) (u / v)).val =
      (cmSign (complexEmbeddingOf e g) * cmSign (complexEmbeddingOf e g') : ℤ) * ℓ ^ j := by
  apply unitsMap_eq_cmSign_mul_pow hξ hstar e g g' (N.factorization ℓ) j
    (smul_eq_pow_of_coefficientEmbedding_eq_pow hζ hpow _ hroot) _ _
    ((Nat.coprime_ordCompl hp.out (NeZero.ne N)).pow_left _)
  rw [hu, hv, ← pow_mul]
  apply New.Parameters.pow_eq_pow_of_modEq hC
  rw [← ZMod.natCast_eq_natCast_iff]
  simp [Nat.cast_mul]
  exact congrArg Units.val (show v * (u / v) = u from mul_div_cancel _ _).symm

/-- For any two returns strictly before the certificate horizon, three coefficient letters
on the orbit cannot all come from marked places. Reading backwards from time `j` gives the
two signed ratios at times `j - i` and `j`. The three places may coincide. -/
lemma New.Selmer.SignedLabelCertificate.notMem_of_letterPowers
    {R : ℕ} {C : Set (ZMod N)ˣ} (hc : SignedLabelCertificate N ℓ R C)
    {ξ : E} (hξ : IsPrimitiveRoot ξ N) (hstar : star ξ = ξ⁻¹)
    {ξC : ℂ} (hC : IsPrimitiveRoot ξC N) (e : E →+* PadicAlgCl ℓ)
    {B : Set (InfinitePlace E)} {label : InfinitePlace E → (ZMod N)ˣ}
    (hlabel : ∀ w ∈ B, Φ w ξ = ξC ^ (label w : ZMod N).val)
    (hmarked : ∀ w ∈ B, label w ∈ C) {f : ℕ+} {O : CoeffRing ℓ} {ζ : ↑O}
    (hζ : IsPrimitiveRoot ζ (ℓ ^ f.val - 1))
    (hroot : (e ξ ^ ℓ ^ N.factorization ℓ) ^ (ℓ ^ f.val - 1) = 1)
    {g₀ g₁ g₂ : Gp ℓ} {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j < R)
    (h₁₀ : coefficientEmbedding O g₁ ζ = coefficientEmbedding O g₀ ζ ^ ℓ ^ i)
    (h₂₀ : coefficientEmbedding O g₂ ζ = coefficientEmbedding O g₀ ζ ^ ℓ ^ j)
    (h₀ : InfinitePlace.mk (complexEmbeddingOf e g₀) ∈ B)
    (h₁ : InfinitePlace.mk (complexEmbeddingOf e g₁) ∈ B) :
    InfinitePlace.mk (complexEmbeddingOf e g₂) ∉ B := by
  intro h₂
  have h₂₁ : coefficientEmbedding O g₂ ζ = coefficientEmbedding O g₁ ζ ^ ℓ ^ (j - i) := by
    rw [h₁₀, ← pow_mul, ← pow_add, Nat.add_sub_of_le hij.le, h₂₀]
  exact hc (j - i) j (by omega) (by omega) hj
    ⟨_, hmarked _ h₂, _, hmarked _ h₁, _, hmarked _ h₀,
      cmSign (complexEmbeddingOf e g₁) * cmSign (complexEmbeddingOf e g₂),
      cmSign (complexEmbeddingOf e g₀) * cmSign (complexEmbeddingOf e g₂),
      signedLabelRatio_of_letterPow hξ hstar hC e (hlabel _ h₁) (hlabel _ h₂) hζ hroot h₂₁,
      signedLabelRatio_of_letterPow hξ hstar hC e (hlabel _ h₀) (hlabel _ h₂) hζ hroot h₂₀⟩

/-- On any CM host with a chosen primitive conductor root, the signed-power certificate on the
marked labels gives the Kummer chart's thick letters. Only marked places need label readings.
At a bad prime the row supplies a common sign; at a good prime the chart separates embeddings. -/
theorem New.Selmer.LettersReadThick.of_signedLabelCertificate
    {Γ : Type} [Group Γ] [𝒥 : OverGp Γ ℓ] [TopologicalSpace Γ] {e : E →+* PadicAlgCl ℓ}
    (hgroup : IsCompletionGroup e 𝒥.toGp) {k : KummerChart ⟨Γ⟩}
    {Q h R : ℕ} (hindex : k.e * k.f = 𝒥.toGp.range.index) (he : k.e ≤ h)
    {F : Gp ℓ} (hFmem : F ∈ 𝒥.toGp.range) (hF : IsFrob (intQpBar ℓ) (ℓ ^ k.f.val) F)
    {O : CoeffRing ℓ} {ζ : ↑O} (hζ : IsPrimitiveRoot ζ (ℓ ^ k.f.val - 1))
    {ξ : E} (hξ : IsPrimitiveRoot ξ N) (hstar : star ξ = ξ⁻¹)
    {ξC : ℂ} (hC : IsPrimitiveRoot ξC N)
    (B : Set (InfinitePlace E)) (label : InfinitePlace E → (ZMod N)ˣ)
    (hlabel : ∀ w ∈ B, Φ w ξ = ξC ^ (label w : ZMod N).val)
    (horizon : ℓ ≤ Q → 2 * ℓ.log (h ^ 3) < R)
    {C : Set (ZMod N)ˣ} (hmarked : ∀ w ∈ B, label w ∈ C)
    (sparse : ℓ ≤ Q → SignedLabelCertificate N ℓ R C)
    (hlocal : k.IsUnramified ∧ 5 ≤ ℓ ∨ ℓ ≤ Q ∧ ∀ g g' : Gp ℓ,
      InfinitePlace.mk (complexEmbeddingOf e g) ∈ B →
      InfinitePlace.mk (complexEmbeddingOf e g') ∈ B →
      cmSign (complexEmbeddingOf e g) = cmSign (complexEmbeddingOf e g')) :
    ∃ (T : ℂ_[ℓ] → Prop) (s : ℂ_[ℓ] → ℤˣ),
      LettersReadThick k (fun g : Gp ℓ ↦ coefficientEmbedding O g ζ)
        (fun g ↦ InfinitePlace.mk (complexEmbeddingOf e g) ∈ B)
        (fun g ↦ cmSign (complexEmbeddingOf e g)) Q h T s := by
  classical
  let letter (g : Gp ℓ) := coefficientEmbedding O g ζ
  let marked (g : Gp ℓ) := InfinitePlace.mk (complexEmbeddingOf e g) ∈ B
  let good := k.IsUnramified ∧ 5 ≤ ℓ
  let reads (z : ℂ_[ℓ]) (g : Gp ℓ) := if good then letter g = z else marked g
  let s (z : ℂ_[ℓ]) := cmSign (complexEmbeddingOf e (Classical.epsilon (reads z)))
  have hroot := pow_ordProj_pow_sub_one_eq_one hF (hξ.map_of_injective e.injective)
    ((hgroup.2 F).1 hFmem ξ)
  have hemb (hg : good) {g g' : Gp ℓ} (hgg : letter g = letter g') :
      complexEmbeddingOf e g = complexEmbeddingOf e g' :=
    complexEmbeddingOf_eq_of_coefficientEmbedding_eq hgroup hg.1 hζ hgg
  refine ⟨fun z ↦ ∃ g, marked g ∧ letter g = z, s, hindex, he, ?_, ?_, ?_, ?_⟩
  · intro g hg
    refine ⟨fun hg' ↦ ⟨g, hg', rfl⟩, fun ⟨g', hg', hgg⟩ ↦ ?_⟩
    rcases hg with hg | hlarge
    · exact hg
    · have hgood := hlocal.resolve_right fun hb ↦ hlarge.not_ge hb.1
      simpa only [marked, hemb hgood hgg] using hg'
  · intro g hg
    by_cases hgood : good
    · have hr : reads (letter g) (Classical.epsilon (reads (letter g))) :=
        Classical.epsilon_spec ⟨g, by simp [reads, hgood]⟩
      exact congrArg cmSign (hemb hgood (by simpa [reads, hgood] using hr)).symm
    · obtain ⟨hsmall, hsign⟩ := hlocal.resolve_left hgood
      have hm : marked g := hg.resolve_right hsmall.not_gt
      have hr : reads (letter g) (Classical.epsilon (reads (letter g))) :=
        Classical.epsilon_spec ⟨g, by simpa [reads, hgood] using hm⟩
      exact hsign _ _ hm (by simpa [reads, hgood] using hr)
  · rcases hlocal with hg | ⟨hsmall, hsign⟩
    · exact Or.inl hg
    · by_cases hg : good
      · exact Or.inl hg
      · exact Or.inr ⟨hsmall, by simp [s, reads, hg]⟩
  · rintro hℓ z a ha b hb ⟨g₀, h₀, rfl⟩ ⟨g₁, h₁, h₁₀⟩ ⟨g₂, h₂, h₂₀⟩
    have hbound := horizon hℓ
    rw [mem_Icc] at ha hb
    exact (sparse hℓ).notMem_of_letterPowers hξ hstar hC e hlabel hmarked hζ hroot
      (by omega : 0 < a) (by omega : a < a + b) (by omega) h₁₀ h₂₀ h₀ h₁ h₂

/-- At a completion of any CM host, the signed label certificate supplies a chart and thick
readers over every sufficiently large coefficient ring. The same chart works for all these rings.
For a nonempty base certificate the horizon is at most twice the residue degree. The completion
index bounds the ramification degree. The marks may be thinned over a divisor of the conductor. -/
theorem New.Selmer.SignedLabelCertificate.exists_kummerChart
    {Γ : Type} [Group Γ] [𝒥 : OverGp Γ ℓ] [TopologicalSpace Γ] {e : E →+* PadicAlgCl ℓ}
    (hgroup : IsCompletionGroup e 𝒥.toGp) {Q h R : ℕ} (hdegree : 𝒥.toGp.range.index ≤ h)
    {ξ : E} (hξ : IsPrimitiveRoot ξ N) {ξC : ℂ} (hC : IsPrimitiveRoot ξC N)
    (B : Set (InfinitePlace E)) (label : InfinitePlace E → (ZMod N)ˣ)
    (hlabel : ∀ w ∈ B, Φ w ξ = ξC ^ (label w : ZMod N).val)
    (horizon : ℓ ≤ Q → 2 * ℓ.log (h ^ 3) < R)
    {M : ℕ} (hMN : M ∣ N) {C : Set (ZMod M)ˣ}
    (hmarked : ∀ w ∈ B, ZMod.unitsMap hMN (label w) ∈ C)
    (sparse : ℓ ≤ Q → SignedLabelCertificate M ℓ R C)
    (hlocal : inertiaGroup (Gp ℓ) (intQpBar ℓ) ≤ 𝒥.toGp.range ∧ 5 ≤ ℓ ∨
      ℓ ≤ Q ∧ ∀ g g' : Gp ℓ,
        InfinitePlace.mk (complexEmbeddingOf e g) ∈ B →
        InfinitePlace.mk (complexEmbeddingOf e g') ∈ B →
        cmSign (complexEmbeddingOf e g) = cmSign (complexEmbeddingOf e g')) :
    ∃ k : KummerChart ⟨Γ⟩, KummerChart.IsChartFor Γ k ∧ (ℓ ≤ Q → C.Nonempty → R ≤ 2 * k.f.val) ∧
      ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
        ∃ (ζ : k.LetterRoot (Γ := ⟨Γ⟩) O) (T : ℂ_[ℓ] → Prop) (s : ℂ_[ℓ] → ℤˣ),
          LettersReadThick k (fun g : Gp ℓ ↦ coefficientEmbedding O g ζ)
            (fun g ↦ InfinitePlace.mk (complexEmbeddingOf e g) ∈ B)
            (fun g ↦ cmSign (complexEmbeddingOf e g)) Q h T s := by
  obtain ⟨k, hk⟩ := New.Lift.exists_kummerChart Γ
  have hindex := hk.e_mul_f_eq_index
  obtain ⟨F, hFmem, hF⟩ := hk.exists_isFrob
  have he : k.e ≤ h := (Nat.le_mul_of_pos_right k.e k.f.pos).trans (hindex.trans_le hdegree)
  let w : InfinitePlace E := Classical.choice inferInstance
  have hnorm : ‖Φ w ξ‖ = 1 := (hξ.map_of_injective (Φ w).injective).norm'_eq_one (NeZero.ne N)
  have hstar : star ξ = ξ⁻¹ := (Φ w).injective (by simp [Complex.inv_eq_conj hnorm])
  refine ⟨k, hk, ?_, ?_⟩
  · intro hsmall ⟨u, hu⟩
    obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective hMN u
    exact ((sparse hsmall).comap_unitsMap hMN).horizon_le_two_mul_of_isFrob
      ⟨v, by simpa [Set.mem_preimage, hv] using hu⟩ hF (hξ.map_of_injective e.injective)
      ((hgroup.2 F).1 hFmem ξ)
  filter_upwards [eventually_exists_isPrimitiveRoot (ℓ ^ k.f.val - 1)] with O ⟨ζ, hζ⟩
  obtain ⟨T, s, ht⟩ := LettersReadThick.of_signedLabelCertificate hgroup hindex he hFmem hF hζ
    (C := ZMod.unitsMap hMN ⁻¹' C) hξ hstar hC B label hlabel horizon hmarked
    (fun hsmall ↦ (sparse hsmall).comap_unitsMap hMN)
    (hlocal.imp_left fun hs ↦ ⟨hk.isUnramified_of_inertia_le hs.1, hs.2⟩)
  have hroot : ζ ^ Nat.card (k.Letter (Γ := ⟨Γ⟩)) = 1 := by
    simp [KummerChart.Letter, Nat.card_units, card_flatFq, hζ.pow_eq_one]
  exact ⟨⟨ζ, hroot⟩, T, s, ht⟩

/-- The eventual thick-letter reader obtained from a base-conductor certificate. -/
theorem New.Selmer.eventually_exists_lettersReadThick_of_signedLabelCertificate
    {Γ : Type} [Group Γ] [𝒥 : OverGp Γ ℓ] [TopologicalSpace Γ] {e : E →+* PadicAlgCl ℓ}
    (hgroup : IsCompletionGroup e 𝒥.toGp) {Q h R : ℕ} (hdegree : 𝒥.toGp.range.index ≤ h)
    {ξ : E} (hξ : IsPrimitiveRoot ξ N) {ξC : ℂ} (hC : IsPrimitiveRoot ξC N)
    (B : Set (InfinitePlace E)) (label : InfinitePlace E → (ZMod N)ˣ)
    (hlabel : ∀ w ∈ B, Φ w ξ = ξC ^ (label w : ZMod N).val)
    (horizon : ℓ ≤ Q → 2 * ℓ.log (h ^ 3) < R)
    {M : ℕ} (hMN : M ∣ N) {C : Set (ZMod M)ˣ}
    (hmarked : ∀ w ∈ B, ZMod.unitsMap hMN (label w) ∈ C)
    (sparse : ℓ ≤ Q → SignedLabelCertificate M ℓ R C)
    (hlocal : inertiaGroup (Gp ℓ) (intQpBar ℓ) ≤ 𝒥.toGp.range ∧ 5 ≤ ℓ ∨
      ℓ ≤ Q ∧ ∀ g g' : Gp ℓ,
        InfinitePlace.mk (complexEmbeddingOf e g) ∈ B →
        InfinitePlace.mk (complexEmbeddingOf e g') ∈ B →
        cmSign (complexEmbeddingOf e g) = cmSign (complexEmbeddingOf e g')) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
      ∃ (k : KummerChart ⟨Γ⟩) (ζ : k.LetterRoot (Γ := ⟨Γ⟩) O) (T : ℂ_[ℓ] → Prop) (s : ℂ_[ℓ] → ℤˣ),
        LettersReadThick k (fun g : Gp ℓ ↦ coefficientEmbedding O g ζ)
          (fun g ↦ InfinitePlace.mk (complexEmbeddingOf e g) ∈ B)
          (fun g ↦ cmSign (complexEmbeddingOf e g)) Q h T s := by
  obtain ⟨k, -, -, hk⟩ := SignedLabelCertificate.exists_kummerChart hgroup hdegree hξ hC B label
    hlabel horizon hMN hmarked sparse hlocal
  filter_upwards [hk] with O ⟨ζ, T, s, ht⟩
  exact ⟨k, ζ, T, s, ht⟩

end IntrinsicLetters

/-- Let `𝒥.toGp : Γ → G_ℓ` be an open embedding onto the elements of `G_ℓ = Gal(ℚ̄_ℓ / ℚ_ℓ)` that
fix `e E`, where `E = D.E`, and put `Q = D.k * D.t`. There is a Kummer chart of `Γ`
(a subring `W(𝔽_{ℓ^f})⟦z⟧` of `A_inf` adapted to `Γ`, of ramification `k.e` and with `f = k.f`)
with `l₀ ≤ 2 f` for `ℓ ≤ Q`. For sufficiently large `O`, it admits a root `ζ` with
`ζ ^ (ℓ ^ f - 1) = 1`, a predicate `T` and a sign `s` on `ℂ_ℓ` satisfying `LettersReadThick`. The degree `k.e * k.f` is `[G_ℓ : Γ]` and
`k.e ≤ h₂ = D.halfGap`. Write `g ζ` for `coefficientEmbedding O g ζ` and
`σ = complexEmbeddingOf e g`. The place of `σ` lies in the set `D.bPlaces` of places of weight
`D.natB` if and only if `T (g ζ)`, and the sign `cmSign σ` of `σ` for the CM type is `s (g ζ)`; this
holds for every `g` if `Q < ℓ`, and otherwise for the `g` at b-places. The chart is unramified with
`5 ≤ ℓ`, or else `ℓ ≤ Q` and `s` is constant. For `ℓ ≤ Q` no three values with `T` follow one
another at distances `≤ log_ℓ h₂³` along `z ↦ z ^ ℓ`. -/
theorem New.Selmer.exists_kummerChart_lettersReadThick {P : Parameters kBase} {D : Data P} {ℓ : ℕ}
    [hp : ThePrime ℓ] [PadicIso ℓ] {Γ : Type} [Group Γ] [𝒥 : OverGp Γ ℓ] [TopologicalSpace Γ]
    {e : D.E →+* PadicAlgCl ℓ} (h_group : IsCompletionGroup e 𝒥.toGp) :
    ∃ k : KummerChart ⟨Γ⟩, KummerChart.IsChartFor Γ k ∧
      (ℓ ≤ D.k * D.t → l₀ D.towerExp ≤ 2 * k.f.val) ∧
      ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
        ∃ (ζ : k.LetterRoot (Γ := ⟨Γ⟩) O) (T : ℂ_[ℓ] → Prop) (s : ℂ_[ℓ] → ℤˣ),
          LettersReadThick k (fun g : Gp ℓ ↦ coefficientEmbedding O g ζ)
            (fun g : Gp ℓ ↦ InfinitePlace.mk (complexEmbeddingOf e g) ∈ D.bPlaces)
            (fun g : Gp ℓ ↦ cmSign (complexEmbeddingOf e g)) (D.k * D.t) D.halfGap T s := by
  have h_small (h_cond : ℓ ∣ D.cyclotomicConductor) : ℓ ≤ D.k * D.t :=
    (le_of_dvd one_le (hp.out.dvd_of_dvd_pow (h_cond.trans P.q₁_mul_d_dvd_q₂))).trans
      D.nat_le_of_hasLogBound
  -- If `ℓ` is prime to the conductor, `ℓ ∤ discr kBase` as well (`discrRad kBase ∣ q₀`), so
  -- `ℓ ∤ diffBound`, hence `ℓ ∤ discr D.E`, inertia fixes `E`, and the chart is unramified.
  have h_un (h_cond : ¬ℓ ∣ D.cyclotomicConductor) :
      inertiaGroup (Gp ℓ) (intQpBar ℓ) ≤ 𝒥.toGp.range := by
    have h_not_diff : ¬ℓ ∣ P.diffBound D.towerExp := by
      intro h_dvd
      obtain h_discr | h_c := hp.out.dvd_mul.1 h_dvd
      · have h_rad : ℓ ∣ discrRad kBase :=
          (prime_dvd_discrRad_iff kBase hp.out).2 (Int.ofNat_dvd_left.2 h_discr)
        exact h_cond (((h_rad.trans P.discrRad_dvd_q₀).mul_right _).mul_right _)
      · exact h_cond h_c
    exact h_group.inertiaGroup_le_range_of_not_dvd_discr
      (not_dvd_discr_of_mem_differentIdeal P.diffBound_mem_differentIdeal h_not_diff)
  have h_degree : 𝒥.toGp.range.index ≤ D.halfGap := by
    rw [h_group.index_eq_card_range]
    refine (Finite.card_subtype_le _).trans ?_
    simpa [Embeddings.card, finrank_eq_two_mul_card_infinitePlace] using D.nat_le_of_hasLogBound
  have horizon : 2 * ℓ.log (D.halfGap ^ 3) < l₀ D.towerExp := by
    have h_size : D.halfGap ^ 3 ≤ (2 ^ D.towerExp) ^ 12 := D.nat_le_of_hasLogBound
    have hlog : ℓ.log (D.halfGap ^ 3) ≤ D.towerExp * 12 := by
      simpa [← pow_mul 2] using log_mono .refl hp.out.one_lt h_size
    have := mul_lt_l₀ D.towerExp
    omega
  obtain ⟨k, hchart, hk, hO⟩ := SignedLabelCertificate.exists_kummerChart
    (C := P.placeCoord D.towerExp '' (D.bPlaces : Set _)) h_group h_degree
    (P.isPrimitiveRoot_zeta (s := D.towerExp)) (P.isPrimitiveRoot_zetaC D.towerExp)
    (D.bPlaces : Set _) (P.placeCoord D.towerExp) (fun w _ ↦ P.phi_zeta_eq_zetaC_pow _ w)
    (fun _ ↦ horizon) (dvd_refl D.q₁) (fun w hw ↦ ⟨w, hw, by simp⟩)
    (D.signedLabelCertificate hp.out) (by
      by_cases hc : ℓ ∣ D.cyclotomicConductor
      · exact Or.inr ⟨h_small hc, fun _ _ h h' ↦ cmSign_eq_of_mem_bPlaces h h' hc⟩
      · refine Or.inl ⟨h_un hc, le_of_not_ge fun h_le ↦ hc ?_⟩
        have hd : ℓ ∣ P.q₀ := (hp.out.dvd_primorial_iff.mpr h_le).trans (.trans (by cbv) P.dvd_18480)
        exact (hd.mul_right _).mul_right _)
  exact ⟨k, hchart, fun hs ↦ hk hs (D.bPlaces_nonempty.to_set.image _), hO⟩

/-- The native crystalline-defect caller uses the thick letters on the fixed completion chart. -/
lemma New.Selmer.eventually_exists_lettersReadThick {P : Parameters kBase} {D : Data P} {ℓ : ℕ}
    [hp : ThePrime ℓ] [PadicIso ℓ] {Γ : Type} [Group Γ] [𝒥 : OverGp Γ ℓ] [TopologicalSpace Γ]
    {e : D.E →+* PadicAlgCl ℓ} (h_group : IsCompletionGroup e 𝒥.toGp) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
      ∃ (k : KummerChart ⟨Γ⟩) (ζ : k.LetterRoot (Γ := ⟨Γ⟩) O) (T : ℂ_[ℓ] → Prop) (s : ℂ_[ℓ] → ℤˣ),
        LettersReadThick k (fun g : Gp ℓ ↦ coefficientEmbedding O g ζ)
          (fun g : Gp ℓ ↦ InfinitePlace.mk (complexEmbeddingOf e g) ∈ D.bPlaces)
          (fun g : Gp ℓ ↦ cmSign (complexEmbeddingOf e g)) (D.k * D.t) D.halfGap T s := by
  obtain ⟨k, -, -, hO⟩ := exists_kummerChart_lettersReadThick (D := D) h_group
  filter_upwards [hO] with O ⟨ζ, T, s, ht⟩
  exact ⟨k, ζ, T, s, ht⟩

/-- Every jump `u` of a main summand, that is every member of a multiset `J σ` that satisfies
`New.Selmer.IsMainSummandWeights`, has `|u| ≥ h₂ / 2` with `h₂ = D.halfGap`: either it is low, so
that `|u| ≥ Δ / 4` with `Δ = D.gap = 2 h₂`, or it lies within `D.t` of the weight `∓ w_i` of the
data, signed by the CM type (`cmSign`), and `w_i ≥ h₂ ≥ 3 D.t`. -/
lemma New.Selmer.IsMainSummandWeights.le_two_mul_natAbs {P : Parameters kBase} {D : Data P} {r t : ℕ}
    {J : (D.E →+* ℂ) → Multiset ℤ} (hJ : IsMainSummandWeights D r t J) {σ : D.E →+* ℂ} {u : ℤ}
    (hu : u ∈ J σ) : D.halfGap ≤ 2 * u.natAbs := by
  obtain ⟨i, -, h_mem⟩ := hJ.low_or_high
  have ht_small : 3 * D.t ≤ D.halfGap := D.nat_le_of_hasLogBound
  have hw : D.halfGap ≤ D.liftWeight i (InfinitePlace.mk σ) := by grind
  obtain ⟨h_low, -⟩ | h_high := h_mem σ u hu
  · grind [Data.gap]
  · have ht_pos : 0 < D.t := D.t_odd.pos
    have h_lt : D.halfGap / 2 < u.natAbs := lt_natAbs_of_abs_add_liftWeight_le (by omega) h_high
    omega

/-- Let `ℓ = D.levelPrime n` be one of the two level primes of the data `D`, let `r = D.r` be the
rank, `t = D.t = 5 r` and `0 < x ≤ t`. The number `3 r² ((r + t) r + 1)² + 150 (h₂² + 4 t + 2)` is
the exponent of `ℓ` that `New.Lift.hasCupExponent_of_isTameType` gives at the sizes of the data.
Twice this number is at most `defectBound D ℓ / x`, with
`defectBound D ℓ = 10⁶ (m / k) (b v_ℓ(M) + λ)` in the nonnegative reals, where `m = D.m`,
`k = D.k = D.r + 1 - m`, `b = D.natB` is the weight at the b-places, `M = D.M` is the product of the
two level primes, and `λ = crystallineLoss h₂ b ℓ` is the `ℓ`-adic valuation of
`(2 b)! (∏ a) ^ h₂³`, with `a` over the positive integers in `(b - 30 h₂³, b + 30 h₂³]` and
`h₂ = D.halfGap = D.r ^ 8`. The term `10⁶ (m / k) b v_ℓ(M) / x` suffices. -/
lemma New.Selmer.two_mul_tame_exponent_le_defectBound {P : Parameters kBase} (D : Data P) (n : Fin 2)
    {x : ℕ} (hx_pos : 0 < x) (hx_le : x ≤ D.t) :
    2 * ((3 * (D.r ^ 2 * ((D.r + D.t) * D.r + 1) ^ 2) +
      144 * (D.halfGap ^ 2 + 1 + 4 * D.t) + 12 : ℕ) : NNReal) ≤
      defectBound D (D.levelPrime n) / x := by
  have h_val : 1 ≤ padicValNat (D.levelPrime n) D.M := by
    rw [Nat.padicValNat_def]
    exact one_le_multiplicity_of_dvd out (by fin_cases n <;> simp [M])
  calc _ ≤ (5237 * (D.m / D.k * (D.natB * 1)) / D.t : NNReal) := by
         -- A comparison of sizes, read off the logarithmic scales of the data.
         rify
         exact D.le_of_hasLogBound
    _ ≤ defectBound D (D.levelPrime n) / x := by
      grw [defectBound, ← h_val, ← le_self_add, hx_le]
      simp

/-- Let `t = D.t = 5 D.r` and `0 < x ≤ t`. Then
`2610 (ρ ⌊2 λ / (k t)⌋ m) + 17 (⌊ρ m / (k x)⌋ λ) ≤ ρ · defectBound D ℓ / x`, with
`defectBound D ℓ = 5237 (m / k) (b v_ℓ(M) + λ)` in the nonnegative reals, where `m = D.m`,
`k = D.k = D.r + 1 - m`, `b = D.natB` is the weight at the b-places, `M = D.M` is the product of the
two level primes, and `λ = crystallineLoss h₂ b ℓ` is the `ℓ`-adic valuation of
`(2 b)! (∏ a) ^ h₂³`, with `a` over the positive integers in `(b - 30 h₂³, b + 30 h₂³]` and
`h₂ = D.halfGap = D.r ^ 8`. The left side is the bound of
`New.Selmer.normLength_dualDefect_le_of_crystallineSizes` for a lattice of rank `ρ`, with `Q = k t`
and `μ = ⌊ρ m / (k x)⌋`. -/
lemma New.Selmer.crystalline_bound_le_defectBound {P : Parameters kBase} (D : Data P) (ℓ ρ : ℕ) {x : ℕ}
    (hx_pos : 0 < x) (hx_le : x ≤ D.t) :
    ((2610 * (ρ * (2 * crystallineLoss D.halfGap D.natB ℓ / (D.k * D.t) * D.m)) +
      17 * (ρ * D.m / (D.k * x) * crystallineLoss D.halfGap D.natB ℓ) : ℕ) : NNReal) ≤
      ρ * (defectBound D ℓ / x) := by
  have hk_pos : 0 < D.k := D.k_pos
  set v : ℕ := crystallineLoss D.halfGap D.natB ℓ with hv
  have h_div : ((2 * v / (D.k * D.t) : ℕ) : NNReal) ≤ 2 * v / (D.k * x) := by
    grw [cast_div_le, ← hx_le]
    simp
  have h_low : ((ρ * D.m / (D.k * x) : ℕ) : NNReal) ≤ ρ * D.m / (D.k * x) :=
    cast_div_le.trans_eq (by simp)
  calc _ ≤ (2610 * (ρ * (2 * v / (D.k * x) * D.m)) + 17 * (ρ * D.m / (D.k * x) * v) : NNReal) := by
         push_cast
         gcongr
    _ = 5237 * ρ * D.m * v / (D.k * x) := by
      field_simp
      ring
    _ ≤ 5237 * ρ * D.m * (D.natB * padicValNat ℓ D.M + v) / (D.k * x) := by
      grw [← le_add_self]
    _ = ρ * (defectBound D ℓ / x) := by
      rw [defectBound, ← hv]
      field_simp

/-- The lattices `L i` are the summands at a place above `ℓ`, and `F`, `K`, `U` are the data of a
class `New.Lift.InClass F K U` adapted to them. The summand `L none` is the main summand, of rank
`r` and with jumps `J g` at `coefficientEmbedding O g`; the summand `L (some c)` has the single jump
`c < t`. -/
structure New.Selmer.IsSummandClass {P : Parameters kBase} (D : Data P) {ℓ : ℕ} [ThePrime ℓ] {Γ : Type}
    [Group Γ] [𝒥 : OverGp Γ ℓ] {O : CoeffRing ℓ} (r : ℕ) (J : Gp ℓ → Multiset ℤ) {t : ℕ}
    (L : Option (Fin t) → GalLattice O Γ) (F : Filter Γ) (K : Γ → Polynomial O → Prop)
    (U : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ) : Prop where
  /-- The class is tame, with `ℓ` one of the primes `D.levelPrime n`, or crystalline with no
  condition on inertia. -/
  tame_or_crystalline :
    (∃ n : Fin 2, ℓ = D.levelPrime n ∧
      ∀ s : Γ, IsWeilPair (𝒥.toGp s) 0 → IsTameType ℓ D.r ((D.r + D.t) * D.r) (K s)) ∨
    (F = ⊤ ∧ K = ⊥)
  /-- Every jump allowed by `U` is a jump of one of the summands. -/
  exists_jump_ne_zero (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (u : ℤ) (hu : u ∈ U γ) :
    ∃ i : Option (Fin t), jump (L i).ρ γ u ≠ 0
  /-- The main summand has the jumps `J`. -/
  hasJumps_none (g : Gp ℓ) : HasJumps (L none).ρ (coefficientEmbedding O g) (J g)
  /-- The summand `L (some c)` has the single jump `c`. -/
  hasJumps_some (c : Fin t) (g : Gp ℓ) : HasJumps (L (some c)).ρ (coefficientEmbedding O g)
    {(c : ℤ)}
  /-- The main summand has rank `r`. -/
  finrank_none : finrank O (L none) = r

/-- The data satisfy the size conditions `CrystallineSizes` with `Q = D.k * D.t`, `m = D.m`,
`h = D.halfGap`, `G = D.offWeight`, `b = D.natB`, `η = h² + 1`, `W = 4 D.t` and the shift
`δ = i D.gap + h - 2 D.t`, for `i ≤ D.m`; each condition is a comparison of logarithmic scales. -/
lemma New.Selmer.crystallineSizes_data {P : Parameters kBase} (D : Data P) {i : ℕ} (hi : i ≤ D.m) :
    CrystallineSizes (D.k * D.t) D.m D.halfGap D.offWeight D.natB
      (i * D.gap + D.halfGap - 2 * D.t) (D.halfGap ^ 2 + 1) (4 * D.t) := by
  have h_shift : i * D.gap + D.halfGap - 2 * D.t < D.halfGap ^ 2 + 1 := by
    grw [sub_le, hi]
    exact D.nat_lt_of_hasLogBound
  exact ⟨D.nat_le_of_hasLogBound, D.nat_le_of_hasLogBound, D.nat_le_of_hasLogBound,
    D.nat_le_of_hasLogBound, D.lt_of_hasLogBound, h_shift, D.nat_le_of_hasLogBound⟩

/-- Put `h₂ = D.halfGap`, `m = D.m` and `k = D.k = D.r + 1 - m`. Let the multisets `J σ`, for the
complex embeddings `σ` of `D.E`, be the weights of a main summand. Let `L` be a potentially
crystalline lattice over the ring of integers `O` of a finite Galois extension of `ℚ_ℓ`, with an
action of `Γ → G_ℓ`, whose Hodge–Tate jumps at each embedding `γ` of `O`, with multiplicity
`jump L.ρ γ u`, are `J (σ γ)`. Let `U γ` consist of members of `J (σ γ)` and integers in `[0, t)`,
and `U' γ` of jumps of the Tate dual of `L`. Then the dual has few low jumps (`HasFewLowJumps`): the
negative members of `U γ` and `U' γ` are at most `-h₂ / 2`, and at most `⌊r m / k⌋` of its jumps at
`γ` lie in `[-h₂² - 1, h₂² + 1]`. -/
lemma New.Selmer.hasFewLowJumps_tateDual_of_isMainSummandWeights {P : Parameters kBase} {D : Data P}
    {ℓ : ℕ} [ThePrime ℓ] {Γ : Type} [Group Γ] [OverGp Γ ℓ] {O : CoeffRing ℓ}
    {L : GalLattice O Γ} (hL : IsPotentiallyCrystalline L.ρ) {r t : ℕ}
    {J : (D.E →+* ℂ) → Multiset ℤ}
    (hJ : IsMainSummandWeights D r t J) {σ : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → D.E →+* ℂ}
    (h_jumps : ∀ (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (u : ℤ), jump L.ρ γ u = Multiset.count u (J (σ γ)))
    {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (hU : ∀ γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ∀ u ∈ U γ, u ∈ J (σ γ) ∨ ∃ c < t, u = (c : ℕ))
    (hU' : ∀ γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ∀ u ∈ U' γ, jump L.tateDual.ρ γ u ≠ 0) :
    HasFewLowJumps L.tateDual D.halfGap (r * D.m / D.k) (D.halfGap ^ 2 + 1) U U' := by
  refine ⟨fun γ u hu_neg h_mem ↦ ?_, fun γ ↦ ?_⟩
  · obtain hu | hu := h_mem
    · -- A negative member of `U γ` is a jump of the main summand.
      have h_main : u ∈ J (σ γ) := (hU γ u hu).resolve_right fun ⟨_, _, hc⟩ ↦ by omega
      have h_size : D.halfGap ≤ 2 * u.natAbs := hJ.le_two_mul_natAbs h_main
      omega
    · have h_main : -u - 1 ∈ J (σ γ) := by simpa [jump_tateDual hL, h_jumps] using hU' γ u hu
      have h_size : D.halfGap ≤ 2 * (-u - 1).natAbs := hJ.le_two_mul_natAbs h_main
      omega
  · have ht_small : 3 * D.t ≤ D.halfGap := D.nat_le_of_hasLogBound
    have h_sq : 2 ≤ D.halfGap ^ 2 := by nlinarith [D.t_odd.pos]
    suffices (∑ u ∈ Finset.Icc (-1 + -(D.halfGap : ℤ) ^ 2) ((D.halfGap : ℤ) ^ 2 + 1),
        Multiset.count (-u - 1) (J (σ γ))) * D.k ≤ r * D.m by
      simpa [jump_tateDual hL, h_jumps, le_div_iff_mul_le D.k_pos] using this
    grw [sum_count_neg_sub_one_le h_sq, hJ.card_small_le]

/-- If the lattice `L` is potentially crystalline with the single Hodge–Tate jump `c < D.t`, then
every jump of its Tate dual, which is `-c - 1`, lies in `[-h₂² - 1, 0]`, where `h₂ = D.halfGap`. -/
lemma New.Selmer.subset_Icc_of_jump_eq_single {P : Parameters kBase} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    {Γ : Type} [Group Γ] [OverGp Γ ℓ] {O : CoeffRing ℓ} {L : GalLattice O Γ}
    (hL : IsPotentiallyCrystalline L.ρ) {c : ℕ} (hc : c < D.t)
    (h_jumps : ∀ (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (u : ℤ), jump L.ρ γ u = Multiset.count u {(c : ℤ)})
    {γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]} {U : Finset ℤ} (hU : ∀ u ∈ U, jump L.tateDual.ρ γ u ≠ 0) :
    U ⊆ Finset.Icc (-(D.halfGap ^ 2 + 1 : ℕ) : ℤ) 0 := by
  intro u hu
  have hu_eq : -u - 1 = c := by simpa [jump_tateDual hL, h_jumps] using hU u hu
  have ht_small : 3 * D.t ≤ D.halfGap := D.nat_le_of_hasLogBound
  exact mem_Icc.2 ⟨by push_cast; nlinarith, by omega⟩

/-- The tame case, at one of the two level primes `ℓ = D.levelPrime n` of the data `D`. Here `D.r`
is the rank parameter of the data and `D.t = 5 D.r`; the rank of the lattice `L` is arbitrary.
Let `𝒥.toGp : Γ → G_ℓ` be an open embedding onto the elements of
`G_ℓ = Gal(ℚ̄_ℓ / ℚ_ℓ)` that fix `e E`, where `E = D.E`. A lattice lies in `InClass F K U` if its
crystalline periods fixed on a neighbourhood of `1` that belongs to the filter `F` span, its
Hodge–Tate jumps at each embedding `γ` of `O` lie in `U γ`, and each polynomial allowed by `K s`
kills `s` on its periods, for `s` in inertia. Assume:
* `hL`: `L` lies in the class for `F`, `s ↦ K s⁻¹` and `U'`;
* `h_tame`: for each `s` in inertia (`IsWeilPair (𝒥.toGp s) 0`) the condition `K s` on polynomials
  holds for `X ^ e' - 1`, with `e'` the least common multiple of the `ℓ ^ a - 1` for `1 ≤ a ≤ D.r`,
  and for a monic polynomial over `ℤ_ℓ` of degree at most `(D.r + D.t) D.r` (`IsTameType`);
* `hU`, `hU'`: with `η = h₂² + 1`, the sign `ε = cmSign σ` of a complex embedding `σ` for the CM
  type, and `S = farWindowStart D i σ` (the `i`-th lift weight at `σ` minus `2 D.t`, `i ≤ D.m`),
  each `U γ` lies in `[-η, η] ∪ -ε · [S, S + 4 D.t]` and each `U' γ` in
  `[-η, η] ∪ ε · [S, S + 4 D.t]`.

Then the defect of `L` for the class `InClass F K U`, the length of the crystalline cocycles modulo
those orthogonal, under cup products, to the crystalline cocycles of the lattices in the class,
normalised so that `O / ℓ` has length `1`, is at most `[G_ℓ : Γ] · rank L · defectBound D ℓ / x` for
`0 < x ≤ D.t`. Here `defectBound D ℓ = 10⁶ (m / k) (b v_ℓ(M) + λ)` in the nonnegative reals, where
`m = D.m`, `k = D.k = D.r + 1 - m`, `b = D.natB` is the weight at the b-places, `M = D.M` is the
product of the two level primes, and `λ = crystallineLoss h₂ b ℓ` is the `ℓ`-adic valuation of
`(2 b)! (∏ a) ^ h₂³`, with `a` over the positive integers in `(b - 30 h₂³, b + 30 h₂³]` and
`h₂ = D.halfGap = D.r ^ 8`. -/
lemma New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType {P : Parameters kBase} {D : Data P}
    {n : Fin 2} [ThePrime (D.levelPrime n)] {Γ : Type} [Group Γ]
    [𝒥 : OverGp Γ (D.levelPrime n)] [TopologicalSpace Γ]
    {e : D.E →+* PadicAlgCl (D.levelPrime n)} (h_group : IsCompletionGroup e 𝒥.toGp)
    {O : CoeffRing (D.levelPrime n)} {L : GalLattice O Γ} {F : Filter Γ}
    {K : Γ → Polynomial O → Prop} {U U' : (O →ₐ[ℤ_[D.levelPrime n]] ℂ_[D.levelPrime n]) → Finset ℤ}
    (hL : InClass F (fun s : Γ ↦ K s⁻¹) U' L)
    (h_tame : ∀ s : Γ, IsWeilPair (𝒥.toGp s) 0 →
      IsTameType (D.levelPrime n) D.r ((D.r + D.t) * D.r) (K s))
    {i : ℕ} (hi : i ≤ D.m) {σ : D.E →+* ℂ}
    (hU : ∀ γ : O →ₐ[ℤ_[D.levelPrime n]] ℂ_[D.levelPrime n],
      FitsWindows (D.halfGap ^ 2 + 1) (-cmSign σ) (farWindowStart D i σ) (4 * D.t) (U γ))
    (hU' : ∀ γ : O →ₐ[ℤ_[D.levelPrime n]] ℂ_[D.levelPrime n],
      FitsWindows (D.halfGap ^ 2 + 1) (cmSign σ) (farWindowStart D i σ) (4 * D.t) (U' γ))
    {x : ℕ} (hx_pos : 0 < x) (hx_le : x ≤ D.t) :
    O.normLength (dualDefect (InClass F K U) L) ≤
      𝒥.toGp.range.index * ↑(finrank O L * (defectBound D (D.levelPrime n) / x)) := by
  -- `ℓ` exceeds the bound that `hasCupExponent_of_isTameType` asks for, at b-places and at the
  -- other places.
  have h_large : farWindowStart D i σ + 6 * (4 * D.t + (D.halfGap ^ 2 + 1)) +
      D.r ^ 2 * ((D.r + D.t) * D.r + 1) ^ 2 + 2 < D.levelPrime n := by
    grw [farWindowStart, sub_le, hi]
    split_ifs <;> exact D.nat_lt_of_hasLogBound
  exact normLength_dualDefect_le_of_hasCupExponent hL.isPotentiallyCrystalline
    (by grw [two_mul_tame_exponent_le_defectBound D n hx_pos hx_le])
    (hasCupExponent_of_isTameType (Γ := ⟨Γ⟩) h_group.1
      ((D.levelPrime_splitsCompletely n).mem_range h_group) hL h_tame hU hU' h_large)

/-- The defect bound at one place above `ℓ`. Let `𝒥.toGp : Γ → G_ℓ` be an open embedding onto the
elements of `G_ℓ = Gal(ℚ̄_ℓ / ℚ_ℓ)` that fix `e E`, where `E = D.E`; each `g` in `G_ℓ` gives a
complex embedding `complexEmbeddingOf e g` of `E`. Let the multisets `J σ` be the weights of a main
summand (`IsMainSummandWeights`): `1 ≤ r ≤ D.r`, `t ≤ D.t = 5 D.r`, each member `u` of `J σ` has
`h₂ / 2 ≤ |u| ≤ 4 m h₂` or lies within `D.t` of `∓ w_i(σ)` for one lift weight
`w_i = D.liftWeight i` with `i ≤ m`, at most `r m / k` members have `|u| ≤ 2 h₂²`, and at most `r`
members of `J σ` and `J σ̄` together are negative. Here `O` runs over the rings of integers of
finite Galois extensions of `ℚ_ℓ`, and large means containing a given one. Let `O` be large. A
lattice lies in `InClass F K U` if its crystalline periods fixed on a neighbourhood of `1` that
belongs to the filter `F` span, its Hodge–Tate jumps at each embedding `γ` of `O` lie in `U γ`, and
each polynomial allowed by `K s` kills `s` on its periods, for `s` in inertia. Let the class be
adapted to the lattices `L c` (`IsSummandClass`): it is tame with `ℓ` a level prime of `D`, or
crystalline (`F = ⊤`, `K = ⊥`); each member of `U γ` is a jump of some `L c`; the main summand
`L none` has rank `r` and jumps `J (complexEmbeddingOf e g)` at the embedding `a ↦ g a` of `O`; and
`L (some c)` has the single jump `c`. If `L c` lies in the class, then the defect of its Tate dual,
the length of the crystalline cocycles modulo those orthogonal, under cup products, to the
crystalline cocycles of the lattices in the class, normalised so that `O / ℓ` has length `1`, is at
most `[G_ℓ : Γ] · rank (L c) · defectBound D ℓ / x`, where `x = 1` for the main summand and
`x = D.t` otherwise. Here `defectBound D ℓ = 10⁶ (m / k) (b v_ℓ(M) + λ)` in the nonnegative reals,
where `m = D.m`, `k = D.k = D.r + 1 - m`, `b = D.natB` is the weight at the b-places, `M = D.M` is
the product of the two level primes, and `λ = crystallineLoss h₂ b ℓ` is the `ℓ`-adic valuation of
`(2 b)! (∏ a) ^ h₂³`, with `a` over the positive integers in `(b - 30 h₂³, b + 30 h₂³]` and
`h₂ = D.halfGap = D.r ^ 8`; the division by `x` is exact. -/
lemma New.Selmer.normLength_dualDefect_le_of_isSummandClass {P : Parameters kBase} {ℓ : ℕ} {Γ : Type}
    {D : Data P} [hp : ThePrime ℓ] [PadicIso ℓ] [Group Γ] [𝒥 : OverGp Γ ℓ] [TopologicalSpace Γ]
    {e : D.E →+* PadicAlgCl ℓ} {r t : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ}
    (hJ : IsMainSummandWeights D r t J) (h_group : IsCompletionGroup e 𝒥.toGp) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
      ∀ {L : Option (Fin t) → GalLattice O Γ} {F : Filter Γ} {K : Γ → Polynomial O → Prop}
        {U : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ},
      IsSummandClass D r (fun g : Gp ℓ ↦ J (complexEmbeddingOf e g)) L F K U →
      ∀ c : Option (Fin t), InClass F K U (L c) →
        O.normLength (dualDefect (InClass F K U) (L c).tateDual) ≤
          𝒥.toGp.range.index *
            ↑(finrank O (L c) * (defectBound D ℓ / (if c = none then 1 else D.t : ℕ))) := by
  -- In the tame case the bound is `normLength_dualDefect_le_defectBound_of_isTameType`; in the
  -- crystalline case it is `normLength_dualDefect_le_of_crystallineSizes`, with the sizes of the
  -- data checked by `crystallineSizes_data`.
  filter_upwards [eventually_exists_lettersReadThick (D := D) h_group] with
    O h_chart L F K U ⟨h_type, h_jump, h_main, h_char, h_rank⟩ c h_in
  subst h_rank
  set x : ℕ := if c = none then 1 else D.t
  obtain ⟨i, hi, h_mem⟩ := hJ.low_or_high
  obtain ⟨hx_le, hx_pos⟩ : x ≤ D.t ∧ 0 < x := by have := D.t_odd.pos; lia
  -- Every coefficient embedding is given by an element of `G_ℓ`.
  choose lift h_lift using
    (coefficientEmbedding_surjective : ∀ γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ∃ g : Gp ℓ,
      coefficientEmbedding O g = γ)
  let σ (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) : D.E →+* ℂ := complexEmbeddingOf e (lift γ)
  have h_count (b : Option (Fin t)) (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (u : ℤ) :
      jump (L b).ρ γ u = Multiset.count u (b.elim (J (σ γ)) fun c : Fin t ↦ {↑c}) := by
    cases b with
    | none => simpa only [h_lift, Option.elim_none] using h_main (lift γ) u
    | some c => simpa only [h_lift, Option.elim_some] using h_char c (lift γ) u
  -- A jump of the class is a jump of the main summand or of one of the characters.
  have hU : ∀ γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ∀ u ∈ U γ, u ∈ J (σ γ) ∨ ∃ c < t, u = (c : ℕ) := by
    simpa [h_count, Option.exists, Fin.exists_iff] using h_jump
  -- The jumps of the class and of its dual lie in opposite windows.
  have h_win (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) :
      FitsWindows (D.halfGap ^ 2 + 1) (-cmSign (σ γ)) (farWindowStart D i (σ γ)) (4 * D.t)
          (U γ) ∧
        FitsWindows (D.halfGap ^ 2 + 1) (cmSign (σ γ)) (farWindowStart D i (σ γ)) (4 * D.t)
          ((U γ).image fun u : ℤ ↦ -u - 1) :=
    fitsWindows_and_image_neg_sub_one hJ.t_le (h_mem (σ γ)) (hU γ)
  have h_dual : InClass F (fun s : Γ ↦ K s⁻¹)
      (fun γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ] ↦ (U γ).image fun u : ℤ ↦ -u - 1) (L c).tateDual := h_in.dual
  obtain ⟨n, rfl, h_tame⟩ | ⟨rfl, rfl⟩ := h_type
  · -- Tame case, `ℓ = D.levelPrime n`. As `ℓ ≡ 1` modulo the conductor, all `g` read the same
    -- embedding.
    have h_emb (g : Gp (D.levelPrime n)) : complexEmbeddingOf e g = complexEmbeddingOf e 1 :=
      h_group.complexEmbeddingOf_eq_iff.2
        ((D.levelPrime_splitsCompletely n).mem_range h_group _)
    simp only [σ, h_emb] at h_win
    simpa only [finrank_linearMap_self] using
      normLength_dualDefect_le_defectBound_of_isTameType h_group h_dual h_tame hi
        (fun γ ↦ (h_win γ).1) (fun γ ↦ (h_win γ).2) hx_pos hx_le
  -- Crystalline case: `normLength_dualDefect_le_of_crystallineSizes` with `Q = k t`, `h = h₂`,
  -- `G = offWeight`, `b = natB` and at most `μ = rank · m / (k x)` low jumps.
  obtain ⟨k, ζ, T, s, h_reads⟩ := h_chart
  -- The class of the dual is kept with its true jumps only.
  let U' (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) : Finset ℤ :=
    ((U γ).image fun u : ℤ ↦ -u - 1).filter (jump (L c).tateDual.ρ γ · ≠ 0)
  have hU' (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) : ∀ u ∈ U' γ, jump (L c).tateDual.ρ γ u ≠ 0 :=
    fun _ hu ↦ (mem_filter.1 hu).2
  have h_dual' : InClass ⊤ ⊥ U' (L c).tateDual := h_dual.imp_right (by simp +contextual [U'])
  have h_reads' : LettersReadThick k (fun γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ] ↦ γ ζ)
      (fun γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ] ↦ InfinitePlace.mk (σ γ) ∈ D.bPlaces)
      (fun γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ] ↦ cmSign (σ γ)) (D.k * D.t) D.halfGap T s :=
    { h_reads with
      thick_iff := fun γ hγ ↦ by simpa only [h_lift] using h_reads.thick_iff (lift γ) hγ
      sign_eq := fun γ hγ ↦ by simpa only [h_lift] using h_reads.sign_eq (lift γ) hγ }
  refine normLength_dualDefect_le_of_crystallineSizes (Γ := ⟨Γ⟩) (D.k * D.t) D.m D.halfGap
    (finrank O (L c) * D.m / (D.k * x)) (crystallineSizes_data D hi) (fun γ ↦ (h_win γ).1)
    (fun γ u hu ↦ (h_win γ).2 u (filter_subset _ _ hu)) h_dual' ?_ ?_ h_group.1 k ζ h_reads'
  · cases c with
    | none =>
      -- The main summand: the negative jumps are at most `-h₂ / 2`, and few jumps are low.
      refine .inl ?_
      simpa [x] using hasFewLowJumps_tateDual_of_isMainSummandWeights h_in.isPotentiallyCrystalline
        hJ (h_count none) hU hU'
    | some c =>
      -- A character: the only jump is `-c - 1`, which is low and negative.
      exact .inr fun γ ↦ subset_Icc_of_jump_eq_single h_in.isPotentiallyCrystalline
        (c.2.trans_le hJ.t_le) (h_count (some c)) (hU' γ)
  · simpa only [finrank_linearMap_self] using
      crystalline_bound_le_defectBound D ℓ (finrank O (L c)) hx_pos hx_le

/-- The bound of `New.Selmer.normLength_dualDefect_le_of_isSummandClass`, with the clauses of
`New.Selmer.IsSummandClass` as separate hypotheses. Let `𝒥.toGp : Γ → G_ℓ` be an open embedding onto
the elements of `G_ℓ = Gal(ℚ̄_ℓ / ℚ_ℓ)` that fix `e E`, where `E = D.E`. Let the multisets `J σ`,
for the complex embeddings `σ` of `E`, be the weights of a main summand (`IsMainSummandWeights`):
`1 ≤ r ≤ D.r`, `t ≤ D.t = 5 D.r`, each member `u` of `J σ` has `h₂ / 2 ≤ |u| ≤ 4 m h₂` or lies
within `D.t` of `∓ w_i(σ)` for one lift weight `w_i = D.liftWeight i` with `i ≤ m`, at most
`r m / k` members have `|u| ≤ 2 h₂²`, and at most `r` members of `J σ` and `J σ̄` together are
negative. Let the coefficient ring `O` be large. The class `InClass F K U` of lattices (given by
admissibility along `F`, polynomial conditions `K s` on inertia and allowed Hodge–Tate jumps `U γ`)
is crystalline without condition on inertia, or tame: `ℓ` is one of the two level primes
`D.levelPrime n`, and for each `s` in inertia (`IsWeilPair (𝒥.toGp s) 0`) the condition `K s` on
polynomials holds for `X ^ e' - 1`, with `e'` the least common multiple of the `ℓ ^ a - 1` for
`1 ≤ a ≤ D.r`, and for a monic polynomial over `ℤ_ℓ` of degree at most `(D.r + D.t) D.r`
(`IsTameType`). Each member of `U γ` is a jump of a summand `L i`. At the embedding
`coefficientEmbedding O g : a ↦ g a` of `O`, the main summand `L none`, of rank `r`, has the jumps
`J σ` for the complex embedding `σ = complexEmbeddingOf e g` given by `g`, and `L (some c)` has the
single jump `c`. If `L c` lies in the class, the defect of its Tate dual, the length of the
crystalline cocycles modulo those orthogonal, under cup products, to the crystalline cocycles of the
lattices in the class, normalised so that `O / ℓ` has length `1`, is at most
`[G_ℓ : Γ] · rank (L c) · defectBound D ℓ / x`, where `x = 1` for the main summand and `x = D.t`
otherwise. Here `defectBound D ℓ = 10⁶ (m / k) (b v_ℓ(M) + λ)` in the nonnegative reals, where
`m = D.m`, `k = D.k = D.r + 1 - m`, `b = D.natB` is the weight at the b-places, `M = D.M` is the
product of the two level primes, and `λ = crystallineLoss h₂ b ℓ` is the `ℓ`-adic valuation of
`(2 b)! (∏ a) ^ h₂³`, with `a` over the positive integers in `(b - 30 h₂³, b + 30 h₂³]` and
`h₂ = D.halfGap = D.r ^ 8`. -/
lemma New.Selmer.summand_defect_le_at_place {P : Parameters kBase} {ℓ : ℕ} {Γ : Type} {D : Data P}
    [hp : ThePrime ℓ] [PadicIso ℓ] [Group Γ] [𝒥 : OverGp Γ ℓ] [TopologicalSpace Γ]
    {e : D.E →+* PadicAlgCl ℓ} {r t : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ}
    (h_weights : IsMainSummandWeights D r t J) (h_group : IsCompletionGroup e 𝒥.toGp) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
      ∀ {L : Option (Fin t) → GalLattice O Γ} {F : Filter Γ} {K : Γ → Polynomial O → Prop}
        {U : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
        (_h_tame_or_crystalline : (∃ n : Fin 2, ℓ = D.levelPrime n ∧
            ∀ s : Γ, IsWeilPair (𝒥.toGp s) 0 → IsTameType ℓ D.r ((D.r + D.t) * D.r) (K s)) ∨
          (F = ⊤ ∧ K = ⊥))
        (_h_class_jump : ∀ γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ∀ u ∈ U γ,
          ∃ i : Option (Fin t), jump (L i).ρ γ u ≠ 0)
        (_h_jumps : ∀ (i : Option (Fin t)) (g : Gp ℓ), HasJumps (L i).ρ (coefficientEmbedding O g)
          (i.elim (J (complexEmbeddingOf e g)) fun c : Fin t ↦ {↑c}))
        (_h_rank : finrank O (L none) = r) (c : Option (Fin t)) (_h_mem : InClass F K U (L c)),
        O.normLength (dualDefect (InClass F K U) (L c).tateDual) ≤
          𝒥.toGp.range.index *
            ↑(finrank O (L c) * (defectBound D ℓ / (if c = none then 1 else D.t : ℕ))) := by
  filter_upwards [normLength_dualDefect_le_of_isSummandClass h_weights h_group] with
    O h_bound L F K U h_type h_jump h_jumps h_rank
  exact h_bound ⟨h_type, h_jump, h_jumps none, fun c ↦ h_jumps (some c), h_rank⟩

end OnePlaceDefect
