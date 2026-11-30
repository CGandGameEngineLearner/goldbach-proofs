import New.Derivatives.Sharpness.JetModuleCriterion

/-!
# Split level-prime small-jet image theorem

Formalisation of `tools/crux/codex6/level-prime-jet-image-proof.md` (GoldbachResearch, §§1–7),
stated over a **general local base `R`** (e.g. a finite DVR), a **general line power `f_pow`**
(`L^M` or `L`, keeping the power-one conversion strictly separate in
`JetModuleCriterion.jetFrameLattice_pow_eq_of_similitude_limit`), and a **general cell count `t`**
(specialising to `t = 12` with exact scalar `(c / d_β) ^ 12`):

1. **Weight basis, cleared character projections, and exact mod-`𝔪_R` `C_p`-invariants (§§2–3, §7,
   eqs. (5)–(6)):**
   over any local ring `R` of residue characteristic `p`, with `C = C_p × C'` (`C_p` a finite
   `p`-group, `p ∤ |C'|`), finite set `B`, and unit `u_scale = d_β / |C| ∈ Rˣ`, the reductions of
   the cleared indicators `u_(ξ, d) = u_scale · ∑_{x ∈ C} ξ(x)⁻¹ e_(x, d)` span **precisely** the
   `C_p`-orbit sums `∑_{x_p ∈ C_p} ē_((x_p, x'), d)` of exact dimension `|C'| · |B|` — proving both
   eq. (6) and the §7 global-section mismatch `|C'| · |B| < |C| · |B|` whenever `|C_p| > 1`.
2. **Cube-monomial jet separation (§4, general power `n ≥ 3 D + 2`):**
   over any field `κ` and graded section algebra `H : ℕ → Submodule κ (MvPowerSeries X κ)` with
   degree-3 formal-parameter sections `s₀, s_i` (`s₀(0) ≠ 0`, `T_i = s_i / s₀` formally invertible)
   and a nonvanishing degree-`(n - 3 D)` section `h`, the monomials
   `h · s₀^{D - |α|} ∏ s_i^{α_i} ∈ H n` surject onto `JetSpace X D κ` in any nonvanishing frame.
3. **Nakayama finite-local-base small-jet equality & flat base change (§§4–5, eqs. (3)–(4), (8)–(9)):**
   surjectivity of the reduced `D`-jet matrix `U mod 𝔪_R` extracts a square submatrix with unit
   determinant over `R`, proving exact saturation `span_R {I_y} = c • M_R` over `R`, carrying it
   with zero loss along any ring homomorphism `φ : R →+* S` (flat base change to `valRingCp p`,
   avoiding DVR Smith theory on `valRingCp p`), tensoring to `t` cells with exact scalar
   `(c / d_β) ^ t`, and applying any `K`-linear marginal-factorial projection `B` (eq. (9)).
4. **Small-degree `D < p` factorial units and marginal-factorial warning (§6 last paragraph):**
   every multi-index factorial `α!` (`|α| ≤ D < p`) is a `p`-adic unit, while the marginal factorial
   `m_α = ∏ τ, (∑_b α(τ, b))!` can still be divisible by `p` (explicit `p = 3`, `D = 2` witness).
-/

noncomputable section

namespace New

namespace LevelPrimeJetImage

open Finset Finsupp MvPowerSeries JetModuleCriterion

/-! ## §1. Weight basis, cleared character projections, & exact mod-`𝔪_R` `C_p`-invariants -/

section WeightBasisAndReduction

variable {R : Type*} [CommRing R] [IsLocalRing R]
variable {p : ℕ} [hp : Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]

/-- Every character of a finite `p`-group into `Rˣ` reduces to `1` in `IsLocalRing.ResidueField R`
of characteristic `p` (`level-prime-jet-image-proof.md` §3). -/
private lemma residue_char_pGroup_eq_one {C_p : Type*} [CommGroup C_p]
    (hCp : ∀ x : C_p, ∃ k : ℕ, x ^ (p ^ k) = 1) (χ : C_p →* Rˣ) (x : C_p) :
    IsLocalRing.residue R (χ x : R) = 1 := by
  obtain ⟨k, hk⟩ := hCp x
  set z : IsLocalRing.ResidueField R := IsLocalRing.residue R (χ x : R)
  have hz_pow : z ^ (p ^ k) = 1 := by
    have h1 : ((χ x : R) ^ (p ^ k)) = 1 := by
      have h2 : (χ x) ^ (p ^ k) = 1 := by rw [← map_pow, hk, map_one]
      rw [← Units.val_pow_eq_pow_val, h2, Units.val_one]
    calc z ^ (p ^ k) = IsLocalRing.residue R ((χ x : R) ^ (p ^ k)) := (map_pow _ _ _).symm
      _ = 1 := by rw [h1, map_one]
  have hsub : (z - 1) ^ (p ^ k) = 0 := by
    have h_char_pow : ∀ m : ℕ, (z - 1) ^ (p ^ m) = z ^ (p ^ m) - 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, pow_mul, ih, pow_mul, sub_pow_char (R := IsLocalRing.ResidueField R) (p := p),
          one_pow]
    rw [h_char_pow k, hz_pow, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero hsub)

/-- The cleared physical indicator vector `u_(ξ, d) = (d_β / |C|) ∑_{x ∈ C} ξ(x)⁻¹ e_(x, d)`
(`level-prime-jet-image-proof.md` §2 eq. (5) cleared by `d_β`, with `u_scale = d_β / |C| ∈ Rˣ`),
represented by its coordinates in the weight basis `e_((x_p, x'), d)`. -/
def clearedIndicator {C_p C' B : Type*} [CommGroup C_p] [CommGroup C'] [DecidableEq B]
    (u_scale : Rˣ) (χ_p : C_p →* Rˣ) (χ' : C' →* Rˣ) (d : B) : ((C_p × C') × B) → R :=
  fun y ↦
    if y.2 = d then (u_scale : R) * (((χ_p y.1.1)⁻¹ : Rˣ) : R) * (((χ' y.1.2)⁻¹ : Rˣ) : R)
    else 0

/-- The `C_p`-orbit sum `∑_{x_p ∈ C_p} ē_((x_p, x'), d)` in the reduced weight space
`((C_p × C') × B) → κ` (`level-prime-jet-image-proof.md` §3 eq. (6)). -/
def orbitSum {C_p C' B κ : Type*} [CommRing κ] [DecidableEq C'] [DecidableEq B]
    (x' : C') (d : B) : ((C_p × C') × B) → κ :=
  fun y ↦ if y.1.2 = x' ∧ y.2 = d then 1 else 0

/-- Reducing `clearedIndicator` modulo `𝔪_R` kills the `p`-part character `χ_p` and produces a
`κ`-linear combination of the `C_p`-orbit sums (`level-prime-jet-image-proof.md` §3). -/
private lemma residue_clearedIndicator_eq_sum_orbitSum {C_p C' B : Type*}
    [CommGroup C_p] [CommGroup C'] [Fintype C'] [DecidableEq C'] [DecidableEq B]
    (hCp : ∀ x : C_p, ∃ k : ℕ, x ^ (p ^ k) = 1)
    (u_scale : Rˣ) (χ_p : C_p →* Rˣ) (χ' : C' →* Rˣ) (d : B) :
    (fun y ↦ IsLocalRing.residue R (clearedIndicator u_scale χ_p χ' d y)) =
      ∑ x' : C',
        (IsLocalRing.residue R (u_scale : R) * IsLocalRing.residue R (((χ' x')⁻¹ : Rˣ) : R)) •
          orbitSum (C_p := C_p) (κ := IsLocalRing.ResidueField R) x' d := by
  ext ⟨⟨x_p, y'⟩, d'⟩
  simp only [clearedIndicator, Finset.sum_apply, Pi.smul_apply, orbitSum, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  by_cases hd : d' = d
  · subst hd
    have h_inv_one : IsLocalRing.residue R (((χ_p x_p)⁻¹ : Rˣ) : R) = 1 := by
      have h1 : IsLocalRing.residue R ((χ_p x_p⁻¹ : Rˣ) : R) = 1 :=
        residue_char_pGroup_eq_one (p := p) hCp χ_p x_p⁻¹
      simpa [map_inv] using h1
    rw [ite_eq_left rfl, map_mul, map_mul, h_inv_one, mul_one]
    rw [Finset.sum_eq_single y']
    · simp
    · intro x' _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ y') h
  · rw [ite_eq_right hd, map_zero]
    symm
    exact Finset.sum_eq_zero fun x' _ ↦ by simp [hd]

/-- **Exact mod-`𝔪_R` identification of the cleared indicator span with `C_p`-orbit sums**
(`level-prime-jet-image-proof.md` §3 eq. (6)): over `κ = IsLocalRing.ResidueField R` of
characteristic `p`, when `C_p` is a finite `p`-group and `p ∤ |C'|`, the reduced cleared indicators
`ū_(ξ, d)` span **exactly** the `C_p`-orbit-sum subspace `{ ∑_{x_p ∈ C_p} ē_((x_p, x'), d) }`. -/
theorem span_residue_clearedIndicator_eq_span_orbitSum {C_p C' B Ξ_p Ξ' : Type*}
    [CommGroup C_p] [CommGroup C'] [Fintype C'] [DecidableEq C'] [DecidableEq B] [Nonempty Ξ_p]
    [Fintype Ξ']
    (hCp : ∀ x : C_p, ∃ k : ℕ, x ^ (p ^ k) = 1)
    (hC'_cop : ¬ p ∣ Fintype.card C')
    (u_scale : Rˣ) (χ_p : Ξ_p → (C_p →* Rˣ)) (χ' : Ξ' → (C' →* Rˣ))
    (h_orth : ∀ x' y' : C',
      ∑ ξ' : Ξ', (χ' ξ' x' : R) * (((χ' ξ' y')⁻¹ : Rˣ) : R) =
        if x' = y' then (Fintype.card C' : R) else 0) :
    let κ := IsLocalRing.ResidueField R
    Submodule.span κ (Set.range fun t : (Ξ_p × Ξ') × B ↦
        fun y ↦ IsLocalRing.residue R (clearedIndicator u_scale (χ_p t.1.1) (χ' t.1.2) t.2 y)) =
      Submodule.span κ (Set.range fun t : C' × B ↦ orbitSum (C_p := C_p) (κ := κ) t.1 t.2) := by
  intro κ
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨⟨ξ_p, ξ'⟩, d⟩, rfl⟩
    dsimp only
    rw [residue_clearedIndicator_eq_sum_orbitSum (p := p) hCp u_scale (χ_p ξ_p) (χ' ξ') d]
    exact Submodule.sum_mem _ fun x' _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(x', d), rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨x', d⟩, rfl⟩
    dsimp only
    obtain ⟨ξ₀⟩ := ‹Nonempty Ξ_p›
    have hu_ne : IsLocalRing.residue R (u_scale : R) ≠ 0 := by
      intro h0
      have h1 : IsLocalRing.residue R ((u_scale : R) * ((u_scale⁻¹ : Rˣ) : R)) = 0 := by
        rw [map_mul, h0, zero_mul]
      have h2 : ((u_scale : R) * ((u_scale⁻¹ : Rˣ) : R)) = 1 := u_scale.mul_inv
      rw [h2, map_one] at h1
      exact one_ne_zero h1
    have hcard_ne : (Fintype.card C' : κ) ≠ 0 := by
      intro h0
      exact hC'_cop ((CharP.cast_eq_zero_iff κ p (Fintype.card C')).1 h0)
    have hdenom_ne : IsLocalRing.residue R (u_scale : R) * (Fintype.card C' : κ) ≠ 0 :=
      mul_ne_zero hu_ne hcard_ne
    have h_inv_comb :
        (IsLocalRing.residue R (u_scale : R) * (Fintype.card C' : κ))⁻¹ •
          ∑ ξ' : Ξ',
            IsLocalRing.residue R (χ' ξ' x' : R) •
              (fun y ↦ IsLocalRing.residue R
                (clearedIndicator u_scale (χ_p ξ₀) (χ' ξ') d y)) =
        orbitSum (C_p := C_p) (κ := κ) x' d := by
      have h_sum_eq :
          ∑ ξ' : Ξ',
            IsLocalRing.residue R (χ' ξ' x' : R) •
              (fun y ↦ IsLocalRing.residue R
                (clearedIndicator u_scale (χ_p ξ₀) (χ' ξ') d y)) =
          (IsLocalRing.residue R (u_scale : R) * (Fintype.card C' : κ)) •
            orbitSum (C_p := C_p) (κ := κ) x' d := by
        ext ⟨⟨x_p, y'⟩, d'⟩
        simp only [Finset.sum_apply, Pi.smul_apply, clearedIndicator, orbitSum, smul_eq_mul]
        by_cases hd : d' = d
        · subst d'
          have h_inv_one : IsLocalRing.residue R (((χ_p ξ₀ x_p)⁻¹ : Rˣ) : R) = 1 := by
            have h1 : IsLocalRing.residue R ((χ_p ξ₀ x_p⁻¹ : Rˣ) : R) = 1 :=
              residue_char_pGroup_eq_one (p := p) hCp (χ_p ξ₀) x_p⁻¹
            simpa [map_inv] using h1
          have h_term (ξ' : Ξ') :
              IsLocalRing.residue R (χ' ξ' x' : R) *
                  IsLocalRing.residue R
                    (if d = d then
                        (u_scale : R) * (((χ_p ξ₀ x_p)⁻¹ : Rˣ) : R) * (((χ' ξ' y')⁻¹ : Rˣ) : R)
                      else 0) =
                IsLocalRing.residue R (u_scale : R) *
                  IsLocalRing.residue R ((χ' ξ' x' : R) * (((χ' ξ' y')⁻¹ : Rˣ) : R)) := by
            rw [ite_eq_left rfl, map_mul, map_mul, map_mul, h_inv_one, mul_one]
            ring
          rw [Finset.sum_congr rfl fun ξ' _ ↦ h_term ξ', ← Finset.mul_sum, ← map_sum, h_orth x' y']
          by_cases hxy : y' = x'
          · subst hxy
            simp [map_natCast]
          · have hxy' : x' ≠ y' := Ne.symm hxy
            simp [hxy, hxy']
        · simp only [ite_eq_right hd, map_zero, mul_zero, Finset.sum_const_zero,
            ite_eq_right (fun h : y' = x' ∧ d' = d ↦ hd h.2)]
      rw [h_sum_eq, smul_smul, inv_mul_cancel₀ hdenom_ne, one_smul]
    rw [← h_inv_comb]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun ξ' _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨((ξ₀, ξ'), d), rfl⟩))

/-- The `C_p`-orbit sums `orbitSum x' d` are linearly independent over any field `κ` when `C_p` is
nonempty, so the `C_p`-invariant subspace has exact dimension `|C'| · |B|`. -/
private lemma linearIndependent_orbitSum {C_p C' B κ : Type*} [Field κ] [Nonempty C_p]
    [DecidableEq C'] [DecidableEq B] :
    LinearIndependent κ (fun t : C' × B ↦ orbitSum (C_p := C_p) (κ := κ) t.1 t.2) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum t ht
  obtain ⟨x₀⟩ := ‹Nonempty C_p›
  have heval := congrFun hsum ((x₀, t.1), t.2)
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, orbitSum, smul_eq_mul, mul_ite,
    mul_one, mul_zero] at heval
  rw [Finset.sum_eq_single t] at heval
  · simpa using heval
  · intro u _ hne
    have hnot : ¬ (t.1 = u.1 ∧ t.2 = u.2) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1.symm h2.symm)
    simp [hnot]
  · intro hnot; exact absurd ht hnot

/-- **Exact reduced rank and global-section mismatch (`level-prime-jet-image-proof.md` §3 & §7):**
the reduced cleared indicators span a subspace of exact dimension `|C'| · |B|`; whenever
`1 < |C_p|` and `0 < |C'| · |B|`, this is strictly smaller than the full global section space
dimension `|C_p| · |C'| · |B|` (proving why global section lattice equality is false in general). -/
theorem finrank_span_residue_clearedIndicator_eq {C_p C' B Ξ_p Ξ' : Type*}
    [CommGroup C_p] [Fintype C_p] [CommGroup C'] [Fintype C'] [DecidableEq C'] [Fintype B]
    [DecidableEq B] [Nonempty Ξ_p] [Fintype Ξ']
    (hCp : ∀ x : C_p, ∃ k : ℕ, x ^ (p ^ k) = 1)
    (hC'_cop : ¬ p ∣ Fintype.card C')
    (u_scale : Rˣ) (χ_p : Ξ_p → (C_p →* Rˣ)) (χ' : Ξ' → (C' →* Rˣ))
    (h_orth : ∀ x' y' : C',
      ∑ ξ' : Ξ', (χ' ξ' x' : R) * (((χ' ξ' y')⁻¹ : Rˣ) : R) =
        if x' = y' then (Fintype.card C' : R) else 0) :
    let κ := IsLocalRing.ResidueField R
    let W := Submodule.span κ (Set.range fun t : (Ξ_p × Ξ') × B ↦
        fun y ↦ IsLocalRing.residue R (clearedIndicator u_scale (χ_p t.1.1) (χ' t.1.2) t.2 y))
    Module.finrank κ W = Fintype.card C' * Fintype.card B ∧
      (1 < Fintype.card C_p → 0 < Fintype.card C' * Fintype.card B →
        Module.finrank κ W < Module.finrank κ (((C_p × C') × B) → κ)) := by
  intro κ W
  have hW : W = Submodule.span κ (Set.range fun t : C' × B ↦ orbitSum (C_p := C_p) (κ := κ) t.1 t.2) :=
    span_residue_clearedIndicator_eq_span_orbitSum (p := p) hCp hC'_cop u_scale χ_p χ' h_orth
  have h_ne : Nonempty C_p := ⟨1⟩
  have h_dim : Module.finrank κ W = Fintype.card C' * Fintype.card B := by
    rw [hW, finrank_span_eq_card (linearIndependent_orbitSum (C_p := C_p) (κ := κ)),
      Fintype.card_prod]
  refine ⟨h_dim, fun hCp_gt hpos ↦ ?_⟩
  rw [h_dim, Module.finrank_pi, Fintype.card_prod, Fintype.card_prod, mul_assoc]
  exact lt_mul_of_one_lt_left hpos hCp_gt

end WeightBasisAndReduction

/-! ## §2. Graded cube-monomial jet surjectivity (`level-prime-jet-image-proof.md` §4) -/

section CubeMonomialJetSurjectivity

/-- **Invertible formal parameters span the full `D`-jet space over any field `κ`:**
if `T, T_inv : X → MvPowerSeries X κ` have zero constant term and `(T_inv i).subst T = X i`,
then `jetFrameLattice (R := κ) D u_frame hT0 = ⊤` for any unit frame `u_frame`
(`IsUnit (constantCoeff u_frame)`). -/
private lemma jetFrameLattice_eq_top_of_formal_equiv {X κ : Type*} [Fintype X] [Field κ] (D : ℕ)
    {u_frame : MvPowerSeries X κ} (hu : IsUnit (MvPowerSeries.constantCoeff u_frame))
    {T T_inv : X → MvPowerSeries X κ}
    (hT0 : ∀ i, MvPowerSeries.constantCoeff (T i) = 0)
    (hTinv0 : ∀ i, MvPowerSeries.constantCoeff (T_inv i) = 0)
    (h_left : ∀ i, (T_inv i).subst T = MvPowerSeries.X i) :
    jetFrameLattice (R := κ) D u_frame hT0 = ⊤ := by
  classical
  have hT : MvPowerSeries.HasSubst T := MvPowerSeries.hasSubst_of_constantCoeff_zero hT0
  have hTinv : MvPowerSeries.HasSubst T_inv := MvPowerSeries.hasSubst_of_constantCoeff_zero hTinv0
  have hu_unit : IsUnit u_frame := MvPowerSeries.isUnit_iff_constantCoeff.2 hu
  obtain ⟨u_inv, hu_mul⟩ := hu_unit.exists_right_inv
  rw [eq_top_iff]
  intro v _
  let P : MvPowerSeries X κ := ∑ α : JetIdx X D, MvPowerSeries.monomial α.1 (v α)
  have hP_trunc : jetTrunc D P = v := by
    ext α
    simp only [jetTrunc_apply, P, map_sum, MvPowerSeries.coeff_monomial]
    rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hne
      have hval : β.1 ≠ α.1 := fun h ↦ hne (Subtype.ext h)
      simp [Ne.symm hval]
    · intro h; exact absurd (Finset.mem_univ α) h
  refine ⟨(u_inv * P).subst T_inv, ?_⟩
  change jetTrunc D (u_frame * (MvPowerSeries.map (RingHom.id κ) ((u_inv * P).subst T_inv)).subst T) = v
  have hmap : MvPowerSeries.map (RingHom.id κ) ((u_inv * P).subst T_inv) = (u_inv * P).subst T_inv := by
    ext α; simp
  rw [hmap, MvPowerSeries.subst_comp_subst_apply hTinv hT]
  have h_id : (fun i ↦ (T_inv i).subst T) = fun i ↦ MvPowerSeries.X i := funext h_left
  rw [h_id, congrFun MvPowerSeries.subst_self, id_eq, ← mul_assoc, hu_mul, one_mul, hP_trunc]

/-- **Cube-monomial jet separation (`level-prime-jet-image-proof.md` §4, general power `n ≥ 3 D + 2`):**
for any field `κ`, graded section subspaces `H : ℕ → Submodule κ (MvPowerSeries X κ)` closed under
multiplication (`H k₁ * H k₂ ⊆ H (k₁ + k₂)`), degree-3 sections `s₀, s_i ∈ H 3` with
`constantCoeff s₀ ≠ 0`, `constantCoeff (s i) = 0`, and formally invertible parameter ratios
`T i = s i * s₀⁻¹`, and a nonvanishing residual section `h ∈ H (n - 3 * D)` (for any `n ≥ 3 * D`,
in particular `n ≥ 3 * D + 2` where `N^{n - 3 D}` is globally generated):
1. Every cube monomial `h * s₀ ^ (D - α.degree) * ∏ i, s i ^ α i` (`|α| ≤ D`) lies in `H n`.
2. In any nonvanishing local frame (`u_frame` a unit), `Submodule.map (jetTrunc D) (H n) = ⊤`
   (the degree-`n` sections surject onto ALL `D`-jets `JetSpace X D κ`). -/
theorem map_jetTrunc_graded_eq_top_of_cubeMonomials {X κ : Type*} [Fintype X] [Field κ]
    {D n : ℕ} (hn : 3 * D ≤ n)
    (H : ℕ → Submodule κ (MvPowerSeries X κ))
    (hH_one : (1 : MvPowerSeries X κ) ∈ H 0)
    (hH_mul : ∀ {k₁ k₂ : ℕ} {a b : MvPowerSeries X κ}, a ∈ H k₁ → b ∈ H k₂ → a * b ∈ H (k₁ + k₂))
    {s₀ : MvPowerSeries X κ} (hs₀_mem : s₀ ∈ H 3)
    (hs₀_ne : MvPowerSeries.constantCoeff s₀ ≠ 0)
    {s : X → MvPowerSeries X κ} (hs_mem : ∀ i, s i ∈ H 3)
    (hs_zero : ∀ i, MvPowerSeries.constantCoeff (s i) = 0)
    {s₀_inv : MvPowerSeries X κ} (hs₀_inv : s₀ * s₀_inv = 1)
    {T_inv : X → MvPowerSeries X κ}
    (hTinv0 : ∀ i, MvPowerSeries.constantCoeff (T_inv i) = 0)
    (h_left : ∀ i, (T_inv i).subst (fun j ↦ s j * s₀_inv) = MvPowerSeries.X i)
    {h : MvPowerSeries X κ} (hh_mem : h ∈ H (n - 3 * D))
    (hh_ne : MvPowerSeries.constantCoeff h ≠ 0) :
    (∀ α : JetIdx X D,
        h * s₀ ^ (D - α.1.degree) * (α.1.prod fun i k ↦ (s i) ^ k) ∈ H n) ∧
      Submodule.map (jetTrunc D) (H n) = ⊤ := by
  classical
  have hH_pow {k : ℕ} {a : MvPowerSeries X κ} (ha : a ∈ H k) (m : ℕ) : a ^ m ∈ H (k * m) := by
    induction m with
    | zero => simpa using hH_one
    | succ m ih =>
      rw [pow_succ, Nat.mul_succ]
      exact hH_mul ih ha
  have h_prod_mem (α : X →₀ ℕ) : (α.prod fun i k ↦ (s i) ^ k) ∈ H (3 * α.degree) := by
    induction α using Finsupp.induction with
    | zero => simpa using hH_one
    | single_add i k α hi hk ih =>
      have hprod : ((Finsupp.single i k + α).prod fun j m ↦ (s j) ^ m) =
          (s i) ^ k * (α.prod fun j m ↦ (s j) ^ m) := by
        rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        simp [Finsupp.prod_single_index]
      have hdeg : 3 * (Finsupp.single i k + α).degree = 3 * k + 3 * α.degree := by
        simp [map_add, Nat.mul_add]
      rw [hprod, hdeg]
      exact hH_mul (hH_pow (hs_mem i) k) ih
  have h_cube_mem (α : JetIdx X D) :
      h * s₀ ^ (D - α.1.degree) * (α.1.prod fun i k ↦ (s i) ^ k) ∈ H n := by
    have h1 := hH_mul (hH_mul hh_mem (hH_pow hs₀_mem (D - α.1.degree))) (h_prod_mem α.1)
    have h_deg_eq : n - 3 * D + 3 * (D - α.1.degree) + 3 * α.1.degree = n := by
      have hα := α.2
      omega
    rwa [h_deg_eq] at h1
  refine ⟨h_cube_mem, ?_⟩
  let T : X → MvPowerSeries X κ := fun i ↦ s i * s₀_inv
  have hT0 : ∀ i, MvPowerSeries.constantCoeff (T i) = 0 := fun i ↦ by
    simp [T, hs_zero i]
  let u_frame : MvPowerSeries X κ := h * s₀ ^ D
  have hu_unit : IsUnit (MvPowerSeries.constantCoeff u_frame) := by
    simp only [u_frame, map_mul, map_pow]
    exact (IsUnit.mk0 _ hh_ne).mul ((IsUnit.mk0 _ hs₀_ne).pow D)
  have h_mon_eq (α : JetIdx X D) :
      u_frame * (α.1.prod fun i k ↦ (T i) ^ k) =
        h * s₀ ^ (D - α.1.degree) * (α.1.prod fun i k ↦ (s i) ^ k) := by
    have hT_prod : (α.1.prod fun i k ↦ (T i) ^ k) =
        (α.1.prod fun i k ↦ (s i) ^ k) * s₀_inv ^ α.1.degree := by
      induction α.1 using Finsupp.induction with
      | zero => simp
      | single_add i k β hi hk ih =>
        have h1 : ((Finsupp.single i k + β).prod fun j m ↦ (T j) ^ m) =
            (T i) ^ k * (β.prod fun j m ↦ (T j) ^ m) := by
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          simp [Finsupp.prod_single_index]
        have h2 : ((Finsupp.single i k + β).prod fun j m ↦ (s j) ^ m) =
            (s i) ^ k * (β.prod fun j m ↦ (s j) ^ m) := by
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          simp [Finsupp.prod_single_index]
        rw [h1, h2, ih, show (Finsupp.single i k + β).degree = k + β.degree by simp [map_add],
          pow_add, show T i = s i * s₀_inv from rfl, mul_pow]
        ring
    have hsD : s₀ ^ D * s₀_inv ^ α.1.degree = s₀ ^ (D - α.1.degree) := by
      have hsplit : s₀ ^ D = s₀ ^ (D - α.1.degree) * s₀ ^ α.1.degree := by
        rw [← pow_add, Nat.sub_add_cancel α.2]
      rw [hsplit, mul_assoc, ← mul_pow, hs₀_inv, one_pow, mul_one]
    dsimp only [u_frame]
    rw [hT_prod]
    calc h * s₀ ^ D * ((α.1.prod fun i k ↦ s i ^ k) * s₀_inv ^ α.1.degree)
        = h * (s₀ ^ D * s₀_inv ^ α.1.degree) * (α.1.prod fun i k ↦ s i ^ k) := by ring
      _ = h * s₀ ^ (D - α.1.degree) * (α.1.prod fun i k ↦ s i ^ k) := by rw [hsD]
  have h_top : jetFrameLattice (R := κ) D u_frame hT0 = ⊤ :=
    jetFrameLattice_eq_top_of_formal_equiv D hu_unit hT0 hTinv0 h_left
  rw [eq_top_iff, ← h_top, jetFrameLattice_eq_span_basis, Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  refine ⟨h * s₀ ^ (D - α.1.degree) * (α.1.prod fun i k ↦ (s i) ^ k), h_cube_mem α, ?_⟩
  change jetTrunc D _ = jetTrunc D (u_frame * α.1.prod fun i k ↦ (T i) ^ k)
  rw [h_mon_eq α]

end CubeMonomialJetSurjectivity

/-! ## §3. Nakayama unit-minor extraction, general-base small-jet equality, & flat base change -/

section NakayamaAndFlatBaseChange

/-- **Column basis extraction over any field `κ`:**
if the columns of `M : Matrix ι J κ` (`Fintype ι`) span `ι → κ`, then there exists a square column
selection `col : ι → J` with `(M.submatrix id col).det ≠ 0`. -/
private lemma exists_submatrix_det_ne_zero_of_span_eq_top {ι J κ : Type*} [Fintype ι] [DecidableEq ι]
    [Field κ] (M : Matrix ι J κ)
    (hspan : Submodule.span κ (Set.range fun j : J ↦ fun i : ι ↦ M i j) = ⊤) :
    ∃ col : ι → J, (M.submatrix id col).det ≠ 0 := by
  classical
  have h_exists_basis := exists_linearIndependent κ (Set.range fun j : J ↦ fun i : ι ↦ M i j)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := h_exists_basis
  have hs_top : Submodule.span κ s = ⊤ := hs_span.trans hspan
  have hs_fin : s.Finite := hs_li.finite
  let : Fintype s := hs_fin.fintype
  have hcard : Fintype.card s = Fintype.card ι := by
    have h1 := finrank_span_eq_card hs_li
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_top, finrank_top, Module.finrank_pi] at h1
    exact h1.symm
  let e : ι ≃ s := (Fintype.equivOfCardEq hcard).symm
  have h_in_range (i : ι) : ∃ j : J, (fun r : ι ↦ M r j) = (e i : ι → κ) := by
    obtain ⟨j, hj⟩ := hs_sub (e i).2
    exact ⟨j, hj⟩
  choose col hcol using h_in_range
  refine ⟨col, ?_⟩
  have h_col_li : LinearIndependent κ (fun i : ι ↦ fun r : ι ↦ (M.submatrix id col) r i) := by
    have heq : (fun i : ι ↦ fun r : ι ↦ (M.submatrix id col) r i) =
        (fun x : s ↦ (x : ι → κ)) ∘ e := by
      funext i r
      exact congrFun (hcol i) r
    rw [heq]
    exact hs_li.comp e e.injective
  let B_col : Module.Basis ι κ (ι → κ) :=
    Module.Basis.mk h_col_li (by
      have h_rng : Set.range (fun i : ι ↦ fun r : ι ↦ (M.submatrix id col) r i) = s := by
        ext v
        constructor
        · rintro ⟨i, rfl⟩
          dsimp only
          have h1 : (fun r ↦ (M.submatrix id col) r i) = (e i : ι → κ) := hcol i
          rw [h1]
          exact (e i).2
        · intro hv
          refine ⟨e.symm ⟨v, hv⟩, ?_⟩
          have h1 := hcol (e.symm ⟨v, hv⟩)
          simpa using h1
      rw [h_rng, hs_top])
  let B_inv : Matrix ι ι κ := Matrix.of fun i r ↦ B_col.repr (Pi.single i 1) r
  have h_left_inv : B_inv * (M.submatrix id col).transpose = 1 := by
    ext i k
    simp only [B_inv, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
    have hrepr : ∑ r : ι, B_col.repr (Pi.single i 1) r • B_col r = Pi.single i (1 : κ) :=
      B_col.sum_repr (Pi.single i 1)
    have hB_apply (r : ι) : B_col r k = M k (col r) := by simp [B_col]
    have heval := congrFun hrepr k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hB_apply, Pi.single_apply] at heval
    simpa [eq_comm] using heval
  have h_det_t : ((M.submatrix id col).transpose).det ≠ 0 :=
    Matrix.det_ne_zero_of_left_inverse h_left_inv
  rwa [Matrix.det_transpose] at h_det_t

/-- **Nakayama small-jet saturation over ANY local ring `R` and general frame power**
(`level-prime-jet-image-proof.md` §4 & `lead-c` 17:56 UTC #2):
if `u j = c • ∑ β, U β j • b β` (`U : Matrix ι J R`) and the residue-field columns of `U` span
all of `ι → IsLocalRing.ResidueField R`, then there exists a square column selection `col : ι → J`
with unit determinant `IsUnit (U.submatrix id col).det`, giving exact saturation
`Submodule.span R (Set.range u) = c • Submodule.span R (Set.range b)` over `R`. -/
theorem exists_unit_minor_and_span_eq_smul_of_residue_span_top {R K V ι J : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing R] [IsLocalRing R] [CommRing K] [Algebra R K] [AddCommGroup V]
    [Module K V] [Module R V] [IsScalarTower R K V]
    {b : ι → V} {u : J → V} {c : K} (U : Matrix ι J R)
    (hU : ∀ j : J, u j = c • ∑ β : ι, U β j • b β)
    (hspan : Submodule.span (IsLocalRing.ResidueField R)
      (Set.range fun j : J ↦ fun β : ι ↦ IsLocalRing.residue R (U β j)) = ⊤) :
    ∃ col : ι → J,
      IsUnit (U.submatrix id col).det ∧
      Submodule.span R (Set.range u) =
        Submodule.map (LinearMap.lsmul K V c |>.restrictScalars R)
          (Submodule.span R (Set.range b)) := by
  obtain ⟨col, hdet_res⟩ :=
    exists_submatrix_det_ne_zero_of_span_eq_top (U.map (IsLocalRing.residue R)) hspan
  have hres : ((U.submatrix id col).map (IsLocalRing.residue R)).det ≠ 0 := hdet_res
  have hdet_ne : IsLocalRing.residue R (U.submatrix id col).det ≠ 0 := by
    have hmap : IsLocalRing.residue R (U.submatrix id col).det =
        ((U.submatrix id col).map (IsLocalRing.residue R)).det :=
      RingHom.map_det (IsLocalRing.residue R) (U.submatrix id col)
    rwa [hmap]
  have hunit : IsUnit (U.submatrix id col).det := by
    by_contra hnu
    exact hdet_ne ((IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hnu))
  exact ⟨col, hunit, eq_smul_of_isUnit_submatrix_det U hU col hunit⟩

/-- **Complete split level-prime small-jet theorem over a general local base `R` and general line
power `f_pow`, with flat base change to any ring `S` (including `S = valRingCp p`)**
(`level-prime-jet-image-proof.md` §§1–5, eqs. (3)–(4), (8)–(9)):

1. Over any local ring `R` of residue characteristic `p`, combine:
   - the `C = C_p × C'`, `B` cleared character projections `clearedIndicator u_scale (χ_p ξ_p) (χ' ξ') d`
     (with `u_scale = d_β / |C| ∈ Rˣ`),
   - the graded étale-quotient section space `H n` (`n ≥ 3 D`, in particular `p' ≥ 3 D + 2`) whose
     `D`-jets agree with the reduced `C_p`-orbit sums `orbitSum x' d`,
   - and the cube-monomial formal-parameter sections `s₀, s_i ∈ H 3`, `h ∈ H (n - 3 D)`.
   Then the reduced indicator `D`-jets surject onto `JetSpace X D (IsLocalRing.ResidueField R)`,
   extracting a unit square minor `col` over `R` and proving exact saturation over `R`:
   `span_R { jetTrunc D (I_y) } = (c / d_β) • jetFrameLattice_R D f_pow T`.
2. Flat base change along ANY ring hom `φ : R →+* S` (specialising to `R →+* valRingCp p`) carries
   the exact same unit minor `φ(δ)` and exact saturation to `S`:
   `span_S { jetTrunc D (I_y) } = (c / d_β) • jetFrameLattice_S D f_pow T`
   without invoking DVR Smith theory on `S`.
3. Applying any `K`-linear functional list `C` (e.g. marginal factorials `m_α [Z^α]`) preserves the
   exact image equality `I_C(span_S {I_y}) = (c / d_β) • I_C(jetFrameLattice_S D f_pow T)` (eq. (9)). -/
theorem levelPrime_smallJet_exact_general {R S K X : Type*} [Fintype X] [DecidableEq X]
    [CommRing R] [IsLocalRing R] [CommRing S] [CommRing K] [Algebra R K] [Algebra S K]
    (φ : R →+* S) (hφ_alg : ∀ r : R, algebraMap S K (φ r) = algebraMap R K r)
    {p : ℕ} [hp : Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
    {D n : ℕ} (hn : 3 * D ≤ n)
    {C_p C' B Ξ_p Ξ' : Type*} [CommGroup C_p] [Fintype C_p] [CommGroup C'] [Fintype C']
    [DecidableEq C'] [Fintype B] [DecidableEq B] [Nonempty Ξ_p] [Fintype Ξ']
    (hCp : ∀ x : C_p, ∃ k : ℕ, x ^ (p ^ k) = 1)
    (hC'_cop : ¬ p ∣ Fintype.card C')
    (u_scale : Rˣ) (χ_p : Ξ_p → (C_p →* Rˣ)) (χ' : Ξ' → (C' →* Rˣ))
    (h_orth : ∀ x' y' : C',
      ∑ ξ' : Ξ', (χ' ξ' x' : R) * (((χ' ξ' y')⁻¹ : Rˣ) : R) =
        if x' = y' then (Fintype.card C' : R) else 0)
    -- Graded reduced étale-quotient section space `H` with cube monomials (`n ≥ 3 D + 2`).
    (H : ℕ → Submodule (IsLocalRing.ResidueField R) (MvPowerSeries X (IsLocalRing.ResidueField R)))
    (hH_one : (1 : MvPowerSeries X (IsLocalRing.ResidueField R)) ∈ H 0)
    (hH_mul : ∀ {k₁ k₂ : ℕ} {a b : MvPowerSeries X (IsLocalRing.ResidueField R)},
      a ∈ H k₁ → b ∈ H k₂ → a * b ∈ H (k₁ + k₂))
    {s₀ : MvPowerSeries X (IsLocalRing.ResidueField R)} (hs₀_mem : s₀ ∈ H 3)
    (hs₀_ne : MvPowerSeries.constantCoeff s₀ ≠ 0)
    {s : X → MvPowerSeries X (IsLocalRing.ResidueField R)} (hs_mem : ∀ i, s i ∈ H 3)
    (hs_zero : ∀ i, MvPowerSeries.constantCoeff (s i) = 0)
    {s₀_inv : MvPowerSeries X (IsLocalRing.ResidueField R)} (hs₀_inv : s₀ * s₀_inv = 1)
    {T_inv_res : X → MvPowerSeries X (IsLocalRing.ResidueField R)}
    (hTinv0_res : ∀ i, MvPowerSeries.constantCoeff (T_inv_res i) = 0)
    (h_left_res : ∀ i, (T_inv_res i).subst (fun j ↦ s j * s₀_inv) = MvPowerSeries.X i)
    {h_res : MvPowerSeries X (IsLocalRing.ResidueField R)} (hh_mem : h_res ∈ H (n - 3 * D))
    (hh_ne : MvPowerSeries.constantCoeff h_res ≠ 0)
    -- General frame power `f_pow` (`L^M` or `L`), formal parameters `T`, scalar `c_ratio = c / d_β`,
    -- and physical indicator jets `I_jet` expressed via `R`-matrix `U` in `jetFrameBasis D f_pow T`.
    {f_pow : MvPowerSeries X K} {T : X → MvPowerSeries X K}
    (hT0 : ∀ i, MvPowerSeries.constantCoeff (T i) = 0)
    (c_ratio : K)
    (I_jet : ((Ξ_p × Ξ') × B) → JetSpace X D K)
    (U : Matrix (JetIdx X D) ((Ξ_p × Ξ') × B) R)
    (hU : ∀ t, I_jet t = c_ratio • ∑ β : JetIdx X D, U β t • jetFrameBasis D f_pow T β)
    -- Reduction compatibility: the reduced jet map factors through the weight space via a linear
    -- map `ev_res` carrying the `C_p`-orbit-sum subspace onto `Submodule.map (jetTrunc D) (H n)`.
    (ev_res : (((C_p × C') × B) → IsLocalRing.ResidueField R) →ₗ[IsLocalRing.ResidueField R]
      JetSpace X D (IsLocalRing.ResidueField R))
    (hev_ind : ∀ t : (Ξ_p × Ξ') × B,
      (fun β : JetIdx X D ↦ IsLocalRing.residue R (U β t)) =
        ev_res (fun y ↦ IsLocalRing.residue R (clearedIndicator u_scale (χ_p t.1.1) (χ' t.1.2) t.2 y)))
    (hev_quot :
      Submodule.map (jetTrunc D) (H n) ≤
        Submodule.map ev_res
          (Submodule.span (IsLocalRing.ResidueField R)
            (Set.range fun t : C' × B ↦ orbitSum (C_p := C_p) (κ := IsLocalRing.ResidueField R) t.1 t.2))) :
    ∃ col : JetIdx X D → ((Ξ_p × Ξ') × B),
      IsUnit (U.submatrix id col).det ∧
      -- (a) Exact saturation over the finite local base `R` (eq. (3)).
      Submodule.span R (Set.range I_jet) =
        Submodule.map (LinearMap.lsmul K _ c_ratio |>.restrictScalars R)
          (jetFrameLattice (R := R) D f_pow hT0) ∧
      -- (b) Exact saturation after flat base change `φ : R →+* S` (e.g. `S = valRingCp p`, §5).
      Submodule.span S (Set.range I_jet) =
        Submodule.map (LinearMap.lsmul K _ c_ratio |>.restrictScalars S)
          (jetFrameLattice (R := S) D f_pow hT0) ∧
      -- (c) Exact coefficient-ideal equality under any `K`-linear map list `C` (eq. (9)).
      ∀ {I_idx : Type} (C : I_idx → (JetSpace X D K →ₗ[K] K)),
        coeffIdeal (R := S) C (Submodule.span S (Set.range I_jet)) =
          Submodule.map (LinearMap.lsmul K K c_ratio |>.restrictScalars S)
            (coeffIdeal (R := S) C (jetFrameLattice (R := S) D f_pow hT0)) := by
  classical
  let κ := IsLocalRing.ResidueField R
  have hH_top : Submodule.map (jetTrunc D) (H n) = ⊤ :=
    (map_jetTrunc_graded_eq_top_of_cubeMonomials hn H hH_one hH_mul hs₀_mem hs₀_ne hs_mem hs_zero
      hs₀_inv hTinv0_res h_left_res hh_mem hh_ne).2
  have h_orb_eq := span_residue_clearedIndicator_eq_span_orbitSum (R := R) (p := p)
    (C_p := C_p) (C' := C') (B := B) hCp hC'_cop u_scale χ_p χ' h_orth
  have hspan_res :
      Submodule.span κ (Set.range fun t : (Ξ_p × Ξ') × B ↦
        fun β : JetIdx X D ↦ IsLocalRing.residue R (U β t)) = ⊤ := by
    rw [eq_top_iff, ← hH_top]
    refine hev_quot.trans ?_
    rw [← h_orb_eq, Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, hev_ind t⟩
  obtain ⟨col, hunitR, hsatR⟩ :=
    exists_unit_minor_and_span_eq_smul_of_residue_span_top U hU hspan_res
  have hU_S : ∀ t, I_jet t = c_ratio • ∑ β : JetIdx X D, (U.map φ) β t • jetFrameBasis D f_pow T β := by
    intro t
    rw [hU t]
    congr 1
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    change U β t • jetFrameBasis D f_pow T β = φ (U β t) • jetFrameBasis D f_pow T β
    rw [← algebraMap_smul K (U β t), ← algebraMap_smul K (φ (U β t)), hφ_alg]
  have hunitS : IsUnit ((U.map φ).submatrix id col).det := by
    have hdet : ((U.map φ).submatrix id col).det = φ (U.submatrix id col).det := by
      change ((U.submatrix id col).map φ).det = _
      exact (RingHom.map_det φ (U.submatrix id col)).symm
    rw [hdet]
    exact hunitR.map φ
  have hsatS :
      Submodule.span S (Set.range I_jet) =
        Submodule.map (LinearMap.lsmul K _ c_ratio |>.restrictScalars S)
          (Submodule.span S (Set.range (jetFrameBasis D f_pow T))) :=
    eq_smul_of_isUnit_submatrix_det (U.map φ) hU_S col hunitS
  rw [← jetFrameLattice_eq_span_basis (R := R) D f_pow hT0] at hsatR
  rw [← jetFrameLattice_eq_span_basis (R := S) D f_pow hT0] at hsatS
  refine ⟨col, hunitR, hsatR, hsatS, fun C ↦ ?_⟩
  have htop_le : Ideal.span {(1 : S)} •
      Submodule.map (LinearMap.lsmul K _ c_ratio |>.restrictScalars S)
        (jetFrameLattice (R := S) D f_pow hT0) ≤
      Submodule.span S (Set.range I_jet) := by
    rw [hsatS, Submodule.smul_le]
    intro r _ x hx
    exact Submodule.smul_mem _ r hx
  have hsand := coeffIdeal_sandwich (R := S) C
    (M := jetFrameLattice (R := S) D f_pow hT0)
    (N := Submodule.span S (Set.range I_jet)) (c := c_ratio) (𝔞 := Ideal.span {(1 : S)})
    htop_le hsatS.le
  refine le_antisymm hsand.2 fun x hx ↦ ?_
  have hmem := hsand.1 (Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton (1 : S))) hx)
  simpa using hmem

/-- Integral span membership for a product of jets along arbitrary coordinate embeddings. -/
theorem jetTrunc_prod_rename_mem_span {S K X Y : Type*} [CommRing S]
    [CommRing K] [Algebra S K] {t : ℕ} (d : ℕ) (emb : Fin t → X ↪ Y) {J : Fin t → Type*} [∀ b, Fintype (J b)]
    {u : ∀ b : Fin t, J b → MvPowerSeries X K}
    {a : Fin t → S} {c : Fin t → K} {m : Fin t → MvPowerSeries X K}
    (h : ∀ b : Fin t,
      a b • (c b • jetTrunc d (m b)) ∈
        Submodule.span S (Set.range fun j : J b ↦ jetTrunc d (u b j))) :
    (∏ b : Fin t, a b) • ((∏ b : Fin t, c b) •
        jetTrunc d (∏ b : Fin t, MvPowerSeries.rename (emb b) (m b))) ∈
      Submodule.span S (Set.range fun j : ∀ b : Fin t, J b ↦
        jetTrunc d (∏ b : Fin t, MvPowerSeries.rename (emb b) (u b (j b)))) := by
  classical
  have hr_exists (b : Fin t) :
      ∃ r : J b → S, ∑ j : J b, r j • jetTrunc d (u b j) = a b • (c b • jetTrunc d (m b)) :=
    (Submodule.mem_span_range_iff_exists_fun S).1 (h b)
  choose r hr using hr_exists
  -- Replace each cell's series by the `S`-combination `G b = ∑ j, r b j • u b j` having identical `d`-jet.
  let F_cell (b : Fin t) : MvPowerSeries X K := a b • (c b • m b)
  let G_cell (b : Fin t) : MvPowerSeries X K := ∑ j : J b, r b j • u b j
  have h_coeff_eq (b : Fin t) (α : X →₀ ℕ) (hα : α.degree ≤ d) :
      MvPowerSeries.coeff α (F_cell b) = MvPowerSeries.coeff α (G_cell b) := by
    have h1 := congrFun (hr b).symm ⟨α, hα⟩
    simp only [Finset.sum_apply, Pi.smul_apply, jetTrunc_apply] at h1
    dsimp only [F_cell, G_cell]
    rw [← algebraMap_smul K (a b), map_smul, map_smul, map_sum]
    have h_lhs_eq :
        algebraMap S K (a b) • (c b • MvPowerSeries.coeff α (m b)) =
          ∑ j : J b, r b j • MvPowerSeries.coeff α (u b j) := by
      rw [algebraMap_smul]
      exact h1
    rw [h_lhs_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← algebraMap_smul K (r b j) (u b j), map_smul, algebraMap_smul]
  -- Product of `t` series has identical `d`-jet when each factor has identical `d`-jet.
  have h_prod_jet_eq :
      jetTrunc d (∏ b : Fin t, MvPowerSeries.rename (emb b) (F_cell b)) =
        jetTrunc d (∏ b : Fin t, MvPowerSeries.rename (emb b) (G_cell b)) := by
    have h_gen : ∀ (s : Finset (Fin t)),
        jetTrunc d (∏ b ∈ s, MvPowerSeries.rename (emb b) (F_cell b)) =
          jetTrunc d (∏ b ∈ s, MvPowerSeries.rename (emb b) (G_cell b)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert b s hb ih =>
        rw [Finset.prod_insert hb, Finset.prod_insert hb]
        have h_ren_b :
            ∀ α : Y →₀ ℕ, α.degree ≤ d →
              MvPowerSeries.coeff α (MvPowerSeries.rename (emb b) (F_cell b)) =
                MvPowerSeries.coeff α (MvPowerSeries.rename (emb b) (G_cell b)) := by
          intro α hα
          by_cases hrng : α ∈ Set.range (Finsupp.mapDomain (emb b))
          · obtain ⟨β, rfl⟩ := hrng
            rw [← Finsupp.embDomain_eq_mapDomain,
              MvPowerSeries.coeff_embDomain_rename, MvPowerSeries.coeff_embDomain_rename]
            have hβ : β.degree ≤ d := by
              have hdeg : (Finsupp.embDomain (emb b) β).degree = β.degree := by
                change (Finsupp.embDomain (emb b) β).sum (fun _ n ↦ n) = β.sum (fun _ n ↦ n)
                exact Finsupp.sum_embDomain
              rw [← Finsupp.embDomain_eq_mapDomain] at hα
              exact hdeg ▸ hα
            exact h_coeff_eq b β hβ
          · rw [MvPowerSeries.coeff_rename_eq_zero _ _ hrng,
              MvPowerSeries.coeff_rename_eq_zero _ _ hrng]
        have h_step1 :
            jetTrunc d (MvPowerSeries.rename (emb b) (F_cell b) *
                ∏ b' ∈ s, MvPowerSeries.rename (emb b') (F_cell b')) =
              jetTrunc d (MvPowerSeries.rename (emb b) (F_cell b) *
                ∏ b' ∈ s, MvPowerSeries.rename (emb b') (G_cell b')) :=
          jetTrunc_mul_eq_of_coeff_eq d _ _ _ fun α hα ↦ congrFun ih ⟨α, hα⟩
        have h_step2 :
            jetTrunc d (MvPowerSeries.rename (emb b) (F_cell b) *
                ∏ b' ∈ s, MvPowerSeries.rename (emb b') (G_cell b')) =
              jetTrunc d (MvPowerSeries.rename (emb b) (G_cell b) *
                ∏ b' ∈ s, MvPowerSeries.rename (emb b') (G_cell b')) := by
          rw [mul_comm, mul_comm (MvPowerSeries.rename (emb b) (G_cell b))]
          exact jetTrunc_mul_eq_of_coeff_eq d _ _ _ h_ren_b
        exact h_step1.trans h_step2
    exact h_gen Finset.univ
  have h_lhs :
      (∏ b : Fin t, a b) • ((∏ b : Fin t, c b) •
          jetTrunc d (∏ b : Fin t, MvPowerSeries.rename (emb b) (m b))) =
        jetTrunc d (∏ b : Fin t, MvPowerSeries.rename (emb b) (F_cell b)) := by
    have h_each (b : Fin t) :
        MvPowerSeries.rename (emb b) (F_cell b) =
          MvPowerSeries.C (algebraMap S K (a b)) *
            (MvPowerSeries.C (c b) * MvPowerSeries.rename (emb b) (m b)) := by
      dsimp only [F_cell]
      rw [← algebraMap_smul K (a b), map_smul, map_smul,
        MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul]
    simp_rw [h_each, Finset.prod_mul_distrib, ← map_prod, ← MvPowerSeries.smul_eq_C_mul,
      map_smul, algebraMap_smul]
  have h_rhs :
      jetTrunc d (∏ b : Fin t, MvPowerSeries.rename (emb b) (G_cell b)) =
        ∑ j : ∀ b : Fin t, J b,
          (∏ b : Fin t, r b (j b)) •
            jetTrunc d (∏ b : Fin t, MvPowerSeries.rename (emb b) (u b (j b))) := by
    have h_each (b : Fin t) :
        MvPowerSeries.rename (emb b) (G_cell b) =
          ∑ j : J b, MvPowerSeries.C (algebraMap S K (r b j)) *
            MvPowerSeries.rename (emb b) (u b j) := by
      dsimp only [G_cell]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← algebraMap_smul K (r b j), map_smul, MvPowerSeries.smul_eq_C_mul]
    simp_rw [h_each]
    rw [Fintype.prod_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.prod_mul_distrib, ← map_prod, ← MvPowerSeries.smul_eq_C_mul,
      map_smul, algebraMap_smul]
  rw [h_lhs, h_prod_jet_eq, h_rhs]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Truncated `t`-cell product transfer with zero global-section equality**
(`level-prime-jet-image-proof.md` §§4–5 & §7, eq. (4)):
if each cell `b : Fin t` satisfies the TRUNCATED `d`-jet inclusion
`a b • (c b • jetTrunc d (m b)) ∈ span_S { jetTrunc d (u b j) | j }` (requiring ONLY finite
`d`-jet equality, NEVER untruncated global section equality), then the `t`-copy product satisfies
`(∏ b, a b) • ((∏ b, c b) • jetTrunc d (∏ b, rename (cellEmb b) (m b))) ∈
  span_S { jetTrunc d (∏ b, rename (cellEmb b) (u b (j b))) | j }`.
For `t = 12` and `c b = c / d_β`, the scalar is **exactly `(c / d_β) ^ 12`**. -/
theorem jetTrunc_prod_cells_mem_span_of_jetTrunc_mem_span {S K X : Type*} [CommRing S]
    [CommRing K] [Algebra S K] {t : ℕ} (d : ℕ) {J : Fin t → Type*} [∀ b, Fintype (J b)]
    {u : ∀ b : Fin t, J b → MvPowerSeries X K}
    {a : Fin t → S} {c : Fin t → K} {m : Fin t → MvPowerSeries X K}
    (h : ∀ b : Fin t,
      a b • (c b • jetTrunc d (m b)) ∈
        Submodule.span S (Set.range fun j : J b ↦ jetTrunc d (u b j))) :
    (∏ b : Fin t, a b) • ((∏ b : Fin t, c b) •
        jetTrunc d (∏ b : Fin t, MvPowerSeries.rename (cellEmb b) (m b))) ∈
      Submodule.span S (Set.range fun j : ∀ b : Fin t, J b ↦
        jetTrunc d (∏ b : Fin t, MvPowerSeries.rename (cellEmb b) (u b (j b)))) :=
  jetTrunc_prod_rename_mem_span d cellEmb h

end NakayamaAndFlatBaseChange

/-! ## §4. Small-degree `D < p` factorial units & marginal-factorial warning (§6) -/

section SmallDegreeFactorials

/-- **Small-degree multi-index factorials are `p`-adic units (`level-prime-jet-image-proof.md` §6
last paragraph):** when `D < p`, every multi-index `α : X →₀ ℕ` with `α.degree ≤ D` has
`‖((α.prod fun _ k ↦ k! : ℕ) : ℂ_[p])‖ = 1`. -/
lemma norm_monomialFactorial_eq_one_of_degree_lt {p : ℕ} [hp : Fact p.Prime] {X : Type*}
    {D : ℕ} (hDp : D < p) {α : X →₀ ℕ} (hα : α.degree ≤ D) :
    ‖((α.prod fun _ k ↦ Nat.factorial k : ℕ) : ℂ_[p])‖ = 1 := by
  have h_le (i : X) : α i ≤ D := by
    by_cases hi : i ∈ α.support
    · have h1 : α i ≤ α.degree := by
        rw [Finsupp.degree_apply]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      exact h1.trans hα
    · simp only [Finsupp.mem_support_iff, not_not] at hi
      omega
  have h_cop : Nat.Coprime (α.prod fun _ k ↦ Nat.factorial k) p := by
    rw [Finsupp.prod]
    refine Nat.Coprime.prod_left fun i _ ↦ ?_
    have hlt : α i < p := (h_le i).trans_lt hDp
    have hndvd : ¬ p ∣ Nat.factorial (α i) := by
      intro hdvd
      have := hp.out.dvd_factorial.1 hdvd
      omega
    exact (hp.out.coprime_iff_not_dvd.2 hndvd).symm
  simpa using h_cop.symm.norm_natCast_eq_one (F := ℂ_[p])

/-- **Marginal-factorial warning (`level-prime-jet-image-proof.md` §6 last paragraph):**
even when EVERY cell has degree `D_i < p` (so every monomial factorial `α!` is a `p`-adic unit),
the marginal factorial `m_α = ∏ τ, (∑ b, α(τ, b))!` can STILL be divisible by `p` and therefore
cannot be dropped without the stronger marginal bound `l_τ < p`.
Explicit witness: `p = 3`, `D = 2 < 3`, two cells of degrees `2` and `1` (`α! = 2! · 1! = 2` is a
`3`-adic unit), marginal total `l = 3` (`‖(3! : ℂ_[3])‖ = 1/3 < 1`). -/
lemma marginal_factorial_not_unit_of_cell_lt_prime :
    let α : Unit × Fin 12 →₀ ℕ := Finsupp.single ((), 0) 2 + Finsupp.single ((), 1) 1
    let l : ℕ := ∑ b : Fin 12, α ((), b)
    (∀ b : Fin 12, α ((), b) < 3) ∧
      ‖((α.prod fun _ k ↦ Nat.factorial k : ℕ) : ℂ_[3])‖ = 1 ∧
      l = 3 ∧
      ‖((Nat.factorial l : ℕ) : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro α l
  have hα0 : α ((), 0) = 2 := by simp [α]
  have hα1 : α ((), 1) = 1 := by simp [α]
  have hα_other (b : Fin 12) (hb0 : b ≠ 0) (hb1 : b ≠ 1) : α ((), b) = 0 := by
    simp [α, hb0.symm, hb1.symm]
  have h_lt : ∀ b : Fin 12, α ((), b) < 3 := by
    intro b
    by_cases h0 : b = 0
    · subst h0; rw [hα0]; omega
    · by_cases h1 : b = 1
      · subst h1; rw [hα1]; omega
      · rw [hα_other b h0 h1]; omega
  have h_prod : (α.prod fun _ k ↦ Nat.factorial k) = 2 := by
    have hdisj : Disjoint (Finsupp.single ((), (0 : Fin 12)) 2).support
        (Finsupp.single ((), (1 : Fin 12)) 1).support := by
      simp
    dsimp only [α]
    rw [Finsupp.prod_add_index_of_disjoint hdisj,
      Finsupp.prod_single_index (by decide), Finsupp.prod_single_index (by decide)]
    decide
  have h_l : l = 3 := by
    dsimp only [l]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest : ∑ x : Fin 10, α ((), x.succ.succ) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ hα_other _ (Fin.succ_ne_zero _) (by
        intro h; have := congrArg Fin.val h; simp at this)
    have h1eq : (Fin.succ (0 : Fin 11) : Fin 12) = 1 := rfl
    rw [h1eq, hα0, hα1, hrest, add_zero]
  have h_norm2 : ‖((2 : ℕ) : ℂ_[3])‖ = 1 := by
    have hcop : Nat.Coprime 3 2 := by decide
    simpa using hcop.norm_natCast_eq_one (F := ℂ_[3])
  have h_norm6 : ‖((Nat.factorial 3 : ℕ) : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
    have h6 : (Nat.factorial 3 : ℕ) = 2 * 3 := by decide
    rw [h6, Nat.cast_mul, norm_mul, h_norm2, one_mul]
    exact norm_p_eq_inv (p := 3) (F := ℂ_[3])
  refine ⟨h_lt, by rw [h_prod, h_norm2], h_l, by rw [h_l, h_norm6]⟩

/-- Substituting series `T₁, T₂` with zero constant term that agree through degree `d` yields the
same `d`-jet (`theta-dictionary.md` §4 O3 & §5 Field 4 truncated modulo degree `p`). -/
private lemma jetTrunc_subst_eq_of_coeff_le_eq {X K : Type*} [Fintype X] [CommRing K] (d : ℕ)
    {T₁ T₂ : X → MvPowerSeries X K}
    (hT₁0 : ∀ i, MvPowerSeries.constantCoeff (T₁ i) = 0)
    (hT₂0 : ∀ i, MvPowerSeries.constantCoeff (T₂ i) = 0)
    (hT_eq : ∀ i (α : X →₀ ℕ), α.degree ≤ d →
      MvPowerSeries.coeff α (T₁ i) = MvPowerSeries.coeff α (T₂ i))
    (h : MvPowerSeries X K) :
    jetTrunc d (h.subst T₁) = jetTrunc d (h.subst T₂) := by
  classical
  have h_pow_eq (i : X) (k : ℕ) :
      ∀ α : X →₀ ℕ, α.degree ≤ d →
        MvPowerSeries.coeff α ((T₁ i) ^ k) = MvPowerSeries.coeff α ((T₂ i) ^ k) := by
    induction k with
    | zero => intro α _; simp
    | succ k ih =>
      intro α hα
      rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun xy hxy ↦ ?_
      have hsum : xy.1.degree + xy.2.degree = α.degree := by
        have h1 := congrArg Finsupp.degree (HasAntidiagonal.mem_antidiagonal.1 hxy)
        simpa [map_add] using h1
      rw [ih xy.1 (by omega), hT_eq i xy.2 (by omega)]
  have h_mon_eq (β : X →₀ ℕ) :
      ∀ α : X →₀ ℕ, α.degree ≤ d →
        MvPowerSeries.coeff α (β.prod fun i k ↦ (T₁ i) ^ k) =
          MvPowerSeries.coeff α (β.prod fun i k ↦ (T₂ i) ^ k) := by
    induction β using Finsupp.induction with
    | zero => intro α _; simp
    | single_add i k β hi hk ih =>
      intro α hα
      have h1 : ((Finsupp.single i k + β).prod fun j m ↦ (T₁ j) ^ m) =
          (T₁ i) ^ k * (β.prod fun j m ↦ (T₁ j) ^ m) := by
        rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        simp [Finsupp.prod_single_index]
      have h2 : ((Finsupp.single i k + β).prod fun j m ↦ (T₂ j) ^ m) =
          (T₂ i) ^ k * (β.prod fun j m ↦ (T₂ j) ^ m) := by
        rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        simp [Finsupp.prod_single_index]
      rw [h1, h2, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun xy hxy ↦ ?_
      have hsum : xy.1.degree + xy.2.degree = α.degree := by
        have hdeg := congrArg Finsupp.degree (HasAntidiagonal.mem_antidiagonal.1 hxy)
        simpa [map_add] using hdeg
      rw [h_pow_eq i k xy.1 (by omega), ih xy.2 (by omega)]
  ext ⟨α, hα⟩
  simp only [jetTrunc_apply, coeff_subst_eq_sum_jetIdx d hT₁0 h hα,
    coeff_subst_eq_sum_jetIdx d hT₂0 h hα]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [h_mon_eq β.1 α hα]

/-- `jetFrameLattice d f T` depends ONLY on the coefficients of `f` and `T` of degree `≤ d`
(`theta-dictionary.md` §4 O3 & §5 Field 4). -/
private lemma jetFrameLattice_eq_of_coeff_le_eq {X R K : Type*} [Fintype X] [CommRing R] [CommRing K]
    [Algebra R K] (d : ℕ) {f₁ f₂ : MvPowerSeries X K}
    (hf_eq : ∀ α : X →₀ ℕ, α.degree ≤ d → MvPowerSeries.coeff α f₁ = MvPowerSeries.coeff α f₂)
    {T₁ T₂ : X → MvPowerSeries X K}
    (hT₁0 : ∀ i, MvPowerSeries.constantCoeff (T₁ i) = 0)
    (hT₂0 : ∀ i, MvPowerSeries.constantCoeff (T₂ i) = 0)
    (hT_eq : ∀ i (α : X →₀ ℕ), α.degree ≤ d →
      MvPowerSeries.coeff α (T₁ i) = MvPowerSeries.coeff α (T₂ i)) :
    jetFrameLattice (R := R) d f₁ hT₁0 = jetFrameLattice (R := R) d f₂ hT₂0 := by
  have hmap_eq (h : MvPowerSeries X R) :
      jetFrameMap (R := R) d f₁ hT₁0 h = jetFrameMap (R := R) d f₂ hT₂0 h := by
    change jetTrunc d (f₁ * (MvPowerSeries.map (algebraMap R K) h).subst T₁) =
      jetTrunc d (f₂ * (MvPowerSeries.map (algebraMap R K) h).subst T₂)
    have h1 : jetTrunc d (f₁ * (MvPowerSeries.map (algebraMap R K) h).subst T₁) =
        jetTrunc d (f₁ * (MvPowerSeries.map (algebraMap R K) h).subst T₂) :=
      jetTrunc_mul_eq_of_coeff_eq d f₁ _ _ fun α hα ↦
        congrFun (jetTrunc_subst_eq_of_coeff_le_eq d hT₁0 hT₂0 hT_eq _) ⟨α, hα⟩
    have h2 : jetTrunc d (f₁ * (MvPowerSeries.map (algebraMap R K) h).subst T₂) =
        jetTrunc d (f₂ * (MvPowerSeries.map (algebraMap R K) h).subst T₂) := by
      rw [mul_comm f₁, mul_comm f₂]
      exact jetTrunc_mul_eq_of_coeff_eq d _ f₁ f₂ hf_eq
    exact h1.trans h2
  ext v
  simp only [jetFrameLattice, LinearMap.mem_range, hmap_eq]

/-- **Truncated split-unit collapse (`theta-dictionary.md` §4 O3 & §5 Field 4, `level-prime-jet-image-proof.md`
§6 last paragraph):**
over ANY `[CommRing R]` and `[CommRing K]` `[Algebra R K]` (specialising directly to
`R = valRingCp p`, `K = ℂ_[p]` at any split prime `p > d`!), if `f` and `T` agree through degree
`≤ d` with `R`-integral series `f_int` (`IsUnit (constantCoeff f_int)`) and `T_int` (`constantCoeff = 0`,
linear-part Jacobian matrix having unit determinant in `R`), then **EVERY `R`-integral `d`-jet
(in particular every monomial `jetTrunc d (monomial α 1)` with `|α| ≤ d`) lies in
`jetFrameLattice (R := R) d f hT0`** — using ONLY degree `≤ d` integrality (`< p` when `d < p`),
NEVER all-degree integrality of `f` or `T`. -/
theorem jetTrunc_integral_mem_jetFrameLattice_of_truncUnit {X R K : Type*} [Fintype X]
    [DecidableEq X] [CommRing R] [CommRing K] [Algebra R K] (d : ℕ)
    {f : MvPowerSeries X K} {T : X → MvPowerSeries X K}
    (hT0 : ∀ i, MvPowerSeries.constantCoeff (T i) = 0)
    {f_int : MvPowerSeries X R} (hf_unit : IsUnit (MvPowerSeries.constantCoeff f_int))
    (hf_eq : ∀ α : X →₀ ℕ, α.degree ≤ d →
      MvPowerSeries.coeff α f = algebraMap R K (MvPowerSeries.coeff α f_int))
    {T_int : X → MvPowerSeries X R} (hTint0 : ∀ i, MvPowerSeries.constantCoeff (T_int i) = 0)
    (hT_eq : ∀ i (α : X →₀ ℕ), α.degree ≤ d →
      MvPowerSeries.coeff α (T i) = algebraMap R K (MvPowerSeries.coeff α (T_int i)))
    (hJ_unit : IsUnit (Matrix.of fun i j : X ↦
      MvPowerSeries.coeff (Finsupp.single j 1) (T_int i)).det)
    (G : MvPowerSeries X R) :
    jetTrunc d (MvPowerSeries.map (algebraMap R K) G) ∈
      jetFrameLattice (R := R) d f hT0 := by
  classical
  let T_K : X → MvPowerSeries X K := fun i ↦ MvPowerSeries.map (algebraMap R K) (T_int i)
  have hTK0 : ∀ i, MvPowerSeries.constantCoeff (T_K i) = 0 := fun i ↦ by simp [T_K, hTint0 i]
  have h_lat_eq :
      jetFrameLattice (R := R) d f hT0 =
        jetFrameLattice (R := R) d (MvPowerSeries.map (algebraMap R K) f_int) hTK0 :=
    jetFrameLattice_eq_of_coeff_le_eq (R := R) d
      (fun α hα ↦ by rw [hf_eq α hα, MvPowerSeries.coeff_map])
      hT0 hTK0 (fun i α hα ↦ by simp [T_K, hT_eq i α hα])
  rw [h_lat_eq]
  have h_funit : IsUnit f_int := MvPowerSeries.isUnit_iff_constantCoeff.2 hf_unit
  obtain ⟨f_inv, hf_inv⟩ := h_funit.exists_right_inv
  let J : Matrix X X R := Matrix.of fun i j : X ↦ MvPowerSeries.coeff (Finsupp.single j 1) (T_int i)
  obtain ⟨uJ, huJ⟩ := hJ_unit
  let J_inv : Matrix X X R := ((uJ⁻¹ : Rˣ) : R) • J.adjugate
  have hJ_left : J_inv * J = 1 := by
    dsimp only [J_inv]
    rw [Matrix.smul_mul, Matrix.adjugate_mul, ← huJ, smul_smul, Units.inv_mul, one_smul]
  let L (i : X) : MvPowerSeries X R := ∑ j : X, J_inv i j • MvPowerSeries.X j
  let T_norm (i : X) : MvPowerSeries X R := ∑ j : X, J_inv i j • T_int j
  have hTint : MvPowerSeries.HasSubst T_int := MvPowerSeries.hasSubst_of_constantCoeff_zero hTint0
  let φ : MvPowerSeries X R →ₐ[R] MvPowerSeries X R := MvPowerSeries.substAlgHom hTint
  have hL_sub (i : X) : φ (L i) = T_norm i := by
    simp only [L, T_norm, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show φ (MvPowerSeries.X j) = (MvPowerSeries.X j).subst T_int from
      congrFun (MvPowerSeries.coe_substAlgHom hTint) _, MvPowerSeries.subst_X hTint]
  have hTnorm0 (i : X) : MvPowerSeries.constantCoeff (T_norm i) = 0 := by
    simp [T_norm, hTint0]
  have hTnorm_lin (i k : X) :
      MvPowerSeries.coeff (Finsupp.single k 1) (T_norm i) = if i = k then 1 else 0 := by
    simp only [T_norm, map_sum, MvPowerSeries.coeff_smul]
    have h_entry := congrFun (congrFun hJ_left i) k
    simpa only [Matrix.mul_apply, Matrix.one_apply, J, Matrix.of_apply] using h_entry
  have h_one (j : X) (γ : X →₀ ℕ)
      (hγ : ∀ δ : X →₀ ℕ, δ.degree = γ.degree →
        MvPowerSeries.coeff δ (γ.prod fun a n ↦ (T_norm a) ^ n) = if δ = γ then 1 else 0) :
      ∀ β : X →₀ ℕ, β.degree = (Finsupp.single j 1 + γ).degree →
        MvPowerSeries.coeff β ((Finsupp.single j 1 + γ).prod fun a n ↦ (T_norm a) ^ n) =
          if β = Finsupp.single j 1 + γ then 1 else 0 := by
    intro β hβ
    have hprod : ((Finsupp.single j 1 + γ).prod fun a n ↦ (T_norm a) ^ n) =
        T_norm j * (γ.prod fun a n ↦ (T_norm a) ^ n) := by
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      simp [Finsupp.prod_single_index]
    have hdeg_rhs : (Finsupp.single j 1 + γ).degree = 1 + γ.degree := by simp [map_add]
    rw [hprod, MvPowerSeries.coeff_mul]
    have h_term (xy : (X →₀ ℕ) × (X →₀ ℕ)) (hxy : xy ∈ HasAntidiagonal.antidiagonal β) :
        MvPowerSeries.coeff xy.1 (T_norm j) *
            MvPowerSeries.coeff xy.2 (γ.prod fun a n ↦ (T_norm a) ^ n) =
          if xy = (Finsupp.single j 1, γ) then 1 else 0 := by
      have hsum : xy.1.degree + xy.2.degree = 1 + γ.degree := by
        have h1 := congrArg Finsupp.degree (HasAntidiagonal.mem_antidiagonal.1 hxy)
        rw [map_add] at h1
        omega
      by_cases h1 : xy.1.degree = 0
      · have hx1 : xy.1 = 0 := by
          ext x
          have hle : xy.1 x ≤ xy.1.degree := by
            rw [Finsupp.degree_eq_sum]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
          simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
        have hne : xy ≠ (Finsupp.single j 1, γ) := fun h ↦ by
          have := congrArg (fun p : (X →₀ ℕ) × (X →₀ ℕ) ↦ p.1.degree) h
          simp [hx1] at this
        rw [hx1, MvPowerSeries.coeff_zero_eq_constantCoeff, hTnorm0 j, zero_mul, ite_eq_right hne]
      · by_cases h2 : xy.2.degree < γ.degree
        · have hne : xy ≠ (Finsupp.single j 1, γ) := fun h ↦ by
            have := congrArg (fun p : (X →₀ ℕ) × (X →₀ ℕ) ↦ p.2.degree) h
            dsimp only at this; omega
          rw [coeff_monomial_prod_eq_zero_of_degree_lt hTnorm0 γ h2, mul_zero, ite_eq_right hne]
        · have h1_eq : xy.1.degree = 1 := by omega
          have h2_eq : xy.2.degree = γ.degree := by omega
          obtain ⟨k, hk1⟩ : ∃ k : X, xy.1 = Finsupp.single k 1 := by
            have hne0 : xy.1 ≠ 0 := fun h0 ↦ by simp [h0] at h1_eq
            obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 hne0
            refine ⟨k, ?_⟩
            ext x
            have hle_k : xy.1 k ≤ 1 := by
              rw [← h1_eq, Finsupp.degree_eq_sum]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
            have hkx : xy.1 k = 1 := by have : 0 < xy.1 k := Nat.pos_of_ne_zero hk; omega
            by_cases hx : x = k
            · subst hx; simp [hkx]
            · have h_sum2 : xy.1 k + xy.1 x ≤ xy.1.degree := by
                rw [Finsupp.degree_eq_sum]
                have hsub : ({k, x} : Finset X) ⊆ Finset.univ := Finset.subset_univ _
                have := Finset.sum_le_sum_of_subset (f := fun t ↦ xy.1 t) hsub
                rwa [Finset.sum_pair (Ne.symm hx)] at this
              simp only [Finsupp.single_apply, ite_eq_right (Ne.symm hx)]; omega
          rw [hk1, hTnorm_lin j k, hγ xy.2 h2_eq]
          by_cases hjk : j = k
          · subst hjk
            by_cases hxy2 : xy.2 = γ
            · subst hxy2
              have heq : xy = (Finsupp.single j 1, xy.2) := Prod.ext hk1 rfl
              rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left heq, one_mul]
            · have hne : xy ≠ (Finsupp.single j 1, γ) := fun h ↦ hxy2 (congrArg Prod.snd h)
              simp [hxy2, hne]
          · have hne : xy ≠ (Finsupp.single j 1, γ) := fun h ↦ hjk <| by
              have h1' : Finsupp.single k 1 = Finsupp.single j 1 := hk1.symm.trans (congrArg Prod.fst h)
              have h2' := congrFun (congrArg DFunLike.coe h1') j
              simp [Ne.symm hjk] at h2'
            simp [hjk, hne]
    rw [Finset.sum_congr rfl h_term]
    by_cases hmem : (Finsupp.single j 1, γ) ∈ HasAntidiagonal.antidiagonal β
    · have hβ_eq : β = Finsupp.single j 1 + γ := (HasAntidiagonal.mem_antidiagonal.1 hmem).symm
      rw [Finset.sum_ite_eq' _ (Finsupp.single j 1, γ), ite_eq_left hmem, ite_eq_left hβ_eq]
    · have hβ_ne : β ≠ Finsupp.single j 1 + γ := fun h ↦
        hmem (HasAntidiagonal.mem_antidiagonal.2 h.symm)
      rw [Finset.sum_ite_eq' _ (Finsupp.single j 1, γ), ite_eq_right hmem, ite_eq_right hβ_ne]
  -- For any `α`, the degree-`|α|` coefficients of `∏ i, (T_norm i) ^ (α i)` are `δ_{β, α}`.
  have h_top_coeff (α : X →₀ ℕ) :
      ∀ β : X →₀ ℕ, β.degree = α.degree →
        MvPowerSeries.coeff β (α.prod fun i k ↦ (T_norm i) ^ k) = if β = α then 1 else 0 := by
    induction α using Finsupp.induction with
    | zero =>
      intro β hβ
      have hβ0 : β = 0 := by
        ext x
        have hle : β x ≤ β.degree := by
          rw [Finsupp.degree_eq_sum]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        have : β.degree = 0 := by simpa using hβ
        omega
      subst hβ0; simp [MvPowerSeries.coeff_one]
    | single_add i k α hi hk ih =>
      induction k with
      | zero => exact absurd rfl hk
      | succ k ihk =>
        rcases k with _ | k
        · exact h_one i α ih
        · have hsplit : Finsupp.single i (k + 2) + α =
              Finsupp.single i 1 + (Finsupp.single i (k + 1) + α) := by
            ext x; by_cases hx : x = i <;> simp [hx]; omega
          rw [hsplit]
          exact h_one i (Finsupp.single i (k + 1) + α) (ihk (Nat.succ_ne_zero k))
  -- Induction on `m ≤ d + 1`: any `H` vanishing in degrees `< d + 1 - m` equals `h.subst T_int` mod `d + 1`.
  have h_lift : ∀ m : ℕ, m ≤ d + 1 → ∀ H : MvPowerSeries X R,
      (∀ β : X →₀ ℕ, β.degree < d + 1 - m → MvPowerSeries.coeff β H = 0) →
      ∃ h : MvPowerSeries X R, ∀ β : X →₀ ℕ, β.degree ≤ d →
        MvPowerSeries.coeff β (φ h) = MvPowerSeries.coeff β H := by
    intro m
    induction m with
    | zero =>
      intro _ H hH
      refine ⟨0, fun β hβ ↦ ?_⟩
      rw [map_zero, map_zero, hH β (by omega)]
    | succ m ih =>
      intro hm H hH
      let r : ℕ := d - m
      let h₁ : MvPowerSeries X R :=
        ∑ α ∈ (Finset.univ : Finset (JetIdx X d)).filter (fun α ↦ α.1.degree = r),
          MvPowerSeries.coeff α.1 H • (α.1.prod fun i k ↦ (L i) ^ k)
      have hh₁_sub :
          φ h₁ =
            ∑ α ∈ (Finset.univ : Finset (JetIdx X d)).filter (fun α ↦ α.1.degree = r),
              MvPowerSeries.coeff α.1 H • (α.1.prod fun i k ↦ (T_norm i) ^ k) := by
        simp only [h₁, map_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [map_smul, Finsupp.prod, Finsupp.prod, map_prod]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [map_pow, hL_sub i]
      have hH'_vanish : ∀ β : X →₀ ℕ, β.degree < d + 1 - m →
          MvPowerSeries.coeff β (H - φ h₁) = 0 := by
        intro β hβ
        rw [map_sub, hh₁_sub, map_sum]
        by_cases hlt : β.degree < r
        · rw [hH β (by omega), zero_sub, neg_eq_zero]
          refine Finset.sum_eq_zero fun α hα ↦ ?_
          have hαr : α.1.degree = r := (Finset.mem_filter.1 hα).2
          rw [MvPowerSeries.coeff_smul, coeff_monomial_prod_eq_zero_of_degree_lt hTnorm0 α.1
            (by omega), mul_zero]
        · have hβr : β.degree = r := by omega
          have hβd : β.degree ≤ d := by omega
          have h_term (α : JetIdx X d) (hα : α ∈ (Finset.univ : Finset (JetIdx X d)).filter
              (fun α ↦ α.1.degree = r)) :
              MvPowerSeries.coeff β (MvPowerSeries.coeff α.1 H • (α.1.prod fun i k ↦ (T_norm i) ^ k)) =
                if α = ⟨β, hβd⟩ then MvPowerSeries.coeff β H else 0 := by
            have hαr : α.1.degree = r := (Finset.mem_filter.1 hα).2
            rw [MvPowerSeries.coeff_smul, h_top_coeff α.1 β (by omega)]
            by_cases heq : α = ⟨β, hβd⟩
            · subst heq; simp
            · have hne : β ≠ α.1 := fun h ↦ heq (Subtype.ext h.symm)
              simp [hne, heq]
          rw [Finset.sum_congr rfl h_term, Finset.sum_ite_eq']
          have hmem : (⟨β, hβd⟩ : JetIdx X d) ∈ (Finset.univ : Finset (JetIdx X d)).filter
              (fun α ↦ α.1.degree = r) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hβr⟩
          rw [ite_eq_left hmem, sub_self]
      obtain ⟨h₂, hh₂⟩ := ih (by omega) (H - φ h₁) hH'_vanish
      refine ⟨h₁ + h₂, fun β hβ ↦ ?_⟩
      rw [map_add, map_add, hh₂ β hβ, map_sub]
      ring
  obtain ⟨h, hh⟩ := h_lift (d + 1) le_rfl (f_inv * G) (fun _ hlt ↦ by omega)
  refine ⟨h, ?_⟩
  change jetTrunc d (MvPowerSeries.map (algebraMap R K) f_int *
      (MvPowerSeries.map (algebraMap R K) h).subst T_K) =
    jetTrunc d (MvPowerSeries.map (algebraMap R K) G)
  have hsub_map : (MvPowerSeries.map (algebraMap R K) h).subst T_K =
      MvPowerSeries.map (algebraMap R K) (h.subst T_int) :=
    (MvPowerSeries.map_subst hTint h).symm
  rw [hsub_map]
  have h1 : jetTrunc d (MvPowerSeries.map (algebraMap R K) f_int *
        MvPowerSeries.map (algebraMap R K) (h.subst T_int)) =
      jetTrunc d (MvPowerSeries.map (algebraMap R K) f_int *
        MvPowerSeries.map (algebraMap R K) (f_inv * G)) :=
    jetTrunc_mul_eq_of_coeff_eq d _ _ _ fun α hα ↦ by
      rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map,
        ← congrFun (MvPowerSeries.coe_substAlgHom hTint) h, hh α hα]
  rw [h1, ← map_mul, ← mul_assoc, hf_inv, one_mul]

/-- **Full truncated inverse equality (`upper-lower-profile-bridge.md` §3 eq. (1)):**
under the same degree-`≤ d` truncated unit hypotheses as
`jetTrunc_integral_mem_jetFrameLattice_of_truncUnit`, `jetFrameLattice (R := R) d f hT0` is
**literally equal** to the full `R`-integral truncated jet module
`J_d(R) = Submodule.pi Set.univ (fun _ : JetIdx X d ↦ LinearMap.range (Algebra.linearMap R K))`
(never assuming all-degree integrality of `f` or `T`). -/
theorem jetFrameLattice_eq_integralJetSpace_of_truncUnit {X R K : Type*} [Fintype X]
    [DecidableEq X] [CommRing R] [CommRing K] [Algebra R K] (d : ℕ)
    {f : MvPowerSeries X K} {T : X → MvPowerSeries X K}
    (hT0 : ∀ i, MvPowerSeries.constantCoeff (T i) = 0)
    {f_int : MvPowerSeries X R} (hf_unit : IsUnit (MvPowerSeries.constantCoeff f_int))
    (hf_eq : ∀ α : X →₀ ℕ, α.degree ≤ d →
      MvPowerSeries.coeff α f = algebraMap R K (MvPowerSeries.coeff α f_int))
    {T_int : X → MvPowerSeries X R} (hTint0 : ∀ i, MvPowerSeries.constantCoeff (T_int i) = 0)
    (hT_eq : ∀ i (α : X →₀ ℕ), α.degree ≤ d →
      MvPowerSeries.coeff α (T i) = algebraMap R K (MvPowerSeries.coeff α (T_int i)))
    (hJ_unit : IsUnit (Matrix.of fun i j : X ↦
      MvPowerSeries.coeff (Finsupp.single j 1) (T_int i)).det) :
    jetFrameLattice (R := R) d f hT0 =
      Submodule.pi Set.univ
        (fun _ : JetIdx X d ↦ LinearMap.range (Algebra.linearMap R K)) := by
  classical
  apply le_antisymm
  · let T_K : X → MvPowerSeries X K := fun i ↦ MvPowerSeries.map (algebraMap R K) (T_int i)
    have hTK0 : ∀ i, MvPowerSeries.constantCoeff (T_K i) = 0 := fun i ↦ by simp [T_K, hTint0 i]
    have hTint : MvPowerSeries.HasSubst T_int := MvPowerSeries.hasSubst_of_constantCoeff_zero hTint0
    have h_lat_eq :
        jetFrameLattice (R := R) d f hT0 =
          jetFrameLattice (R := R) d (MvPowerSeries.map (algebraMap R K) f_int) hTK0 :=
      jetFrameLattice_eq_of_coeff_le_eq (R := R) d
        (fun α hα ↦ by rw [hf_eq α hα, MvPowerSeries.coeff_map])
        hT0 hTK0 (fun i α hα ↦ by simp [T_K, hT_eq i α hα])
    rw [h_lat_eq]
    rintro v ⟨h, rfl⟩ α _
    change ∃ r : R, algebraMap R K r =
      MvPowerSeries.coeff α.1 (MvPowerSeries.map (algebraMap R K) f_int *
        (MvPowerSeries.map (algebraMap R K) h).subst T_K)
    refine ⟨MvPowerSeries.coeff α.1 (f_int * h.subst T_int), ?_⟩
    rw [← MvPowerSeries.coeff_map, map_mul, MvPowerSeries.map_subst hTint h]
  · intro v hv
    choose r hr using fun α : JetIdx X d ↦ hv α (Set.mem_univ α)
    let G : MvPowerSeries X R := fun α ↦ if hα : α.degree ≤ d then r ⟨α, hα⟩ else 0
    have hG_eq : jetTrunc d (MvPowerSeries.map (algebraMap R K) G) = v := by
      ext α
      change MvPowerSeries.coeff α.1 (MvPowerSeries.map (algebraMap R K) G) = v α
      rw [MvPowerSeries.coeff_map]
      change algebraMap R K (G α.1) = v α
      simp only [G, α.2, ↓reduceDIte]
      exact hr α
    rw [← hG_eq]
    exact jetTrunc_integral_mem_jetFrameLattice_of_truncUnit d hT0 hf_unit hf_eq hTint0 hT_eq
      hJ_unit G

/-- Diagonal rescaling automorphism `R_u : ∑ c_α Z^α ↦ ∑ (∏ x, u x ^ α x) c_α Z^α` on
`JetSpace X d K` (`upper-lower-profile-bridge.md` §4). -/
def jetRescaleMap {X K : Type*} [CommRing K] (d : ℕ) (u : X → K) :
    JetSpace X d K →ₗ[K] JetSpace X d K where
  toFun v α := (α.1.prod fun x k ↦ u x ^ k) * v α
  map_add' _ _ := by ext α; simp [mul_add]
  map_smul' _ _ := by ext α; simp [mul_left_comm]

lemma jetRescaleMap_jetTrunc {X K : Type*} [CommRing K] (d : ℕ) (u : X → K)
    (F : MvPowerSeries X K) :
    jetRescaleMap d u (jetTrunc d F) = jetTrunc d (F.rescale u) := by
  ext α
  simp [jetRescaleMap, jetTrunc, MvPowerSeries.coeff_rescale]

/-- **Diagonal `R`-unit invariance of the truncated jet frame lattice
(`upper-lower-profile-bridge.md` §§3–4):** under the degree-`≤ d` truncated unit hypotheses,
`jetFrameLattice (R := R) d f hT0` is preserved identically by every diagonal `R`-unit rescaling
`jetRescaleMap d (fun x ↦ algebraMap R K (u x : R))`. -/
theorem map_jetRescaleMap_jetFrameLattice_eq_of_truncUnit {X R K : Type*} [Fintype X]
    [DecidableEq X] [CommRing R] [CommRing K] [Algebra R K] (d : ℕ)
    {f : MvPowerSeries X K} {T : X → MvPowerSeries X K}
    (hT0 : ∀ i, MvPowerSeries.constantCoeff (T i) = 0)
    {f_int : MvPowerSeries X R} (hf_unit : IsUnit (MvPowerSeries.constantCoeff f_int))
    (hf_eq : ∀ α : X →₀ ℕ, α.degree ≤ d →
      MvPowerSeries.coeff α f = algebraMap R K (MvPowerSeries.coeff α f_int))
    {T_int : X → MvPowerSeries X R} (hTint0 : ∀ i, MvPowerSeries.constantCoeff (T_int i) = 0)
    (hT_eq : ∀ i (α : X →₀ ℕ), α.degree ≤ d →
      MvPowerSeries.coeff α (T i) = algebraMap R K (MvPowerSeries.coeff α (T_int i)))
    (hJ_unit : IsUnit (Matrix.of fun i j : X ↦
      MvPowerSeries.coeff (Finsupp.single j 1) (T_int i)).det)
    (u : X → Rˣ) :
    Submodule.map
        ((jetRescaleMap d (fun x ↦ algebraMap R K (u x : R))).restrictScalars R)
        (jetFrameLattice (R := R) d f hT0) =
      jetFrameLattice (R := R) d f hT0 := by
  rw [jetFrameLattice_eq_integralJetSpace_of_truncUnit d hT0 hf_unit hf_eq hTint0 hT_eq hJ_unit]
  ext v
  simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, Submodule.mem_pi, Set.mem_univ,
    forall_true_left, LinearMap.mem_range, Algebra.linearMap_apply]
  constructor
  · rintro ⟨w, hw, rfl⟩ α
    obtain ⟨r, hr⟩ := hw α
    refine ⟨(α.1.prod fun x k ↦ (u x : R) ^ k) * r, ?_⟩
    simp only [jetRescaleMap, LinearMap.coe_mk, AddHom.coe_mk, map_mul, hr]
    congr 1
    simp [Finsupp.prod, map_prod, map_pow]
  · intro hv
    refine ⟨jetRescaleMap d (fun x ↦ algebraMap R K ((u x)⁻¹ : Rˣ).val) v, ?_, ?_⟩
    · intro α
      obtain ⟨r, hr⟩ := hv α
      refine ⟨(α.1.prod fun x k ↦ ((u x)⁻¹ : Rˣ).val ^ k) * r, ?_⟩
      simp only [jetRescaleMap, LinearMap.coe_mk, AddHom.coe_mk, map_mul, hr]
      congr 1
      simp [Finsupp.prod, map_prod, map_pow]
    · ext α
      simp only [jetRescaleMap, LinearMap.coe_mk, AddHom.coe_mk, ← mul_assoc]
      have h_one :
          (α.1.prod fun x k ↦ algebraMap R K (u x : R) ^ k) *
            (α.1.prod fun x k ↦ algebraMap R K ((u x)⁻¹ : Rˣ).val ^ k) = 1 := by
        rw [← Finsupp.prod_mul]
        refine Finset.prod_eq_one fun x _ ↦ ?_
        dsimp only
        rw [← mul_pow, ← map_mul, Units.mul_inv, map_one, one_pow]
      rw [h_one, one_mul]

end SmallDegreeFactorials
/-! ## §5. Physical indicator projectors & multi-cell factorization (`physical-indicator-projectors.md` §§1–4) -/

section PhysicalIndicatorProjectors

open NumberField Matrix Ideal Space stdLattice Heisenberg

/-- **Original indicator partition of unity (`physical-indicator-projectors.md` §1 eq. (2)):**
the sum of the original Weil residue indicators `modDatum V V' 𝔪 (Pi.single t 1) Fock.vacVector`
over all `t : Matrix n' n 𝔪.ResidueRing` equals the vacuum `Space.vacElem (V.hom V')` with
coefficient `1` (exact equality of vectors, not merely spans or lines). -/
theorem sum_modDatum_vacVector_eq_vacElem {n n' E : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {s' : n' → ℤˣ} (V : Space E n s) (V' : Space E n' s') (𝔪 : Modulus E) :
    ∑ t : Matrix n' n 𝔪.ResidueRing,
        modDatum V V' 𝔪 (Pi.single t 1) Fock.vacVector =
      (V.hom V').vacElem := by
  have h_one : (∑ t : Matrix n' n 𝔪.ResidueRing,
      modDatum V V' 𝔪 (Pi.single t 1) Fock.vacVector) =
      modDatum V V' 𝔪 (fun _ ↦ 1) Fock.vacVector := by
    rw [modDatum_eq_sum]
    simp
  have h_lift : 𝔪.liftFn ((fun _ : Matrix n' n 𝔪.ResidueRing ↦ (1 : ℂ)) ∘ vecToMatrix) =
      boxIndicator (n' × n) 𝔪.places := by
    classical
    ext x
    simp only [Modulus.liftFn_apply, Function.comp_apply, boxIndicator_apply, mem_integralBox,
      dite_eq_ite]
  rw [h_one, modDatum_vacVector, h_lift,
    (V.hom V').schrodingerOp_boxIndicator 𝔪.isConjDisjoint_places, projOn_vacElem]

/-- **Original indicator theta-function partition (`physical-indicator-projectors.md` §1 eq. (2)):**
summing the complex theta functions `entireTheta` of the original residue indicators equals
`entireTheta (V.hom V').vacElem` with coefficient `1`. -/
theorem sum_entireTheta_modDatum_vacVector {n n' E : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {s' : n' → ℤˣ} (V : Space E n s) (V' : Space E n' s') (𝔪 : Modulus E) :
    ∑ t : Matrix n' n 𝔪.ResidueRing,
        entireTheta (modDatum V V' 𝔪 (Pi.single t 1) Fock.vacVector) =
      entireTheta (V.hom V').vacElem := by
  have h := congrArg (V.hom V').entireThetaHom (sum_modDatum_vacVector_eq_vacElem V V' 𝔪)
  simpa only [map_sum, Space.entireThetaHom_apply] using h

/-- An off-support integral finite Heisenberg operator `finHeisenbergOp r` (`r ∈ stdLattice`,
`idem S.conjClosure • r = 0`) fixes every `schrodingerOp S Ψ vacElem`. -/
private lemma finHeisenbergOp_schrodingerOp_vacElem_of_disjoint {n E : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] {s : n → ℤˣ} (W : Space E n s)
    {S : Set (FinPlace E)} (hS : S.IsConjDisjoint) {Ψ : (n → 𝔸f E) → ℂ}
    [hΨ : IsSchwartzBruhat S Ψ] {r : n → 𝔸f E} (hr : r ∈ stdLattice E n)
    (hr_supp : idem S.conjClosure • r = 0) :
    W.finHeisenbergOp r (W.schrodingerOp S Ψ W.vacElem) = W.schrodingerOp S Ψ W.vacElem := by
  obtain ⟨c, rfl⟩ := mem_range_schrodingerCombination hS hΨ
  rw [W.schrodingerOp_schrodingerCombination hS]
  have h_comm (y : n → 𝔸f E) :
      W.finHeisenbergOp r (W.ϱ (finVec (idem S.conjClosure • y)) W.vacElem) =
        W.ϱ (finVec (idem S.conjClosure • y)) W.vacElem := by
    have hdot1 : star (idem S.conjClosure • y) ⬝ᵥ r = 0 := by
      have h1 : star (idem S.conjClosure • y) ⬝ᵥ r =
          star y ⬝ᵥ (idem S.conjClosure • r) := by
        rw [star_smul, star_idem_conjClosure, smul_dotProduct, dotProduct_smul]
      rw [h1, hr_supp, dotProduct_zero]
    have hdot2 : star r ⬝ᵥ (idem S.conjClosure • y) = 0 := by
      have h1 : star (star r ⬝ᵥ (idem S.conjClosure • y)) = 0 := by
        rw [Matrix.star_dotProduct, star_star, hdot1]
      exact star_eq_zero.1 h1
    have h_swap :
        W.ϱ (finVec r) (W.ϱ (finVec (idem S.conjClosure • y)) W.vacElem) =
          W.ϱ (finVec (idem S.conjClosure • y)) (W.ϱ (finVec r) W.vacElem) := by
      rw [W.rho_finVec_rho_finVec, W.rho_finVec_rho_finVec, hdot1, hdot2, add_comm]
    calc W.finHeisenbergOp r (W.ϱ (finVec (idem S.conjClosure • y)) W.vacElem)
        = semichar r • W.ϱ (finVec r) (W.ϱ (finVec (idem S.conjClosure • y)) W.vacElem) := rfl
      _ = semichar r • W.ϱ (finVec (idem S.conjClosure • y)) (W.ϱ (finVec r) W.vacElem) := by
            rw [h_swap]
      _ = W.ϱ (finVec (idem S.conjClosure • y)) (W.finHeisenbergOp r W.vacElem) := by
            rw [← map_smul]; rfl
      _ = W.ϱ (finVec (idem S.conjClosure • y)) W.vacElem := by
            rw [finHeisenbergOp_vacElem hr]
  simp only [heisenbergCombination, Finsupp.lift_apply, Finsupp.sum, _root_.sum_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply, projOn_vacElem, map_sum,
    map_smul, h_comm]

/-- Off-support unsigned finite translation `ϱ (finVec r)` (`r ∈ stdLattice`,
`idem S.conjClosure • r = 0`) acts on `schrodingerOp S Ψ vacElem` by `(semichar r)⁻¹`. -/
private lemma rho_finVec_schrodingerOp_vacElem_of_disjoint {n E : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] {s : n → ℤˣ} (W : Space E n s)
    {S : Set (FinPlace E)} (hS : S.IsConjDisjoint) {Ψ : (n → 𝔸f E) → ℂ}
    [hΨ : IsSchwartzBruhat S Ψ] {r : n → 𝔸f E} (hr : r ∈ stdLattice E n)
    (hr_supp : idem S.conjClosure • r = 0) :
    W.ϱ (finVec r) (W.schrodingerOp S Ψ W.vacElem) =
      (semichar r)⁻¹ • W.schrodingerOp S Ψ W.vacElem := by
  have hfix := finHeisenbergOp_schrodingerOp_vacElem_of_disjoint W hS (Ψ := Ψ) hr hr_supp
  change semichar r • W.ϱ (finVec r) (W.schrodingerOp S Ψ W.vacElem) = _ at hfix
  have h_inv := congrArg ((semichar r)⁻¹ • ·) hfix
  simpa [smul_smul, inv_mul_cancel₀ (semichar_ne_zero r)] using h_inv

/-- **Original indicator automorphy (`physical-indicator-projectors.md` §1):**
for `𝔪.ideal = Ideal.span {β}` (`β : 𝓞 E`) and any `v ∈ stdLattice E (n' × n)`, the full
`finHeisenbergOp (β • v)` fixes `modDatum V V' 𝔪 Ψ Fock.vacVector` for every `Ψ` (in particular
every original residue indicator `Pi.single t 1`). -/
theorem finHeisenbergOp_modDatum_vacVector_eq_self {n n' E : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {s' : n' → ℤˣ} (V : Space E n s) (V' : Space E n' s') {𝔪 : Modulus E}
    {β : 𝓞 E} (h𝔪 : 𝔪.ideal = Ideal.span {β})
    {v : n' × n → 𝔸f E} (hv : v ∈ stdLattice E (n' × n))
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) :
    (V.hom V').finHeisenbergOp (algebraMap (𝓞 E) (𝔸f E) β • v)
        (modDatum V V' 𝔪 Ψ Fock.vacVector) =
      modDatum V V' 𝔪 Ψ Fock.vacVector := by
  classical
  let W := V.hom V'
  let S := 𝔪.places
  have hS : S.IsConjDisjoint := 𝔪.isConjDisjoint_places
  let y : n' × n → 𝔸f E := algebraMap (𝓞 E) (𝔸f E) β • v
  have hy_lat : y ∈ stdLattice E (n' × n) :=
    smul_mem_stdLattice (algebraMap_mem_Ô.2 β.2) hv
  let yS : n' × n → 𝔸f E := idem S.conjClosure • y
  let r : n' × n → 𝔸f E := (1 - idem S.conjClosure) • y
  have hy_split : y = yS + r := by
    funext q
    change y q = idem S.conjClosure * y q + (1 - idem S.conjClosure) * y q
    rw [sub_mul, one_mul, add_sub_cancel]
  have hyS_lat : yS ∈ stdLattice E (n' × n) := smul_mem_stdLattice (idem_mem_Ô _) hy_lat
  have hr_lat : r ∈ stdLattice E (n' × n) :=
    smul_mem_stdLattice (sub_mem (one_mem _) (idem_mem_Ô _)) hy_lat
  have hr_supp : idem S.conjClosure • r = 0 := by
    funext q
    change idem S.conjClosure * ((1 - idem S.conjClosure) * y q) = 0
    rw [← mul_assoc, mul_sub, mul_one, idem_mul_self, sub_self, zero_mul]
  have hyS_mem : ∀ q, idem S * y q ∈ Ô E := fun q ↦ mul_mem (idem_mem_Ô S) (hy_lat q)
  have hy_red (q : n' × n) : 𝔪.reduction ⟨idem S * y q, hyS_mem q⟩ = 0 := by
    rw [Modulus.reduction_eq_zero_iff, h𝔪, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton]
    refine ⟨⟨idem S * v q, mul_mem (idem_mem_Ô S) (hv q)⟩, Subtype.ext ?_⟩
    change idem S * (algebraMap (𝓞 E) (𝔸f E) β * v q) =
      algebraMap (𝓞 E) (𝔸f E) β * (idem S * v q)
    exact mul_left_comm _ _ _
  have h_act : semichar yS • schrodingerAct S y (𝔪.liftFn (Ψ ∘ vecToMatrix)) =
      𝔪.liftFn (Ψ ∘ vecToMatrix) := by
    have h_idem : star (idem S.conjClosure) * idem S = idem S := by
      simp [idem_conjClosure_eq_add_star hS, mul_add, idem_mul_self, mul_comm _ (idem S),
        idem_mul_star hS]
    have hyS_lat' : idem S • y ∈ stdLattice E (n' × n) := fun q ↦ hyS_mem q
    have h_phase (x : n' × n → 𝔸f E) (hx : ∀ q, idem S * x q ∈ Ô E) :
        selfDualAddChar E (star y ⬝ᵥ idem S • (x + (traceOneAdele : 𝔸f E) • y)) = 1 := by
      have h_vec : idem S • (x + (traceOneAdele : 𝔸f E) • y) ∈ stdLattice E (n' × n) := by
        rw [smul_add, smul_comm]
        exact add_mem hx (smul_mem_stdLattice traceOneAdele_mem hyS_lat')
      have h_int : star yS ⬝ᵥ idem S • (x + (traceOneAdele : 𝔸f E) • y) ∈ Ô E :=
        star_dotProduct_mem h_vec hyS_lat
      rw [star_smul, smul_dotProduct, ← dotProduct_smul, smul_smul, h_idem] at h_int
      exact selfDualAddChar_eq_one_of_mem h_int
    rw [semichar_smul_schrodingerAct hS]
    ext x
    have h_box : (∀ q, idem S * (x + y) q ∈ Ô E) ↔ ∀ q, idem S * x q ∈ Ô E := by
      refine forall_congr' fun q ↦ ?_
      simp only [Pi.add_apply, mul_add]
      exact add_mem_cancel_right (hyS_mem q)
    by_cases hx : ∀ q, idem S * x q ∈ Ô E
    · have hxy : ∀ q, idem S * (x + y) q ∈ Ô E := h_box.2 hx
      have hred_eq : (fun q ↦ 𝔪.reduction ⟨idem S * (x + y) q, hxy q⟩) =
          fun q ↦ 𝔪.reduction ⟨idem S * x q, hx q⟩ := by
        funext q
        have hsum : (⟨idem S * (x + y) q, hxy q⟩ : Ô E) =
            ⟨idem S * x q, hx q⟩ + ⟨idem S * y q, hyS_mem q⟩ := by
          ext; simp [mul_add]
        rw [hsum, map_add, hy_red q, add_zero]
      have hx' : ∀ q, idem 𝔪.places * x q ∈ Ô E := hx
      have hxy' : ∀ q, idem 𝔪.places * (x + y) q ∈ Ô E := hxy
      rw [Modulus.liftFn_apply, Modulus.liftFn_apply, dite_eq_left hxy', dite_eq_left hx',
        h_phase x hx, one_mul]
      exact congrArg (Ψ ∘ vecToMatrix) hred_eq
    · have hxy : ¬ ∀ q, idem S * (x + y) q ∈ Ô E := fun h ↦ hx (h_box.1 h)
      have hx' : ¬ ∀ q, idem 𝔪.places * x q ∈ Ô E := hx
      have hxy' : ¬ ∀ q, idem 𝔪.places * (x + y) q ∈ Ô E := hxy
      rw [Modulus.liftFn_apply, Modulus.liftFn_apply, dite_eq_right hxy', dite_eq_right hx',
        mul_zero]
  have : IsSchwartzBruhat S (𝔪.liftFn (Ψ ∘ vecToMatrix)) :=
    𝔪.isSchwartzBruhat_liftFn (Ψ ∘ vecToMatrix)
  rw [modDatum_vacVector]
  change W.finHeisenbergOp y (W.schrodingerOp S (𝔪.liftFn (Ψ ∘ vecToMatrix)) W.vacElem) = _
  rw [hy_split, W.finHeisenbergOp_add hyS_lat hr_lat,
    finHeisenbergOp_schrodingerOp_vacElem_of_disjoint W hS hr_lat hr_supp]
  change semichar yS • W.ϱ (finVec yS) (W.schrodingerOp S (𝔪.liftFn (Ψ ∘ vecToMatrix)) W.vacElem) = _
  rw [W.rho_schrodingerOp hS y W.vacElem, ← _root_.smul_apply, ← LinearMap.map_smul, h_act]

/-- **Original indicator automorphy on theta functions (`physical-indicator-projectors.md` §1):**
for a standard hom space `V.hom V'` (`[V.IsStd]`, `[V'.IsStd]`), `𝔪.ideal = Ideal.span {β}`, and
every lattice vector `γ ∈ idealLattice E (n' × n)`, `entireTheta (modDatum V V' 𝔪 Ψ vacVector)` is
fixed by `signedShift (-(β • γ))` (so its pullback by `β` is a genuine section of `L^M`). -/
theorem signedShift_entireTheta_modDatum_eq_self {n n' E : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {s' : n' → ℤˣ} (V : Space E n s) (V' : Space E n' s')
    [(V.hom V').IsStd] {𝔪 : Modulus E} {β : 𝓞 E} (h𝔪 : 𝔪.ideal = Ideal.span {β})
    {γ : n' × n → E} (hγ : γ ∈ idealLattice E (n' × n))
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) :
    signedShift (-(algebraMap (𝓞 E) E β • γ))
        (entireTheta (modDatum V V' 𝔪 Ψ Fock.vacVector)) =
      entireTheta (modDatum V V' 𝔪 Ψ Fock.vacVector) := by
  have hfin : finiteImage (algebraMap (𝓞 E) E β • γ) =
      algebraMap (𝓞 E) (𝔸f E) β • finiteImage γ := by
    funext q
    change finiteImage (algebraMap (𝓞 E) E β • γ) q =
      algebraMap (𝓞 E) (𝔸f E) β * finiteImage γ q
    rw [finiteImage_smul_apply (E := E) (γ := γ) (algebraMap (𝓞 E) E β) q]
    rfl
  rw [← (V.hom V').entireTheta_finHeisenbergOp, hfin,
    finHeisenbergOp_modDatum_vacVector_eq_self V V' h𝔪 (mem_idealLattice.1 hγ) Ψ]

/-- **Exact finite Heisenberg eigenvalue of each original residue indicator**
(`physical-indicator-projectors.md` §2 eqs. (3)–(5)):
let `𝔪.ideal = Ideal.span {β}` (`β : 𝓞 E`, `β ≠ 0`), let `h : n' × n → E` be a rational period
representative of `A[star β]` (`star β • h ∈ idealLattice E (n' × n)`), put
`z_h := finiteImage (β • h)` and `r_h := (1 - idem 𝔪.places.conjClosure) • z_h`, and let
`x_t : n' × n → Ô E` be ANY integral lift of `t : Matrix n' n 𝔪.ResidueRing`
(`∀ q, 𝔪.reduction (x_t q) = vecToMatrix (fun q ↦ ...)`, i.e., `𝔪.reduction (x_t q) = matrixToVec t q`).
Then:
1. `r_h ∈ stdLattice E (n' × n)`;
2. `(V.hom V').ϱ (finVec z_h)` acts on `modDatum V V' 𝔪 (Pi.single t 1) Fock.vacVector` by the
   EXACT scalar `(semichar r_h)⁻¹ * selfDualAddChar E (half * star z_h ⬝ᵥ idem 𝔪.places • (2 • (Subtype.val ∘ x_t) + z_h))`
   (retaining every finite phase and off-half semicharacter, independent of the lift `x_t`);
3. on a standard hom space, `ratShift (-(β • h))` acts on `entireTheta` of that original indicator
   by the exact same scalar (giving `D_h^Y I_t = λ_t(h) • I_t` upon multiplying by the deck sign
   `χ(star β • h)⁻¹`). -/
theorem rho_finVec_modDatum_vacVector_eq_smul {n n' E : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {s' : n' → ℤˣ} (V : Space E n s) (V' : Space E n' s') {𝔪 : Modulus E}
    {β : 𝓞 E} (h𝔪 : 𝔪.ideal = Ideal.span {β}) (hβ_ne : β ≠ 0)
    {h : n' × n → E} (hh : algebraMap (𝓞 E) E (star β) • h ∈ idealLattice E (n' × n))
    (t : Matrix n' n 𝔪.ResidueRing) (x_t : n' × n → Ô E)
    (hx_t : ∀ q : n' × n, 𝔪.reduction (x_t q) = matrixToVec t q) :
    let z_h : n' × n → 𝔸f E := finiteImage (algebraMap (𝓞 E) E β • h)
    let r_h : n' × n → 𝔸f E := (1 - idem 𝔪.places.conjClosure) • z_h
    r_h ∈ stdLattice E (n' × n) ∧
    (V.hom V').ϱ (finVec z_h) (modDatum V V' 𝔪 (Pi.single t 1) Fock.vacVector) =
      ((semichar r_h)⁻¹ *
          selfDualAddChar E (half * star z_h ⬝ᵥ
            idem 𝔪.places • ((Subtype.val ∘ x_t) + ((Subtype.val ∘ x_t) + z_h)))) •
        modDatum V V' 𝔪 (Pi.single t 1) Fock.vacVector := by
  classical
  intro z_h r_h
  let W := V.hom V'
  let S := 𝔪.places
  have hS : S.IsConjDisjoint := 𝔪.isConjDisjoint_places
  let u : n' × n → 𝔸f E := finiteImage (algebraMap (𝓞 E) E (star β) • h)
  have hu_lat : u ∈ stdLattice E (n' × n) := mem_idealLattice.1 hh
  have hβ_E : (algebraMap (𝓞 E) E β) ≠ 0 := by
    intro h0; exact hβ_ne (Subtype.ext h0)
  have hstarβ_E : (algebraMap (𝓞 E) E (star β)) ≠ 0 := by
    intro h0
    have hs : star β = 0 := Subtype.ext h0
    exact hβ_ne (by simpa using congrArg star hs)
  have hz_rel (q : n' × n) :
      algebraMap (𝓞 E) (𝔸f E) (star β) * z_h q = algebraMap (𝓞 E) (𝔸f E) β * u q := by
    have h1 : z_h q = algebraMap E (𝔸f E) (algebraMap (𝓞 E) E β) * finiteImage h q :=
      finiteImage_smul_apply (E := E) (γ := h) _ q
    have h2 : u q = algebraMap E (𝔸f E) (algebraMap (𝓞 E) E (star β)) * finiteImage h q :=
      finiteImage_smul_apply (E := E) (γ := h) _ q
    have h3 : algebraMap (𝓞 E) (𝔸f E) β = algebraMap E (𝔸f E) (algebraMap (𝓞 E) E β) := rfl
    have h4 : algebraMap (𝓞 E) (𝔸f E) (star β) =
        algebraMap E (𝔸f E) (algebraMap (𝓞 E) E (star β)) := rfl
    rw [h1, h2, h3, h4]
    exact mul_left_comm _ _ _
  -- At every place `w ∉ star '' S`, `star β ∉ w.asIdeal` so `v_w(star β) = 1`.
  have hv_starβ_eq_one {w : FinPlace E} (hw : star w ∉ S) :
      Valued.v (evalAt w (algebraMap (𝓞 E) (𝔸f E) (star β))) = 1 := by
    have hnotmem : star β ∉ w.asIdeal := by
      intro hmem
      apply hw
      change 𝔪.ideal ≤ (star w).asIdeal
      rw [h𝔪, Ideal.span_singleton_le_iff_mem]
      exact mem_star_place.2 (by simpa using hmem)
    have hval := w.intValuation_eq_one_iff.2 hnotmem
    have hcoe : Valued.v (evalAt w (algebraMap (𝓞 E) (𝔸f E) (star β))) =
        w.intValuation (star β) := by
      have h1 : Valued.v (evalAt w (algebraMap (𝓞 E) (𝔸f E) (star β))) =
          w.valuation E ((star β : 𝓞 E) : E) :=
        IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w
          ((star β : 𝓞 E) : E)
      rw [h1, w.valuation_of_algebraMap]
    rw [hcoe, hval]
  -- At every `w` with `star w ∉ S`, `v_w(z_h q) ≤ v_w(β) * v_w(u q) ≤ 1`.
  have hz_loc_le (q : n' × n) {w : FinPlace E} (hw : star w ∉ S) :
      Valued.v (evalAt w (z_h q)) ≤ Valued.v (evalAt w (algebraMap (𝓞 E) (𝔸f E) β)) := by
    have hmul := congrArg (fun a : 𝔸f E ↦ Valued.v (evalAt w a)) (hz_rel q)
    simp only [map_mul] at hmul
    rw [hv_starβ_eq_one hw, one_mul] at hmul
    rw [hmul]
    have hu_le : Valued.v (evalAt w (u q)) ≤ 1 := (mem_Ô.1 (hu_lat q)) w
    exact mul_le_of_le_one_right' hu_le
  -- 1. `r_h ∈ stdLattice E (n' × n)`.
  have hr_lat : r_h ∈ stdLattice E (n' × n) := by
    intro q
    rw [mem_Ô]
    intro w
    change Valued.v (evalAt w ((1 - idem S.conjClosure) * z_h q)) ≤ 1
    rw [map_mul, map_sub, map_one, evalAt_apply, idem_apply]
    by_cases hw : w ∈ S.conjClosure
    · simp [hw]
    · simp only [hw, ↓reduceIte, sub_zero, one_mul]
      have hsw : star w ∉ S := fun h ↦ hw (Or.inr (by simpa using h))
      have hβ_le : Valued.v (evalAt w (algebraMap (𝓞 E) (𝔸f E) β)) ≤ 1 :=
        (mem_Ô.1 (algebraMap_mem_Ô.2 β.2)) w
      exact (hz_loc_le q hsw).trans hβ_le
  -- 2. `idem S * z_h q ∈ Ô E` and reduces to `0 mod 𝔪`.
  have hzS_mem (q : n' × n) : idem S * z_h q ∈ Ô E := by
    rw [mem_Ô]
    intro w
    change Valued.v (evalAt w (idem S * z_h q)) ≤ 1
    rw [map_mul, evalAt_apply, idem_apply]
    by_cases hw : w ∈ S
    · simp only [hw, ↓reduceIte, one_mul]
      have hsw : star w ∉ S := 𝔪.not_le_star w hw
      have hβ_le : Valued.v (evalAt w (algebraMap (𝓞 E) (𝔸f E) β)) ≤ 1 :=
        (mem_Ô.1 (algebraMap_mem_Ô.2 β.2)) w
      exact (hz_loc_le q hsw).trans hβ_le
    · simp [hw]
  have hzS_red (q : n' × n) : 𝔪.reduction ⟨idem S * z_h q, hzS_mem q⟩ = 0 := by
    rw [Modulus.reduction_eq_zero_iff, h𝔪, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton]
    have hdiv_mem : (algebraMap E (𝔸f E) (algebraMap (𝓞 E) E β)⁻¹) * (idem S * z_h q) ∈ Ô E := by
      rw [mem_Ô]
      intro w
      change Valued.v (evalAt w ((algebraMap E (𝔸f E) (algebraMap (𝓞 E) E β)⁻¹) *
        (idem S * z_h q))) ≤ 1
      rw [map_mul, map_mul, map_mul, map_mul]
      have h_id_w : evalAt w (idem S) = if w ∈ S then 1 else 0 := rfl
      rw [h_id_w]
      by_cases hw : w ∈ S
      · simp only [hw, ↓reduceIte, map_one, one_mul]
        have hsw : star w ∉ S := 𝔪.not_le_star w hw
        have hinv : evalAt w (algebraMap E (𝔸f E) (algebraMap (𝓞 E) E β)⁻¹) =
            (evalAt w (algebraMap (𝓞 E) (𝔸f E) β))⁻¹ := by
          change algebraMap E (w.adicCompletion E) ((algebraMap (𝓞 E) E β)⁻¹) =
            (algebraMap E (w.adicCompletion E) (algebraMap (𝓞 E) E β))⁻¹
          exact map_inv₀ (algebraMap E (w.adicCompletion E)) (algebraMap (𝓞 E) E β)
        rw [hinv, map_inv₀]
        exact inv_mul_le_one_of_le₀ (hz_loc_le q hsw) zero_le
      · simp [hw]
    refine ⟨⟨_, hdiv_mem⟩, Subtype.ext ?_⟩
    change idem S * z_h q =
      algebraMap (𝓞 E) (𝔸f E) β *
        ((algebraMap E (𝔸f E) (algebraMap (𝓞 E) E β)⁻¹) * (idem S * z_h q))
    rw [← mul_assoc]
    have hmul1 : algebraMap (𝓞 E) (𝔸f E) β *
        algebraMap E (𝔸f E) (algebraMap (𝓞 E) E β)⁻¹ = 1 := by
      change algebraMap E (𝔸f E) (algebraMap (𝓞 E) E β) *
        algebraMap E (𝔸f E) (algebraMap (𝓞 E) E β)⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hβ_E, map_one]
    rw [hmul1, one_mul]
  -- 3. `star (z_h q) * a ∈ Ô E` whenever `a ∈ Ô E` has `𝔪.reduction a = 0`.
  have hstarz_mul_ker (q : n' × n) (a : Ô E) (ha : 𝔪.reduction a = 0) :
      star (z_h q) * (a : 𝔸f E) ∈ Ô E := by
    rw [Modulus.reduction_eq_zero_iff, h𝔪, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton] at ha
    obtain ⟨c, hc⟩ := ha
    have h_a_eq : (a : 𝔸f E) = algebraMap (𝓞 E) (𝔸f E) β * (c : 𝔸f E) := by
      have h1 := congrArg Subtype.val hc
      simpa [IsScalarTower.algebraMap_apply (𝓞 E) E (𝔸f E)] using h1
    have h_star_rel : star (z_h q) * algebraMap (𝓞 E) (𝔸f E) β =
        algebraMap (𝓞 E) (𝔸f E) (star β) * star (u q) := by
      have h1 : z_h q = algebraMap (𝓞 E) (𝔸f E) β * finiteImage h q :=
        finiteImage_smul_apply (E := E) (γ := h) (algebraMap (𝓞 E) E β) q
      have h2 : u q = algebraMap (𝓞 E) (𝔸f E) (star β) * finiteImage h q :=
        finiteImage_smul_apply (E := E) (γ := h) (algebraMap (𝓞 E) E (star β)) q
      have hs1 : star (algebraMap (𝓞 E) (𝔸f E) β) = algebraMap (𝓞 E) (𝔸f E) (star β) := by
        change star (algebraMap E (𝔸f E) (β : E)) = algebraMap E (𝔸f E) ((star β : 𝓞 E) : E)
        rw [star_algebraMap_finAdele, coe_star_ringOfIntegers]
      have hs2 : star (algebraMap (𝓞 E) (𝔸f E) (star β)) = algebraMap (𝓞 E) (𝔸f E) β := by
        rw [← hs1, star_star]
      rw [h1, h2, star_mul', star_mul', hs1, hs2, mul_assoc, mul_comm (star (finiteImage h q))]
    rw [h_a_eq, ← mul_assoc, h_star_rel]
    exact mul_mem (mul_mem (algebraMap_mem_Ô.2 (star β).2) (star_mem_Ô (hu_lat q))) c.2
  -- 4. Compute `schrodingerAct S z_h` on the original indicator `liftFn (Pi.single t 1 ∘ vecToMatrix)`.
  let Ψ_t : (n' × n → 𝔸f E) → ℂ := 𝔪.liftFn (Pi.single t 1 ∘ vecToMatrix)
  have h_act : schrodingerAct S z_h Ψ_t =
      selfDualAddChar E (half * star z_h ⬝ᵥ
          idem S • ((Subtype.val ∘ x_t) + ((Subtype.val ∘ x_t) + z_h))) • Ψ_t := by
    ext x
    rw [schrodingerAct_apply, Pi.smul_apply, smul_eq_mul]
    have h_box : (∀ q, idem S * (x + z_h) q ∈ Ô E) ↔ ∀ q, idem S * x q ∈ Ô E := by
      refine forall_congr' fun q ↦ ?_
      simp only [Pi.add_apply, mul_add]
      exact add_mem_cancel_right (hzS_mem q)
    by_cases hx : ∀ q, idem S * x q ∈ Ô E
    · have hxz : ∀ q, idem S * (x + z_h) q ∈ Ô E := h_box.2 hx
      have hred_eq : (fun q ↦ 𝔪.reduction ⟨idem S * (x + z_h) q, hxz q⟩) =
          fun q ↦ 𝔪.reduction ⟨idem S * x q, hx q⟩ := by
        funext q
        have hsum : (⟨idem S * (x + z_h) q, hxz q⟩ : Ô E) =
            ⟨idem S * x q, hx q⟩ + ⟨idem S * z_h q, hzS_mem q⟩ := by
          ext; simp [mul_add]
        rw [hsum, map_add, hzS_red q, add_zero]
      have hx' : ∀ q, idem 𝔪.places * x q ∈ Ô E := hx
      have hxz' : ∀ q, idem 𝔪.places * (x + z_h) q ∈ Ô E := hxz
      by_cases ht : vecToMatrix (fun q ↦ 𝔪.reduction ⟨idem S * x q, hx q⟩) = t
      · -- On the residue class `t`, `idem S * x q - x_t q` reduces to `0 mod 𝔪`, so the phase
        -- difference is `selfDualAddChar` of an integral element, hence `1`.
        have hdiff_int :
            half * star z_h ⬝ᵥ idem S • (x + (x + z_h)) -
              half * star z_h ⬝ᵥ idem S • ((Subtype.val ∘ x_t) + ((Subtype.val ∘ x_t) + z_h)) ∈
                Ô E := by
          have h_alg :
              half * star z_h ⬝ᵥ idem S • (x + (x + z_h)) -
                half * star z_h ⬝ᵥ idem S • ((Subtype.val ∘ x_t) + ((Subtype.val ∘ x_t) + z_h)) =
              ∑ q : n' × n,
                star (z_h q) * ((⟨idem S * x q, hx q⟩ - x_t q : Ô E) : 𝔸f E) * idem S := by
            have h2 : (2 : 𝔸f E) * half = 1 := two_mul_half
            simp only [dotProduct, Pi.smul_apply, Pi.add_apply, Pi.star_apply, smul_eq_mul,
              Function.comp_apply, AddSubgroupClass.coe_sub, ← Finset.sum_sub_distrib,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            have h_id (h_half sz e xq xt zq : 𝔸f E) (h2e : (2 : 𝔸f E) * h_half = 1)
                (hsq : e * e = e) :
                h_half * (sz * (e * (xq + (xq + zq)))) -
                  h_half * (sz * (e * (xt + (xt + zq)))) =
                  sz * (e * xq - xt) * e := by
              calc h_half * (sz * (e * (xq + (xq + zq)))) -
                    h_half * (sz * (e * (xt + (xt + zq))))
                  = ((2 : 𝔸f E) * h_half) * (sz * (e * (xq - xt))) := by ring
                _ = sz * (e * (xq - xt)) := by rw [h2e, one_mul]
                _ = sz * ((e * e) * xq - e * xt) := by rw [hsq]; ring
                _ = sz * (e * xq - xt) * e := by ring
            exact h_id half (star (z_h q)) (idem S) (x q) (x_t q : 𝔸f E) (z_h q) h2
              (idem_mul_self S)
          rw [h_alg]
          refine sum_mem fun q _ ↦ mul_mem (hstarz_mul_ker q _ ?_) (idem_mem_Ô S)
          rw [map_sub, hx_t q, ← ht]
          exact sub_self _
        have hphase :
            selfDualAddChar E (half * star z_h ⬝ᵥ idem S • (x + (x + z_h))) =
              selfDualAddChar E (half * star z_h ⬝ᵥ
                idem S • ((Subtype.val ∘ x_t) + ((Subtype.val ∘ x_t) + z_h))) := by
          have h1 := selfDualAddChar_eq_one_of_mem hdiff_int
          set a := half * star z_h ⬝ᵥ idem S • (x + (x + z_h))
          set b := half * star z_h ⬝ᵥ idem S • ((Subtype.val ∘ x_t) + ((Subtype.val ∘ x_t) + z_h))
          calc selfDualAddChar E a = selfDualAddChar E ((a - b) + b) := by rw [sub_add_cancel]
            _ = selfDualAddChar E (a - b) * selfDualAddChar E b := AddChar.map_add_eq_mul _ _ _
            _ = selfDualAddChar E b := by rw [h1, one_mul]
        have hred_eq' : vecToMatrix (fun q ↦ 𝔪.reduction ⟨idem 𝔪.places * (x + z_h) q, hxz' q⟩) = t := by
          simpa only [S] using (congrArg vecToMatrix hred_eq).trans ht
        have ht' : vecToMatrix (fun q ↦ 𝔪.reduction ⟨idem 𝔪.places * x q, hx' q⟩) = t := ht
        dsimp only [Ψ_t]
        rw [Modulus.liftFn_apply, Modulus.liftFn_apply, dite_eq_left hxz', dite_eq_left hx',
          Function.comp_apply, Function.comp_apply, hred_eq', ht', Pi.single_eq_same, hphase]
      · have hred_ne : vecToMatrix (fun q ↦ 𝔪.reduction ⟨idem 𝔪.places * (x + z_h) q, hxz' q⟩) ≠ t := by
          intro heq
          apply ht
          exact (congrArg vecToMatrix hred_eq).symm.trans heq
        have ht' : vecToMatrix (fun q ↦ 𝔪.reduction ⟨idem 𝔪.places * x q, hx' q⟩) ≠ t := ht
        dsimp only [Ψ_t]
        rw [Modulus.liftFn_apply, Modulus.liftFn_apply, dite_eq_left hxz', dite_eq_left hx',
          Function.comp_apply, Function.comp_apply, Pi.single_eq_of_ne hred_ne,
          Pi.single_eq_of_ne ht', mul_zero, mul_zero]
    · have hxz : ¬ ∀ q, idem S * (x + z_h) q ∈ Ô E := fun h ↦ hx (h_box.1 h)
      have hx' : ¬ ∀ q, idem 𝔪.places * x q ∈ Ô E := hx
      have hxz' : ¬ ∀ q, idem 𝔪.places * (x + z_h) q ∈ Ô E := hxz
      dsimp only [Ψ_t]
      rw [Modulus.liftFn_apply, Modulus.liftFn_apply, dite_eq_right hxz', dite_eq_right hx',
        mul_zero, mul_zero]
  -- 5. Combine `z_h = zS + r_h` with zero cross-term (`star zS ⬝ᵥ r_h = 0`).
  refine ⟨hr_lat, ?_⟩
  let zS : n' × n → 𝔸f E := idem S.conjClosure • z_h
  have hz_split : z_h = zS + r_h := by
    funext q
    change z_h q = idem S.conjClosure * z_h q + (1 - idem S.conjClosure) * z_h q
    rw [sub_mul, one_mul, add_sub_cancel]
  have hr_supp : idem S.conjClosure • r_h = 0 := by
    funext q
    change idem S.conjClosure * ((1 - idem S.conjClosure) * z_h q) = 0
    rw [← mul_assoc, mul_sub, mul_one, idem_mul_self, sub_self, zero_mul]
  have hdot : star r_h ⬝ᵥ zS = 0 := by
    have h1 : star r_h ⬝ᵥ zS = star (idem S.conjClosure • r_h) ⬝ᵥ z_h := by
      calc star r_h ⬝ᵥ (idem S.conjClosure • z_h)
          = idem S.conjClosure • (star r_h ⬝ᵥ z_h) := dotProduct_smul _ _ _
        _ = (idem S.conjClosure • star r_h) ⬝ᵥ z_h := (smul_dotProduct _ _ _).symm
        _ = (star (idem S.conjClosure) • star r_h) ⬝ᵥ z_h := by rw [star_idem_conjClosure]
        _ = star (idem S.conjClosure • r_h) ⬝ᵥ z_h := by rw [← star_smul]
    rw [h1, hr_supp, star_zero, zero_dotProduct]
  have : IsSchwartzBruhat S Ψ_t := 𝔪.isSchwartzBruhat_liftFn _
  rw [modDatum_vacVector]
  change W.ϱ (finVec z_h) (W.schrodingerOp S Ψ_t W.vacElem) = _
  have hsplit_rho :
      W.ϱ (finVec z_h) (W.schrodingerOp S Ψ_t W.vacElem) =
        W.ϱ (finVec zS) (W.ϱ (finVec r_h) (W.schrodingerOp S Ψ_t W.vacElem)) := by
    rw [W.rho_finVec_rho_finVec, hdot, mul_zero, AddChar.map_zero_eq_one, one_smul, ← hz_split]
  rw [hsplit_rho, rho_finVec_schrodingerOp_vacElem_of_disjoint W hS (Ψ := Ψ_t) hr_lat hr_supp,
    map_smul, W.rho_schrodingerOp hS z_h W.vacElem, h_act, LinearMap.map_smul,
    _root_.smul_apply, smul_smul]

/-- **Exact deck-action eigenvalue on `entireTheta` of each original residue indicator**
(`physical-indicator-projectors.md` §2 eqs. (3)–(5)):
multiplying `rho_finVec_modDatum_vacVector_eq_smul` by the genuine deck sign
`(semichar (finiteImage (star β • h)))⁻¹` gives the exact complex theta-function eigenvalue
`λ_t(h)` of eq. (4) with zero discarded phases. -/
theorem ratShift_entireTheta_modDatum_vacVector_eq_smul {n n' E : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {s' : n' → ℤˣ} (V : Space E n s) (V' : Space E n' s')
    [(V.hom V').IsStd] {𝔪 : Modulus E}
    {β : 𝓞 E} (h𝔪 : 𝔪.ideal = Ideal.span {β}) (hβ_ne : β ≠ 0)
    {h : n' × n → E} (hh : algebraMap (𝓞 E) E (star β) • h ∈ idealLattice E (n' × n))
    (t : Matrix n' n 𝔪.ResidueRing) (x_t : n' × n → Ô E)
    (hx_t : ∀ q : n' × n, 𝔪.reduction (x_t q) = matrixToVec t q) :
    let z_h : n' × n → 𝔸f E := finiteImage (algebraMap (𝓞 E) E β • h)
    let r_h : n' × n → 𝔸f E := (1 - idem 𝔪.places.conjClosure) • z_h
    ratShift (-(algebraMap (𝓞 E) E β • h))
        (entireTheta (modDatum V V' 𝔪 (Pi.single t 1) Fock.vacVector)) =
      ((semichar r_h)⁻¹ *
          selfDualAddChar E (half * star z_h ⬝ᵥ
            idem 𝔪.places • ((Subtype.val ∘ x_t) + ((Subtype.val ∘ x_t) + z_h)))) •
        entireTheta (modDatum V V' 𝔪 (Pi.single t 1) Fock.vacVector) := by
  intro z_h r_h
  have h_eq := (rho_finVec_modDatum_vacVector_eq_smul V V' h𝔪 hβ_ne hh t x_t hx_t).2
  have h_th := congrArg (V.hom V').entireThetaHom h_eq
  rw [Space.entireThetaHom_apply, Space.entireTheta_rho, map_smul, Space.entireThetaHom_apply] at h_th
  exact h_th

/-- Orthogonality of two unit-valued complex characters of a finite group. -/
theorem sum_inv_mul_character {Y : Type*} [CommGroup Y] [Fintype Y] [DecidableEq (Y →* ℂˣ)] (χ₁ χ₂ : Y →* ℂˣ) :
    ∑ h : Y, (((χ₁ h)⁻¹ : ℂˣ) : ℂ) * (χ₂ h : ℂ) =
      if χ₁ = χ₂ then (Fintype.card Y : ℂ) else 0 := by
  classical
  by_cases heq : χ₁ = χ₂
  · subst heq
    simp
  · rw [ite_eq_right heq]
    obtain ⟨g, hg⟩ : ∃ g : Y, χ₁ g ≠ χ₂ g := by
      by_contra hall
      push Not at hall
      exact heq (MonoidHom.ext hall)
    let ψ : Y →* ℂˣ := χ₁⁻¹ * χ₂
    have hψg : (ψ g : ℂ) ≠ 1 := by
      intro h1
      have h1' : (χ₁ g)⁻¹ * χ₂ g = 1 := Units.ext h1
      exact hg (inv_mul_eq_one.1 h1')
    have hsum_eq : (∑ h : Y, (ψ h : ℂ)) = (ψ g : ℂ) * ∑ h : Y, (ψ h : ℂ) := by
      symm
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h ↦ ?_
      change (ψ g : ℂ) * (ψ h : ℂ) = (ψ (g * h) : ℂ)
      rw [map_mul, Units.val_mul]
    have hsum0 : ∑ h : Y, (ψ h : ℂ) = 0 := by
      have hfac : (1 - (ψ g : ℂ)) * (∑ h : Y, (ψ h : ℂ)) = 0 := by
        linear_combination hsum_eq
      exact (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 hψg.symm)
    simpa [ψ] using hsum0

/-- The Fourier projector on the vacuum sums exactly the original vectors of the given
character. The evaluations may be specified by individual linear operators. -/
theorem deckProjector_eq_sum_filter {Y X W : Type*} [CommGroup Y] [Fintype Y] [DecidableEq (Y →* ℂˣ)]
    [Fintype X] [AddCommGroup W] [Module ℂ W]
    (D : Y → Module.End ℂ W) (I : X → W) (w : W) (lam : X → (Y →* ℂˣ))
    (h_sum : ∑ t : X, I t = w) (h_eig : ∀ t h, D h (I t) = (lam t h : ℂ) • I t)
    (χ : Y →* ℂˣ) :
    (Fintype.card Y : ℂ)⁻¹ • ∑ h : Y, (((χ h)⁻¹ : ℂˣ) : ℂ) • D h w =
      ∑ t ∈ Finset.univ.filter (fun t : X ↦ lam t = χ), I t := by
  classical
  have hY_ne : (Fintype.card Y : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [← h_sum]
  have h_inner_sum (h : Y) :
      (((χ h)⁻¹ : ℂˣ) : ℂ) • D h (∑ t : X, I t) =
        ∑ t : X, ((((χ h)⁻¹ : ℂˣ) : ℂ) * (lam t h : ℂ)) • I t := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [h_eig, smul_smul]
  simp_rw [h_inner_sum]
  rw [Finset.sum_comm, Finset.smul_sum]
  have h_inner (t : X) :
      (Fintype.card Y : ℂ)⁻¹ •
          ∑ h : Y, ((((χ h)⁻¹ : ℂˣ) : ℂ) * (lam t h : ℂ)) • I t =
        if lam t = χ then I t else 0 := by
    rw [← Finset.sum_smul, sum_inv_mul_character χ (lam t), smul_smul]
    by_cases heq : lam t = χ
    · rw [ite_eq_left heq.symm, ite_eq_left heq, inv_mul_cancel₀ hY_ne, one_smul]
    · have hne : χ ≠ lam t := fun h ↦ heq h.symm
      rw [ite_eq_right hne, ite_eq_right heq, mul_zero, zero_smul]
  simp_rw [h_inner, ← Finset.sum_filter]

/-- **Exact deck-character projection identity (`physical-indicator-projectors.md` §3 eq. (6)):**
if a finite abelian group `Y` acts on a `ℂ`-module `W` via `D : Y →* Module.End ℂ W`, `|X| = |Y|`,
`∑ t : X, I t = w`, each `I t` is a `D`-eigenvector of character `λ t : Y →* ℂˣ`, and every
character projection `P_χ w = |Y|⁻¹ ∑ h, (χ h)⁻¹ • D h w` is nonzero (for `χ` ranging over a
`Fintype` `Ψ` of `|X|` pairwise distinct characters containing `range λ`), then:
1. `λ` is bijective onto `Ψ`,
2. every `I t ≠ 0`, and
3. every `I t` EQUALS its exact character projection `P_{λ t} w` with scalar `1` (no unknown
   per-indicator unit or phase is possible). -/
theorem indicator_eq_deckProjector {Y X W : Type*} [CommGroup Y] [Fintype Y]
    [Fintype X] [AddCommGroup W] [Module ℂ W]
    (D : Y →* Module.End ℂ W) (I : X → W) (w : W) (lam : X → (Y →* ℂˣ))
    (h_sum : ∑ t : X, I t = w)
    (h_eig : ∀ (t : X) (h : Y), D h (I t) = (lam t h : ℂ) • I t)
    {Ψ : Finset (Y →* ℂˣ)}
    (hΨ_card : Ψ.card = Fintype.card X)
    (hΨ_mem : ∀ t : X, lam t ∈ Ψ)
    (h_proj_ne : ∀ χ ∈ Ψ,
      ((Fintype.card Y : ℂ)⁻¹ • ∑ h : Y, (((χ h)⁻¹ : ℂˣ) : ℂ) • D h w) ≠ 0) :
    Function.Injective lam ∧
    (∀ t : X, I t ≠ 0) ∧
    ∀ t : X,
      I t = (Fintype.card Y : ℂ)⁻¹ • ∑ h : Y, (((lam t h)⁻¹ : ℂˣ) : ℂ) • D h w := by
  classical
  have h_proj_eval := deckProjector_eq_sum_filter (fun h ↦ D h) I w lam h_sum h_eig
  -- Every `χ ∈ Ψ` must be hit by `lam`, so `lam : X → Ψ` is surjective, hence bijective.
  let lamSub : X → Ψ := fun t ↦ ⟨lam t, hΨ_mem t⟩
  have h_surj : Function.Surjective lamSub := by
    rintro ⟨χ, hχ⟩
    have hne := h_proj_ne χ hχ
    rw [h_proj_eval χ] at hne
    have hnonemp : (Finset.univ.filter (fun t : X ↦ lam t = χ)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact hne (by simp [hempty])
    obtain ⟨t, ht⟩ := hnonemp
    exact ⟨t, Subtype.ext (Finset.mem_filter.1 ht).2⟩
  have h_bij : Function.Bijective lamSub :=
    (Fintype.bijective_iff_surjective_and_card lamSub).2
      ⟨h_surj, by simp [hΨ_card]⟩
  have h_inj : Function.Injective lam := fun t₁ t₂ heq ↦
    h_bij.1 (Subtype.ext heq)
  have h_eq (t : X) :
      I t = (Fintype.card Y : ℂ)⁻¹ • ∑ h : Y, (((lam t h)⁻¹ : ℂˣ) : ℂ) • D h w := by
    have hfilt : Finset.univ.filter (fun t' : X ↦ lam t' = lam t) = {t} := by
      ext t'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact h_inj.eq_iff
    rw [h_proj_eval (lam t), hfilt, Finset.sum_singleton]
  refine ⟨h_inj, fun t ↦ ?_, h_eq⟩
  rw [h_eq t]
  exact h_proj_ne (lam t) (hΨ_mem t)

/-- Fourier inversion on the finite split group, applied to the readings of the translated
vacuum in any characteristic-zero field. -/
theorem fourier_weight_sum {C H B W K : Type*} [Field K] [CharZero K] [CommGroup C] [Fintype C]
    [CommGroup H] [Fintype H] [Fintype B] [DecidableEq B] [AddCommGroup W] [Module K W]
    (F : C × H → W) (d_char : B → (H →* Kˣ))
    (hd_orth : ∀ d₁ d₂ : B,
      ∑ h : H, (((d_char d₁ h)⁻¹ : Kˣ) : K) * (d_char d₂ h : K) =
        if d₁ = d₂ then (Fintype.card H : K) else 0)
    (e : C × B → W) (c : K)
    (hD : ∀ (x : C) (h : H), F (x, h) = c • ∑ d : B, (d_char d h : K) • e (x, d))
    (ξ : C →* Kˣ) (d₀ : B) :
    (Fintype.card (C × H) : K)⁻¹ •
        ∑ y : C × H, ((((ξ y.1 * d_char d₀ y.2)⁻¹ : Kˣ) : K)) • F y =
      (c / (Fintype.card C : K)) • ∑ x : C, (((ξ x)⁻¹ : Kˣ) : K) • e (x, d₀) := by
  have hH_ne : (Fintype.card H : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Fintype.sum_prod_type]
  have h_inner (x : C) :
      ∑ h : H, ((((ξ x * d_char d₀ h)⁻¹ : Kˣ) : K)) • F (x, h) =
        (c * (Fintype.card H : K) * (((ξ x)⁻¹ : Kˣ) : K)) • e (x, d₀) := by
    have h_step (h : H) :
        ((((ξ x * d_char d₀ h)⁻¹ : Kˣ) : K)) • F (x, h) =
          ∑ d : B, ((((ξ x * d_char d₀ h)⁻¹ : Kˣ) : K) * (c * (d_char d h : K))) • e (x, d) := by
      rw [hD, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [smul_smul, smul_smul, mul_assoc]
    rw [Finset.sum_congr rfl fun h _ ↦ h_step h, Finset.sum_comm]
    have h_term (d : B) :
        ∑ h : H, ((((ξ x * d_char d₀ h)⁻¹ : Kˣ) : K) * (c * (d_char d h : K))) • e (x, d) =
          if d₀ = d then (c * (Fintype.card H : K) * (((ξ x)⁻¹ : Kˣ) : K)) • e (x, d) else 0 := by
      rw [← Finset.sum_smul]
      have h_fac :
          ∑ h : H, ((((ξ x * d_char d₀ h)⁻¹ : Kˣ) : K) * (c * (d_char d h : K))) =
            (c * (((ξ x)⁻¹ : Kˣ) : K)) *
              ∑ h : H, (((d_char d₀ h)⁻¹ : Kˣ) : K) * (d_char d h : K) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        have hinv : (((ξ x * d_char d₀ h)⁻¹ : Kˣ) : K) =
            (((ξ x)⁻¹ : Kˣ) : K) * (((d_char d₀ h)⁻¹ : Kˣ) : K) := by
          rw [mul_inv, Units.val_mul, mul_comm]
        rw [hinv]
        ring
      rw [h_fac, hd_orth d₀ d]
      split_ifs
      · congr 1; ring
      · simp
    simp_rw [h_term]
    rw [Finset.sum_ite_eq Finset.univ d₀]
    simp
  simp_rw [h_inner]
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_smul, smul_smul]
  congr 1
  field_simp [hH_ne]

/-- **Exact integral weight-basis formula at a level prime (`physical-indicator-projectors.md` §4
eqs. (7)–(8) → `level-prime-jet-image-proof.md` eq. (5)):**
for `Y = C × H` (`H` representing `μ_p^b` on the generic fibre), orthogonal `H`-characters
`d_char : B → (H →* ℂˣ)`, and `D (x, h) w = c • ∑ d : B, d_char d h • e (x, d)` (eq. (7)),
the character projector for `λ (x, h) = ξ x * d_char d₀ h` cancels `|H|` identically and yields
`(c / |C|) • ∑ x : C, (ξ x)⁻¹ • e (x, d₀)` — directly producing `LevelPrimeJetImage.clearedIndicator`
after clearing by `d_β` with `u_scale = d_β / |C|`. -/
theorem deckProjector_eq_cleared_weightBasis {C H B W : Type*} [CommGroup C] [Fintype C]
    [CommGroup H] [Fintype H] [Fintype B] [DecidableEq B] [AddCommGroup W] [Module ℂ W]
    (D : C × H →* Module.End ℂ W) (d_char : B → (H →* ℂˣ))
    (hd_orth : ∀ d₁ d₂ : B,
      ∑ h : H, (((d_char d₁ h)⁻¹ : ℂˣ) : ℂ) * (d_char d₂ h : ℂ) =
        if d₁ = d₂ then (Fintype.card H : ℂ) else 0)
    (e : C × B → W) (c : ℂ) (w : W)
    (hD : ∀ (x : C) (h : H), D (x, h) w = c • ∑ d : B, (d_char d h : ℂ) • e (x, d))
    (ξ : C →* ℂˣ) (d₀ : B) :
    (Fintype.card (C × H) : ℂ)⁻¹ •
        ∑ y : C × H, ((((ξ y.1 * d_char d₀ y.2)⁻¹ : ℂˣ) : ℂ)) • D y w =
      (c / (Fintype.card C : ℂ)) • ∑ x : C, (((ξ x)⁻¹ : ℂˣ) : ℂ) • e (x, d₀) :=
  fourier_weight_sum (fun y ↦ D y w) d_char hd_orth e c hD ξ d₀

/-- **Two-block product factorization of `Space.jetSeriesPi` for `modDatum`**
(`physical-indicator-projectors.md` §4): along any equivalence `e : n₁ ⊕ n₂ ≃ n'`, the per-place
jet series of `modDatum (stdSpace E Unit) (stdSpace E n') 𝔪 (Ψ₁ ⊠ Ψ₂) vacVector` factors as the
product of the renamed per-place jet series on `n₁` and `n₂`. -/
private lemma jetSeriesPi_modDatum_block {n₁ n₂ n' E : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype n'] [DecidableEq n']
    (e : n₁ ⊕ n₂ ≃ n') (𝔪 : Modulus E) (s_τ : InfinitePlace E → ℂ)
    (Ψ₁ : Matrix n₁ Unit 𝔪.ResidueRing → ℂ) (Ψ₂ : Matrix n₂ Unit 𝔪.ResidueRing → ℂ) :
    ((stdSpace E Unit).hom (stdSpace E n')).jetSeriesPi s_τ
        (modDatum (stdSpace E Unit) (stdSpace E n') 𝔪
          (fun x : Matrix n' Unit 𝔪.ResidueRing ↦
            Ψ₁ (x.submatrix (e ∘ Sum.inl) id) * Ψ₂ (x.submatrix (e ∘ Sum.inr) id))
          Fock.vacVector) =
      MvPowerSeries.rename (fun x : InfinitePlace E × n₁ × Unit ↦ (x.1, e (.inl x.2.1), x.2.2))
          (((stdSpace E Unit).hom (stdSpace E n₁)).jetSeriesPi s_τ
            (modDatum (stdSpace E Unit) (stdSpace E n₁) 𝔪 Ψ₁ Fock.vacVector)) *
        MvPowerSeries.rename (fun x : InfinitePlace E × n₂ × Unit ↦ (x.1, e (.inr x.2.1), x.2.2))
          (((stdSpace E Unit).hom (stdSpace E n₂)).jetSeriesPi s_τ
            (modDatum (stdSpace E Unit) (stdSpace E n₂) 𝔪 Ψ₂ Fock.vacVector)) := by
  classical
  let emb₁ : InfinitePlace E × n₁ × Unit ↪ InfinitePlace E × n' × Unit :=
    ⟨fun x ↦ (x.1, e (.inl x.2.1), x.2.2), fun ⟨τ₁, i₁, u₁⟩ ⟨τ₂, i₂, u₂⟩ h ↦ by
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 (Subsingleton.elim u₁ u₂))⟩
  let emb₂ : InfinitePlace E × n₂ × Unit ↪ InfinitePlace E × n' × Unit :=
    ⟨fun x ↦ (x.1, e (.inr x.2.1), x.2.2), fun ⟨τ₁, i₁, u₁⟩ ⟨τ₂, i₂, u₂⟩ h ↦ by
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 (Subsingleton.elim u₁ u₂))⟩
  -- For any `α : InfinitePlace E × n' × Unit →₀ ℕ`, split `α = emb₁ α₁ + emb₂ α₂` uniquely.
  let split₁ (α : InfinitePlace E × n' × Unit →₀ ℕ) : InfinitePlace E × n₁ × Unit →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun x ↦ α (emb₁ x)
  let split₂ (α : InfinitePlace E × n' × Unit →₀ ℕ) : InfinitePlace E × n₂ × Unit →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun x ↦ α (emb₂ x)
  have h_split_sum (α : InfinitePlace E × n' × Unit →₀ ℕ) :
      Finsupp.embDomain emb₁ (split₁ α) + Finsupp.embDomain emb₂ (split₂ α) = α := by
    ext ⟨τ, i, u⟩
    simp only [Finsupp.coe_add, Pi.add_apply]
    rcases e.surjective i with ⟨i₁ | i₂, rfl⟩
    · have h1 : Finsupp.embDomain emb₁ (split₁ α) (emb₁ (τ, i₁, u)) = α (emb₁ (τ, i₁, u)) := by
        rw [Finsupp.embDomain_apply_self]; rfl
      have h2 : emb₁ (τ, i₁, u) ∉ Set.range emb₂ := by
        rintro ⟨⟨_, i₂, _⟩, h⟩
        have h' : Sum.inr i₂ = Sum.inl i₁ := e.injective (congrArg (fun p ↦ p.2.1) h)
        exact Sum.inr_ne_inl h'
      change Finsupp.embDomain emb₁ (split₁ α) (emb₁ (τ, i₁, u)) +
        Finsupp.embDomain emb₂ (split₂ α) (emb₁ (τ, i₁, u)) = α (emb₁ (τ, i₁, u))
      rw [h1, Finsupp.embDomain_of_notMem_range _ _ _ h2, add_zero]
    · have h2 : Finsupp.embDomain emb₂ (split₂ α) (emb₂ (τ, i₂, u)) = α (emb₂ (τ, i₂, u)) := by
        rw [Finsupp.embDomain_apply_self]; rfl
      have h1 : emb₂ (τ, i₂, u) ∉ Set.range emb₁ := by
        rintro ⟨⟨_, i₁, _⟩, h⟩
        have h' : Sum.inl i₁ = Sum.inr i₂ := e.injective (congrArg (fun p ↦ p.2.1) h)
        exact Sum.inl_ne_inr h'
      change Finsupp.embDomain emb₁ (split₁ α) (emb₂ (τ, i₂, u)) +
        Finsupp.embDomain emb₂ (split₂ α) (emb₂ (τ, i₂, u)) = α (emb₂ (τ, i₂, u))
      rw [h2, Finsupp.embDomain_of_notMem_range _ _ _ h1, zero_add]
  have h_kernel (α : InfinitePlace E × n' × Unit →₀ ℕ) :
      ((stdSpace E Unit).hom (stdSpace E n')).θ
          (((stdSpace E Unit).hom (stdSpace E n')).integrated
            (Fock.polyVector (realSigns E (homSigns (1 : Unit → ℤˣ) (1 : n' → ℤˣ)))
              (MvPolynomial.monomial α 1))
            (modDatum (stdSpace E Unit) (stdSpace E n') 𝔪
              (fun x ↦ Ψ₁ (x.submatrix (e ∘ Sum.inl) id) * Ψ₂ (x.submatrix (e ∘ Sum.inr) id))
              Fock.vacVector)) =
        ((stdSpace E Unit).hom (stdSpace E n₁)).θ
          (((stdSpace E Unit).hom (stdSpace E n₁)).integrated
            (Fock.polyVector (realSigns E (homSigns (1 : Unit → ℤˣ) (1 : n₁ → ℤˣ)))
              (MvPolynomial.monomial (split₁ α) 1))
            (modDatum (stdSpace E Unit) (stdSpace E n₁) 𝔪 Ψ₁ Fock.vacVector)) *
        ((stdSpace E Unit).hom (stdSpace E n₂)).θ
          (((stdSpace E Unit).hom (stdSpace E n₂)).integrated
            (Fock.polyVector (realSigns E (homSigns (1 : Unit → ℤˣ) (1 : n₂ → ℤˣ)))
              (MvPolynomial.monomial (split₂ α) 1))
            (modDatum (stdSpace E Unit) (stdSpace E n₂) 𝔪 Ψ₂ Fock.vacVector)) := by
    have h_mon :
        renameRowsCols (e ∘ Sum.inl) id (MvPolynomial.monomial (split₁ α) (1 : ℂ)) *
          renameRowsCols (e ∘ Sum.inr) id (MvPolynomial.monomial (split₂ α) (1 : ℂ)) =
        MvPolynomial.monomial α 1 := by
      simp only [renameRowsCols, MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial,
        mul_one]
      have h_deg :
          Finsupp.mapDomain (Prod.map id (Prod.map (e ∘ Sum.inl) id)) (split₁ α) +
            Finsupp.mapDomain (Prod.map id (Prod.map (e ∘ Sum.inr) id)) (split₂ α) = α := by
        have h1 : Prod.map (id : InfinitePlace E → InfinitePlace E) (Prod.map (e ∘ Sum.inl) id) =
            emb₁ := by ext ⟨τ, i₁, u⟩ <;> rfl
        have h2 : Prod.map (id : InfinitePlace E → InfinitePlace E) (Prod.map (e ∘ Sum.inr) id) =
            emb₂ := by ext ⟨τ, i₂, u⟩ <;> rfl
        rw [h1, h2, ← Finsupp.embDomain_eq_mapDomain, ← Finsupp.embDomain_eq_mapDomain]
        exact h_split_sum α
      rw [h_deg]
    have h_adele_one {m : Type} [Fintype m] [DecidableEq m] :
        G.adeleMatrix (1 : G E (1 : m → ℤˣ)) = (1 : Matrix m m (𝔸 E)) := by
      simp [G.adeleMatrix]
    have h_mk := modKernel_block_right (stdSpace E Unit) (stdSpace E n') (1 : AutChar E)
      (1 : AutChar E) 𝔪 (e := e) (s₁ := 1) (s₂ := 1)
      (by ext x; rcases x with i₁ | i₂ <;> rfl)
      (V₁ := stdSpace E n₁) (V₂ := stdSpace E n₂)
      (by
        change (1 : Matrix n' n' (𝔸 E)).submatrix e e =
          Matrix.fromBlocks (1 : Matrix n₁ n₁ (𝔸 E)) 0 0 (1 : Matrix n₂ n₂ (𝔸 E))
        rw [Matrix.submatrix_one_equiv, Matrix.fromBlocks_one])
      (h := 1) (h₁ := 1) (h₂ := 1)
      (by
        rw [h_adele_one, h_adele_one, h_adele_one, Matrix.submatrix_one_equiv,
          Matrix.fromBlocks_one])
      (1 : AutChar E) Ψ₁ Ψ₂
      (MvPolynomial.monomial (split₁ α) 1) (MvPolynomial.monomial (split₂ α) 1) (1 : G E 1)
    rw [one_mul, h_mon] at h_mk
    -- Unfold `modKernel` at `(1, 1)` and `1`: `pairWeil` and `modDatum` simplify to `θ (integrated _ _)`.
    have h_eval {m : Type} [Fintype m] [DecidableEq m] (Ψ : Matrix m Unit 𝔪.ResidueRing → ℂ)
        (P : MvPolynomial (InfinitePlace E × m × Unit) ℂ) :
        modKernel (stdSpace E Unit) (stdSpace E m) 1 1 𝔪 Ψ P 1 1 =
          ((stdSpace E Unit).hom (stdSpace E m)).θ
            (((stdSpace E Unit).hom (stdSpace E m)).integrated
              (Fock.polyVector (realSigns E (homSigns (1 : Unit → ℤˣ) (1 : m → ℤˣ))) P)
              (modDatum (stdSpace E Unit) (stdSpace E m) 𝔪 Ψ Fock.vacVector)) := by
      simp [modKernel, pairTheta, pairWeil, modDatum, Prod.mk_one_one]
    rw [h_eval, h_eval, h_eval] at h_mk
    exact h_mk
  ext α
  rw [MvPowerSeries.coeff_mul]
  -- In the antidiagonal sum for `α`, only the unique pair `(emb₁ (split₁ α), emb₂ (split₂ α))`
  -- has both renamed coefficients nonzero.
  have h_term (p : (InfinitePlace E × n' × Unit →₀ ℕ) × (InfinitePlace E × n' × Unit →₀ ℕ))
      (hp : p ∈ HasAntidiagonal.antidiagonal α) :
      MvPowerSeries.coeff p.1 (MvPowerSeries.rename emb₁
          (((stdSpace E Unit).hom (stdSpace E n₁)).jetSeriesPi s_τ
            (modDatum (stdSpace E Unit) (stdSpace E n₁) 𝔪 Ψ₁ Fock.vacVector))) *
        MvPowerSeries.coeff p.2 (MvPowerSeries.rename emb₂
          (((stdSpace E Unit).hom (stdSpace E n₂)).jetSeriesPi s_τ
            (modDatum (stdSpace E Unit) (stdSpace E n₂) 𝔪 Ψ₂ Fock.vacVector))) =
      if p = (Finsupp.embDomain emb₁ (split₁ α), Finsupp.embDomain emb₂ (split₂ α)) then
        MvPowerSeries.coeff (split₁ α)
          (((stdSpace E Unit).hom (stdSpace E n₁)).jetSeriesPi s_τ
            (modDatum (stdSpace E Unit) (stdSpace E n₁) 𝔪 Ψ₁ Fock.vacVector)) *
        MvPowerSeries.coeff (split₂ α)
          (((stdSpace E Unit).hom (stdSpace E n₂)).jetSeriesPi s_τ
            (modDatum (stdSpace E Unit) (stdSpace E n₂) 𝔪 Ψ₂ Fock.vacVector))
      else 0 := by
    by_cases hpeq : p = (Finsupp.embDomain emb₁ (split₁ α), Finsupp.embDomain emb₂ (split₂ α))
    · subst hpeq
      rw [ite_eq_left rfl, MvPowerSeries.coeff_embDomain_rename,
        MvPowerSeries.coeff_embDomain_rename]
    · rw [ite_eq_right hpeq]
      by_cases hr1 : p.1 ∈ Set.range (Finsupp.mapDomain emb₁)
      · by_cases hr2 : p.2 ∈ Set.range (Finsupp.mapDomain emb₂)
        · exfalso
          obtain ⟨β₁, hβ₁⟩ := hr1
          obtain ⟨β₂, hβ₂⟩ := hr2
          have hsum : Finsupp.embDomain emb₁ β₁ + Finsupp.embDomain emb₂ β₂ = α := by
            rw [Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain, hβ₁, hβ₂]
            exact HasAntidiagonal.mem_antidiagonal.1 hp
          have h1eq : β₁ = split₁ α := by
            ext ⟨τ, i₁, u⟩
            have hval := congrArg (fun f : InfinitePlace E × n' × Unit →₀ ℕ ↦ f (emb₁ (τ, i₁, u))) hsum
            have hnotin : emb₁ (τ, i₁, u) ∉ Set.range emb₂ := by
              rintro ⟨⟨_, i₂, _⟩, h⟩
              exact Sum.inr_ne_inl (e.injective (congrArg (fun p ↦ p.2.1) h))
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.embDomain_apply_self,
              Finsupp.embDomain_of_notMem_range _ _ _ hnotin, add_zero] at hval
            exact hval
          have h2eq : β₂ = split₂ α := by
            ext ⟨τ, i₂, u⟩
            have hval := congrArg (fun f : InfinitePlace E × n' × Unit →₀ ℕ ↦ f (emb₂ (τ, i₂, u))) hsum
            have hnotin : emb₂ (τ, i₂, u) ∉ Set.range emb₁ := by
              rintro ⟨⟨_, i₁, _⟩, h⟩
              exact Sum.inl_ne_inr (e.injective (congrArg (fun p ↦ p.2.1) h))
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.embDomain_apply_self,
              Finsupp.embDomain_of_notMem_range _ _ _ hnotin, zero_add] at hval
            exact hval
          apply hpeq
          ext1
          · rw [← hβ₁, ← Finsupp.embDomain_eq_mapDomain, h1eq]
          · rw [← hβ₂, ← Finsupp.embDomain_eq_mapDomain, h2eq]
        · rw [MvPowerSeries.coeff_rename_eq_zero _ _ hr2, mul_zero]
      · rw [MvPowerSeries.coeff_rename_eq_zero _ _ hr1, zero_mul]
  change MvPowerSeries.coeff α _ =
    ∑ p ∈ HasAntidiagonal.antidiagonal α,
      MvPowerSeries.coeff p.1 (MvPowerSeries.rename emb₁ _) *
        MvPowerSeries.coeff p.2 (MvPowerSeries.rename emb₂ _)
  rw [Finset.sum_congr rfl h_term, Finset.sum_ite_eq']
  have hmem : (Finsupp.embDomain emb₁ (split₁ α), Finsupp.embDomain emb₂ (split₂ α)) ∈
      HasAntidiagonal.antidiagonal α := HasAntidiagonal.mem_antidiagonal.2 (h_split_sum α)
  rw [ite_eq_left hmem]
  simp only [Space.jetSeriesPi_apply, MvPowerSeries.coeff_apply]
  have hθ_eq (α' : InfinitePlace E × n' × Unit →₀ ℕ) :
      (((stdSpace E Unit).hom (stdSpace E n')).integrated
            (Fock.polyVector (realSigns E (homSigns (1 : Unit → ℤˣ) (1 : n' → ℤˣ)))
              (MvPolynomial.monomial α' 1))
            (modDatum (stdSpace E Unit) (stdSpace E n') 𝔪
              (fun x ↦ Ψ₁ (x.submatrix (e ∘ Sum.inl) id) * Ψ₂ (x.submatrix (e ∘ Sum.inr) id))
              Fock.vacVector)) 0 =
        (((stdSpace E Unit).hom (stdSpace E n₁)).integrated
            (Fock.polyVector (realSigns E (homSigns (1 : Unit → ℤˣ) (1 : n₁ → ℤˣ)))
              (MvPolynomial.monomial (split₁ α') 1))
            (modDatum (stdSpace E Unit) (stdSpace E n₁) 𝔪 Ψ₁ Fock.vacVector)) 0 *
        (((stdSpace E Unit).hom (stdSpace E n₂)).integrated
            (Fock.polyVector (realSigns E (homSigns (1 : Unit → ℤˣ) (1 : n₂ → ℤˣ)))
              (MvPolynomial.monomial (split₂ α') 1))
            (modDatum (stdSpace E Unit) (stdSpace E n₂) 𝔪 Ψ₂ Fock.vacVector)) 0 :=
    h_kernel α'
  rw [hθ_eq α]
  have h_prod_s :
      (∏ a : InfinitePlace E × n' × Unit, s_τ a.1 ^ α a) =
        (∏ a : InfinitePlace E × n₁ × Unit, s_τ a.1 ^ (split₁ α) a) *
          (∏ a : InfinitePlace E × n₂ × Unit, s_τ a.1 ^ (split₂ α) a) := by
    have h_sup (m : Type) [Fintype m] (β : InfinitePlace E × m × Unit →₀ ℕ) :
        (∏ a : InfinitePlace E × m × Unit, s_τ a.1 ^ β a) = β.prod fun x k ↦ s_τ x.1 ^ k :=
      (Finsupp.prod_of_support_subset β (Finset.subset_univ _) (fun x k ↦ s_τ x.1 ^ k)
        (fun _ _ ↦ pow_zero _)).symm
    rw [h_sup n' α, h_sup n₁ (split₁ α), h_sup n₂ (split₂ α)]
    conv_lhs => rw [← h_split_sum α]
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_embDomain, Finsupp.prod_embDomain]
    rfl
  have h_prod_f :
      (α.prod fun _ k ↦ (k.factorial : ℂ)) =
        ((split₁ α).prod fun _ k ↦ (k.factorial : ℂ)) *
          ((split₂ α).prod fun _ k ↦ (k.factorial : ℂ)) := by
    have hdisj : Disjoint (Finsupp.embDomain emb₁ (split₁ α)).support
        (Finsupp.embDomain emb₂ (split₂ α)).support := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finsupp.support_embDomain, Finset.mem_map] at hx1 hx2
      obtain ⟨y₁, -, hy₁⟩ := hx1
      obtain ⟨y₂, -, hy₂⟩ := hx2
      have heq : emb₁ y₁ = emb₂ y₂ := hy₁.trans hy₂.symm
      exact Sum.inl_ne_inr (e.injective (congrArg (fun p ↦ p.2.1) heq))
    conv_lhs => rw [← h_split_sum α]
    rw [Finsupp.prod_add_index_of_disjoint hdisj, Finsupp.prod_embDomain, Finsupp.prod_embDomain]
  rw [h_prod_s, h_prod_f]
  have hf1 : ((split₁ α).prod fun _ k ↦ (k.factorial : ℂ)) ≠ 0 := by
    simp [Finsupp.prod, Finset.prod_ne_zero_iff, Nat.factorial_ne_zero]
  have hf2 : ((split₂ α).prod fun _ k ↦ (k.factorial : ℂ)) ≠ 0 := by
    simp [Finsupp.prod, Finset.prod_ne_zero_iff, Nat.factorial_ne_zero]
  field_simp [hf1, hf2]

/-- **Multi-cell product factorization of physical `modDatum` indicator jet series**
(`physical-indicator-projectors.md` §4): for ANY `m : ℕ`, modulus `𝔪`, per-place scale `s_τ`, and
`m`-cell residue label `y₀ : Matrix (Fin m) Unit 𝔪.ResidueRing`, the `m`-cell `jetSeriesPi` of the
original indicator `modDatum (stdSpace E Unit) (stdSpace E (Fin m)) 𝔪 (Pi.single y₀ 1) vacVector`
is **literally** the `m`-fold product of the single-cell indicator jet series (discharging the
product-span hypothesis in `LevelPrimeSmallJetModel` automatically for actual indicators!). -/
theorem jetSeriesPi_modDatum_fin_eq_prod {E : Type} [Field E] [CMType E] [WeilData E]
    (𝔪 : Modulus E) (s_τ : InfinitePlace E → ℂ) :
    ∀ (m : ℕ) (y₀ : Matrix (Fin m) Unit 𝔪.ResidueRing),
      ((stdSpace E Unit).hom (stdSpace E (Fin m))).jetSeriesPi s_τ
          (modDatum (stdSpace E Unit) (stdSpace E (Fin m)) 𝔪 (Pi.single y₀ 1) Fock.vacVector) =
        ∏ b : Fin m,
          MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ (x.1, b, x.2.2))
            (((stdSpace E Unit).hom (stdSpace E Unit)).jetSeriesPi s_τ
              (modDatum (stdSpace E Unit) (stdSpace E Unit) 𝔪
                (Pi.single (fun _ _ ↦ y₀ b ()) 1) Fock.vacVector)) := by
  classical
  intro m
  induction m with
  | zero =>
    intro y₀
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    ext α
    have hα : α = 0 := Subsingleton.elim α 0
    subst hα
    rw [MvPowerSeries.coeff_one, ite_eq_left rfl]
    simp only [Space.jetSeriesPi_apply, MvPowerSeries.coeff_apply, Finsupp.prod_zero_index,
      div_one]
    have h_mod_eq :
        modDatum (stdSpace E Unit) (stdSpace E (Fin 0)) 𝔪 (Pi.single y₀ 1) Fock.vacVector =
          ((stdSpace E Unit).hom (stdSpace E (Fin 0))).vacElem := by
      rw [← sum_modDatum_vacVector_eq_vacElem (stdSpace E Unit) (stdSpace E (Fin 0)) 𝔪]
      symm
      exact Finset.sum_eq_single y₀ (fun t _ hne ↦ absurd (Subsingleton.elim t y₀) hne)
        (fun h ↦ absurd (Finset.mem_univ y₀) h)
    rw [h_mod_eq]
    have hpoly : Fock.polyVector (realSigns E (homSigns (1 : Unit → ℤˣ) (1 : Fin 0 → ℤˣ)))
        (MvPolynomial.monomial (0 : InfinitePlace E × Fin 0 × Unit →₀ ℕ) 1) = Fock.vacVector := by
      simp
    rw [hpoly]
    have h_int_vac :
        ((stdSpace E Unit).hom (stdSpace E (Fin 0))).integrated Fock.vacVector
            ((stdSpace E Unit).hom (stdSpace E (Fin 0))).vacElem =
          ((stdSpace E Unit).hom (stdSpace E (Fin 0))).vacElem := by
      simp
    rw [h_int_vac]
    -- Show `θ vacElem = 1` on `Hom(E, E⁰)` via `theta_boxProd_target` against `Hom(E, E¹)`.
    let V0 := (stdSpace E Unit).hom (stdSpace E (Fin 0))
    let V1 := (stdSpace E Unit).hom (stdSpace E Unit)
    have hne : entireTheta V1.vacElem ≠ 0 := V1.entireTheta_vacElem_ne_zero
    obtain ⟨z, hz⟩ : ∃ z, entireTheta V1.vacElem z ≠ 0 := by
      by_contra h0; push Not at h0; exact hne (funext h0)
    have hθ_ne : ∃ f : 𝒮 V1, V1.θ f ≠ 0 := by
      refine ⟨V1.ϱ (realVec z) V1.vacElem, ?_⟩
      intro h0
      apply hz
      change V1.vacElem (realVec z) / Fock.realVac z = 0
      have h1 : V1.vacElem (realVec z) = V1.θ (V1.ϱ (realVec z) V1.vacElem) := (V1.theta_rho _ _).symm
      rw [h1, h0, zero_div]
    obtain ⟨f, hf⟩ := hθ_ne
    let e0 : Fin 0 ⊕ Unit ≃ Unit := Equiv.emptySum (Fin 0) Unit
    have hbox := theta_boxProd_target (E := E) (e := e0) (s := 1) (s₁ := 1) (s₂ := 1)
      (by ext x; rcases x with i | ⟨⟩; exact Fin.elim0 i; rfl)
      (stdSpace E Unit) (V := stdSpace E Unit) (V₁ := stdSpace E (Fin 0)) (V₂ := stdSpace E Unit)
      (by
        change (1 : Matrix Unit Unit (𝔸 E)).submatrix e0 e0 =
          Matrix.fromBlocks (1 : Matrix (Fin 0) (Fin 0) (𝔸 E)) 0 0 (1 : Matrix Unit Unit (𝔸 E))
        rw [Matrix.submatrix_one_equiv, Matrix.fromBlocks_one])
      V0.vacElem f
    have hbox_eq : boxProd (homSigns_sum_target (e := e0) (s := (1 : Unit → ℤˣ))
        (by ext x; rcases x with i | ⟨⟩; exact Fin.elim0 i; rfl)) V0.vacElem f = f := by
      refine Heisenberg.IsVacuum.ext fun x ↦ ?_
      rw [boxProd_val]
      have hvac0 (y : Fin 0 × Unit → 𝔸 E) : V0.vacElem.val y = 1 := by
        rw [Subsingleton.elim y 0]
        change vacuumFn (0 : Fin 0 × Unit → 𝔸 E) = 1
        simp [vacuumFn_eq_exp_mul_ite]
      rw [hvac0, one_mul]
      congr 1
    rw [hbox_eq] at hbox
    exact mul_right_cancel₀ hf (by simpa using hbox.symm)
  | succ m ih =>
    intro y₀
    let e : Fin m ⊕ Unit ≃ Fin (m + 1) :=
      { toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last m)
        invFun i := if h : i.1 < m then .inl ⟨i.1, h⟩ else .inr ()
        left_inv x := by
          rcases x with i | ⟨⟩
          · simp [Fin.castSucc, i.isLt]
          · simp [Fin.last]
        right_inv i := by
          by_cases h : i.1 < m
          · simp [h, Fin.castSucc]
          · have hi : i = Fin.last m := Fin.ext (by
              have hlt := i.isLt
              simp only [Fin.val_last]
              omega)
            simp [hi] }
    let y₁ : Matrix (Fin m) Unit 𝔪.ResidueRing := fun i u ↦ y₀ i.castSucc u
    let y₂ : Matrix Unit Unit 𝔪.ResidueRing := fun _ u ↦ y₀ (Fin.last m) u
    have h_ind_eq :
        (Pi.single y₀ (1 : ℂ) : Matrix (Fin (m + 1)) Unit 𝔪.ResidueRing → ℂ) =
          fun x : Matrix (Fin (m + 1)) Unit 𝔪.ResidueRing ↦
            (Pi.single y₁ (1 : ℂ) : Matrix (Fin m) Unit 𝔪.ResidueRing → ℂ)
                (x.submatrix (e ∘ Sum.inl) id) *
              (Pi.single y₂ (1 : ℂ) : Matrix Unit Unit 𝔪.ResidueRing → ℂ)
                (x.submatrix (e ∘ Sum.inr) id) := by
      ext x
      by_cases hx : x = y₀
      · subst x
        have h1 : y₀.submatrix (e ∘ Sum.inl) id = y₁ := by ext i u; rfl
        have h2 : y₀.submatrix (e ∘ Sum.inr) id = y₂ := by ext ⟨⟩ u; rfl
        rw [Pi.single_eq_same, h1, h2, Pi.single_eq_same, Pi.single_eq_same, mul_one]
      · rw [Pi.single_eq_of_ne hx]
        symm
        by_cases h1 : x.submatrix (e ∘ Sum.inl) id = y₁
        · have h2 : x.submatrix (e ∘ Sum.inr) id ≠ y₂ := by
            intro h2
            apply hx
            ext i u
            refine Fin.lastCases (motive := fun i ↦ x i u = y₀ i u) ?_ ?_ i
            · exact congrFun (congrFun h2 ()) u
            · intro j; exact congrFun (congrFun h1 j) u
          simp [Pi.single_eq_of_ne h2]
        · simp [Pi.single_eq_of_ne h1]
    rw [h_ind_eq, jetSeriesPi_modDatum_block e 𝔪 s_τ (Pi.single y₁ 1) (Pi.single y₂ 1), ih y₁,
      map_prod, Fin.prod_univ_castSucc]
    congr 1
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [MvPowerSeries.rename_rename]
    rfl

end PhysicalIndicatorProjectors

/-! ## §6. Ordinary Hermitian-frame unit lemma (`fj-independent-proof.md` §7, eqs. (12)–(13)) -/

section OrdinaryHermitianFrame

open MvPowerSeries

/-- Over any commutative ring `R` in which `2` is a unit (e.g. a complete local ring of odd
residue characteristic `p`), every formal power series `G ∈ R[[X]]` with `constantCoeff G = 1`
admits a normalized square root `F ∈ R[[X]]` with `constantCoeff F = 1` and `F ^ 2 = G`. -/
private lemma exists_sqrt_unit_of_constantCoeff_one {X R : Type*} [CommRing R]
    (h2 : IsUnit (2 : R)) {G : MvPowerSeries X R} (hG0 : MvPowerSeries.constantCoeff G = 1) :
    ∃ F : MvPowerSeries X R, MvPowerSeries.constantCoeff F = 1 ∧ F ^ 2 = G := by
  classical
  obtain ⟨u2, hu2⟩ := h2
  have hu2_inv : (u2⁻¹ : Rˣ).val * 2 = 1 := by
    rw [← hu2]; exact Units.inv_mul u2
  -- Degree-by-degree recursion via `WellFounded.fix` on `n = α.degree`.
  let step : ∀ k : ℕ, (∀ j : ℕ, j < k → (α : X →₀ ℕ) → α.degree = j → R) →
      (α : X →₀ ℕ) → α.degree = k → R :=
    fun k ih α _ ↦
      if k = 0 then 1
      else
        (u2⁻¹ : Rˣ).val * (MvPowerSeries.coeff α G -
          ∑ p ∈ ((Finset.HasAntidiagonal.antidiagonal α).erase (0, α)).erase (α, 0),
            if hp : p.1.degree < k ∧ p.2.degree < k then
              ih p.1.degree hp.1 p.1 rfl * ih p.2.degree hp.2 p.2 rfl
            else 0)
  let coeffRec : ∀ n : ℕ, (α : X →₀ ℕ) → α.degree = n → R :=
    WellFounded.fix Nat.lt_wfRel.wf step
  have hcoeffRec_eq (n : ℕ) (α : X →₀ ℕ) (hα : α.degree = n) :
      coeffRec n α hα = step n (fun j _ ↦ coeffRec j) α hα :=
    congrFun (congrFun (WellFounded.fix_eq Nat.lt_wfRel.wf step n) α) hα
  have hdeg_pos_of_ne_zero (β : X →₀ ℕ) (hβ : β ≠ 0) : 0 < β.degree := by
    rw [Nat.pos_iff_ne_zero]
    intro hd
    apply hβ
    ext x
    by_cases hx : β x = 0
    · exact hx
    · have hle : β x ≤ β.degree :=
        Finset.single_le_sum (f := fun i ↦ β i) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.2 hx)
      omega
  let F : MvPowerSeries X R := fun α ↦ coeffRec α.degree α rfl
  have hF0 : MvPowerSeries.constantCoeff F = 1 := by
    change coeffRec (0 : X →₀ ℕ).degree 0 rfl = 1
    rw [hcoeffRec_eq]
    simp [step]
  have hF_sq : F ^ 2 = G := by
    ext α
    rw [sq, MvPowerSeries.coeff_mul]
    by_cases hα0 : α = 0
    · subst hα0
      have hanti0 : Finset.HasAntidiagonal.antidiagonal (0 : X →₀ ℕ) = {(0, 0)} := by
        ext p; simp [Prod.ext_iff]
      rw [hanti0, Finset.sum_singleton]
      change MvPowerSeries.constantCoeff F * MvPowerSeries.constantCoeff F =
        MvPowerSeries.constantCoeff G
      rw [hF0, hG0, one_mul]
    · have hdeg_pos : 0 < α.degree := hdeg_pos_of_ne_zero α hα0
      have hne_pairs : (0, α) ≠ (α, 0) := fun h ↦ hα0 (Prod.mk.inj h).1.symm
      have hmem1 : (0, α) ∈ Finset.HasAntidiagonal.antidiagonal α :=
        Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add α)
      have hmem2 : (α, 0) ∈ (Finset.HasAntidiagonal.antidiagonal α).erase (0, α) :=
        Finset.mem_erase.2 ⟨hne_pairs.symm, Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero α)⟩
      have hsplit : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
            MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 F =
          2 * MvPowerSeries.coeff α F +
            ∑ p ∈ ((Finset.HasAntidiagonal.antidiagonal α).erase (0, α)).erase (α, 0),
              MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 F := by
        rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
        have h0 : MvPowerSeries.coeff 0 F = 1 := hF0
        rw [h0, one_mul, mul_one, ← add_assoc, two_mul]
      rw [hsplit]
      have hFα : MvPowerSeries.coeff α F = (u2⁻¹ : Rˣ).val * (MvPowerSeries.coeff α G -
          ∑ p ∈ ((Finset.HasAntidiagonal.antidiagonal α).erase (0, α)).erase (α, 0),
            MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 F) := by
        change coeffRec α.degree α rfl = _
        rw [hcoeffRec_eq]
        dsimp only [step]
        rw [ite_eq_right hdeg_pos.ne']
        congr 2
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_ne2 : p ≠ (α, 0) := (Finset.mem_erase.1 hp).1
        have hp_ne1 : p ≠ (0, α) := (Finset.mem_erase.1 (Finset.mem_erase.1 hp).2).1
        have hp_add : p.1 + p.2 = α :=
          Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hp).2).2
        have hdeg_add : p.1.degree + p.2.degree = α.degree := by
          rw [← map_add, hp_add]
        have hp1_ne : p.1 ≠ 0 := fun h1 ↦ hp_ne1 (Prod.ext h1 (by simpa [h1] using hp_add))
        have hp2_ne : p.2 ≠ 0 := fun h2 ↦ hp_ne2 (Prod.ext (by simpa [h2] using hp_add) h2)
        have hdeg1_pos : 0 < p.1.degree := hdeg_pos_of_ne_zero p.1 hp1_ne
        have hdeg2_pos : 0 < p.2.degree := hdeg_pos_of_ne_zero p.2 hp2_ne
        have hlt : p.1.degree < α.degree ∧ p.2.degree < α.degree := ⟨by omega, by omega⟩
        rw [dite_eq_left hlt]
        rfl
      rw [hFα, ← mul_assoc, mul_comm (2 : R), hu2_inv, one_mul, sub_add_cancel]
  exact ⟨F, hF0, hF_sq⟩

/-- Uniqueness of the normalized square root (`constantCoeff = 1`) over any commutative ring `K`
in which `2` is a unit. -/
private lemma eq_of_sq_eq_of_constantCoeff_one {X K : Type*} [CommRing K]
    (h2 : IsUnit (2 : K)) {F₁ F₂ : MvPowerSeries X K}
    (h₁ : MvPowerSeries.constantCoeff F₁ = 1) (h₂ : MvPowerSeries.constantCoeff F₂ = 1)
    (hsq : F₁ ^ 2 = F₂ ^ 2) : F₁ = F₂ := by
  classical
  ext α
  induction hn : α.degree using Nat.strong_induction_on generalizing α with
  | _ n ih =>
    by_cases hα0 : α = 0
    · subst hα0; exact h₁.trans h₂.symm
    · have hcoeff := congrArg (MvPowerSeries.coeff α) hsq
      rw [sq, sq, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul] at hcoeff
      have hne_pairs : (0, α) ≠ (α, 0) := fun h ↦ hα0 (Prod.mk.inj h).1.symm
      have hmem1 : (0, α) ∈ Finset.HasAntidiagonal.antidiagonal α :=
        Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add α)
      have hmem2 : (α, 0) ∈ (Finset.HasAntidiagonal.antidiagonal α).erase (0, α) :=
        Finset.mem_erase.2 ⟨hne_pairs.symm, Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero α)⟩
      have hsplit (F : MvPowerSeries X K) (hF0 : MvPowerSeries.constantCoeff F = 1) :
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
              MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 F =
            2 * MvPowerSeries.coeff α F +
              ∑ p ∈ ((Finset.HasAntidiagonal.antidiagonal α).erase (0, α)).erase (α, 0),
                MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 F := by
        rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
        have h0 : MvPowerSeries.coeff 0 F = 1 := hF0
        rw [h0, one_mul, mul_one, ← add_assoc, two_mul]
      rw [hsplit F₁ h₁, hsplit F₂ h₂] at hcoeff
      have hmid :
          ∑ p ∈ ((Finset.HasAntidiagonal.antidiagonal α).erase (0, α)).erase (α, 0),
            MvPowerSeries.coeff p.1 F₁ * MvPowerSeries.coeff p.2 F₁ =
          ∑ p ∈ ((Finset.HasAntidiagonal.antidiagonal α).erase (0, α)).erase (α, 0),
            MvPowerSeries.coeff p.1 F₂ * MvPowerSeries.coeff p.2 F₂ := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_ne2 : p ≠ (α, 0) := (Finset.mem_erase.1 hp).1
        have hp_ne1 : p ≠ (0, α) := (Finset.mem_erase.1 (Finset.mem_erase.1 hp).2).1
        have hp_add : p.1 + p.2 = α :=
          Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hp).2).2
        have hdeg_add : p.1.degree + p.2.degree = n := by rw [← map_add, hp_add, hn]
        have hp1_ne : p.1 ≠ 0 := fun h1 ↦ hp_ne1 (Prod.ext h1 (by simpa [h1] using hp_add))
        have hp2_ne : p.2 ≠ 0 := fun h2 ↦ hp_ne2 (Prod.ext (by simpa [h2] using hp_add) h2)
        have hdeg1_pos : 0 < p.1.degree := by
          rw [Nat.pos_iff_ne_zero]; intro hd; apply hp1_ne; ext x
          by_cases hx : p.1 x = 0
          · exact hx
          · have hle : p.1 x ≤ p.1.degree :=
              Finset.single_le_sum (f := fun i ↦ p.1 i) (fun _ _ ↦ Nat.zero_le _)
                (Finsupp.mem_support_iff.2 hx)
            omega
        have hdeg2_pos : 0 < p.2.degree := by
          rw [Nat.pos_iff_ne_zero]; intro hd; apply hp2_ne; ext x
          by_cases hx : p.2 x = 0
          · exact hx
          · have hle : p.2 x ≤ p.2.degree :=
              Finset.single_le_sum (f := fun i ↦ p.2 i) (fun _ _ ↦ Nat.zero_le _)
                (Finsupp.mem_support_iff.2 hx)
            omega
        have h1_eq : MvPowerSeries.coeff p.1 F₁ = MvPowerSeries.coeff p.1 F₂ :=
          ih p.1.degree (by omega) p.1 rfl
        have h2_eq : MvPowerSeries.coeff p.2 F₁ = MvPowerSeries.coeff p.2 F₂ :=
          ih p.2.degree (by omega) p.2 rfl
        rw [h1_eq, h2_eq]
      rw [hmid] at hcoeff
      exact h2.mul_left_cancel (add_right_cancel hcoeff)

/-- **Ordinary Hermitian-frame unit lemma (`fj-independent-proof.md` §7 eq. (13), GoldbachResearch
PR 1504):**
for any commutative `R`-algebra `K` with `IsUnit (2 : R)` (odd residue characteristic `p`), if a
normalized formal Hermitian representative `F ∈ K[[X]]` (`constantCoeff F = 1`) satisfies:
1. the Poincaré identity `F(add(X, Y)) = F(X) F(Y) P(X, Y)` with `P ∈ R[[X, Y]]` (`P(0, 0) = 1`,
   supplied at split level primes by the multiplicative CM idempotent `e` with `e * star e = 0`),
2. the cubical identity `F([2] X) = F(X) ^ 4 * Q(X)` with `Q ∈ R[[X]]ˣ` (`Q(0) = 1`),
then `F ^ 2 = P(X, X) / Q(X) ∈ R[[X]]ˣ` and its unique normalized formal square root `F` lies in
`R[[X]]ˣ` (both `F` and `F⁻¹` are `R`-integral in all degrees, without any normal-form estimate). -/
theorem isUnit_series_of_poincare_and_cubical_unit {X R K : Type*} [Finite X] [CommRing R] [CommRing K]
    [Algebra R K] (h2 : IsUnit (2 : R))
    {F : MvPowerSeries X K} (hF0 : MvPowerSeries.constantCoeff F = 1)
    {add : X → MvPowerSeries (X ⊕ X) K}
    (hadd0 : ∀ i, MvPowerSeries.constantCoeff (add i) = 0)
    {P_int : MvPowerSeries (X ⊕ X) R} (hP0 : MvPowerSeries.constantCoeff P_int = 1)
    (hP_eq : F.subst add =
      MvPowerSeries.rename Sum.inl F * MvPowerSeries.rename Sum.inr F *
        P_int.map (algebraMap R K))
    {Q_int : MvPowerSeries X R} (hQ0 : MvPowerSeries.constantCoeff Q_int = 1)
    (hQ_eq : F.subst (fun i ↦ (add i).subst (Sum.elim MvPowerSeries.X MvPowerSeries.X)) =
      F ^ 4 * Q_int.map (algebraMap R K)) :
    ∃ F_int : MvPowerSeries X R, IsUnit F_int ∧ F = F_int.map (algebraMap R K) := by
  have hdiagK : MvPowerSeries.HasSubst
      (Sum.elim (MvPowerSeries.X (R := K)) (MvPowerSeries.X (R := K)) :
        X ⊕ X → MvPowerSeries X K) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun y : X ⊕ X ↦ by cases y <;> simp
  have hdiagR : MvPowerSeries.HasSubst
      (Sum.elim (MvPowerSeries.X (R := R)) (MvPowerSeries.X (R := R)) :
        X ⊕ X → MvPowerSeries X R) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun y : X ⊕ X ↦ by cases y <;> simp
  have hadd : MvPowerSeries.HasSubst add := MvPowerSeries.hasSubst_of_constantCoeff_zero hadd0
  have hQ_unit : IsUnit Q_int := MvPowerSeries.isUnit_iff_constantCoeff.2 (by rw [hQ0]; exact isUnit_one)
  obtain ⟨Q_inv, hQ_mul⟩ := hQ_unit.exists_right_inv
  have hQinv0 : MvPowerSeries.constantCoeff Q_inv = 1 := by
    have h1 := congrArg MvPowerSeries.constantCoeff hQ_mul
    rw [map_mul, map_one, hQ0, one_mul] at h1
    exact h1
  let P_diag : MvPowerSeries X R := P_int.subst (Sum.elim MvPowerSeries.X MvPowerSeries.X)
  have hPdiag0 : MvPowerSeries.constantCoeff P_diag = 1 := by
    dsimp only [P_diag]
    rw [MvPowerSeries.constantCoeff_subst hdiagR, finsum_eq_single _ (0 : X ⊕ X →₀ ℕ)]
    · simpa using hP0
    · intro e he
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 he
      rw [smul_eq_mul, map_finsuppProd]
      have hprod0 : (e.prod fun k n ↦
          MvPowerSeries.constantCoeff ((Sum.elim (MvPowerSeries.X (R := R)) MvPowerSeries.X k) ^ n)) =
          0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hj) ?_
        rw [map_pow]
        have h0 : MvPowerSeries.constantCoeff (Sum.elim (MvPowerSeries.X (R := R)) MvPowerSeries.X j) = 0 := by
          cases j <;> simp
        rw [h0, zero_pow hj]
      rw [hprod0, mul_zero]
  let G_int : MvPowerSeries X R := P_diag * Q_inv
  have hG0 : MvPowerSeries.constantCoeff G_int = 1 := by
    simp [G_int, hPdiag0, hQinv0]
  -- Evaluate Poincaré along the diagonal `Sum.elim X X` to obtain `F([2] X) = F(X)^2 * P_diag`.
  have h_diag_eval :
      F.subst (fun i ↦ (add i).subst (Sum.elim MvPowerSeries.X MvPowerSeries.X)) =
        F ^ 2 * P_diag.map (algebraMap R K) := by
    have h1 := congrArg (MvPowerSeries.substAlgHom hdiagK) hP_eq
    rw [map_mul, map_mul] at h1
    simp only [MvPowerSeries.coe_substAlgHom] at h1
    rw [MvPowerSeries.subst_comp_subst_apply hadd hdiagK] at h1
    have h_inl : (MvPowerSeries.rename Sum.inl F).subst
        (Sum.elim (MvPowerSeries.X (R := K)) MvPowerSeries.X) = F := by
      rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.subst_comp_subst_apply (.X_comp _) hdiagK]
      have hcomp : (fun s : X ↦
          ((MvPowerSeries.X (R := K) ∘ (Sum.inl : X → X ⊕ X)) s).subst
            (Sum.elim (MvPowerSeries.X (R := K)) (MvPowerSeries.X (R := K)))) =
          MvPowerSeries.X := by
        funext i; exact MvPowerSeries.subst_X hdiagK _
      rw [hcomp]
      exact congrFun MvPowerSeries.subst_self F
    have h_inr : (MvPowerSeries.rename Sum.inr F).subst
        (Sum.elim (MvPowerSeries.X (R := K)) MvPowerSeries.X) = F := by
      rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.subst_comp_subst_apply (.X_comp _) hdiagK]
      have hcomp : (fun s : X ↦
          ((MvPowerSeries.X (R := K) ∘ (Sum.inr : X → X ⊕ X)) s).subst
            (Sum.elim (MvPowerSeries.X (R := K)) (MvPowerSeries.X (R := K)))) =
          MvPowerSeries.X := by
        funext i; exact MvPowerSeries.subst_X hdiagK _
      rw [hcomp]
      exact congrFun MvPowerSeries.subst_self F
    have h_Pdiag : (P_int.map (algebraMap R K)).subst
        (Sum.elim (MvPowerSeries.X (R := K)) MvPowerSeries.X) = P_diag.map (algebraMap R K) := by
      dsimp only [P_diag]
      rw [MvPowerSeries.map_subst hdiagR]
      congr 1
      funext y; cases y <;> simp
    rw [h_inl, h_inr, h_Pdiag, ← sq] at h1
    exact h1
  have hF_sq : F ^ 2 = G_int.map (algebraMap R K) := by
    have hF_unit : IsUnit F := MvPowerSeries.isUnit_iff_constantCoeff.2 (by rw [hF0]; exact isUnit_one)
    have hF2_unit : IsUnit (F ^ 2) := hF_unit.pow 2
    have h4 : F ^ 2 * (F ^ 2 * Q_int.map (algebraMap R K)) =
        F ^ 2 * P_diag.map (algebraMap R K) := by
      rw [← mul_assoc, ← pow_add, show 2 + 2 = 4 by rfl, ← hQ_eq, h_diag_eval]
    have hcancel : F ^ 2 * Q_int.map (algebraMap R K) = P_diag.map (algebraMap R K) :=
      hF2_unit.mul_left_cancel h4
    have hmul_inv := congrArg (· * Q_inv.map (algebraMap R K)) hcancel
    rw [mul_assoc, ← map_mul, hQ_mul, map_one, mul_one, ← map_mul] at hmul_inv
    exact hmul_inv
  obtain ⟨F_int, hFint0, hFint_sq⟩ := exists_sqrt_unit_of_constantCoeff_one h2 hG0
  have hF_eq : F = F_int.map (algebraMap R K) := by
    refine eq_of_sq_eq_of_constantCoeff_one
      (by simpa [map_ofNat] using h2.map (algebraMap R K)) hF0 ?_ ?_
    · rw [MvPowerSeries.constantCoeff_map, hFint0, map_one]
    · rw [hF_sq, ← map_pow, hFint_sq]
  exact ⟨F_int, MvPowerSeries.isUnit_iff_constantCoeff.2 (by rw [hFint0]; exact isUnit_one), hF_eq⟩

/-- **Power-one frame lattice invariance at odd split level primes (`fj-independent-proof.md` §§7–8,
`M_M = M_1`):** under the hypotheses of `isUnit_series_of_poincare_and_cubical_unit`, for every
`d : ℕ`, `M ≥ 1`, and formal coordinate tuple `T` (`T(0) = 0`),
`jetFrameLattice (R := R) d ((F.subst T) ^ M) hT0 = jetFrameLattice (R := R) d (F.subst T) hT0`
without invoking any normal-form coefficient estimate. -/
theorem jetFrameLattice_pow_eq_of_poincare_and_cubical_unit {X R K : Type*} [Finite X]
    [CommRing R] [CommRing K] [Algebra R K] (h2 : IsUnit (2 : R))
    {F : MvPowerSeries X K} (hF0 : MvPowerSeries.constantCoeff F = 1)
    {add : X → MvPowerSeries (X ⊕ X) K}
    (hadd0 : ∀ i, MvPowerSeries.constantCoeff (add i) = 0)
    {P_int : MvPowerSeries (X ⊕ X) R} (hP0 : MvPowerSeries.constantCoeff P_int = 1)
    (hP_eq : F.subst add =
      MvPowerSeries.rename Sum.inl F * MvPowerSeries.rename Sum.inr F *
        P_int.map (algebraMap R K))
    {Q_int : MvPowerSeries X R} (hQ0 : MvPowerSeries.constantCoeff Q_int = 1)
    (hQ_eq : F.subst (fun i ↦ (add i).subst (Sum.elim MvPowerSeries.X MvPowerSeries.X)) =
      F ^ 4 * Q_int.map (algebraMap R K))
    {T : X → MvPowerSeries X K} (hT0 : ∀ i, MvPowerSeries.constantCoeff (T i) = 0)
    (d M : ℕ) (hM : 1 ≤ M) :
    jetFrameLattice (R := R) d ((F.subst T) ^ M) hT0 =
      jetFrameLattice (R := R) d (F.subst T) hT0 := by
  obtain ⟨F_int, hF_unit, rfl⟩ :=
    isUnit_series_of_poincare_and_cubical_unit h2 hF0 hadd0 hP0 hP_eq hQ0 hQ_eq
  have hT : MvPowerSeries.HasSubst T := MvPowerSeries.hasSubst_of_constantCoeff_zero hT0
  have hpow : (F_int.map (algebraMap R K)).subst T ^ M =
      (F_int.map (algebraMap R K)).subst T *
        ((F_int ^ (M - 1)).map (algebraMap R K)).subst T := by
    have h_sub_pow : ((F_int ^ (M - 1)).map (algebraMap R K)).subst T =
        ((F_int.map (algebraMap R K)).subst T) ^ (M - 1) := by
      rw [map_pow, ← congrFun (MvPowerSeries.coe_substAlgHom hT),
        ← congrFun (MvPowerSeries.coe_substAlgHom hT), map_pow]
    rw [h_sub_pow, ← pow_succ', Nat.sub_add_cancel hM]
  rw [hpow]
  exact JetModuleCriterion.jetFrameLattice_mul_unit d _ hT0
    (MvPowerSeries.isUnit_iff_constantCoeff.1 (hF_unit.pow (M - 1)))

end OrdinaryHermitianFrame

end LevelPrimeJetImage

end New
