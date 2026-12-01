import New.Derivatives.Sharpness.PhysicalCharacterValuation
import New.Derivatives.Field.FrobeniusPatternAverage
import New.Reduction.Lattices.Heights

noncomputable section

namespace ERH.GeometricSuppliers

open AlgebraicGeometry CategoryTheory CommRingCat Finset NumberField New
  ERH.VacuumDescent.CubicalFibreModel Tate.CarryWeightMinimum
open scoped Classical

/-! ## §3. Exact All-Prime `CarryWeight.radius` ↔ `P.exitFractionAt` Identity -/

section RadiusExitFraction

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]

/-- For any element `z` of `embValRing (p := p)`, `‖ιₚ z‖ < 1` iff its residue is `0`. -/
private lemma norm_iota_lt_one_iff_residue_eq_zero {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (z : New.embValRing (p := p)) :
    ‖New.ιₚ (z : ℂ)‖ < 1 ↔ IsLocalRing.residue (New.embValRing (p := p)) z = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff]
  change ‖New.ιₚ (z : ℂ)‖ < 1 ↔ ¬ IsUnit z
  constructor
  · intro hlt ⟨u, hu⟩
    let uinv : New.embValRing (p := p) := (u⁻¹ : (New.embValRing (p := p))ˣ)
    have hle2 : ‖New.ιₚ (uinv : ℂ)‖ ≤ 1 := uinv.2
    have h1u : (z : ℂ) * (uinv : ℂ) = 1 :=
      congrArg (fun x : New.embValRing (p := p) ↦ (x : ℂ))
        (hu ▸ (show (u : New.embValRing (p := p)) * uinv = 1 from u.mul_inv))
    have hmul : ‖New.ιₚ (z : ℂ)‖ * ‖New.ιₚ (uinv : ℂ)‖ = 1 := by
      rw [← norm_mul, ← map_mul, h1u, map_one, norm_one]
    nlinarith [norm_nonneg (New.ιₚ (z : ℂ)), norm_nonneg (New.ιₚ (uinv : ℂ))]
  · intro hnot
    refine lt_of_le_of_ne z.2 fun heq1 ↦ hnot ?_
    have hne0 : (z : ℂ) ≠ 0 := fun hz ↦ by rw [hz, map_zero, norm_zero] at heq1; norm_num at heq1
    have hinv_le : ‖New.ιₚ (z : ℂ)⁻¹‖ ≤ 1 := by rw [map_inv₀, norm_inv, heq1, inv_one]
    exact ⟨⟨z, ⟨(z : ℂ)⁻¹, hinv_le⟩, Subtype.ext (mul_inv_cancel₀ hne0),
      Subtype.ext (inv_mul_cancel₀ hne0)⟩, rfl⟩

/-- For any prime `p`, period `h > 0`, and periodic weights `b : ℕ → ℚ`,
`((CarryWeight.radius p h b 0 : ℚ) : ℝ) = ∑' n, if n = 0 then 0 else (b (n % h) : ℝ) / p ^ n`. -/
lemma carryWeightRadius_zero_eq_tsum {p h : ℕ} [hp : Fact p.Prime] (hh : 0 < h) (b : ℕ → ℚ) :
    ((New.CarryWeight.radius p h b 0 : ℚ) : ℝ) =
      ∑' n : ℕ, if n = 0 then 0 else (b (n % h) : ℝ) / (p : ℝ) ^ n := by
  have hp1 : (1 : ℝ) < (p : ℝ) := mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hph1 : (1 : ℝ) < (p : ℝ) ^ h := one_lt_pow₀ hp1 hh.ne'
  have hph_sub_ne : (p : ℝ) ^ h - 1 ≠ 0 := by linarith
  have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |(b (n % h) : ℝ)| ≤ C := by
    refine ⟨∑ j ∈ Finset.range h, |(b j : ℝ)|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun n ↦ ?_⟩
    exact Finset.single_le_sum (f := fun j ↦ |(b j : ℝ)|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (Nat.mod_lt n hh))
  obtain ⟨C, hC0, hC⟩ := hbound
  have hgeom : Summable fun n : ℕ ↦ C * ((p : ℝ)⁻¹) ^ n :=
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)).mul_left C
  have hsumm : Summable fun n : ℕ ↦ if n = 0 then 0 else (b (n % h) : ℝ) / (p : ℝ) ^ n := by
    refine Summable.of_norm_bounded hgeom fun n ↦ ?_
    split_ifs
    · rw [norm_zero]; positivity
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hp_pos n), inv_pow, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hC n) (by positivity)
  rw [hsumm.tsum_eq_zero_add]
  simp only [↓reduceIte, zero_add]
  have hsumm1 : Summable fun k : ℕ ↦ (b ((k + 1) % h) : ℝ) / (p : ℝ) ^ (k + 1) := by
    have h := hsumm.comp_injective (add_left_injective 1)
    exact h.congr fun k ↦ by simp
  have h_eq1 : (∑' k : ℕ, if k + 1 = 0 then 0 else (b ((k + 1) % h) : ℝ) / (p : ℝ) ^ (k + 1)) =
      ∑' k : ℕ, (b ((k + 1) % h) : ℝ) / (p : ℝ) ^ (k + 1) :=
    tsum_congr fun k ↦ by simp
  rw [h_eq1]
  -- Reindex `k : ℕ` by `Fin h × ℕ` via `k = q * h + j`.
  let e : Fin h × ℕ ≃ ℕ :=
    { toFun := fun jq ↦ jq.2 * h + jq.1.val
      invFun := fun k ↦ (⟨k % h, Nat.mod_lt k hh⟩, k / h)
      left_inv := fun ⟨j, q⟩ ↦ by
        ext
        · dsimp only
          rw [mul_comm q h, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        · dsimp only
          rw [mul_comm q h, Nat.mul_add_div hh, Nat.div_eq_of_lt j.isLt, add_zero]
      right_inv := fun k ↦ by
        dsimp only
        rw [mul_comm (k / h) h]
        exact Nat.div_add_mod k h }
  rw [← e.tsum_eq]
  change _ = ∑' jq : Fin h × ℕ,
      (b ((jq.2 * h + jq.1.val + 1) % h) : ℝ) / (p : ℝ) ^ (jq.2 * h + jq.1.val + 1)
  have hsumm_prod : Summable fun jq : Fin h × ℕ ↦
      (b ((jq.2 * h + jq.1.val + 1) % h) : ℝ) / (p : ℝ) ^ (jq.2 * h + jq.1.val + 1) :=
    hsumm1.comp_injective e.injective
  rw [hsumm_prod.tsum_prod' (fun j ↦ hsumm_prod.comp_injective (Prod.mk_right_injective j))]
  rw [tsum_fintype]
  have h_inner (j : Fin h) :
      (∑' q : ℕ, (b ((q * h + j.val + 1) % h) : ℝ) / (p : ℝ) ^ (q * h + j.val + 1)) =
        ((p : ℝ) ^ (h - 1 - j.val) * (b ((j.val + 1) % h) : ℝ)) / ((p : ℝ) ^ h - 1) := by
    have hmod (q : ℕ) : (q * h + j.val + 1) % h = (j.val + 1) % h := by
      rw [add_assoc, mul_comm q h, Nat.mul_add_mod]
    have hpow (q : ℕ) :
        (b ((q * h + j.val + 1) % h) : ℝ) / (p : ℝ) ^ (q * h + j.val + 1) =
          ((b ((j.val + 1) % h) : ℝ) / (p : ℝ) ^ (j.val + 1)) * (((p : ℝ) ^ h)⁻¹) ^ q := by
      rw [hmod q, add_assoc, pow_add, pow_mul, inv_pow, div_eq_mul_inv, mul_inv]
      ring
    simp_rw [hpow, tsum_mul_left,
      tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hph1)]
    have hsplit : (p : ℝ) ^ (h - 1 - j.val) * (p : ℝ) ^ (j.val + 1) = (p : ℝ) ^ h := by
      rw [← pow_add]
      congr 1
      have := j.isLt
      omega
    have hpj_ne : (p : ℝ) ^ (j.val + 1) ≠ 0 := (pow_pos hp_pos _).ne'
    have hph_ne : (p : ℝ) ^ h ≠ 0 := (pow_pos hp_pos h).ne'
    have h1 : (1 - ((p : ℝ) ^ h)⁻¹)⁻¹ = (p : ℝ) ^ h / ((p : ℝ) ^ h - 1) := by
      have hsub : 1 - ((p : ℝ) ^ h)⁻¹ = ((p : ℝ) ^ h - 1) / (p : ℝ) ^ h := by field_simp [hph_ne]
      rw [hsub, inv_div]
    rw [h1, ← hsplit]
    field_simp [hpj_ne, hph_sub_ne]
  simp_rw [h_inner]
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun j ↦ (p : ℝ) ^ (h - 1 - j) * (b ((j + 1) % h) : ℝ))]
  unfold New.CarryWeight.radius
  push_cast
  simp only [zero_add]

/-- For any prime `p`, period `h > 0`, and periodic weights `b : ℕ → ℚ`,
`1 / (p - 1) - CarryWeight.radius p h b 0 = ∑' n, if n = 0 then 0 else (1 - b (n % h)) / p ^ n`. -/
lemma one_div_sub_carryWeightRadius_eq_tsum {p h : ℕ} [hp : Fact p.Prime] (hh : 0 < h)
    (b : ℕ → ℚ) :
    1 / ((p : ℝ) - 1) - ((New.CarryWeight.radius p h b 0 : ℚ) : ℝ) =
      ∑' n : ℕ, if n = 0 then 0 else (1 - (b (n % h) : ℝ)) / (p : ℝ) ^ n := by
  have hp1 : (1 : ℝ) < (p : ℝ) := mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h1 : 1 / ((p : ℝ) - 1) = ∑' n : ℕ, if n = 0 then 0 else (1 : ℝ) / (p : ℝ) ^ n := by
    have hgeom : Summable fun n : ℕ ↦ ((p : ℝ)⁻¹) ^ n :=
      summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
    have hsumm : Summable fun n : ℕ ↦ if n = 0 then 0 else (1 : ℝ) / (p : ℝ) ^ n :=
      hgeom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun n ↦ by
        split_ifs
        · positivity
        · rw [one_div, inv_pow])
    rw [hsumm.tsum_eq_zero_add]
    simp only [↓reduceIte, zero_add]
    have h_eq : (∑' n : ℕ, if n + 1 = 0 then 0 else (1 : ℝ) / (p : ℝ) ^ (n + 1)) =
        (p : ℝ)⁻¹ * ∑' n : ℕ, ((p : ℝ)⁻¹) ^ n := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      simp [pow_succ', inv_pow, one_div]
      ring
    rw [h_eq, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)]
    have hp_ne : (p : ℝ) ≠ 0 := by linarith
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    have hsub : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) := by field_simp [hp_ne]
    rw [hsub, inv_div]
    field_simp [hp_ne, hp1_ne]
  have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |(b (n % h) : ℝ)| ≤ C := by
    refine ⟨∑ j ∈ Finset.range h, |(b j : ℝ)|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun n ↦ ?_⟩
    exact Finset.single_le_sum (f := fun j ↦ |(b j : ℝ)|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (Nat.mod_lt n hh))
  obtain ⟨C, hC0, hC⟩ := hbound
  have hsumm_one : Summable fun n : ℕ ↦ if n = 0 then 0 else (1 : ℝ) / (p : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)).of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> positivity) (fun n ↦ by
        split_ifs
        · positivity
        · rw [one_div, inv_pow])
  have hsumm_b : Summable fun n : ℕ ↦ if n = 0 then 0 else (b (n % h) : ℝ) / (p : ℝ) ^ n := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)).mul_left C) fun n ↦ ?_
    split_ifs
    · rw [norm_zero]; positivity
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hp_pos n), inv_pow, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hC n) (by positivity)
  rw [h1, carryWeightRadius_zero_eq_tsum hh b, ← hsumm_one.tsum_sub hsumm_b]
  refine tsum_congr fun n ↦ ?_
  split_ifs
  · simp
  · ring

/-- Normal-subgroup conjugation invariance of `New.inertiaSubgroup` under `New.decompSubgroup`. -/
private lemma conj_mem_inertiaSubgroup {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]
    {p : ℕ} [Fact p.Prime] (e : M →ₐ[ℚ] PadicAlgCl p)
    {d i : Gal(M / ℚ)} (hd : d ∈ New.decompSubgroup e) (hi : i ∈ New.inertiaSubgroup e) :
    d⁻¹ * i * d ∈ New.inertiaSubgroup e := by
  intro x
  let dx : 𝓞 M := RingOfIntegers.mapRingHom d.toRingHom x
  let z : 𝓞 M := RingOfIntegers.mapRingHom (d⁻¹ * i * d).toRingHom x - x
  have hz_coe : (z : M) = (d⁻¹ * i * d) (x : M) - (x : M) := rfl
  have hdz_eq : d (z : M) = i (dx : M) - (dx : M) := by
    rw [hz_coe, map_sub]
    congr 1
    change d (d⁻¹ (i (d (x : M)))) = i (d (x : M))
    exact d.apply_symm_apply _
  have hlt_dz : ‖e (d (z : M))‖ < 1 := by
    rw [hdz_eq]
    exact hi dx
  have hdecomp := (New.mem_decompSubgroup_iff_placeOfEmb_eq e d).1 hd
  have hz_mem_d : z ∈ (New.placeOfEmb (e.comp d.toAlgHom).toRingHom).asIdeal :=
    (New.mem_placeOfEmb (σ := (e.comp d.toAlgHom).toRingHom) z).2 hlt_dz
  have hz_mem : z ∈ (New.placeOfEmb e.toRingHom).asIdeal := hdecomp ▸ hz_mem_d
  exact (New.mem_placeOfEmb (σ := e.toRingHom) z).1 hz_mem

/-- Restriction `Gal(M / ℚ) →* Gal(L / ℚ)` along an inclusion `L ≤ M` of Galois subfields of `ℂ`. -/
private def restrictGalC {L M : IntermediateField ℚ ℂ} [FiniteDimensional ℚ L] [IsGalois ℚ L]
    [IsGalois ℚ M] (hLM : L ≤ M) : Gal(M / ℚ) →* Gal(L / ℚ) where
  toFun g :=
    let f : L →ₐ[ℚ] L :=
      { toFun := fun x ↦ ⟨g ⟨x.1, hLM x.2⟩, by
          have hP : (minpoly ℚ (x : L)).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
          have hsp : ((minpoly ℚ (x : L)).map (algebraMap ℚ L)).Splits :=
            Normal.splits (F := ℚ) (K := L) inferInstance x
          have heval : (((minpoly ℚ (x : L)).map (algebraMap ℚ L)).map L.val.toRingHom).eval
              (g ⟨x.1, hLM x.2⟩ : ℂ) = 0 := by
            rw [Polynomial.map_map, show L.val.toRingHom.comp (algebraMap ℚ L) = algebraMap ℚ ℂ from
              RingHom.ext fun q ↦ by simp, Polynomial.eval_map, ← Polynomial.aeval_def]
            have hmin : Polynomial.aeval (⟨x.1, hLM x.2⟩ : M) (minpoly ℚ (x : L)) = 0 := by
              have h1 := congrArg (IntermediateField.inclusion hLM) (minpoly.aeval ℚ x)
              rw [← Polynomial.aeval_algHom_apply, map_zero] at h1
              exact h1
            have h0 : Polynomial.aeval (g ⟨x.1, hLM x.2⟩) (minpoly ℚ (x : L)) = 0 := by
              have h1 := congrArg g.toAlgHom hmin
              rw [← Polynomial.aeval_algHom_apply, map_zero] at h1
              exact h1
            have h2 := congrArg M.val h0
            rw [← Polynomial.aeval_algHom_apply, map_zero] at h2
            exact h2
          exact New.exists_map_eq_of_splits L.val.toRingHom (hP.map _) hsp heval |>.elim
            fun y hy ↦ hy ▸ y.2⟩
        map_one' := Subtype.ext (by change (g 1 : ℂ) = 1; simp)
        map_mul' := fun a b ↦ Subtype.ext
          (congrArg (fun z : M ↦ (z : ℂ)) (map_mul g ⟨a.1, hLM a.2⟩ ⟨b.1, hLM b.2⟩))
        map_zero' := Subtype.ext (by change (g 0 : ℂ) = 0; simp)
        map_add' := fun a b ↦ Subtype.ext
          (congrArg (fun z : M ↦ (z : ℂ)) (map_add g ⟨a.1, hLM a.2⟩ ⟨b.1, hLM b.2⟩))
        commutes' := fun q ↦ Subtype.ext (by
          change (g (algebraMap ℚ M q) : ℂ) = (algebraMap ℚ L q : ℂ)
          rw [AlgEquiv.commutes]; simp) }
    AlgEquiv.ofBijective f ⟨f.injective, LinearMap.surjective_of_injective (f := f.toLinearMap) f.injective⟩
  map_one' := AlgEquiv.ext fun x ↦ Subtype.ext rfl
  map_mul' g₁ g₂ := AlgEquiv.ext fun x ↦ Subtype.ext rfl

private lemma restrictGalC_apply {L M : IntermediateField ℚ ℂ} [FiniteDimensional ℚ L]
    [IsGalois ℚ L] [IsGalois ℚ M] (hLM : L ≤ M) (g : Gal(M / ℚ)) (x : L) :
    ((restrictGalC hLM g x : L) : ℂ) = (g ⟨x.1, hLM x.2⟩ : ℂ) := rfl

/-- Any ring homomorphism out of a `[CommRing F]` satisfying `IsField F` into a nontrivial ring is
injective (avoiding `Ideal.Quotient.field` vs `Ideal.Quotient.commRing` kernel unfolding). -/
private lemma ringHom_injective_of_isField {F K : Type*} [CommRing F] [CommRing K] [Nontrivial K]
    (hF : IsField F) (f : F →+* K) : Function.Injective f := by
  let : Field F := hF.toField
  exact f.injective

/-- Over any finite field of cardinality `p ^ r` (passed as `[CommRing F] [Finite F]` + `IsField F`
to avoid kernel unfolding of `Ideal.Quotient.field`), `x ^ (p ^ n) = x ^ (p ^ (n % r))`. -/
private lemma finiteField_pow_pow_mod {F : Type} [CommRing F] [Finite F] (hfield : IsField F)
    {p r : ℕ} (hcard : Nat.card F = p ^ r) (x : F) (n : ℕ) :
    x ^ p ^ n = x ^ p ^ (n % r) := by
  let : Field F := hfield.toField
  let : Fintype F := Fintype.ofFinite F
  have hcard' : Fintype.card F = p ^ r := (Nat.card_eq_fintype_card (α := F)).symm.trans hcard
  have hstep (q : ℕ) : x ^ p ^ (r * q + n % r) = x ^ p ^ (n % r) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_assoc, add_comm r, ← add_assoc, pow_add, pow_mul, ih,
        ← hcard', FiniteField.pow_card]
  simpa [Nat.div_add_mod n r] using hstep (n / r)

/-- Over any finite field of cardinality `p ^ r`, distinct Frobenius powers `k₁ ≠ k₂ < r` are
separated by some element `x : F`. -/
private lemma finiteField_exists_pow_pow_ne {F : Type} [CommRing F] [Finite F] (hfield : IsField F)
    {p r : ℕ} (hp : p.Prime) (hcard : Nat.card F = p ^ r)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < r) (hk₂ : k₂ < r) (hne : k₁ ≠ k₂) :
    ∃ x : F, x ^ p ^ k₁ ≠ x ^ p ^ k₂ := by
  let : Field F := hfield.toField
  let : Fintype F := Fintype.ofFinite F
  have hcard' : Fintype.card F = p ^ r := (Nat.card_eq_fintype_card (α := F)).symm.trans hcard
  obtain ⟨u, hu⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Fˣ)).mp inferInstance
  refine ⟨(u : F), fun hEq ↦ hne ?_⟩
  have hu_pow : u ^ p ^ k₁ = u ^ p ^ k₂ := Units.ext hEq
  have hord_eq : orderOf u = p ^ r - 1 := by
    rw [hu, Nat.card_eq_fintype_card, Fintype.card_units, hcard']
  have hr2 : 2 ≤ r := by omega
  have hlt (k : ℕ) (hk : k < r) : p ^ k < orderOf u := by
    rw [hord_eq]
    have hle : p ^ k * p ≤ p ^ r := by rw [← pow_succ]; exact Nat.pow_le_pow_right hp.pos hk
    have hp2 : 2 ≤ p := hp.two_le
    rcases eq_or_ne k 0 with rfl | hk0
    · have h4 : 4 ≤ p ^ r := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
          _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr2
      simp; omega
    · have h2pk : 2 ≤ p ^ k := hp2.trans (Nat.le_self_pow hk0 p)
      have h2le : 2 * p ^ k ≤ p ^ r := by nlinarith
      omega
  exact Nat.pow_right_injective hp.one_lt
    (pow_injOn_Iio_orderOf (x := u) (hlt k₁ hk₁) (hlt k₂ hk₂) hu_pow)

/-- Part A of `one_sub_rowCost_eq_exitFractionAt`: restriction `Gal(M / ℚ) →* Gal(L / ℚ)` preserves
the exit fraction of `frobCoset`. -/
private lemma frobCoset_restrict_exitFraction_eq (P : New.Parameters kBase) (s : ℕ)
    (ι : New.PrimePadicIso) (τ : InfinitePlace (P.E s)) {n : ℕ} (hn : n ≠ 0) :
    let p : ℕ := ι.prime
    have : Fact p.Prime := ⟨ι.prime.prop⟩
    let M : IntermediateField ℚ ℂ := New.galoisClosureC (P.E s)
    let L : IntermediateField ℚ ℂ := New.galoisClosureC P.F
    let hLM : L ≤ M := New.galoisClosureC_le_of_algHom (IsScalarTower.toAlgHom ℚ P.F (P.E s))
    let incl_LM : L →ₐ[ℚ] M := IntermediateField.inclusion hLM
    let incl := IsScalarTower.toAlgHom ℚ
      (NumberField.maximalRealSubfield (New.galoisClosureC P.F)) (New.galoisClosureC P.F)
    let w := New.FinPlace.comap incl.toRingHom (ι.placeBelow (New.galoisClosureC P.F))
    (((New.frobCoset (ι.emb M) n).filter fun g ↦
        ((g (incl_LM (P.rootNegDelta (P.placeRow s τ))) : ℂ).im < 0)).card : ℝ) /
      ((New.frobCoset (ι.emb M) n).card : ℝ) =
    P.exitFractionAt p n (P.placeRow s τ) w := by
  intro p _ M L hLM incl_LM incl w
  let e_M : M →ₐ[ℚ] PadicAlgCl p := ι.emb M
  let e_L : L →ₐ[ℚ] PadicAlgCl p := ι.emb L
  have he_LM : e_M.comp incl_LM = e_L := AlgHom.ext fun _ ↦ rfl
  have hw_eq : w = New.placeOfEmb (e_L.comp incl).toRingHom := by
    ext a
    rw [New.FinPlace.mem_comap, New.PrimePadicIso.placeBelow, New.mem_placeOfEmb, New.mem_placeOfEmb]
    rfl
  let res_ML : Gal(M / ℚ) →* Gal(L / ℚ) := restrictGalC hLM
  let H_L : Subgroup Gal(M / ℚ) :=
    { carrier := {g | ∀ x : L, g (incl_LM x) = incl_LM x}
      one_mem' := fun _ ↦ rfl
      mul_mem' := fun {a b} ha hb x ↦ by change a (b (incl_LM x)) = incl_LM x; rw [hb x, ha x]
      inv_mem' := fun {a} ha x ↦ by
        change a.symm (incl_LM x) = incl_LM x
        exact a.injective (by rw [AlgEquiv.apply_symm_apply, ha x]) }
  have hker_res : res_ML.ker = H_L := by
    ext g
    simp only [MonoidHom.mem_ker, AlgEquiv.ext_iff, Subgroup.mem_mk, H_L]
    constructor
    · intro hg x
      apply Subtype.ext
      have h1 : ((res_ML g x : L) : ℂ) = (x : ℂ) := congrArg (fun y : L ↦ (y : ℂ)) (hg x)
      rw [restrictGalC_apply] at h1
      exact h1
    · intro hg x
      apply Subtype.ext
      change ((res_ML g x : L) : ℂ) = (x : ℂ)
      rw [restrictGalC_apply]
      exact congrArg (fun y : M ↦ (y : ℂ)) (hg x)
  have hres_inertia : ∀ g ∈ New.inertiaSubgroup e_M, res_ML g ∈ New.inertiaSubgroup e_L := by
    intro g hg x
    let xM : 𝓞 M := RingOfIntegers.mapRingHom incl_LM.toRingHom x
    exact hg xM
  have hres_frob (g : Gal(M / ℚ)) (hg : g ∈ New.frobCoset e_M n) : res_ML g ∈ New.frobCoset e_L n := by
    rw [New.mem_frobCoset] at hg ⊢
    intro x
    let xM : 𝓞 M := RingOfIntegers.mapRingHom incl_LM.toRingHom x
    exact hg xM
  have hcard_inertia_L : Nat.card (New.inertiaSubgroup e_L) =
      (New.placeOfEmb e_L.toRingHom).asIdeal.ramificationIdx ℤ := by
    have h3 := (New.frobCoset_inter_fixing_card e_L (AlgHom.id ℚ L) n).2.2
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h3
    have hbot : (New.inertiaSubgroup e_L ⊓ {
        carrier := {g : Gal(L / ℚ) | ∀ x : L, g (AlgHom.id ℚ L x) = AlgHom.id ℚ L x}
        one_mem' := fun _ ↦ rfl
        mul_mem' := fun {a b} ha hb x ↦ by
          change a (b x) = x
          have ha' : a x = x := ha x
          have hb' : b x = x := hb x
          rw [hb', ha']
        inv_mem' := fun {a} ha x ↦ by
          change a.symm x = x
          have ha' : a x = x := ha x
          exact a.injective (by rw [AlgEquiv.apply_symm_apply, ha']) } :
      Subgroup Gal(L / ℚ)) = ⊥ := by
      ext g
      simp only [Subgroup.mem_inf, Subgroup.mem_bot, AlgEquiv.ext_iff, Subgroup.mem_mk,
        AlgHom.id_apply]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [show g = 1 from AlgEquiv.ext h]; exact (New.inertiaSubgroup e_L).one_mem, h⟩⟩
    have hid : e_L.comp (AlgHom.id ℚ L) = e_L := AlgHom.ext fun _ ↦ rfl
    rw [hbot, hid] at h3
    simpa using h3.symm
  have hcard_I_prod :
      Nat.card (New.inertiaSubgroup e_M ⊓ H_L : Subgroup Gal(M / ℚ)) *
          Nat.card (New.inertiaSubgroup e_L) =
        Nat.card (New.inertiaSubgroup e_M) := by
    have h3 := (New.frobCoset_inter_fixing_card e_M incl_LM n).2.2
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, he_LM] at h3
    rw [hcard_inertia_L]
    exact h3
  have hres_inertia_surj : ∀ h ∈ New.inertiaSubgroup e_L,
      ∃ i ∈ New.inertiaSubgroup e_M, res_ML i = h := by
    let φ : New.inertiaSubgroup e_M →* New.inertiaSubgroup e_L :=
      (res_ML.comp (New.inertiaSubgroup e_M).subtype).codRestrict (New.inertiaSubgroup e_L)
        fun i ↦ hres_inertia i.1 i.2
    have hker_card : Nat.card φ.ker =
        Nat.card (New.inertiaSubgroup e_M ⊓ H_L : Subgroup Gal(M / ℚ)) := by
      refine Nat.card_congr
        { toFun := fun ⟨⟨g, hg⟩, hker⟩ ↦ ⟨g, hg, by
            have h1 : res_ML g = 1 := congrArg Subtype.val hker
            have h2 : g ∈ res_ML.ker := h1
            rwa [hker_res] at h2⟩
          invFun := fun ⟨g, hg, hHL⟩ ↦ ⟨⟨g, hg⟩, Subtype.ext (by
            have h2 : g ∈ res_ML.ker := hker_res ▸ hHL
            exact h2)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hrange_card : Nat.card φ.range = Nat.card (New.inertiaSubgroup e_L) := by
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
      have hquot : Nat.card (New.inertiaSubgroup e_M ⧸ φ.ker) = Nat.card φ.range :=
        Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
      rw [hquot, hker_card, ← hcard_I_prod, mul_comm] at hlag
      exact Nat.eq_of_mul_eq_mul_right
        (Nat.card_pos (α := (New.inertiaSubgroup e_M ⊓ H_L : Subgroup Gal(M / ℚ)))) hlag.symm
    have htop : φ.range = ⊤ := Subgroup.eq_top_of_card_eq _ hrange_card
    intro h hh
    have hmem : (⟨h, hh⟩ : New.inertiaSubgroup e_L) ∈ φ.range := htop.symm ▸ trivial
    obtain ⟨⟨i, hi⟩, hri⟩ := hmem
    exact ⟨i, hi, congrArg Subtype.val hri⟩
  have hfiber_res (h : Gal(L / ℚ)) (hh : h ∈ New.frobCoset e_L n) :
      ((New.frobCoset e_M n).filter fun g ↦ res_ML g = h).card =
        Nat.card (New.inertiaSubgroup e_M ⊓ H_L : Subgroup Gal(M / ℚ)) := by
    let g₀ := New.frobAtEmb e_M ^ n
    have hg₀ : g₀ ∈ New.frobCoset e_M n := New.frobAtEmb_pow_mem_frobCoset e_M n
    have hrg₀ : res_ML g₀ ∈ New.frobCoset e_L n := hres_frob g₀ hg₀
    have hdiff_L : h * (res_ML g₀)⁻¹ ∈ New.inertiaSubgroup e_L := by
      have h1 := (New.mem_frobCoset_iff_mul_inv_mem_inertia e_L n h).1 hh
      have h2 := (New.mem_frobCoset_iff_mul_inv_mem_inertia e_L n (res_ML g₀)).1 hrg₀
      have hmul := (New.inertiaSubgroup e_L).mul_mem h1 ((New.inertiaSubgroup e_L).inv_mem h2)
      simpa [mul_assoc] using hmul
    obtain ⟨i₀, hi₀, hri₀⟩ := hres_inertia_surj _ hdiff_L
    let g₁ := i₀ * g₀
    have hg₁ : g₁ ∈ New.frobCoset e_M n := by
      rw [New.mem_frobCoset_iff_mul_inv_mem_inertia]
      simpa [g₁, g₀, mul_assoc] using hi₀
    have hrg₁ : res_ML g₁ = h := by
      rw [map_mul, hri₀, mul_assoc, inv_mul_cancel, mul_one]
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun ⟨g, hg⟩ ↦
          ⟨g * g₁⁻¹, by
            have hgm := (Finset.mem_filter.1 hg).1
            have hgr := (Finset.mem_filter.1 hg).2
            have hi1 := (New.mem_frobCoset_iff_mul_inv_mem_inertia e_M n g).1 hgm
            have hi2 := (New.mem_frobCoset_iff_mul_inv_mem_inertia e_M n g₁).1 hg₁
            have hin : g * g₁⁻¹ ∈ New.inertiaSubgroup e_M := by
              simpa [mul_assoc] using (New.inertiaSubgroup e_M).mul_mem hi1 ((New.inertiaSubgroup e_M).inv_mem hi2)
            have hHL : g * g₁⁻¹ ∈ H_L := by
              rw [← hker_res]
              change res_ML (g * g₁⁻¹) = 1
              rw [res_ML.map_mul, res_ML.map_inv, hgr, hrg₁, mul_inv_cancel]
            exact ⟨hin, hHL⟩⟩
        invFun := fun ⟨k, hk⟩ ↦
          ⟨k * g₁, Finset.mem_filter.2 ⟨by
            rw [New.mem_frobCoset_iff_mul_inv_mem_inertia]
            have hi2 := (New.mem_frobCoset_iff_mul_inv_mem_inertia e_M n g₁).1 hg₁
            simpa [mul_assoc] using (New.inertiaSubgroup e_M).mul_mem hk.1 hi2, by
            have hk1 : res_ML k = 1 := MonoidHom.mem_ker.1 (hker_res.symm ▸ hk.2)
            rw [res_ML.map_mul, hk1, one_mul, hrg₁]⟩⟩
        left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (by simp)
        right_inv := fun ⟨k, _⟩ ↦ Subtype.ext (by simp) }
  rw [hw_eq, P.exitFractionAt_eq_of_emb hn (P.placeRow s τ) e_L]
  have hnum : ((New.frobCoset e_M n).filter fun g ↦
        ((g (incl_LM (P.rootNegDelta (P.placeRow s τ))) : ℂ).im < 0)).card =
      ((New.frobCoset e_L n).filter fun h ↦
        ((h (P.rootNegDelta (P.placeRow s τ)) : ℂ).im < 0)).card *
        Nat.card (New.inertiaSubgroup e_M ⊓ H_L : Subgroup Gal(M / ℚ)) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    have hcongr : ∑ _h ∈ (New.frobCoset e_L n).filter fun h ↦
          ((h (P.rootNegDelta (P.placeRow s τ)) : ℂ).im < 0),
        Nat.card (New.inertiaSubgroup e_M ⊓ H_L : Subgroup Gal(M / ℚ)) =
      ∑ h ∈ (New.frobCoset e_L n).filter fun h ↦
          ((h (P.rootNegDelta (P.placeRow s τ)) : ℂ).im < 0),
        ((New.frobCoset e_M n).filter fun g ↦ res_ML g = h).card :=
      Finset.sum_congr rfl fun h hh ↦ (hfiber_res h (Finset.mem_filter.1 hh).1).symm
    rw [hcongr, ← Finset.card_biUnion]
    · congr 1
      ext g
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hg, him⟩
        refine ⟨res_ML g, ⟨hres_frob g hg, ?_⟩, hg, rfl⟩
        have hres_eq : ((res_ML g (P.rootNegDelta (P.placeRow s τ)) : L) : ℂ) =
            (g (incl_LM (P.rootNegDelta (P.placeRow s τ))) : ℂ) :=
          restrictGalC_apply hLM g (P.rootNegDelta (P.placeRow s τ))
        rwa [hres_eq]
      · rintro ⟨h, ⟨_, him⟩, hg, rfl⟩
        refine ⟨hg, ?_⟩
        have hres_eq : ((res_ML g (P.rootNegDelta (P.placeRow s τ)) : L) : ℂ) =
            (g (incl_LM (P.rootNegDelta (P.placeRow s τ))) : ℂ) :=
          restrictGalC_apply hLM g (P.rootNegDelta (P.placeRow s τ))
        rwa [← hres_eq]
    · intro h₁ _ h₂ _ hne
      exact Finset.disjoint_filter.2 fun _ _ e1 e2 ↦ hne (e1.symm.trans e2)
  have hden : (New.frobCoset e_M n).card =
      (New.frobCoset e_L n).card *
        Nat.card (New.inertiaSubgroup e_M ⊓ H_L : Subgroup Gal(M / ℚ)) := by
    rw [New.card_frobCoset, New.card_frobCoset, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, mul_comm, hcard_I_prod]
  rw [hnum, hden, Nat.cast_mul, Nat.cast_mul]
  have hpos_k : (Nat.card (New.inertiaSubgroup e_M ⊓ H_L : Subgroup Gal(M / ℚ)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.card_pos (α := (New.inertiaSubgroup e_M ⊓ H_L : Subgroup Gal(M / ℚ)))).ne'
  exact mul_div_mul_right _ _ hpos_k

/-- Frobenius-row occupancy count `d_row k` above `w = placeOfEmb (ιₚ ∘ Φ τ)`: the number of CM
marks `l : InfinitePlace (P.E s)` satisfying `redEmb p (Φ l) = redEmb p (Φ τ) ^ (p ^ k)` for
`k < inertiaDeg w`, and `0` for `k ≥ inertiaDeg w`. -/
def cmRowOccupancy (P : New.Parameters kBase) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (τ : InfinitePlace (P.E s)) (k : ℕ) : ℕ :=
  if k < (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal.inertiaDeg ℤ then
    (Finset.univ.filter fun l : InfinitePlace (P.E s) ↦
      ∀ a : 𝓞 (P.E s), reducedCMEmbedding p (New.Φ l) a =
        reducedCMEmbedding p (New.Φ τ) a ^ p ^ k).card
  else 0

/-- `frobAtEmb e_M` belongs to `decompSubgroup e_M`. -/
private lemma frobAtEmb_mem_decompSubgroup {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]
    {p : ℕ} [hp : Fact p.Prime] (e_M : M →ₐ[ℚ] PadicAlgCl p) :
    New.frobAtEmb e_M ∈ New.decompSubgroup e_M := by
  rw [New.mem_decompSubgroup_iff_placeOfEmb_eq]
  ext a
  rw [New.mem_placeOfEmb, New.mem_placeOfEmb]
  have hspec := New.frobAtEmb_spec e_M a
  change ‖e_M (New.frobAtEmb e_M (a : M))‖ < 1 ↔ ‖e_M (a : M)‖ < 1
  have hpow : ‖e_M (a : M) ^ p‖ < 1 ↔ ‖e_M (a : M)‖ < 1 := by
    rw [norm_pow]
    exact ⟨fun h ↦ by by_contra hge; exact not_lt_of_ge (one_le_pow₀ (not_lt.1 hge)) h,
      fun h ↦ pow_lt_one₀ (norm_nonneg _) h hp.out.ne_zero⟩
  rw [← hpow]
  constructor
  · intro hlt
    have heq : e_M (a : M) ^ p = e_M (New.frobAtEmb e_M (a : M)) +
        (-(e_M (New.frobAtEmb e_M (a : M)) - e_M (a : M) ^ p)) := by ring
    rw [heq]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hlt (by rwa [norm_neg]))
  · intro hlt
    have heq : e_M (New.frobAtEmb e_M (a : M)) = e_M (a : M) ^ p +
        (e_M (New.frobAtEmb e_M (a : M)) - e_M (a : M) ^ p) := by ring
    rw [heq]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hlt hspec)

/-- Fiber cardinality of `g ↦ g ∘ incl_EM` on `New.frobCoset e_M k` over any Galois `M / ℚ`
and embedded subfield `E →ₐ[ℚ] M`. -/
private lemma card_filter_frobCoset_comp_eq {M E : Type} [Field M] [NumberField M] [IsGalois ℚ M]
    [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
    (e_M : M →ₐ[ℚ] PadicAlgCl p) (incl_EM : E →ₐ[ℚ] M) (k : ℕ)
    {g₁ : Gal(M / ℚ)} (hg₁ : g₁ ∈ New.frobCoset e_M k) :
    let H_E : Subgroup Gal(M / ℚ) :=
      { carrier := {g | ∀ x : E, g (incl_EM x) = incl_EM x}
        one_mem' := fun _ ↦ rfl
        mul_mem' := fun {a b} ha hb x ↦ by change a (b (incl_EM x)) = incl_EM x; rw [hb x, ha x]
        inv_mem' := fun {a} ha x ↦ by
          change a.symm (incl_EM x) = incl_EM x
          exact a.injective (by rw [AlgEquiv.apply_symm_apply, ha x]) }
    ((New.frobCoset e_M k).filter fun g ↦ g.toAlgHom.comp incl_EM = g₁.toAlgHom.comp incl_EM).card =
      Nat.card (New.inertiaSubgroup e_M ⊓ H_E : Subgroup Gal(M / ℚ)) := by
  intro H_E
  have hg₁_dec : g₁ ∈ New.decompSubgroup e_M := by
    have hi1 := (New.mem_frobCoset_iff_mul_inv_mem_inertia e_M k g₁).1 hg₁
    have hfrob_dec : New.frobAtEmb e_M ^ k ∈ New.decompSubgroup e_M :=
      (New.decompSubgroup e_M).pow_mem (frobAtEmb_mem_decompSubgroup e_M) k
    have := (New.decompSubgroup e_M).mul_mem (New.inertiaSubgroup_le_decompSubgroup e_M hi1) hfrob_dec
    simpa [mul_assoc] using this
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun ⟨g, hg⟩ ↦
        ⟨g₁⁻¹ * g, by
          have hgm := (Finset.mem_filter.1 hg).1
          have hge := (Finset.mem_filter.1 hg).2
          have hi1 := (New.mem_frobCoset_iff_mul_inv_mem_inertia e_M k g).1 hgm
          have hi2 := (New.mem_frobCoset_iff_mul_inv_mem_inertia e_M k g₁).1 hg₁
          have hmul : g * g₁⁻¹ ∈ New.inertiaSubgroup e_M := by
            simpa [mul_assoc] using (New.inertiaSubgroup e_M).mul_mem hi1 ((New.inertiaSubgroup e_M).inv_mem hi2)
          have hin : g₁⁻¹ * g ∈ New.inertiaSubgroup e_M := by
            have hc := conj_mem_inertiaSubgroup e_M hg₁_dec hmul
            simpa [mul_assoc] using hc
          have hHE : g₁⁻¹ * g ∈ H_E := by
            intro x
            apply g₁.injective
            have h1 : g₁ ((g₁⁻¹ * g) (incl_EM x)) = g (incl_EM x) := by
              change g₁ (g₁⁻¹ (g (incl_EM x))) = _; simp
            rw [h1]
            exact AlgHom.congr_fun hge x
          exact ⟨hin, hHE⟩⟩
      invFun := fun ⟨h, hh⟩ ↦
        ⟨g₁ * h, Finset.mem_filter.2 ⟨by
          have hconj := conj_mem_inertiaSubgroup e_M ((New.decompSubgroup e_M).inv_mem hg₁_dec) hh.1
          have hconj' : g₁ * h * g₁⁻¹ ∈ New.inertiaSubgroup e_M := by
            simpa [inv_inv, mul_assoc] using hconj
          rw [New.mem_frobCoset_iff_mul_inv_mem_inertia]
          have hi2 := (New.mem_frobCoset_iff_mul_inv_mem_inertia e_M k g₁).1 hg₁
          simpa [mul_assoc] using (New.inertiaSubgroup e_M).mul_mem hconj' hi2, by
          ext x
          change g₁ (h (incl_EM x)) = g₁ (incl_EM x)
          rw [hh.2 x]⟩⟩
      left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨h, _⟩ ↦ Subtype.ext (by simp) }

/-- Image cardinality of `g ↦ g ∘ incl_EM` on `New.frobCoset e_M k` equals `ramificationIdx`. -/
private lemma card_image_frobCoset_comp {M E : Type} [Field M] [NumberField M] [IsGalois ℚ M]
    [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
    (e_M : M →ₐ[ℚ] PadicAlgCl p) (incl_EM : E →ₐ[ℚ] M) (k : ℕ) :
    ((New.frobCoset e_M k).image (fun g : Gal(M / ℚ) ↦ g.toAlgHom.comp incl_EM)).card =
      (New.placeOfEmb (e_M.comp incl_EM).toRingHom).asIdeal.ramificationIdx ℤ := by
  let H_E : Subgroup Gal(M / ℚ) :=
    { carrier := {g | ∀ x : E, g (incl_EM x) = incl_EM x}
      one_mem' := fun _ ↦ rfl
      mul_mem' := fun {a b} ha hb x ↦ by change a (b (incl_EM x)) = incl_EM x; rw [hb x, ha x]
      inv_mem' := fun {a} ha x ↦ by
        change a.symm (incl_EM x) = incl_EM x
        exact a.injective (by rw [AlgEquiv.apply_symm_apply, ha x]) }
  have hcard_E_prod :
      Nat.card (New.inertiaSubgroup e_M ⊓ H_E : Subgroup Gal(M / ℚ)) *
          (New.placeOfEmb (e_M.comp incl_EM).toRingHom).asIdeal.ramificationIdx ℤ =
        Nat.card (New.inertiaSubgroup e_M) := by
    have h3 := (New.frobCoset_inter_fixing_card e_M incl_EM 1).2.2
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h3
    exact h3
  have hsum : (New.frobCoset e_M k).card =
      ((New.frobCoset e_M k).image (fun g : Gal(M / ℚ) ↦ g.toAlgHom.comp incl_EM)).card *
        Nat.card (New.inertiaSubgroup e_M ⊓ H_E : Subgroup Gal(M / ℚ)) := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := fun g : Gal(M / ℚ) ↦ g.toAlgHom.comp incl_EM) (s := New.frobCoset e_M k)
      (t := (New.frobCoset e_M k).image (fun g : Gal(M / ℚ) ↦ g.toAlgHom.comp incl_EM))
      (fun g hg ↦ Finset.mem_image_of_mem _ hg)
    rw [hpart]
    have hcongr : ∑ ψ ∈ (New.frobCoset e_M k).image (fun g : Gal(M / ℚ) ↦ g.toAlgHom.comp incl_EM),
        ((New.frobCoset e_M k).filter fun g ↦ g.toAlgHom.comp incl_EM = ψ).card =
      ∑ _ψ ∈ (New.frobCoset e_M k).image (fun g : Gal(M / ℚ) ↦ g.toAlgHom.comp incl_EM),
        Nat.card (New.inertiaSubgroup e_M ⊓ H_E : Subgroup Gal(M / ℚ)) := by
      refine Finset.sum_congr rfl fun ψ hψ ↦ ?_
      obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.1 hψ
      exact card_filter_frobCoset_comp_eq e_M incl_EM k hg₁
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  rw [New.card_frobCoset, ← Nat.card_eq_fintype_card, ← hcard_E_prod, mul_comm] at hsum
  exact Nat.eq_of_mul_eq_mul_right
    (Nat.card_pos (α := (New.inertiaSubgroup e_M ⊓ H_E : Subgroup Gal(M / ℚ)))) hsum.symm

/-- `complexToCp ι` preserves the norm (via `UniformSpace.Completion.norm_coe`, avoiding kernel
unfolding of `NormedAlgebra (PadicAlgCl p) ℂ_[p]`). -/
private lemma norm_complexToCp_eq_norm {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p) (z : ℂ) :
    ‖New.complexToCp ι z‖ = ‖ι z‖ :=
  UniformSpace.Completion.norm_coe (ι z)

private lemma placeOfEmb_emb_comp_toGaloisClosureC (P : New.Parameters kBase) (s : ℕ)
    (ι : New.PrimePadicIso) [New.PadicPlace ι.prime]
    (hι : (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso)
    (τ : InfinitePlace (P.E s)) :
    New.placeOfEmb
      ((ι.emb (New.galoisClosureC (P.E s))).comp
        (New.toGaloisClosureC (P.E s) (New.Φ τ))).toRingHom =
      New.placeOfEmb (New.ιₚ.comp (New.Φ τ)) := by
  have hcomp : ((ι.emb (New.galoisClosureC (P.E s))).comp
      (New.toGaloisClosureC (P.E s) (New.Φ τ))).toRingHom = ι.iso.toRingHom.comp (New.Φ τ) :=
    RingHom.ext fun _ ↦ rfl
  rw [hcomp]
  ext a
  rw [New.mem_placeOfEmb, New.mem_placeOfEmb, RingHom.comp_apply, RingHom.comp_apply, hι,
    norm_complexToCp_eq_norm]
  rfl

private lemma frobCoset_embOf_prod (P : New.Parameters kBase) (s : ℕ)
    (ι : New.PrimePadicIso) [New.PadicPlace ι.prime]
    (hι : (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso)
    (τ : InfinitePlace (P.E s)) :
    let M : IntermediateField ℚ ℂ := New.galoisClosureC (P.E s)
    let incl_EM : P.E s →ₐ[ℚ] M := New.toGaloisClosureC (P.E s) (New.Φ τ)
    let e_M : M →ₐ[ℚ] PadicAlgCl ι.prime := ι.emb M
    let H_E : Subgroup Gal(M / ℚ) :=
      { carrier := {g | ∀ x : P.E s, g (incl_EM x) = incl_EM x}
        one_mem' := fun _ ↦ rfl
        mul_mem' := fun {a b} ha hb x ↦ by change a (b (incl_EM x)) = incl_EM x; rw [hb x, ha x]
        inv_mem' := fun {a} ha x ↦ by
          change a.symm (incl_EM x) = incl_EM x
          exact a.injective (by rw [AlgEquiv.apply_symm_apply, ha x]) }
    Nat.card (New.inertiaSubgroup e_M ⊓ H_E : Subgroup Gal(M / ℚ)) *
        (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal.ramificationIdx ℤ =
      Nat.card (New.inertiaSubgroup e_M) := by
  intro M incl_EM e_M H_E
  have hwE_eq := placeOfEmb_emb_comp_toGaloisClosureC P s ι hι τ
  have h3 := (New.frobCoset_inter_fixing_card e_M incl_EM 1).2.2
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hwE_eq] at h3
  exact h3

private lemma frobCoset_embOf_fiber (P : New.Parameters kBase) (s : ℕ)
    (ι : New.PrimePadicIso) (τ : InfinitePlace (P.E s)) :
    let M : IntermediateField ℚ ℂ := New.galoisClosureC (P.E s)
    let incl_EM : P.E s →ₐ[ℚ] M := New.toGaloisClosureC (P.E s) (New.Φ τ)
    let e_M : M →ₐ[ℚ] PadicAlgCl ι.prime := ι.emb M
    let embOf (g : Gal(M / ℚ)) : P.E s →+* ℂ :=
      M.val.toRingHom.comp (g.toAlgHom.comp incl_EM).toRingHom
    let H_E : Subgroup Gal(M / ℚ) :=
      { carrier := {g | ∀ x : P.E s, g (incl_EM x) = incl_EM x}
        one_mem' := fun _ ↦ rfl
        mul_mem' := fun {a b} ha hb x ↦ by change a (b (incl_EM x)) = incl_EM x; rw [hb x, ha x]
        inv_mem' := fun {a} ha x ↦ by
          change a.symm (incl_EM x) = incl_EM x
          exact a.injective (by rw [AlgEquiv.apply_symm_apply, ha x]) }
    ∀ (k : ℕ) (g₁ : Gal(M / ℚ)), g₁ ∈ New.frobCoset e_M k →
      ((New.frobCoset e_M k).filter fun g ↦ embOf g = embOf g₁).card =
        Nat.card (New.inertiaSubgroup e_M ⊓ H_E : Subgroup Gal(M / ℚ)) := by
  intro M incl_EM e_M embOf H_E k g₁ hg₁
  have hemb_inj : Function.Injective (fun f : P.E s →ₐ[ℚ] M ↦ M.val.toRingHom.comp f.toRingHom) := by
    intro f₁ f₂ h; ext x; exact RingHom.congr_fun h x
  have hfilt : ((New.frobCoset e_M k).filter fun g ↦ embOf g = embOf g₁) =
      ((New.frobCoset e_M k).filter fun g ↦ g.toAlgHom.comp incl_EM = g₁.toAlgHom.comp incl_EM) := by
    ext g
    simp only [Finset.mem_filter, embOf]
    exact and_congr_right fun _ ↦ hemb_inj.eq_iff
  rw [hfilt]
  exact card_filter_frobCoset_comp_eq e_M incl_EM k hg₁

private lemma frobCoset_embOf_card (P : New.Parameters kBase) (s : ℕ)
    (ι : New.PrimePadicIso) [New.PadicPlace ι.prime]
    (hι : (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso)
    (τ : InfinitePlace (P.E s)) :
    let M : IntermediateField ℚ ℂ := New.galoisClosureC (P.E s)
    let incl_EM : P.E s →ₐ[ℚ] M := New.toGaloisClosureC (P.E s) (New.Φ τ)
    let e_M : M →ₐ[ℚ] PadicAlgCl ι.prime := ι.emb M
    let embOf (g : Gal(M / ℚ)) : P.E s →+* ℂ :=
      M.val.toRingHom.comp (g.toAlgHom.comp incl_EM).toRingHom
    ∀ k : ℕ, ((New.frobCoset e_M k).image embOf).card =
      (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal.ramificationIdx ℤ := by
  intro M incl_EM e_M embOf k
  have hwE_eq := placeOfEmb_emb_comp_toGaloisClosureC P s ι hι τ
  have hemb_inj : Function.Injective (fun f : P.E s →ₐ[ℚ] M ↦ M.val.toRingHom.comp f.toRingHom) := by
    intro f₁ f₂ h; ext x; exact RingHom.congr_fun h x
  have himg : (New.frobCoset e_M k).image embOf =
      ((New.frobCoset e_M k).image (fun g : Gal(M / ℚ) ↦ g.toAlgHom.comp incl_EM)).image
        (fun f : P.E s →ₐ[ℚ] M ↦ M.val.toRingHom.comp f.toRingHom) := by
    rw [Finset.image_image]; rfl
  rw [himg, Finset.card_image_of_injective _ hemb_inj, card_image_frobCoset_comp, hwE_eq]

/-- Frobenius-row embeddings of `P.E s` into `ℂ` at exponent `k`. -/
private def cmRowEmbSet (P : New.Parameters kBase) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (τ : InfinitePlace (P.E s)) (k : ℕ) : Finset (P.E s →+* ℂ) :=
  Finset.univ.filter fun ψ : P.E s →+* ℂ ↦
    ∀ a : 𝓞 (P.E s), reducedCMEmbedding p ψ a = reducedCMEmbedding p (New.Φ τ) a ^ p ^ k

private lemma image_frobCoset_subset_cmRowEmbSet (P : New.Parameters kBase) (s : ℕ)
    (ι : New.PrimePadicIso) [New.PadicPlace ι.prime]
    (hι : (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso)
    (τ : InfinitePlace (P.E s)) (k : ℕ) :
    let M : IntermediateField ℚ ℂ := New.galoisClosureC (P.E s)
    let incl_EM : P.E s →ₐ[ℚ] M := New.toGaloisClosureC (P.E s) (New.Φ τ)
    let embOf (g : Gal(M / ℚ)) : P.E s →+* ℂ :=
      M.val.toRingHom.comp (g.toAlgHom.comp incl_EM).toRingHom
    (New.frobCoset (ι.emb M) k).image embOf ⊆ cmRowEmbSet P s ι.prime τ k := by
  intro M incl_EM embOf ψ hψ
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hψ
  rw [cmRowEmbSet, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun a ↦ ?_⟩
  rw [New.mem_frobCoset] at hg
  let aM : 𝓞 M := ⟨incl_EM (a : P.E s), a.2.map incl_EM.toRingHom.toIntAlgHom⟩
  have hlt := hg aM
  have he_g : ι.emb M (g (aM : M)) = ι.iso (embOf g (a : P.E s)) := rfl
  have he_τ : ι.emb M (aM : M) = ι.iso (New.Φ τ (a : P.E s)) := rfl
  rw [map_sub, map_pow, he_g, he_τ, ← map_pow ι.iso, ← map_sub ι.iso] at hlt
  have hlt' : ‖New.ιₚ (((integralCMEmbedding ι.prime (embOf g) a -
      integralCMEmbedding ι.prime (New.Φ τ) a ^ (ι.prime : ℕ) ^ k :
      New.embValRing (p := ι.prime)) : ℂ))‖ < 1 := by
    have heq_sub : ((integralCMEmbedding ι.prime (embOf g) a -
        integralCMEmbedding ι.prime (New.Φ τ) a ^ (ι.prime : ℕ) ^ k :
        New.embValRing (p := ι.prime)) : ℂ) =
        embOf g (a : P.E s) - New.Φ τ (a : P.E s) ^ ((ι.prime : ℕ) ^ k) := by
      rw [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow]; rfl
    rw [heq_sub, hι, norm_complexToCp_eq_norm]
    exact hlt
  have hres0 := (norm_iota_lt_one_iff_residue_eq_zero _).1 hlt'
  rw [map_sub, map_pow, sub_eq_zero] at hres0
  exact hres0

private lemma cmRowEmbSet_place_eq (P : New.Parameters kBase) (s : ℕ)
    (ι : New.PrimePadicIso) [New.PadicPlace ι.prime]
    (hι : (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso)
    (τ : InfinitePlace (P.E s)) (k : ℕ) {ψ : P.E s →+* ℂ}
    (hψ : ψ ∈ cmRowEmbSet P s ι.prime τ k) :
    New.placeOfEmb (ι.iso.toRingHom.comp ψ) = New.placeOfEmb (New.ιₚ.comp (New.Φ τ)) := by
  have hrow := (Finset.mem_filter.1 hψ).2
  ext a
  rw [New.mem_placeOfEmb, New.mem_placeOfEmb]
  change ‖ι.iso (ψ (a : P.E s))‖ < 1 ↔ ‖New.ιₚ (New.Φ τ (a : P.E s))‖ < 1
  have hnorm : ‖New.ιₚ (ψ (a : P.E s))‖ = ‖ι.iso (ψ (a : P.E s))‖ := by
    rw [hι]; exact norm_complexToCp_eq_norm ι.iso _
  rw [← hnorm]
  have hiff (φ : P.E s →+* ℂ) :
      ‖New.ιₚ (φ (a : P.E s))‖ < 1 ↔ reducedCMEmbedding ι.prime φ a = 0 :=
    norm_iota_lt_one_iff_residue_eq_zero (integralCMEmbedding ι.prime φ a)
  rw [hiff ψ, hiff (New.Φ τ), hrow a, pow_eq_zero_iff (pow_ne_zero k ι.prime.prop.ne_zero)]

private lemma cmRowEmbSet_pairwiseDisjoint (P : New.Parameters kBase) (s : ℕ)
    (ι : New.PrimePadicIso) [New.PadicPlace ι.prime] (τ : InfinitePlace (P.E s)) :
    let wE := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
    Set.PairwiseDisjoint (Finset.range (wE.asIdeal.inertiaDeg ℤ) : Set ℕ)
      (cmRowEmbSet P s ι.prime τ) := by
  intro wE k₁ hk₁ k₂ hk₂ hne
  change Disjoint (cmRowEmbSet P s ι.prime τ k₁) (cmRowEmbSet P s ι.prime τ k₂)
  rw [Finset.disjoint_left]
  intro ψ hψ₁ hψ₂
  have h1 := (Finset.mem_filter.1 hψ₁).2
  have h2 := (Finset.mem_filter.1 hψ₂).2
  have hq_natCard : Nat.card (𝓞 (P.E s) ⧸ wE.asIdeal) = (ι.prime : ℕ) ^ wE.asIdeal.inertiaDeg ℤ := by
    have hq := wE.q_eq_pow_inertiaDeg (New.natCast_mem_placeOfEmb (σ := New.ιₚ.comp (New.Φ τ)))
    rw [New.FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply] at hq
    exact hq
  have hfield_wE : IsField (𝓞 (P.E s) ⧸ wE.asIdeal) :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient wE.asIdeal).1 wE.isMaximal
  obtain ⟨u, hu_ne⟩ := finiteField_exists_pow_pow_ne hfield_wE ι.prime.prop hq_natCard
    (Finset.mem_range.1 hk₁) (Finset.mem_range.1 hk₂) hne
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective u
  have hEq := (h1 a).symm.trans (h2 a)
  have hcm : reducedCMEmbedding ι.prime (New.Φ τ) a = cmPrimeResidue ι.prime (New.Φ τ) u := by
    rw [← ha]; rfl
  rw [hcm, ← map_pow, ← map_pow] at hEq
  exact hu_ne (ringHom_injective_of_isField hfield_wE (cmPrimeResidue ι.prime (New.Φ τ)) hEq)

private lemma card_emb_placeOfEmb_eq_localDeg_of (E : Type) [Field E] [NumberField E]
    (ι : New.PrimePadicIso) {wE : New.FinPlace E} (hwE : wE ∈ New.finPlacesAbove E ι.prime) :
    (Finset.univ.filter fun ψ : E →+* ℂ ↦ New.placeOfEmb (ι.iso.toRingHom.comp ψ) = wE).card =
      wE.asIdeal.ramificationIdx ℤ * wE.asIdeal.inertiaDeg ℤ := by
  have hcard_alg := New.card_filter_placeOfEmb_eq_localDeg E (p := ι.prime) hwE
  change _ = wE.localDeg
  rw [← hcard_alg]
  have htoRing (f : E →+* PadicAlgCl ι.prime) : f.toRatAlgHom.toRingHom = f :=
    RingHom.ext fun _ ↦ rfl
  refine Finset.card_bij (fun ψ _ ↦ (ι.iso.toRingHom.comp ψ).toRatAlgHom) ?_ ?_ ?_
  · intro ψ hψ
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [htoRing]
    exact (Finset.mem_filter.1 hψ).2
  · intro ψ₁ _ ψ₂ _ heq
    ext x
    exact ι.iso.injective (AlgHom.congr_fun heq x)
  · intro φ hφ
    refine ⟨ι.iso.symm.toRingHom.comp φ.toRingHom, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hcomp : ι.iso.toRingHom.comp (ι.iso.symm.toRingHom.comp φ.toRingHom) = φ.toRingHom := by
        ext x; exact ι.iso.apply_symm_apply (φ x)
      rw [hcomp]; exact (Finset.mem_filter.1 hφ).2
    · ext x; exact ι.iso.apply_symm_apply (φ x)

private lemma card_emb_placeOfEmb_eq_localDeg (P : New.Parameters kBase) (s : ℕ)
    (ι : New.PrimePadicIso) [New.PadicPlace ι.prime] (τ : InfinitePlace (P.E s)) :
    let wE := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
    (Finset.univ.filter fun ψ : P.E s →+* ℂ ↦ New.placeOfEmb (ι.iso.toRingHom.comp ψ) = wE).card =
      wE.asIdeal.ramificationIdx ℤ * wE.asIdeal.inertiaDeg ℤ :=
  card_emb_placeOfEmb_eq_localDeg_of (P.E s) ι
    ((New.mem_finPlacesAbove_iff ι.prime.prop).2
      (New.natCast_mem_placeOfEmb (σ := New.ιₚ.comp (New.Φ τ))))

private lemma cmRowEmbSet_mod (P : New.Parameters kBase) (s : ℕ)
    (ι : New.PrimePadicIso) [New.PadicPlace ι.prime] (τ : InfinitePlace (P.E s)) (n : ℕ) :
    let wE := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
    cmRowEmbSet P s ι.prime τ n = cmRowEmbSet P s ι.prime τ (n % wE.asIdeal.inertiaDeg ℤ) := by
  intro wE
  have hq_natCard : Nat.card (𝓞 (P.E s) ⧸ wE.asIdeal) = (ι.prime : ℕ) ^ wE.asIdeal.inertiaDeg ℤ := by
    have hq := wE.q_eq_pow_inertiaDeg (New.natCast_mem_placeOfEmb (σ := New.ιₚ.comp (New.Φ τ)))
    rw [New.FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply] at hq
    exact hq
  have hfield_wE : IsField (𝓞 (P.E s) ⧸ wE.asIdeal) :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient wE.asIdeal).1 wE.isMaximal
  ext ψ
  simp only [cmRowEmbSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall_congr' fun a ↦ ?_
  have hcm : reducedCMEmbedding ι.prime (New.Φ τ) a =
      cmPrimeResidue ι.prime (New.Φ τ) (Ideal.Quotient.mk wE.asIdeal a) := rfl
  rw [hcm, ← map_pow (cmPrimeResidue ι.prime (New.Φ τ)),
    ← map_pow (cmPrimeResidue ι.prime (New.Φ τ)),
    finiteField_pow_pow_mod hfield_wE hq_natCard (Ideal.Quotient.mk wE.asIdeal a) n]

/-- Exact image of `frobCoset (ι.emb M) n` under `g ↦ M.val ∘ g ∘ incl_EM` equals the
`(n % r)`-th Frobenius residue row `cmRowEmbSet P s ι.prime τ (n % r)`. -/
private lemma image_frobCoset_eq_rowSet (P : New.Parameters kBase) (s : ℕ)
    (ι : New.PrimePadicIso) [New.PadicPlace ι.prime]
    (hι : (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso)
    (τ : InfinitePlace (P.E s)) (n : ℕ) :
    let wE := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
    let r : ℕ := wE.asIdeal.inertiaDeg ℤ
    let M : IntermediateField ℚ ℂ := New.galoisClosureC (P.E s)
    let incl_EM : P.E s →ₐ[ℚ] M := New.toGaloisClosureC (P.E s) (New.Φ τ)
    let embOf (g : Gal(M / ℚ)) : P.E s →+* ℂ :=
      M.val.toRingHom.comp (g.toAlgHom.comp incl_EM).toRingHom
    (New.frobCoset (ι.emb M) n).image embOf = cmRowEmbSet P s ι.prime τ (n % r) := by
  intro wE r M incl_EM embOf
  let ram : ℕ := wE.asIdeal.ramificationIdx ℤ
  have hcard_image := frobCoset_embOf_card P s ι hι τ
  have himg_sub (k : ℕ) := image_frobCoset_subset_cmRowEmbSet P s ι hι τ k
  have hrow_disj := cmRowEmbSet_pairwiseDisjoint P s ι τ
  have htot_wE := card_emb_placeOfEmb_eq_localDeg P s ι τ
  have hrow_card (k : ℕ) (hk : k < r) : (cmRowEmbSet P s ι.prime τ k).card = ram := by
    have hge (j : ℕ) (_ : j ∈ Finset.range r) : ram ≤ (cmRowEmbSet P s ι.prime τ j).card :=
      le_trans (le_of_eq (hcard_image j).symm) (Finset.card_le_card (himg_sub j))
    have hsum_le : ∑ j ∈ Finset.range r, (cmRowEmbSet P s ι.prime τ j).card ≤
        ∑ _j ∈ Finset.range r, ram := by
      have h1 : ∑ _j ∈ Finset.range r, ram = ram * r := by simp [mul_comm]
      rw [h1, ← Finset.card_biUnion hrow_disj, ← htot_wE]
      refine Finset.card_le_card fun ψ hψ ↦ ?_
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 hψ
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, cmRowEmbSet_place_eq P s ι hι τ j hj⟩
    have hsum_ge : ∑ _j ∈ Finset.range r, ram ≤
        ∑ j ∈ Finset.range r, (cmRowEmbSet P s ι.prime τ j).card :=
      Finset.sum_le_sum hge
    exact ((Finset.sum_eq_sum_iff_of_le hge).1 (le_antisymm hsum_ge hsum_le) k
      (Finset.mem_range.2 hk)).symm
  have hr_pos : 0 < r := wE.asIdeal.inertiaDeg_pos ℤ
  refine Finset.eq_of_subset_of_card_le (by rw [← cmRowEmbSet_mod P s ι τ n]; exact himg_sub n) ?_
  rw [hrow_card (n % r) (Nat.mod_lt n hr_pos), hcard_image n]

/-- **Exact all-prime pointwise identity between `CarryWeight.radius` row occupancy and
`P.exitFractionAt`:** for EVERY totally real `kBase`, EVERY `P : Parameters kBase`, EVERY stage `s`,
EVERY prime reading `ι : PrimePadicIso` (including `p = 2`, `p ∣ discr kBase`, `p ∣ P.q₁ s`, and
`p = P.d`!), EVERY CM mark `τ : InfinitePlace (P.E s)`, and EVERY `n ≠ 0`,
`1 - cmRowOccupancy P s ι.prime τ (n % r) / ram = P.exitFractionAt ι.prime n (P.placeRow s τ) w`. -/
theorem one_sub_rowCost_eq_exitFractionAt (P : New.Parameters kBase) (s : ℕ)
    (ι : New.PrimePadicIso) [New.PadicPlace ι.prime]
    (hι : (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso)
    (τ : InfinitePlace (P.E s)) {n : ℕ} (hn : n ≠ 0) :
    let wE := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
    let r : ℕ := wE.asIdeal.inertiaDeg ℤ
    let ram : ℕ := wE.asIdeal.ramificationIdx ℤ
    let incl := IsScalarTower.toAlgHom ℚ
      (NumberField.maximalRealSubfield (New.galoisClosureC P.F)) (New.galoisClosureC P.F)
    let w := New.FinPlace.comap incl.toRingHom (ι.placeBelow (New.galoisClosureC P.F))
    1 - (cmRowOccupancy P s ι.prime τ (n % r) : ℝ) / (ram : ℝ) =
      P.exitFractionAt ι.prime n (P.placeRow s τ) w := by
  intro wE r ram incl w
  let p : ℕ := ι.prime
  let d_row := cmRowOccupancy P s ι.prime τ
  let M : IntermediateField ℚ ℂ := New.galoisClosureC (P.E s)
  let L : IntermediateField ℚ ℂ := New.galoisClosureC P.F
  have hLM : L ≤ M := New.galoisClosureC_le_of_algHom (IsScalarTower.toAlgHom ℚ P.F (P.E s))
  let incl_LM : L →ₐ[ℚ] M := IntermediateField.inclusion hLM
  let incl_EM : P.E s →ₐ[ℚ] M := New.toGaloisClosureC (P.E s) (New.Φ τ)
  let e_M : M →ₐ[ℚ] PadicAlgCl p := ι.emb M
  have hexit_eq_M := frobCoset_restrict_exitFraction_eq P s ι τ hn
  let embOf (g : Gal(M / ℚ)) : P.E s →+* ℂ :=
    M.val.toRingHom.comp (g.toAlgHom.comp incl_EM).toRingHom
  let H_E : Subgroup Gal(M / ℚ) :=
    { carrier := {g | ∀ x : P.E s, g (incl_EM x) = incl_EM x}
      one_mem' := fun _ ↦ rfl
      mul_mem' := fun {a b} ha hb x ↦ by change a (b (incl_EM x)) = incl_EM x; rw [hb x, ha x]
      inv_mem' := fun {a} ha x ↦ by
        change a.symm (incl_EM x) = incl_EM x
        exact a.injective (by rw [AlgEquiv.apply_symm_apply, ha x]) }
  have hcard_E_prod := frobCoset_embOf_prod P s ι hι τ
  have hfiber_E := frobCoset_embOf_fiber P s ι τ
  let rowSet (k : ℕ) : Finset (P.E s →+* ℂ) := cmRowEmbSet P s ι.prime τ k
  have himg_eq_row : (New.frobCoset e_M n).image embOf = rowSet (n % r) :=
    image_frobCoset_eq_rowSet P s ι hι τ n
  -- Identify `incl_EM (P.rE s) = incl_LM (P.rootNegDelta (P.placeRow s τ))` and relate positive `im` to `d_row`.
  have hrE_eq : incl_EM (P.rE s) = incl_LM (P.rootNegDelta (P.placeRow s τ)) := by
    apply Subtype.ext
    change New.Φ τ (P.rE s) = (P.rootNegDelta (P.placeRow s τ) : ℂ)
    exact P.phi_rE s τ
  have him_ne_zero (g : Gal(M / ℚ)) :
      (g (incl_LM (P.rootNegDelta (P.placeRow s τ))) : ℂ).im ≠ 0 := by
    have hres_eq : ((restrictGalC hLM g (P.rootNegDelta (P.placeRow s τ)) : L) : ℂ) =
        (g (incl_LM (P.rootNegDelta (P.placeRow s τ))) : ℂ) :=
      restrictGalC_apply hLM g (P.rootNegDelta (P.placeRow s τ))
    rw [← hres_eq]
    rcases P.gal_rootNegDelta_eq_or_neg (restrictGalC hLM g) (P.placeRow s τ) with hpos | hneg
    · rw [hpos]; exact (P.rootNegDelta_im_pos _).ne'
    · rw [hneg, NegMemClass.coe_neg, Complex.neg_im]; exact neg_ne_zero.2 (P.rootNegDelta_im_pos _).ne'
  have hpos_card_row :
      ((rowSet (n % r)).filter fun ψ ↦ 0 < (ψ (P.rE s)).im).card = d_row (n % r) := by
    have hr_pos : 0 < r := wE.asIdeal.inertiaDeg_pos ℤ
    dsimp only [d_row, cmRowOccupancy]
    rw [ite_eq_left (Nat.mod_lt n hr_pos)]
    refine Finset.card_bij (fun ψ _ ↦ InfinitePlace.mk ψ) ?_ ?_ ?_
    · intro ψ hψ
      have hrow := (Finset.mem_filter.1 (Finset.mem_filter.1 hψ).1).2
      have him := (Finset.mem_filter.1 hψ).2
      have hψ_eq : ψ = New.Φ (InfinitePlace.mk ψ) := P.embOfPlace_eq_of_mk_eq s rfl him
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a ↦ by rw [← hψ_eq]; exact hrow a⟩
    · intro ψ₁ hψ₁ ψ₂ hψ₂ hmk
      have him1 := (Finset.mem_filter.1 hψ₁).2
      have him2 := (Finset.mem_filter.1 hψ₂).2
      rw [P.embOfPlace_eq_of_mk_eq s rfl him1, P.embOfPlace_eq_of_mk_eq s rfl him2, hmk]
    · intro l hl
      refine ⟨New.Φ l, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 hl).2⟩, P.phi_rE_im_pos s l⟩, New.mk_Φ l⟩
  have hpos_card_M :
      ((New.frobCoset e_M n).filter fun g ↦
        0 < (g (incl_LM (P.rootNegDelta (P.placeRow s τ))) : ℂ).im).card =
      d_row (n % r) * Nat.card (New.inertiaSubgroup e_M ⊓ H_E : Subgroup Gal(M / ℚ)) := by
    rw [← hpos_card_row, ← smul_eq_mul, ← Finset.sum_const]
    have hcongr : ∑ ψ ∈ (rowSet (n % r)).filter fun ψ ↦ 0 < (ψ (P.rE s)).im,
        Nat.card (New.inertiaSubgroup e_M ⊓ H_E : Subgroup Gal(M / ℚ)) =
      ∑ ψ ∈ (rowSet (n % r)).filter fun ψ ↦ 0 < (ψ (P.rE s)).im,
        ((New.frobCoset e_M n).filter fun g ↦ embOf g = ψ).card := by
      refine Finset.sum_congr rfl fun ψ hψ ↦ ?_
      have hmem : ψ ∈ (New.frobCoset e_M n).image embOf := himg_eq_row.symm ▸ (Finset.mem_filter.1 hψ).1
      obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.1 hmem
      exact (hfiber_E n g₁ hg₁).symm
    rw [hcongr, ← Finset.card_biUnion]
    · congr 1
      ext g
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hg, him⟩
        refine ⟨embOf g, ⟨himg_eq_row ▸ Finset.mem_image_of_mem embOf hg, ?_⟩, hg, rfl⟩
        change 0 < (g (incl_EM (P.rE s)) : ℂ).im
        rwa [hrE_eq]
      · rintro ⟨ψ, ⟨_, him⟩, hg, hψg⟩
        refine ⟨hg, ?_⟩
        rw [← hrE_eq]
        change 0 < (embOf g (P.rE s)).im
        rwa [hψg]
    · intro ψ₁ _ ψ₂ _ hne
      exact Finset.disjoint_filter.2 fun _ _ e1 e2 ↦ hne (e1.symm.trans e2)
  -- Combine `im < 0` + `0 < im` = `card (frobCoset e_M n)`.
  have hpart_im :
      ((New.frobCoset e_M n).filter fun g ↦
        (g (incl_LM (P.rootNegDelta (P.placeRow s τ))) : ℂ).im < 0).card +
      ((New.frobCoset e_M n).filter fun g ↦
        0 < (g (incl_LM (P.rootNegDelta (P.placeRow s τ))) : ℂ).im).card =
      (New.frobCoset e_M n).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
    congr 1
    ext g
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hg ↦
      (lt_or_gt_of_ne (him_ne_zero g)).elim (fun h ↦ Or.inl ⟨hg, h⟩) (fun h ↦ Or.inr ⟨hg, h⟩)⟩
  rw [← hexit_eq_M]
  have hpos_M : ((New.frobCoset e_M n).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (New.card_frobCoset_pos e_M n).ne'
  have hram_ne : (ram : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (wE.asIdeal.ramificationIdx_pos ℤ).ne'
  have hden_M : ((New.frobCoset e_M n).card : ℝ) =
      (Nat.card (New.inertiaSubgroup e_M ⊓ H_E : Subgroup Gal(M / ℚ)) : ℝ) * (ram : ℝ) := by
    rw [New.card_frobCoset, ← Nat.card_eq_fintype_card, ← hcard_E_prod, Nat.cast_mul]
  have hpart_R :
      (((New.frobCoset e_M n).filter fun g ↦
          (g (incl_LM (P.rootNegDelta (P.placeRow s τ))) : ℂ).im < 0).card : ℝ) +
      (d_row (n % r) : ℝ) * (Nat.card (New.inertiaSubgroup e_M ⊓ H_E : Subgroup Gal(M / ℚ)) : ℝ) =
      ((New.frobCoset e_M n).card : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hpart_im
    rw [Nat.cast_add, hpos_card_M, Nat.cast_mul] at h
    exact h
  rw [eq_div_iff hpos_M]
  have hmul_eq : (1 - (d_row (n % r) : ℝ) / (ram : ℝ)) * ((New.frobCoset e_M n).card : ℝ) =
      ((New.frobCoset e_M n).card : ℝ) -
      (d_row (n % r) : ℝ) * (Nat.card (New.inertiaSubgroup e_M ⊓ H_E : Subgroup Gal(M / ℚ)) : ℝ) := by
    rw [hden_M]
    field_simp [hram_ne]
  linarith [hmul_eq, hpart_R]

/-- **Exact all-prime `CarryWeight.radius` ↔ `P.exitFractionAt` series identity:**
for EVERY totally real `kBase`, EVERY `P : Parameters kBase`, EVERY stage `s`, EVERY prime reading
`ι : PrimePadicIso` (including `p = 2`, `p ∣ discr kBase`, `p ∣ P.q₁ s`, and `p = P.d`!), and EVERY
CM mark `τ : InfinitePlace (P.E s)`,
```
1 / (p - 1) - CarryWeight.radius p r (rowCost d_row ram) 0 =
  ∑' n : ℕ, P.exitFractionAt p n (P.placeRow s τ) w / p ^ n.
```
-/
theorem one_div_sub_carryWeightRadius_eq_tsum_exitFractionAt
    (P : New.Parameters kBase) (s : ℕ) (ι : New.PrimePadicIso)
    [New.PadicPlace ι.prime] (hι : (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso)
    (τ : InfinitePlace (P.E s)) :
    let wE := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
    let r : ℕ := wE.asIdeal.inertiaDeg ℤ
    let ram : ℕ := wE.asIdeal.ramificationIdx ℤ
    let incl := IsScalarTower.toAlgHom ℚ
      (NumberField.maximalRealSubfield (New.galoisClosureC P.F)) (New.galoisClosureC P.F)
    let w := New.FinPlace.comap incl.toRingHom (ι.placeBelow (New.galoisClosureC P.F))
    1 / (((ι.prime : ℕ) : ℝ) - 1) -
        ((New.CarryWeight.radius ι.prime r (rowCost (cmRowOccupancy P s ι.prime τ) ram) 0 : ℚ) : ℝ) =
      ∑' n : ℕ, P.exitFractionAt ι.prime n (P.placeRow s τ) w / ((ι.prime : ℕ) : ℝ) ^ n := by
  intro wE r ram incl w
  rw [one_div_sub_carryWeightRadius_eq_tsum (p := ι.prime) (wE.asIdeal.inertiaDeg_pos ℤ)
    (rowCost (cmRowOccupancy P s ι.prime τ) ram)]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp [P.exitFractionAt_zero]
  · rw [ite_eq_right hn]
    congr 1
    have hpt := one_sub_rowCost_eq_exitFractionAt P s ι hι τ hn
    dsimp only [rowCost]
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    exact hpt

/-- **Combined Physical Equation (5) in Exact Exit-Rate Form (ALL primes `p`, ramified & unramified!):**
on ANY `CubicalFibreModel` with `(u, mark, dim)`, at EVERY prime reading `ι : PrimePadicIso`
(including `p = 2`, `p ∣ discr kBase`, `p ∣ P.q₁ s`, and `p = P.d`!) and EVERY mark `τ`, supplies
BOTH `HasPhysicalCharacterValuation (ι.prime) τ A` AND the exact identification of its valuation
exponent with the all-prime inertia-averaged exit rate
`∑' n : ℕ, P.exitFractionAt ι.prime n (P.placeRow s τ) w / (ι.prime : ℝ) ^ n`. -/
theorem exists_physicalCharacterValuation_and_exitRateAt
    {P : New.Parameters kBase} {s : ℕ}
    {K : Type} [Field K] {σ : K →+* ℂ}
    {M : ERH.VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    [ModuleObj (𝓞 (P.E s)) M.group]
    (u : New.Uniformisation ((Over.pullback (complexBase σ)).obj M.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (mark : ∀ (a : 𝓞 (P.E s)) (γ : Unit → P.E s),
      u.expMap (New.realImage (a.val • γ)) = a • u.expMap (New.realImage γ))
    (dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) M.group.hom)
    (ι : New.PrimePadicIso) [New.PadicPlace ι.prime]
    (hι : (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso)
    (τ : InfinitePlace (P.E s)) :
    let wE := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
    let r : ℕ := wE.asIdeal.inertiaDeg ℤ
    let ram : ℕ := wE.asIdeal.ramificationIdx ℤ
    let incl := IsScalarTower.toAlgHom ℚ
      (NumberField.maximalRealSubfield (New.galoisClosureC P.F)) (New.galoisClosureC P.F)
    let w := New.FinPlace.comap incl.toRingHom (ι.placeBelow (New.galoisClosureC P.F))
    HasPhysicalCharacterValuation (P := P) (s := s) ι.prime τ
      ((Over.pullback (integralBase σ ι.prime)).obj M.group) ∧
    1 / (((ι.prime : ℕ) : ℝ) - 1) -
        ((New.CarryWeight.radius ι.prime r (rowCost (cmRowOccupancy P s ι.prime τ) ram) 0 : ℚ) : ℝ) =
      ∑' n : ℕ, P.exitFractionAt ι.prime n (P.placeRow s τ) w / ((ι.prime : ℕ) : ℝ) ^ n :=
  ⟨exists_physicalCharacterValuation_at_mark u mark dim ι.prime τ,
   one_div_sub_carryWeightRadius_eq_tsum_exitFractionAt P s ι hι τ⟩

end RadiusExitFraction

end ERH.GeometricSuppliers

end
