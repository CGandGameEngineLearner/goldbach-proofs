import Lib.Adelic.AutomorphicForms.PAdicGauge
import Lib.Weil.Construction.CanonicalTheta
import Lib.Weil.Construction.ThetaDictionary
import Lib.Weil.MixedModel.ThetaInvariance

/-!
# Primitive vacuum unit readings, span invariance, and `2`-torsion content one

This file establishes general CM-field (`[Field E] [CMType E] [WeilData E]`) primitivity lemmas
for rank-`n` external powers `a ^ |n| • V.vacElem` of the Weil vacuum vector at every prime `p`
and `p`-adic place `[PadicPlace p]`:

* `New.Space.exists_smul_vacElem_norm_eq_one`: a rank-one `p`-adic unit reading lifts to a
  rank-`n` `p`-adic unit reading on any standard definite space `V` (`primitive-vacuum-constructor.md`
  §3 eq. (3)).
* `New.Space.norm_div_le_one_of_primitive_at_place`,
  `New.Space.norm_div_eq_one_of_primitive_at_place`: any `p`-integral rank-one vacuum scalar is an
  `embValRing`-multiple of any `p`-primitive scalar, and any two `p`-primitive scalars differ by a
  `p`-adic unit.
* `New.Space.span_finHeisenbergOp_smul_vacElem_le`,
  `New.Space.span_finHeisenbergOp_smul_vacElem_eq_of_primitive`: exact `embValRing`-span
  invariance of `{V.finHeisenbergOp x (a ^ |n| • V.vacElem) | x ∈ S}` across all `p`-primitive
  rank-one vacuum scalars (`primitive-vacuum-constructor.md` §7 eq. (6)).
* `New.Space.exists_finset_twoTorsion_pow_four_le`,
  `New.Space.exists_finset_threeTorsion_pow_nine_le`: **the content inequalities** — for a fixed
  finite set `T` of points of order two (three), every value of `a • vacElem` satisfies
  `‖a v(x₀)‖ ^ 4 ≤ ‖a v(y)‖ * B ^ 3` (`^ 9`, `B ^ 8`) for some `y ∈ T` and every bound `B` of the
  values, at every odd prime (every prime `≠ 3`), with no integrality or unit hypothesis.
* `New.Space.exists_twoTorsion_norm_eq_one_of_primitive`: **all-CM-field `2`-torsion content-one
  theorem at every odd prime `p ≠ 2`** proved purely from the `4 × 4` rational Hadamard involution
  `H₄ ∈ U(4)(E)` without Mumford's theorem — if `a • vacElem` is `p`-integral and attains `p`-adic
  norm `1` at any finite adelic point, then `a • entireTheta vacElem` attains `p`-adic norm `1` at
  some rational `2`-torsion point `γ₂` (`2 • γ₂ ∈ idealLattice E Unit`).
-/

noncomputable section

namespace New.Space

open Fintype Matrix NumberField Submodule

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- **Rank-`n` unit reading from a rank-one unit reading (`primitive-vacuum-constructor.md` §3
eq. (3)):** for any standard space `V` of rank `n`, any prime `p` with `[PadicPlace p]`, and any
scalar `a : ℂ` whose rank-one vacuum `a • vacElem` attains `p`-adic norm `1` at some finite adelic
point `x₁`, the rank-`n` vacuum `a ^ |n| • V.vacElem` attains `p`-adic norm `1` at the diagonal
point `fun _ ↦ x₁ ()`. -/
theorem exists_smul_vacElem_norm_eq_one {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space E n ε) [V.IsStd] {p : ℕ} [Fact p.Prime] [PadicPlace p] {a : ℂ}
    (ha_unit : ∃ x₁ : Unit → 𝔸f E, ‖ιₚ (a * (stdSpace E Unit).vacElem (finVec x₁))‖ = 1) :
    ∃ x : n → 𝔸f E, ‖ιₚ ((a ^ card n • V.vacElem) (finVec x))‖ = 1 := by
  obtain ⟨x₁, hx₁⟩ := ha_unit
  refine ⟨fun _ ↦ x₁ (), ?_⟩
  have hprod : (a ^ card n • V.vacElem) (finVec fun _ : n ↦ x₁ ()) =
      ∏ _i : n, (a * (stdSpace E Unit).vacElem (finVec x₁)) := by
    simp [Space.smul_apply, vacElem_apply_eq_prod_lineTheta, IsStd.signs_eq_one V,
      IsStd.point_eq_one, finVec, signedSpace, vecAtPoint, mul_pow]
  rw [hprod, map_prod, norm_prod]
  exact Finset.prod_eq_one fun _ _ ↦ hx₁

/-- **Local integrality of the vacuum ratio at a single prime `p`:** if `a ≠ 0` attains `p`-adic
unit norm `1` at some finite adelic point and `c` has `p`-integral finite adelic values, then
`‖ιₚ (c / a)‖ ≤ 1`. -/
theorem norm_div_le_one_of_primitive_at_place {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {a c : ℂ} (ha_ne : a ≠ 0)
    (ha_unit : ∃ x₀ : Unit → 𝔸f E, ‖ιₚ (a * (stdSpace E Unit).vacElem (finVec x₀))‖ = 1)
    (hc_int : ∀ x : Unit → 𝔸f E, ‖ιₚ (c * (stdSpace E Unit).vacElem (finVec x))‖ ≤ 1) :
    ‖ιₚ (c / a)‖ ≤ 1 := by
  obtain ⟨x₀, hx₀⟩ := ha_unit
  have hmul : (c / a) * (a * (stdSpace E Unit).vacElem (finVec x₀)) =
      c * (stdSpace E Unit).vacElem (finVec x₀) := by
    rw [← mul_assoc, div_mul_cancel₀ _ ha_ne]
  calc ‖ιₚ (c / a)‖
      = ‖ιₚ (c / a)‖ * 1 := (mul_one _).symm
    _ = ‖ιₚ (c / a)‖ * ‖ιₚ (a * (stdSpace E Unit).vacElem (finVec x₀))‖ := by rw [hx₀]
    _ = ‖ιₚ ((c / a) * (a * (stdSpace E Unit).vacElem (finVec x₀)))‖ := by
          rw [← norm_mul, ← map_mul]
    _ = ‖ιₚ (c * (stdSpace E Unit).vacElem (finVec x₀))‖ := by rw [hmul]
    _ ≤ 1 := hc_int x₀

/-- **Local unit-ratio theorem at a single prime `p`:** if both `a ≠ 0` and `c ≠ 0` have
`p`-integral finite adelic values and attain `p`-adic norm `1` at `p`, then
`‖ιₚ (a / c)‖ = 1` and `‖ιₚ (c / a)‖ = 1`. -/
theorem norm_div_eq_one_of_primitive_at_place {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {a c : ℂ} (ha_ne : a ≠ 0) (hc_ne : c ≠ 0)
    (ha_int : ∀ x : Unit → 𝔸f E, ‖ιₚ (a * (stdSpace E Unit).vacElem (finVec x))‖ ≤ 1)
    (ha_unit : ∃ x₀ : Unit → 𝔸f E, ‖ιₚ (a * (stdSpace E Unit).vacElem (finVec x₀))‖ = 1)
    (hc_int : ∀ x : Unit → 𝔸f E, ‖ιₚ (c * (stdSpace E Unit).vacElem (finVec x))‖ ≤ 1)
    (hc_unit : ∃ x₁ : Unit → 𝔸f E, ‖ιₚ (c * (stdSpace E Unit).vacElem (finVec x₁))‖ = 1) :
    ‖ιₚ (a / c)‖ = 1 ∧ ‖ιₚ (c / a)‖ = 1 := by
  have h1 : ‖ιₚ (a / c)‖ ≤ 1 := norm_div_le_one_of_primitive_at_place hc_ne hc_unit ha_int
  have h2 : ‖ιₚ (c / a)‖ ≤ 1 := norm_div_le_one_of_primitive_at_place ha_ne ha_unit hc_int
  have hpos : 0 < ‖ιₚ (a / c)‖ :=
    norm_pos_iff.2 ((map_ne_zero ιₚ).2 (div_ne_zero ha_ne hc_ne))
  have hinv : ‖ιₚ (c / a)‖ = ‖ιₚ (a / c)‖⁻¹ := by
    rw [show c / a = (a / c)⁻¹ from (inv_div a c).symm, map_inv₀, norm_inv]
  have heq : ‖ιₚ (a / c)‖ = 1 :=
    le_antisymm h1 (by rwa [hinv, inv_le_one₀ hpos] at h2)
  exact ⟨heq, by rw [hinv, heq, inv_one]⟩

/-- **Inclusion of `embValRing`-spans of Heisenberg translates under an integral vacuum ratio:**
for any space `V : Space E n ε`, any translate set `S`, and any `a, c : ℂ` with `c ≠ 0` and
`‖ιₚ (a / c)‖ ≤ 1`, the `a`-scaled translate span is contained in the `c`-scaled translate span. -/
theorem span_finHeisenbergOp_smul_vacElem_le {n : Type*} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space E n ε) {p : ℕ} [Fact p.Prime] [PadicPlace p] (S : Set (n → 𝔸f E))
    {a c : ℂ} (hc_ne : c ≠ 0) (h : ‖ιₚ (a / c)‖ ≤ 1) :
    Submodule.span (embValRing (p := p))
        {V.finHeisenbergOp x (a ^ card n • V.vacElem) | x ∈ S} ≤
      Submodule.span (embValRing (p := p))
        {V.finHeisenbergOp x (c ^ card n • V.vacElem) | x ∈ S} := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  let r : embValRing (p := p) := ⟨(a / c) ^ card n, by
    change ‖ιₚ ((a / c) ^ card n)‖ ≤ 1
    rw [map_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) h⟩
  have h_eq : V.finHeisenbergOp x (a ^ card n • V.vacElem) =
      r • V.finHeisenbergOp x (c ^ card n • V.vacElem) := by
    change V.finHeisenbergOp x (a ^ card n • V.vacElem) =
      (a / c) ^ card n • V.finHeisenbergOp x (c ^ card n • V.vacElem)
    rw [← map_smul, smul_smul, ← mul_pow, div_mul_cancel₀ _ hc_ne]
  rw [h_eq]
  exact Submodule.smul_mem _ r (Submodule.subset_span ⟨x, hx, rfl⟩)

/-- **Exact `embValRing`-span invariance across all `p`-primitive rank-one vacuum scalars
(`primitive-vacuum-constructor.md` §7 eq. (6)):**
for any space `V : Space E n ε`, any translate set `S`, and any two `p`-primitive rank-one vacuum
scalars `a, c : ℂ`, the `embValRing`-spans generated by `{V.finHeisenbergOp x (a ^ |n| • V.vacElem)}`
and `{V.finHeisenbergOp x (c ^ |n| • V.vacElem)}` over `x ∈ S` are literally equal. -/
theorem span_finHeisenbergOp_smul_vacElem_eq_of_primitive {n : Type*} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} (V : Space E n ε) {p : ℕ} [Fact p.Prime] [PadicPlace p] (S : Set (n → 𝔸f E))
    {a c : ℂ} (ha_ne : a ≠ 0) (hc_ne : c ≠ 0)
    (ha_int : ∀ x : Unit → 𝔸f E, ‖ιₚ (a * (stdSpace E Unit).vacElem (finVec x))‖ ≤ 1)
    (ha_unit : ∃ x₀ : Unit → 𝔸f E, ‖ιₚ (a * (stdSpace E Unit).vacElem (finVec x₀))‖ = 1)
    (hc_int : ∀ x : Unit → 𝔸f E, ‖ιₚ (c * (stdSpace E Unit).vacElem (finVec x))‖ ≤ 1)
    (hc_unit : ∃ x₁ : Unit → 𝔸f E, ‖ιₚ (c * (stdSpace E Unit).vacElem (finVec x₁))‖ = 1) :
    Submodule.span (embValRing (p := p))
        {V.finHeisenbergOp x (a ^ card n • V.vacElem) | x ∈ S} =
      Submodule.span (embValRing (p := p))
        {V.finHeisenbergOp x (c ^ card n • V.vacElem) | x ∈ S} := by
  have h := norm_div_eq_one_of_primitive_at_place ha_ne hc_ne ha_int ha_unit hc_int hc_unit
  exact le_antisymm
    (V.span_finHeisenbergOp_smul_vacElem_le S hc_ne h.1.le)
    (V.span_finHeisenbergOp_smul_vacElem_le S ha_ne h.2.le)

/-- **The `2`-torsion content inequality at every odd prime** (from the `4 × 4` rational Hadamard
involution `H₄ = 2⁻¹ • [[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]] ∈ U(4)(E)`, without
Mumford's theorem). For **any** CM field `E` with `[WeilData E]` there is a finite set `T` of finite
adelic points of order two modulo `Ô` such that for every odd prime `p`, every `[PadicPlace p]`,
every scalar `a : ℂ`, every bound `B` for the `p`-adic norms of the values of `a • vacElem` and
every finite adelic point `x₀`, some `y ∈ T` has
`‖ιₚ (a * vacElem x₀)‖ ^ 4 ≤ ‖ιₚ (a * vacElem y)‖ * B ^ 3`.
Neither integrality of `a • vacElem` nor an attained unit value is assumed. -/
theorem exists_finset_twoTorsion_pow_four_le :
    ∃ T : Finset (Unit → 𝔸f E), (∀ y ∈ T, (2 : ℕ) • y ∈ stdLattice E Unit) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], p ≠ 2 →
        ∀ (a : ℂ) (x₀ : Unit → 𝔸f E) (B : ℝ),
        (∀ x : Unit → 𝔸f E, ‖ιₚ (a * (stdSpace E Unit).vacElem (finVec x))‖ ≤ B) →
        ∃ y ∈ T, ‖ιₚ (a * (stdSpace E Unit).vacElem (finVec x₀))‖ ^ 4 ≤
          ‖ιₚ (a * (stdSpace E Unit).vacElem (finVec y))‖ * B ^ 3 := by
  classical
  let V₁ : Space E Unit 1 := stdSpace E Unit
  let V₄ : Space E (Fin 4) 1 := stdSpace E (Fin 4)
  -- The `4 × 4` rational Hadamard involution `H₄ ∈ U(4)(E)`.
  let sgn : Fin 4 → Fin 4 → ℤ :=
    ![![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]
  have hsgn_mul : ∀ i j : Fin 4, ∑ k : Fin 4, sgn i k * sgn k j = if i = j then 4 else 0 := by
    decide
  have hsgn_symm : ∀ i j : Fin 4, sgn j i = sgn i j := by decide
  have hsgn_zero : ∀ i : Fin 4, sgn i 0 = 1 := by decide
  let H4 : Matrix (Fin 4) (Fin 4) E := Matrix.of fun i j ↦ (2⁻¹ : E) * (sgn i j : E)
  have h2_ne : (2 : E) ≠ 0 := two_ne_zero
  have hH4_sq : H4 * H4 = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ k : Fin 4, H4 i k * H4 k j =
        ((2⁻¹ : E) * (2⁻¹ : E)) * ((∑ k : Fin 4, sgn i k * sgn k j : ℤ) : E) := by
      rw [Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [H4, Matrix.of_apply, Int.cast_mul]
      ring
    rw [hsum, hsgn_mul i j]
    split_ifs <;> simp
    field_simp [h2_ne]
    norm_num
  have hH4_ct : H4.conjTranspose = H4 := by
    ext i j
    simp only [H4, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_inv₀,
      star_ofNat, star_intCast, hsgn_symm i j]
  let H4_gl : GL (Fin 4) E := ⟨H4, H4, hH4_sq, hH4_sq⟩
  let γ₄ : U V₄.J := ⟨H4_gl, by
    change H4.conjTranspose * (1 : Matrix (Fin 4) (Fin 4) E) * H4 = 1
    rw [Matrix.mul_one, hH4_ct, hH4_sq]⟩
  have hγ₄_sq : γ₄ * γ₄ = 1 := by
    ext i j; exact congrArg (fun M : Matrix (Fin 4) (Fin 4) E ↦ M i j) hH4_sq
  have hγ₄_inv : γ₄⁻¹ = γ₄ := inv_eq_of_mul_eq_one_right hγ₄_sq
  let g_rat : G E (1 : Fin 4 → ℤˣ) := V₄.ratEmbed γ₄
  let g_f : Gf E (Fin 4) := g_rat.2
  have hg_ad : g_rat.adeleMatrix = H4.map toAdele := by
    have h_ad := V₄.adeleMatrix_ratEmbed γ₄
    simpa [g_rat, V₄, stdSpace, H4_gl, γ₄] using h_ad
  have hg_f_val : (g_f : Matrix (Fin 4) (Fin 4) (𝔸f E)) = H4.map (algebraMap E (𝔸f E)) := by
    have h_emb : g_f = V₄.embFin γ₄ := rfl
    have h_gl : (g_f : GL (Fin 4) (𝔸f E)) =
        Matrix.GeneralLinearGroup.map (algebraMap E (𝔸f E)) H4_gl := by
      rw [h_emb]
      exact stdSpace_embFin γ₄
    exact congrArg Units.val h_gl
  have h2g_f : ∀ i j : Fin 4, (2 : 𝔸f E) * (g_f : Matrix (Fin 4) (Fin 4) (𝔸f E)) i j ∈ Ô E := by
    intro i j
    rw [hg_f_val, Matrix.map_apply]
    have h2H : (2 : E) * H4 i j = (sgn i j : E) := by
      simp [H4]
    rw [show (2 : 𝔸f E) = algebraMap E (𝔸f E) 2 from (map_ofNat _ 2).symm, ← map_mul, h2H,
      map_intCast]
    exact intCast_mem (Ô E) (sgn i j)
  -- Step 1: The archimedean factor `V₄.ω (g_rat.1, 1)` fixes `V₄.vacElem` literally.
  have h_real_fix : V₄.ω (g_rat.1, (1 : Gf E (Fin 4))) V₄.vacElem = V₄.vacElem := by
    refine sub_eq_zero.1 (V₄.eq_zero_of_dataInner_self ?_)
    have h1 : V₄.dataInner V₄.vacElem (V₄.ω (g_rat.1, (1 : Gf E (Fin 4))) V₄.vacElem) = 1 := by
      rw [V₄.dataInner_vacElem_omega_vacElem]
      have hrm (w : NumberField.InfinitePlace E) : Fock.realMultiplier (g_rat.1 w) = 1 := by
        simp only [Fock.realMultiplier, principalMinor]
        have h_empty : IsEmpty {i : Fin 4 // (1 : Fin 4 → ℤˣ) i = -1} :=
          ⟨fun ⟨_, hi⟩ ↦ by simp at hi⟩
        rw [Matrix.det_isEmpty, map_one]
      simp [weilMultiplier, hrm, finMultiplier_eq_one_of_mem (one_mem _)]
    have h2 : V₄.dataInner (V₄.ω (g_rat.1, (1 : Gf E (Fin 4))) V₄.vacElem) V₄.vacElem = 1 := by
      have h_conj : starRingEnd ℂ
            (V₄.dataInner V₄.vacElem (V₄.ω (g_rat.1, (1 : Gf E (Fin 4))) V₄.vacElem)) =
          V₄.dataInner (V₄.ω (g_rat.1, (1 : Gf E (Fin 4))) V₄.vacElem) V₄.vacElem :=
        Heisenberg.IsVacuum.conj_modelInner _ _
      rw [← h_conj, h1, map_one]
    simp [h1, h2, V₄.dataInner_omega, V₄.dataInner_vacElem_vacElem]
  have h_omega_eq : V₄.ω g_rat V₄.vacElem = V₄.ω (1, g_f) V₄.vacElem := by
    have hsplit : g_rat = ((1 : GInf E (1 : Fin 4 → ℤˣ)), g_f) * (g_rat.1, (1 : Gf E (Fin 4))) := by
      ext <;> simp [g_f]
    rw [hsplit, map_mul, mul_apply_eq_comp, h_real_fix]
  -- Step 2: `‖ιₚ (finMultiplier g_f / ‖finMultiplier g_f‖ ^ 2)‖ = 1` for odd `p ≠ 2`.
  let Λ : AddSubgroup (Fin 4 → 𝔸f E) := stdLattice E (Fin 4)
  let Λ' : AddSubgroup (Fin 4 → 𝔸f E) := Λ.comap (g_f : Matrix (Fin 4) (Fin 4) (𝔸f E)).mulVecLin
  let Q := Λ ⧸ Λ'.addSubgroupOf Λ
  have h_two_mem (x : Λ) : (2 : ℕ) • x.val ∈ Λ' := by
    intro i
    change ((g_f : Matrix (Fin 4) (Fin 4) (𝔸f E)).mulVec ((2 : ℕ) • x.val)) i ∈ Ô E
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    refine Subring.sum_mem (Ô E) fun j _ ↦ ?_
    rw [show (g_f : Matrix (Fin 4) (Fin 4) (𝔸f E)) i j * (2 * x.val j) =
        ((2 : 𝔸f E) * (g_f : Matrix (Fin 4) (Fin 4) (𝔸f E)) i j) * x.val j by ring]
    exact Subring.mul_mem (Ô E) (h2g_f i j) (x.2 j)
  have h_two_zero (q : Q) : (2 : ℕ) • q = 0 := by
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      change QuotientAddGroup.mk ((2 : ℕ) • x) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact h_two_mem x
  have h_fin_Q : Finite Q := by
    have h_rel_pos : Λ'.relIndex Λ ≠ 0 := by
      have h_ne : ‖finMultiplier g_f‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.2 (finMultiplier_ne_zero g_f))
      rw [norm_finMultiplier_sq] at h_ne
      exact_mod_cast h_ne
    exact Nat.finite_of_card_ne_zero
      (by simpa [Q, AddSubgroup.relIndex, AddSubgroup.index] using h_rel_pos)
  have _ : Fintype Q := Fintype.ofFinite Q
  have h2y (q : Q) : (2 : ℕ) • (fun _ : Unit ↦
      ((g_f : Matrix (Fin 4) (Fin 4) (𝔸f E)).mulVec q.out.val) 1) ∈ stdLattice E Unit := by
    intro _
    change (2 : ℕ) • ((g_f : Matrix (Fin 4) (Fin 4) (𝔸f E)).mulVec q.out.val) 1 ∈ Ô E
    simp only [Matrix.mulVec, dotProduct, nsmul_eq_mul, Nat.cast_ofNat, Finset.mul_sum]
    refine Subring.sum_mem (Ô E) fun j _ ↦ ?_
    rw [← mul_assoc]
    exact Subring.mul_mem (Ô E) (h2g_f 1 j) (q.out.2 j)
  refine ⟨Finset.univ.image fun q : Q ↦ fun _ : Unit ↦
      ((g_f : Matrix (Fin 4) (Fin 4) (𝔸f E)).mulVec q.out.val) 1, fun y hy ↦ ?_, ?_⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hy
    exact h2y q
  intro p hp _ hp2 a x₀ B hB
  have h_cop_rel : p.Coprime (Λ'.relIndex Λ) := by
    rw [hp.out.coprime_iff_not_dvd]
    intro hdvd
    have hdvd_card : p ∣ Nat.card Q := by
      simpa [Q, AddSubgroup.relIndex, AddSubgroup.index] using hdvd
    rw [Nat.card_eq_fintype_card] at hdvd_card
    obtain ⟨q, hq_ord⟩ := exists_prime_addOrderOf_dvd_card p hdvd_card
    have hdvd2 : addOrderOf q ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero (h_two_zero q)
    rw [hq_ord] at hdvd2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 hdvd2)
  have h_norm_sq_ι : ‖ιₚ ((‖finMultiplier g_f‖ : ℂ) ^ 2)‖ = 1 := by
    rw [← Complex.ofReal_pow, norm_finMultiplier_sq, Complex.ofReal_natCast, map_natCast]
    exact h_cop_rel.norm_natCast_eq_one ℂ_[p]
  have h_finMult_norm : ‖ιₚ (finMultiplier g_f)‖ = 1 := by
    have h_det_sq : g_f.val.det ^ 2 = 1 := by
      have hsq : g_f * g_f = 1 := by
        have h1 : g_rat * g_rat = 1 := by rw [← map_mul, hγ₄_sq, map_one]
        exact congrArg Prod.snd h1
      rw [sq, ← map_mul]
      have hval : g_f.val * g_f.val = 1 := congrArg Subtype.val hsq
      rw [hval, map_one]
    have h_ups_sq : ((WeilData.υ.val (finIdeleIncl g_f.val.det) : Circle) : ℂ) ^ 2 = 1 := by
      have h_cir : (WeilData.υ.val (finIdeleIncl g_f.val.det) : Circle) ^ 2 = 1 := by
        rw [← map_pow, ← map_pow, h_det_sq, map_one, map_one]
      simpa using congrArg (fun z : Circle ↦ (z : ℂ)) h_cir
    have h_ups_norm : ‖ιₚ ((WeilData.υ.val (finIdeleIncl g_f.val.det) : Circle) : ℂ)‖ = 1 := by
      have h2 : ‖ιₚ ((WeilData.υ.val (finIdeleIncl g_f.val.det) : Circle) : ℂ)‖ ^ 2 = 1 := by
        rw [← norm_pow, ← map_pow, h_ups_sq, map_one, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
    have h_rel : ((‖finMultiplier g_f‖ : ℂ) ^ 2) =
        ((WeilData.υ.val (finIdeleIncl g_f.val.det) : Circle) : ℂ) * finMultiplier g_f ^ 2 := by
      have hmul := Complex.mul_conj' (finMultiplier g_f)
      have hups := upsilon_mul_finMultiplier g_f
      rw [← hmul, ← hups]
      ring
    have h_sq_eq : ‖ιₚ (finMultiplier g_f)‖ ^ 2 = 1 := by
      have h := congrArg (fun z : ℂ ↦ ‖ιₚ z‖) h_rel
      rw [h_norm_sq_ι, map_mul, norm_mul, h_ups_norm, one_mul, map_pow, norm_pow] at h
      exact h.symm
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h_sq_eq
  have h_coeff_norm : ‖ιₚ (finMultiplier g_f / (‖finMultiplier g_f‖ : ℂ) ^ 2)‖ = 1 := by
    rw [map_div₀, norm_div, h_finMult_norm, h_norm_sq_ι, div_one]
  -- Step 3: Evaluate `V₄.ω g_rat (a ^ 4 • V₄.vacElem)` at `finVec ![2 * x₀ (), 0, 0, 0]`.
  let x_in : Fin 4 → 𝔸f E := ![2 * x₀ (), 0, 0, 0]
  have h_lhs : (V₄.ω g_rat (a ^ 4 • V₄.vacElem)) (finVec x_in) =
      (a * V₁.vacElem (finVec x₀)) ^ 4 := by
    rw [V₄.omega_ratEmbed_apply γ₄]
    have h_mat : (V₄.ratEmbed γ₄)⁻¹.adeleMatrix.mulVec (finVec x_in) =
        finVec (fun _ : Fin 4 ↦ x₀ ()) := by
      rw [← map_inv, hγ₄_inv]
      change g_rat.adeleMatrix.mulVec (finVec x_in) = finVec (fun _ : Fin 4 ↦ x₀ ())
      rw [hg_ad]
      funext i
      apply Prod.ext
      · simp [Matrix.mulVec, dotProduct, finVec, toAdele, x_in, Fin.sum_univ_four]
      · simp only [Matrix.mulVec, dotProduct, finVec, toAdele, x_in, Fin.sum_univ_four,
          Matrix.map_apply, Prod.snd_add, Prod.snd_mul, mul_zero,
          add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          RingHom.prod_apply]
        have h_entry : H4 i 0 = (2⁻¹ : E) := by simp [H4, hsgn_zero i]
        have h_half_mul : algebraMap E (𝔸f E) (H4 i 0) * (2 : 𝔸f E) = 1 := by
          rw [h_entry, show (2 : 𝔸f E) = algebraMap E (𝔸f E) 2 from (map_ofNat _ 2).symm,
            ← map_mul, inv_mul_cancel₀ h2_ne, map_one]
        change algebraMap E (𝔸f E) (H4 i 0) * (WeilData.α.val * (2 * x₀ ())) =
          WeilData.α.val * x₀ ()
        calc algebraMap E (𝔸f E) (H4 i 0) * (WeilData.α.val * (2 * x₀ ()))
            = (algebraMap E (𝔸f E) (H4 i 0) * 2) * (WeilData.α.val * x₀ ()) := by ring
          _ = 1 * (WeilData.α.val * x₀ ()) := by rw [h_half_mul]
          _ = WeilData.α.val * x₀ () := one_mul _
    rw [h_mat, Space.smul_apply,
      V₄.vacElem_apply_eq_prod_lineTheta (h := fun _ ↦ rfl),
      V₁.vacElem_apply_eq_prod_lineTheta (h := fun _ ↦ rfl)]
    have h4 : (∏ i : Fin 4, lineTheta ((1 : Fin 4 → ℤˣ) i) (finVec (fun _ : Fin 4 ↦ x₀ ()) i)) =
        lineTheta (1 : ℤˣ) (0, WeilData.α.val * x₀ ()) ^ 4 := by
      have hc : (∏ i : Fin 4, lineTheta ((1 : Fin 4 → ℤˣ) i) (finVec (fun _ : Fin 4 ↦ x₀ ()) i)) =
          ∏ _i : Fin 4, lineTheta (1 : ℤˣ) (0, WeilData.α.val * x₀ ()) :=
        Finset.prod_congr rfl fun _ _ ↦ rfl
      rw [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : (∏ i : Unit, lineTheta ((1 : Unit → ℤˣ) i) (finVec x₀ i)) =
        lineTheta (1 : ℤˣ) (0, WeilData.α.val * x₀ ()) := by
      rw [Finset.univ_unique, Finset.prod_singleton]
      rfl
    rw [h4, h1, ← mul_pow]
  have h_lhs_norm : ‖ιₚ ((V₄.ω g_rat (a ^ 4 • V₄.vacElem)) (finVec x_in))‖ =
      ‖ιₚ (a * V₁.vacElem (finVec x₀))‖ ^ 4 := by
    rw [h_lhs, map_pow, norm_pow]
  -- Step 4: Expand the RHS via `omega_vacElem_sum` and extract a coset `q₀` with norm `1`.
  have h_rhs : (V₄.ω g_rat (a ^ 4 • V₄.vacElem)) (finVec x_in) =
      (finMultiplier g_f / (‖finMultiplier g_f‖ : ℂ) ^ 2) *
        ∑ q : Q, (a ^ 4 • V₄.finHeisenbergOp ((g_f : Matrix (Fin 4) (Fin 4) (𝔸f E)).mulVec q.out.val)
          V₄.vacElem) (finVec x_in) := by
    rw [map_smul, h_omega_eq, V₄.omega_vacElem_sum, smul_comm, Space.smul_apply, Space.smul_apply,
      finsum_eq_sum_of_fintype]
    have h_sum_app : (∑ q : Q,
        V₄.finHeisenbergOp ((g_f : Matrix (Fin 4) (Fin 4) (𝔸f E)).mulVec q.out.val) V₄.vacElem)
          (finVec x_in) =
        ∑ q : Q, (V₄.finHeisenbergOp ((g_f : Matrix (Fin 4) (Fin 4) (𝔸f E)).mulVec q.out.val)
          V₄.vacElem) (finVec x_in) := by
      rw [← Space.theta_rho, map_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ Space.theta_rho ..
    rw [h_sum_app, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ (Space.smul_apply ..).symm
  have h_term_factor (q : Q) :
      ∃ ζ : ℂ, ‖ιₚ ζ‖ = 1 ∧
        (a ^ 4 • V₄.finHeisenbergOp ((g_f : Matrix (Fin 4) (Fin 4) (𝔸f E)).mulVec q.out.val)
          V₄.vacElem) (finVec x_in) =
          ζ * ∏ i : Fin 4, a * V₁.vacElem
            (finVec fun _ : Unit ↦ x_in i +
              ((g_f : Matrix (Fin 4) (Fin 4) (𝔸f E)).mulVec q.out.val) i) := by
    let y : Fin 4 → 𝔸f E := (g_f : Matrix (Fin 4) (Fin 4) (𝔸f E)).mulVec q.out.val
    refine ⟨stdLattice.semichar y *
        stdLattice.selfDualAddChar E (stdLattice.half * star y ⬝ᵥ x_in), ?_, ?_⟩
    · have h1 : ‖ιₚ (stdLattice.semichar y)‖ = 1 :=
        ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder (stdLattice.isOfFinOrder_semichar y)).norm_eq_one
      have h2 : ‖ιₚ (stdLattice.selfDualAddChar E (stdLattice.half * star y ⬝ᵥ x_in))‖ = 1 :=
        ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder (isOfFinOrder_ψf _)).norm_eq_one
      rw [map_mul, norm_mul, h1, h2, mul_one]
    · have h_heis : (V₄.finHeisenbergOp y V₄.vacElem) (finVec x_in) =
          (stdLattice.semichar y *
            stdLattice.selfDualAddChar E (stdLattice.half * star y ⬝ᵥ x_in)) *
            V₄.vacElem (finVec (x_in + y)) := by
        rw [← Space.theta_rho]
        simp only [Space.finHeisenbergOp, _root_.smul_apply, map_smul,
          Space.rho_finVec_rho_finVec, smul_eq_mul, Space.theta_rho, mul_assoc]
      rw [Space.smul_apply, h_heis, V₄.vacElem_apply_eq_prod_lineTheta (h := fun _ ↦ rfl)]
      have hV1 (i : Fin 4) :
          V₁.vacElem (finVec fun _ : Unit ↦ x_in i + y i) =
            lineTheta (1 : ℤˣ) (0, WeilData.α.val * (x_in i + y i)) := by
        rw [V₁.vacElem_apply_eq_prod_lineTheta (h := fun _ ↦ rfl)]
        simp only [finVec, Finset.univ_unique, Finset.prod_singleton, Pi.one_apply]
      have hprod_eq : ∏ i : Fin 4, a * V₁.vacElem (finVec fun _ : Unit ↦ x_in i + y i) =
          a ^ 4 * ∏ i : Fin 4, lineTheta (1 : ℤˣ) (0, WeilData.α.val * (x_in i + y i)) := by
        simp_rw [hV1]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod_eq]
      have hV4_prod : (∏ i : Fin 4, lineTheta (1 : ℤˣ) (finVec (x_in + y) i)) =
          ∏ i : Fin 4, lineTheta (1 : ℤˣ) (0, WeilData.α.val * (x_in i + y i)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rfl
      change a ^ 4 * ((stdLattice.semichar y *
          stdLattice.selfDualAddChar E (stdLattice.half * star y ⬝ᵥ x_in)) *
            ∏ i : Fin 4, lineTheta (1 : ℤˣ) (finVec (x_in + y) i)) = _
      rw [hV4_prod]
      ring
  have h_sum_norm :
      ‖ιₚ (∑ q : Q, (a ^ 4 • V₄.finHeisenbergOp ((g_f : Matrix (Fin 4) (Fin 4) (𝔸f E)).mulVec q.out.val)
        V₄.vacElem) (finVec x_in))‖ = ‖ιₚ (a * V₁.vacElem (finVec x₀))‖ ^ 4 := by
    rw [h_rhs, map_mul, norm_mul, h_coeff_norm, one_mul] at h_lhs_norm
    exact h_lhs_norm
  have hQ_ne : (Finset.univ : Finset Q).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨q₀, -, hq₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset Q)
    (fun q ↦ ‖ιₚ ((a ^ 4 • V₄.finHeisenbergOp ((g_f : Matrix (Fin 4) (Fin 4) (𝔸f E)).mulVec q.out.val)
      V₄.vacElem) (finVec x_in))‖) hQ_ne
  have h_q₀_ge :
      ‖ιₚ (a * V₁.vacElem (finVec x₀))‖ ^ 4 ≤ ‖ιₚ ((a ^ 4 • V₄.finHeisenbergOp ((g_f : Matrix (Fin 4) (Fin 4) (𝔸f E)).mulVec q₀.out.val)
        V₄.vacElem) (finVec x_in))‖ := by
    rw [← h_sum_norm, map_sum]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hq₀_max
  obtain ⟨ζ₀, hζ₀_norm, hq₀_eq⟩ := h_term_factor q₀
  rw [hq₀_eq, map_mul ιₚ ζ₀, norm_mul, hζ₀_norm, one_mul, map_prod, norm_prod] at h_q₀_ge
  have h_split := Finset.mul_prod_erase (Finset.univ : Finset (Fin 4))
    (fun i ↦ ‖ιₚ (a * V₁.vacElem (finVec fun _ : Unit ↦
      x_in i + ((g_f : Matrix (Fin 4) (Fin 4) (𝔸f E)).mulVec q₀.out.val) i))‖)
    (Finset.mem_univ (1 : Fin 4))
  have hx1 : x_in 1 = 0 := rfl
  rw [hx1, zero_add] at h_split
  have h_other_le :
      ∏ i ∈ (Finset.univ : Finset (Fin 4)).erase 1,
        ‖ιₚ (a * V₁.vacElem (finVec fun _ : Unit ↦
          x_in i + ((g_f : Matrix (Fin 4) (Fin 4) (𝔸f E)).mulVec q₀.out.val) i))‖ ≤ B ^ 3 := by
    calc _ ≤ ∏ _i ∈ (Finset.univ : Finset (Fin 4)).erase 1, B :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ hB _
      _ = B ^ 3 := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin]
  refine ⟨fun _ : Unit ↦ ((g_f : Matrix (Fin 4) (Fin 4) (𝔸f E)).mulVec q₀.out.val) 1,
    Finset.mem_image_of_mem _ (Finset.mem_univ q₀), ?_⟩
  calc ‖ιₚ (a * V₁.vacElem (finVec x₀))‖ ^ 4
      ≤ _ := h_q₀_ge
    _ = ‖ιₚ (a * V₁.vacElem (finVec fun _ : Unit ↦
          ((g_f : Matrix (Fin 4) (Fin 4) (𝔸f E)).mulVec q₀.out.val) 1))‖ *
          ∏ i ∈ (Finset.univ : Finset (Fin 4)).erase 1,
            ‖ιₚ (a * V₁.vacElem (finVec fun _ : Unit ↦
              x_in i + ((g_f : Matrix (Fin 4) (Fin 4) (𝔸f E)).mulVec q₀.out.val) i))‖ :=
        h_split.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h_other_le (norm_nonneg _)

/-- A finite adelic point `y` of order `N` modulo `Ô` is congruent modulo `Ô` to the finite image
of a rational point `γ` of order `N` modulo the lattice, and the value of `a • vacElem` at `y` is the
reading at the origin of the translate of `a • entireTheta vacElem` by `γ`. -/
lemma exists_ratShift_eq_mul_vacElem_of_nsmul_mem (a : ℂ) (N : ℕ) {y : Unit → 𝔸f E}
    (hy : N • y ∈ stdLattice E Unit) :
    ∃ γ : Unit → E, N • γ ∈ idealLattice E Unit ∧
      ratShift γ (a • (stdSpace E Unit).entireTheta (stdSpace E Unit).vacElem) 0 =
        a * (stdSpace E Unit).vacElem (finVec y) := by
  let V₁ : Space E Unit 1 := stdSpace E Unit
  have h_mem_a : a • V₁.vacElem ∈ V₁.finitePart :=
    SMulMemClass.smul_mem a V₁.vacElem_mem_finitePart
  obtain ⟨γ, h_diff, h_rho⟩ := exists_finiteImage_approx h_mem_a y
  refine ⟨-γ, ?_, ?_⟩
  · rw [smul_neg, neg_mem_iff, mem_idealLattice, map_nsmul]
    have h_eq : N • finiteImage γ = N • (finiteImage γ - y) + N • y := by
      rw [smul_sub, sub_add_cancel]
    rw [h_eq]
    exact add_mem (nsmul_mem h_diff N) hy
  · have h_eth : entireTheta (a • V₁.vacElem) = a • V₁.entireTheta V₁.vacElem := by
      ext z; simp [entireTheta, mul_div_assoc]
    have h_val : ratShift (-γ) (a • V₁.entireTheta V₁.vacElem) 0 =
        (a • V₁.vacElem) (finVec (finiteImage γ)) := by
      rw [← h_eth]
      have h_shift : entireTheta (V₁.ϱ (finVec (finiteImage γ)) (a • V₁.vacElem)) =
          ratShift (-γ) (entireTheta (a • V₁.vacElem)) := by
        rw [← neg_neg γ, V₁.entireTheta_rho, neg_neg]
      rw [← h_shift]
      simp [entireTheta, Fock.realVac]
    have h_at : (a • V₁.vacElem) (finVec (finiteImage γ)) = (a • V₁.vacElem) (finVec y) := by
      rw [← Space.theta_rho, h_rho, Space.theta_rho]
    change ratShift (-γ) (a • V₁.entireTheta V₁.vacElem) 0 = a * V₁.vacElem (finVec y)
    rw [h_val, h_at, Space.smul_apply]

/-- **All-CM-field `2`-torsion content-one theorem at every odd prime `p ≠ 2` (proved purely from
the `4 × 4` rational Hadamard involution, without Mumford's theorem):**
For **any** CM field `E` with `[WeilData E]`, **any** odd prime `p ≠ 2`, **any** `[PadicPlace p]`,
and **any** `p`-integral rank-one vacuum scalar `a : ℂ` attaining `p`-adic unit norm `1` at some
finite adelic point `x₀`, there exists a rational `2`-torsion point `γ₂ : Unit → E`
(`(2 : ℕ) • γ₂ ∈ idealLattice E Unit`) such that
`‖ιₚ (ratShift γ₂ (a • (stdSpace E Unit).entireTheta (stdSpace E Unit).vacElem) 0)‖ = 1`.
Corollary of `exists_finset_twoTorsion_pow_four_le` with `B = 1`. -/
theorem exists_twoTorsion_norm_eq_one_of_primitive
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hp2 : p ≠ 2) {a : ℂ}
    (ha_int : ∀ x : Unit → 𝔸f E, ‖ιₚ (a * (stdSpace E Unit).vacElem (finVec x))‖ ≤ 1)
    (ha_unit : ∃ x₀ : Unit → 𝔸f E, ‖ιₚ (a * (stdSpace E Unit).vacElem (finVec x₀))‖ = 1) :
    ∃ γ₂ : Unit → E, (2 : ℕ) • γ₂ ∈ idealLattice E Unit ∧
      ‖ιₚ (ratShift γ₂ (a • (stdSpace E Unit).entireTheta (stdSpace E Unit).vacElem) 0)‖ = 1 := by
  obtain ⟨x₀, hx₀⟩ := ha_unit
  obtain ⟨T, hT, h⟩ := exists_finset_twoTorsion_pow_four_le (E := E)
  obtain ⟨y, hy, hle⟩ := h p hp2 a x₀ 1 ha_int
  simp only [hx₀, one_pow, mul_one] at hle
  obtain ⟨γ₂, hγ₂, hval⟩ := exists_ratShift_eq_mul_vacElem_of_nsmul_mem a 2 (hT y hy)
  exact ⟨γ₂, hγ₂, by rw [hval]; exact le_antisymm (ha_int y) hle⟩

/-- **The `3`-torsion content inequality at every prime `p ≠ 3` (including `p = 2`)** (from the
`9 × 9` unitary DFT tensor square
`F₉ (i₁, i₂) (j₁, j₂) = 3⁻¹ * ζ ^ (i₁ * j₁ + i₂ * j₂) ∈ U(9)(E)`, without Mumford's theorem).
For **any** CM field `E` with `[WeilData E]` containing a primitive `3`rd root of unity `ζ` there is
a finite set `T` of finite adelic points of order three modulo `Ô` such that for every prime
`p ≠ 3`, every `[PadicPlace p]`, every scalar `a : ℂ`, every bound `B` for the `p`-adic norms of the
values of `a • vacElem` and every finite adelic point `x₀`, some `y ∈ T` has
`‖ιₚ (a * vacElem x₀)‖ ^ 9 ≤ ‖ιₚ (a * vacElem y)‖ * B ^ 8`.
Neither integrality of `a • vacElem` nor an attained unit value is assumed. -/
theorem exists_finset_threeTorsion_pow_nine_le {ζ : E} (hζ : IsPrimitiveRoot ζ 3) :
    ∃ T : Finset (Unit → 𝔸f E), (∀ y ∈ T, (3 : ℕ) • y ∈ stdLattice E Unit) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], p ≠ 3 →
        ∀ (a : ℂ) (x₀ : Unit → 𝔸f E) (B : ℝ),
        (∀ x : Unit → 𝔸f E, ‖ιₚ (a * (stdSpace E Unit).vacElem (finVec x))‖ ≤ B) →
        ∃ y ∈ T, ‖ιₚ (a * (stdSpace E Unit).vacElem (finVec x₀))‖ ^ 9 ≤
          ‖ιₚ (a * (stdSpace E Unit).vacElem (finVec y))‖ * B ^ 8 := by
  classical
  let V₁ : Space E Unit 1 := stdSpace E Unit
  let I := Fin 3 × Fin 3
  let V₉ : Space E I 1 := stdSpace E I
  have h3_ne : (3 : E) ≠ 0 := by norm_num
  have hζ3 : ζ ^ 3 = 1 := hζ.pow_eq_one
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero (by norm_num)
  -- `star ζ = ζ ^ 2` in any CM field `E` (since `‖Φ w ζ‖ = 1` at any infinite place `w`).
  have h_star_ζ : star ζ = ζ ^ 2 := by
    obtain ⟨w⟩ : Nonempty (NumberField.InfinitePlace E) := inferInstance
    have h_norm1 : ‖Φ w ζ‖ = 1 :=
      (hζ.map_of_injective (Φ w).injective).norm'_eq_one (by norm_num)
    have h_mul : star (Φ w ζ) * Φ w ζ = 1 := by
      rw [Complex.star_def, Complex.conj_mul', h_norm1]
      norm_num
    have h_phi_mul : Φ w (star ζ * ζ) = Φ w 1 := by
      rw [map_mul, map_one, map_star_complex (Φ w) ζ, h_mul]
    have h_inv : star ζ * ζ = 1 := (Φ w).injective h_phi_mul
    have h_cube : ζ ^ 2 * ζ = 1 := by rw [← pow_succ, hζ3]
    exact mul_right_cancel₀ hζ_ne (h_inv.trans h_cube.symm)
  have h_geom (d : ℕ) : (∑ k : Fin 3, (ζ ^ d) ^ k.val) = if 3 ∣ d then (3 : E) else 0 := by
    rw [Fin.sum_univ_three]
    by_cases hd : 3 ∣ d
    · rcases hd with ⟨m, rfl⟩
      have h1 : ζ ^ (3 * m) = 1 := by rw [pow_mul, hζ3, one_pow]
      simp [h1]; ring
    · rw [ite_eq_right hd]
      have hr_ne : ζ ^ d ≠ 1 := fun h1 ↦ hd (hζ.dvd_of_pow_eq_one d h1)
      have hr3 : (ζ ^ d) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ3, one_pow]
      have hfac : (ζ ^ d - 1) * ((ζ ^ d) ^ 0 + (ζ ^ d) ^ 1 + (ζ ^ d) ^ 2) = 0 := by
        calc (ζ ^ d - 1) * ((ζ ^ d) ^ 0 + (ζ ^ d) ^ 1 + (ζ ^ d) ^ 2)
            = (ζ ^ d) ^ 3 - 1 := by ring
          _ = 0 := by rw [hr3, sub_self]
      exact (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 hr_ne)
  -- The `9 × 9` unitary DFT tensor square `F₉ ∈ U(9)(E)`.
  let F9 : Matrix I I E := Matrix.of fun i j ↦ (3⁻¹ : E) * ζ ^ (i.1.val * j.1.val + i.2.val * j.2.val)
  have hF9_unitary : F9.conjTranspose * F9 = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1d (a b : Fin 3) :
        (∑ k : Fin 3, star (ζ ^ (k.val * a.val)) * ζ ^ (k.val * b.val)) =
          if a = b then (3 : E) else 0 := by
      have hterm (k : Fin 3) :
          star (ζ ^ (k.val * a.val)) * ζ ^ (k.val * b.val) = (ζ ^ (2 * a.val + b.val)) ^ k.val := by
        rw [star_pow, h_star_ζ, ← pow_mul, ← pow_add, ← pow_mul]
        congr 1; ring
      simp_rw [hterm]
      rw [h_geom]
      have hiff : 3 ∣ 2 * a.val + b.val ↔ a = b := by
        constructor
        · intro ⟨m, hm⟩; ext; omega
        · rintro rfl; exact ⟨a.val, by omega⟩
      simp [hiff]
    have hsum : ∑ k : I, F9.conjTranspose i k * F9 k j =
        ((3⁻¹ : E) * (3⁻¹ : E)) *
          ((∑ k₁ : Fin 3, star (ζ ^ (k₁.val * i.1.val)) * ζ ^ (k₁.val * j.1.val)) *
           (∑ k₂ : Fin 3, star (ζ ^ (k₂.val * i.2.val)) * ζ ^ (k₂.val * j.2.val))) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
      simp only [F9, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_inv₀, star_ofNat,
        pow_add]
      ring
    rw [hsum, h1d i.1 j.1, h1d i.2 j.2]
    by_cases h : i = j
    · rcases i with ⟨i₁, i₂⟩; rcases j with ⟨j₁, j₂⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp only [↓reduceIte]
      field_simp [h3_ne]
    · rw [ite_eq_right h]
      by_cases h1 : i.1 = j.1
      · have h2 : i.2 ≠ j.2 := fun h2 ↦ h (Prod.ext h1 h2)
        simp [h1, h2]
      · simp [h1]
  have hF9_symm : F9.transpose = F9 := by
    ext i j
    simp only [F9, Matrix.transpose_apply, Matrix.of_apply, mul_comm]
  have hF9_mul_ct : F9 * F9.conjTranspose = 1 := by
    have h_t := congrArg Matrix.transpose hF9_unitary
    rw [Matrix.transpose_mul, Matrix.transpose_one, hF9_symm] at h_t
    have h_ct_t : F9.conjTranspose.transpose = F9.map (star : E → E) := by
      ext i j; rfl
    have h_ct_eq : F9.conjTranspose = F9.map (star : E → E) := by
      ext i j; simp [F9, mul_comm]
    rw [h_ct_t, ← h_ct_eq] at h_t
    exact h_t
  -- `F₉ * F₉` is the involution `(i₁, i₂) ↦ (-i₁, -i₂)`, so `F₉ ^ 4 = 1`.
  have hF9_sq : F9 * F9 = Matrix.of fun i j : I ↦
      if (3 ∣ i.1.val + j.1.val ∧ 3 ∣ i.2.val + j.2.val) then (1 : E) else 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply]
    have h1d (a b : Fin 3) :
        (∑ k : Fin 3, ζ ^ (a.val * k.val) * ζ ^ (k.val * b.val)) =
          if 3 ∣ a.val + b.val then (3 : E) else 0 := by
      have hterm (k : Fin 3) :
          ζ ^ (a.val * k.val) * ζ ^ (k.val * b.val) = (ζ ^ (a.val + b.val)) ^ k.val := by
        rw [← pow_add, ← pow_mul]; congr 1; ring
      simp_rw [hterm]
      exact h_geom (a.val + b.val)
    have hsum : ∑ k : I, F9 i k * F9 k j =
        ((3⁻¹ : E) * (3⁻¹ : E)) *
          ((∑ k₁ : Fin 3, ζ ^ (i.1.val * k₁.val) * ζ ^ (k₁.val * j.1.val)) *
           (∑ k₂ : Fin 3, ζ ^ (i.2.val * k₂.val) * ζ ^ (k₂.val * j.2.val))) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
      simp only [F9, Matrix.of_apply, pow_add]
      ring
    rw [hsum, h1d i.1 j.1, h1d i.2 j.2]
    by_cases h1 : 3 ∣ i.1.val + j.1.val <;> by_cases h2 : 3 ∣ i.2.val + j.2.val <;>
      simp [h1, h2]
    field_simp [h3_ne]
  have hF9_pow4 : F9 ^ 4 = 1 := by
    have hP_sq : (F9 * F9) * (F9 * F9) = 1 := by
      rw [hF9_sq]
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      let negI : I → I := fun x ↦ (-x.1, -x.2)
      have h_iff (a b : Fin 3) : 3 ∣ a.val + b.val ↔ b = -a := by
        fin_cases a <;> fin_cases b <;> decide
      have h_pair (x y : I) : (3 ∣ x.1.val + y.1.val ∧ 3 ∣ x.2.val + y.2.val) ↔ y = negI x := by
        rw [h_iff, h_iff, Prod.ext_iff]
      have h_entry (x y : I) :
          (Matrix.of fun u v : I ↦
            if (3 ∣ u.1.val + v.1.val ∧ 3 ∣ u.2.val + v.2.val) then (1 : E) else 0) x y =
          if y = negI x then 1 else 0 := by
        simp [h_pair]
      simp_rw [h_entry]
      rw [Finset.sum_eq_single (negI i)]
      · have h_inv : negI (negI i) = i := by
          rcases i with ⟨i₁, i₂⟩; simp [negI]
        by_cases h : i = j
        · subst h; simp [h_inv]
        · have hj : j ≠ negI (negI i) := by rw [h_inv]; exact Ne.symm h
          simp [h, hj]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h4 : F9 ^ 4 = (F9 * F9) * (F9 * F9) := by
      rw [pow_succ, pow_succ, pow_succ, pow_one, mul_assoc, mul_assoc]
    rw [h4, hP_sq]
  let F9_gl : GL I E := ⟨F9, F9.conjTranspose, hF9_mul_ct, hF9_unitary⟩
  let γ₉ : U V₉.J := ⟨F9_gl, by
    change F9.conjTranspose * (1 : Matrix I I E) * F9 = 1
    rw [Matrix.mul_one, hF9_unitary]⟩
  have hγ₉_pow4 : γ₉ ^ 4 = 1 := by
    ext i j
    have hv : ((γ₉ ^ 4 : U V₉.J) : Matrix I I E) = F9 ^ 4 := by
      simp [pow_succ, γ₉, F9_gl]
    rw [hv, hF9_pow4]; rfl
  let g_rat : G E (1 : I → ℤˣ) := V₉.ratEmbed γ₉
  let g_f : Gf E I := g_rat.2
  have hg_inv_ad : (V₉.ratEmbed γ₉)⁻¹.adeleMatrix = F9.conjTranspose.map toAdele := by
    rw [← map_inv]
    have h_ad := V₉.adeleMatrix_ratEmbed γ₉⁻¹
    have h_inv_val : ((γ₉⁻¹ : U V₉.J) : Matrix I I E) = F9.conjTranspose := rfl
    rw [h_inv_val] at h_ad
    simpa [V₉, stdSpace] using h_ad
  have hg_f_val : (g_f : Matrix I I (𝔸f E)) = F9.map (algebraMap E (𝔸f E)) := by
    have h_emb : g_f = V₉.embFin γ₉ := rfl
    have h_gl : (g_f : GL I (𝔸f E)) =
        Matrix.GeneralLinearGroup.map (algebraMap E (𝔸f E)) F9_gl := by
      rw [h_emb]
      exact stdSpace_embFin γ₉
    exact congrArg Units.val h_gl
  have hζ_mem_Ô : algebraMap E (𝔸f E) ζ ∈ Ô E := by
    rw [mem_Ô]
    intro w
    have h3v : Valued.v ((algebraMap E (𝔸f E) ζ) w) ^ 3 = 1 := by
      have hpow : ((algebraMap E (𝔸f E) ζ) w) ^ 3 = (algebraMap E (𝔸f E) (ζ ^ 3)) w := by
        rw [map_pow]; rfl
      rw [← map_pow, hpow, hζ3, map_one]; exact map_one _
    have hle : Valued.v ((algebraMap E (𝔸f E) ζ) w) ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hgt3 : (1 : WithZero (Multiplicative ℤ)) < Valued.v ((algebraMap E (𝔸f E) ζ) w) ^ 3 :=
        one_lt_pow₀ hgt (by norm_num)
      exact hgt3.ne' h3v
    exact hle
  have h3g_f : ∀ i j : I, (3 : 𝔸f E) * (g_f : Matrix I I (𝔸f E)) i j ∈ Ô E := by
    intro i j
    rw [hg_f_val, Matrix.map_apply]
    have h3F : (3 : E) * F9 i j = ζ ^ (i.1.val * j.1.val + i.2.val * j.2.val) := by
      simp [F9]
    rw [show (3 : 𝔸f E) = algebraMap E (𝔸f E) 3 from (map_ofNat _ 3).symm, ← map_mul, h3F,
      map_pow]
    exact pow_mem hζ_mem_Ô _
  -- Step 1: The archimedean factor `V₉.ω (g_rat.1, 1)` fixes `V₉.vacElem` literally.
  have h_real_fix : V₉.ω (g_rat.1, (1 : Gf E I)) V₉.vacElem = V₉.vacElem := by
    refine sub_eq_zero.1 (V₉.eq_zero_of_dataInner_self ?_)
    have h1 : V₉.dataInner V₉.vacElem (V₉.ω (g_rat.1, (1 : Gf E I)) V₉.vacElem) = 1 := by
      rw [V₉.dataInner_vacElem_omega_vacElem]
      have hrm (w : NumberField.InfinitePlace E) : Fock.realMultiplier (g_rat.1 w) = 1 := by
        simp only [Fock.realMultiplier, principalMinor]
        have h_empty : IsEmpty {i : I // (1 : I → ℤˣ) i = -1} :=
          ⟨fun ⟨_, hi⟩ ↦ by simp at hi⟩
        rw [Matrix.det_isEmpty, map_one]
      simp [weilMultiplier, hrm, finMultiplier_eq_one_of_mem (one_mem _)]
    have h2 : V₉.dataInner (V₉.ω (g_rat.1, (1 : Gf E I)) V₉.vacElem) V₉.vacElem = 1 := by
      have h_conj : starRingEnd ℂ
            (V₉.dataInner V₉.vacElem (V₉.ω (g_rat.1, (1 : Gf E I)) V₉.vacElem)) =
          V₉.dataInner (V₉.ω (g_rat.1, (1 : Gf E I)) V₉.vacElem) V₉.vacElem :=
        Heisenberg.IsVacuum.conj_modelInner _ _
      rw [← h_conj, h1, map_one]
    simp [h1, h2, V₉.dataInner_omega, V₉.dataInner_vacElem_vacElem]
  have h_omega_eq : V₉.ω g_rat V₉.vacElem = V₉.ω (1, g_f) V₉.vacElem := by
    have hsplit : g_rat = ((1 : GInf E (1 : I → ℤˣ)), g_f) * (g_rat.1, (1 : Gf E I)) := by
      ext <;> simp [g_f]
    rw [hsplit, map_mul, mul_apply_eq_comp, h_real_fix]
  -- Step 2: `‖ιₚ (finMultiplier g_f / ‖finMultiplier g_f‖ ^ 2)‖ = 1` for `p ≠ 3`.
  let Λ : AddSubgroup (I → 𝔸f E) := stdLattice E I
  let Λ' : AddSubgroup (I → 𝔸f E) := Λ.comap (g_f : Matrix I I (𝔸f E)).mulVecLin
  let Q := Λ ⧸ Λ'.addSubgroupOf Λ
  have h_three_mem (x : Λ) : (3 : ℕ) • x.val ∈ Λ' := by
    intro i
    change ((g_f : Matrix I I (𝔸f E)).mulVec ((3 : ℕ) • x.val)) i ∈ Ô E
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    refine Subring.sum_mem (Ô E) fun j _ ↦ ?_
    rw [show (g_f : Matrix I I (𝔸f E)) i j * (3 * x.val j) =
        ((3 : 𝔸f E) * (g_f : Matrix I I (𝔸f E)) i j) * x.val j by ring]
    exact Subring.mul_mem (Ô E) (h3g_f i j) (x.2 j)
  have h_three_zero (q : Q) : (3 : ℕ) • q = 0 := by
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      change QuotientAddGroup.mk ((3 : ℕ) • x) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact h_three_mem x
  have h_fin_Q : Finite Q := by
    have h_rel_pos : Λ'.relIndex Λ ≠ 0 := by
      have h_ne : ‖finMultiplier g_f‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.2 (finMultiplier_ne_zero g_f))
      rw [norm_finMultiplier_sq] at h_ne
      exact_mod_cast h_ne
    exact Nat.finite_of_card_ne_zero
      (by simpa [Q, AddSubgroup.relIndex, AddSubgroup.index] using h_rel_pos)
  have _ : Fintype Q := Fintype.ofFinite Q
  have h3y (q : Q) : (3 : ℕ) • (fun _ : Unit ↦
      ((g_f : Matrix I I (𝔸f E)).mulVec q.out.val) ((0, 1) : I)) ∈ stdLattice E Unit := by
    intro _
    change (3 : ℕ) • ((g_f : Matrix I I (𝔸f E)).mulVec q.out.val) ((0, 1) : I) ∈ Ô E
    simp only [Matrix.mulVec, dotProduct, nsmul_eq_mul, Nat.cast_ofNat, Finset.mul_sum]
    refine Subring.sum_mem (Ô E) fun j _ ↦ ?_
    rw [← mul_assoc]
    exact Subring.mul_mem (Ô E) (h3g_f ((0, 1) : I) j) (q.out.2 j)
  refine ⟨Finset.univ.image fun q : Q ↦ fun _ : Unit ↦
      ((g_f : Matrix I I (𝔸f E)).mulVec q.out.val) ((0, 1) : I), fun y hy ↦ ?_, ?_⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hy
    exact h3y q
  intro p hp _ hp3 a x₀ B hB
  have h_cop_rel : p.Coprime (Λ'.relIndex Λ) := by
    rw [hp.out.coprime_iff_not_dvd]
    intro hdvd
    have hdvd_card : p ∣ Nat.card Q := by
      simpa [Q, AddSubgroup.relIndex, AddSubgroup.index] using hdvd
    rw [Nat.card_eq_fintype_card] at hdvd_card
    obtain ⟨q, hq_ord⟩ := exists_prime_addOrderOf_dvd_card p hdvd_card
    have hdvd3 : addOrderOf q ∣ 3 := addOrderOf_dvd_of_nsmul_eq_zero (h_three_zero q)
    rw [hq_ord] at hdvd3
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1 hdvd3)
  have h_norm_sq_ι : ‖ιₚ ((‖finMultiplier g_f‖ : ℂ) ^ 2)‖ = 1 := by
    rw [← Complex.ofReal_pow, norm_finMultiplier_sq, Complex.ofReal_natCast, map_natCast]
    exact h_cop_rel.norm_natCast_eq_one ℂ_[p]
  have h_finMult_norm : ‖ιₚ (finMultiplier g_f)‖ = 1 := by
    have h_det_pow4 : g_f.val.det ^ 4 = 1 := by
      have h4 : g_f ^ 4 = 1 := by
        have h1 : g_rat ^ 4 = 1 := by rw [← map_pow, hγ₉_pow4, map_one]
        exact congrArg Prod.snd h1
      rw [← map_pow]
      have hval : g_f.val ^ 4 = 1 := congrArg Subtype.val h4
      rw [hval, map_one]
    have h_ups_pow4 : ((WeilData.υ.val (finIdeleIncl g_f.val.det) : Circle) : ℂ) ^ 4 = 1 := by
      have h_cir : (WeilData.υ.val (finIdeleIncl g_f.val.det) : Circle) ^ 4 = 1 := by
        rw [← map_pow, ← map_pow, h_det_pow4, map_one, map_one]
      simpa using congrArg (fun z : Circle ↦ (z : ℂ)) h_cir
    have h_ups_norm : ‖ιₚ ((WeilData.υ.val (finIdeleIncl g_f.val.det) : Circle) : ℂ)‖ = 1 := by
      have h4 : ‖ιₚ ((WeilData.υ.val (finIdeleIncl g_f.val.det) : Circle) : ℂ)‖ ^ 4 = 1 := by
        rw [← norm_pow, ← map_pow, h_ups_pow4, map_one, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h4
    have h_rel : ((‖finMultiplier g_f‖ : ℂ) ^ 2) =
        ((WeilData.υ.val (finIdeleIncl g_f.val.det) : Circle) : ℂ) * finMultiplier g_f ^ 2 := by
      have hmul := Complex.mul_conj' (finMultiplier g_f)
      have hups := upsilon_mul_finMultiplier g_f
      rw [← hmul, ← hups]
      ring
    have h_sq_eq : ‖ιₚ (finMultiplier g_f)‖ ^ 2 = 1 := by
      have h := congrArg (fun z : ℂ ↦ ‖ιₚ z‖) h_rel
      rw [h_norm_sq_ι, map_mul, norm_mul, h_ups_norm, one_mul, map_pow, norm_pow] at h
      exact h.symm
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h_sq_eq
  have h_coeff_norm : ‖ιₚ (finMultiplier g_f / (‖finMultiplier g_f‖ : ℂ) ^ 2)‖ = 1 := by
    rw [map_div₀, norm_div, h_finMult_norm, h_norm_sq_ι, div_one]
  -- Step 3: Evaluate `V₉.ω g_rat (a ^ 9 • V₉.vacElem)` at `finVec (Pi.single (0, 0) (3 * x₀ ()))`.
  let i₀ : I := (0, 0)
  let i₁ : I := (0, 1)
  have hi₁_ne : i₁ ≠ i₀ := by decide
  let x_in : I → 𝔸f E := Pi.single i₀ (3 * x₀ ())
  have h_lhs : (V₉.ω g_rat (a ^ 9 • V₉.vacElem)) (finVec x_in) =
      (a * V₁.vacElem (finVec x₀)) ^ 9 := by
    rw [V₉.omega_ratEmbed_apply γ₉]
    have h_mat : (V₉.ratEmbed γ₉)⁻¹.adeleMatrix.mulVec (finVec x_in) =
        finVec (fun _ : I ↦ x₀ ()) := by
      rw [hg_inv_ad]
      funext i
      have h_single : (F9.conjTranspose.map toAdele).mulVec (finVec x_in) i =
          toAdele (F9.conjTranspose i i₀) * finVec x_in i₀ := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i₀]
        · rfl
        · intro j _ hj
          have h0 : finVec x_in j = 0 := by
            apply Prod.ext
            · rfl
            · simp [finVec, x_in, Pi.single_eq_of_ne hj]
          rw [h0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h_single]
      have h_entry : F9.conjTranspose i i₀ = (3⁻¹ : E) := by
        simp [F9, i₀]
      apply Prod.ext
      · simp [finVec]
      · have h_third_mul : algebraMap E (𝔸f E) (F9.conjTranspose i i₀) * (3 : 𝔸f E) = 1 := by
          rw [h_entry, show (3 : 𝔸f E) = algebraMap E (𝔸f E) 3 from (map_ofNat _ 3).symm,
            ← map_mul, inv_mul_cancel₀ h3_ne, map_one]
        simp only [Prod.snd_mul, toAdele, RingHom.prod_apply, finVec, x_in, Pi.single_eq_same]
        calc algebraMap E (𝔸f E) (F9.conjTranspose i i₀) * (WeilData.α.val * (3 * x₀ ()))
            = (algebraMap E (𝔸f E) (F9.conjTranspose i i₀) * 3) * (WeilData.α.val * x₀ ()) := by
                ring
          _ = 1 * (WeilData.α.val * x₀ ()) := by rw [h_third_mul]
          _ = WeilData.α.val * x₀ () := one_mul _
    rw [h_mat, Space.smul_apply,
      V₉.vacElem_apply_eq_prod_lineTheta (h := fun _ ↦ rfl),
      V₁.vacElem_apply_eq_prod_lineTheta (h := fun _ ↦ rfl)]
    have h9 : (∏ i : I, lineTheta ((1 : I → ℤˣ) i) (finVec (fun _ : I ↦ x₀ ()) i)) =
        lineTheta (1 : ℤˣ) (0, WeilData.α.val * x₀ ()) ^ 9 := by
      have hc : (∏ i : I, lineTheta ((1 : I → ℤˣ) i) (finVec (fun _ : I ↦ x₀ ()) i)) =
          ∏ _i : I, lineTheta (1 : ℤˣ) (0, WeilData.α.val * x₀ ()) :=
        Finset.prod_congr rfl fun _ _ ↦ rfl
      rw [hc, Finset.prod_const, Finset.card_univ]
      have hcard : Fintype.card I = 9 := by decide
      rw [hcard]
    have h1 : (∏ i : Unit, lineTheta ((1 : Unit → ℤˣ) i) (finVec x₀ i)) =
        lineTheta (1 : ℤˣ) (0, WeilData.α.val * x₀ ()) := by
      rw [Finset.univ_unique, Finset.prod_singleton]
      rfl
    rw [h9, h1, ← mul_pow]
  have h_lhs_norm : ‖ιₚ ((V₉.ω g_rat (a ^ 9 • V₉.vacElem)) (finVec x_in))‖ =
      ‖ιₚ (a * V₁.vacElem (finVec x₀))‖ ^ 9 := by
    rw [h_lhs, map_pow, norm_pow]
  -- Step 4: Expand the RHS via `omega_vacElem_sum` and extract a coset `q₀` with norm `1`.
  have h_rhs : (V₉.ω g_rat (a ^ 9 • V₉.vacElem)) (finVec x_in) =
      (finMultiplier g_f / (‖finMultiplier g_f‖ : ℂ) ^ 2) *
        ∑ q : Q, (a ^ 9 • V₉.finHeisenbergOp ((g_f : Matrix I I (𝔸f E)).mulVec q.out.val)
          V₉.vacElem) (finVec x_in) := by
    rw [map_smul, h_omega_eq, V₉.omega_vacElem_sum, smul_comm, Space.smul_apply, Space.smul_apply,
      finsum_eq_sum_of_fintype]
    have h_sum_app : (∑ q : Q,
        V₉.finHeisenbergOp ((g_f : Matrix I I (𝔸f E)).mulVec q.out.val) V₉.vacElem)
          (finVec x_in) =
        ∑ q : Q, (V₉.finHeisenbergOp ((g_f : Matrix I I (𝔸f E)).mulVec q.out.val)
          V₉.vacElem) (finVec x_in) := by
      rw [← Space.theta_rho, map_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ Space.theta_rho ..
    rw [h_sum_app, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ (Space.smul_apply ..).symm
  have h_term_factor (q : Q) :
      ∃ ζ_q : ℂ, ‖ιₚ ζ_q‖ = 1 ∧
        (a ^ 9 • V₉.finHeisenbergOp ((g_f : Matrix I I (𝔸f E)).mulVec q.out.val)
          V₉.vacElem) (finVec x_in) =
          ζ_q * ∏ i : I, a * V₁.vacElem
            (finVec fun _ : Unit ↦ x_in i +
              ((g_f : Matrix I I (𝔸f E)).mulVec q.out.val) i) := by
    let y : I → 𝔸f E := (g_f : Matrix I I (𝔸f E)).mulVec q.out.val
    refine ⟨stdLattice.semichar y *
        stdLattice.selfDualAddChar E (stdLattice.half * star y ⬝ᵥ x_in), ?_, ?_⟩
    · have h1 : ‖ιₚ (stdLattice.semichar y)‖ = 1 :=
        ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder (stdLattice.isOfFinOrder_semichar y)).norm_eq_one
      have h2 : ‖ιₚ (stdLattice.selfDualAddChar E (stdLattice.half * star y ⬝ᵥ x_in))‖ = 1 :=
        ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder (isOfFinOrder_ψf _)).norm_eq_one
      rw [map_mul, norm_mul, h1, h2, mul_one]
    · have h_heis : (V₉.finHeisenbergOp y V₉.vacElem) (finVec x_in) =
          (stdLattice.semichar y *
            stdLattice.selfDualAddChar E (stdLattice.half * star y ⬝ᵥ x_in)) *
            V₉.vacElem (finVec (x_in + y)) := by
        rw [← Space.theta_rho]
        simp only [Space.finHeisenbergOp, _root_.smul_apply, map_smul,
          Space.rho_finVec_rho_finVec, smul_eq_mul, Space.theta_rho, mul_assoc]
      rw [Space.smul_apply, h_heis, V₉.vacElem_apply_eq_prod_lineTheta (h := fun _ ↦ rfl)]
      have hV1 (i : I) :
          V₁.vacElem (finVec fun _ : Unit ↦ x_in i + y i) =
            lineTheta (1 : ℤˣ) (0, WeilData.α.val * (x_in i + y i)) := by
        rw [V₁.vacElem_apply_eq_prod_lineTheta (h := fun _ ↦ rfl)]
        simp only [finVec, Finset.univ_unique, Finset.prod_singleton, Pi.one_apply]
      have hcard : Fintype.card I = 9 := by decide
      have hprod_eq : ∏ i : I, a * V₁.vacElem (finVec fun _ : Unit ↦ x_in i + y i) =
          a ^ 9 * ∏ i : I, lineTheta (1 : ℤˣ) (0, WeilData.α.val * (x_in i + y i)) := by
        simp_rw [hV1]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard]
      rw [hprod_eq]
      have hV9_prod : (∏ i : I, lineTheta (1 : ℤˣ) (finVec (x_in + y) i)) =
          ∏ i : I, lineTheta (1 : ℤˣ) (0, WeilData.α.val * (x_in i + y i)) :=
        Finset.prod_congr rfl fun _ _ ↦ rfl
      change a ^ 9 * ((stdLattice.semichar y *
          stdLattice.selfDualAddChar E (stdLattice.half * star y ⬝ᵥ x_in)) *
            ∏ i : I, lineTheta (1 : ℤˣ) (finVec (x_in + y) i)) = _
      rw [hV9_prod]
      ring
  have h_sum_norm :
      ‖ιₚ (∑ q : Q, (a ^ 9 • V₉.finHeisenbergOp ((g_f : Matrix I I (𝔸f E)).mulVec q.out.val)
        V₉.vacElem) (finVec x_in))‖ = ‖ιₚ (a * V₁.vacElem (finVec x₀))‖ ^ 9 := by
    rw [h_rhs, map_mul, norm_mul, h_coeff_norm, one_mul] at h_lhs_norm
    exact h_lhs_norm
  have hQ_ne : (Finset.univ : Finset Q).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨q₀, -, hq₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset Q)
    (fun q ↦ ‖ιₚ ((a ^ 9 • V₉.finHeisenbergOp ((g_f : Matrix I I (𝔸f E)).mulVec q.out.val)
      V₉.vacElem) (finVec x_in))‖) hQ_ne
  have h_q₀_ge :
      ‖ιₚ (a * V₁.vacElem (finVec x₀))‖ ^ 9 ≤ ‖ιₚ ((a ^ 9 • V₉.finHeisenbergOp ((g_f : Matrix I I (𝔸f E)).mulVec q₀.out.val)
        V₉.vacElem) (finVec x_in))‖ := by
    rw [← h_sum_norm, map_sum]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hq₀_max
  obtain ⟨ζ₀, hζ₀_norm, hq₀_eq⟩ := h_term_factor q₀
  rw [hq₀_eq, map_mul ιₚ ζ₀, norm_mul, hζ₀_norm, one_mul, map_prod, norm_prod] at h_q₀_ge
  have h_split := Finset.mul_prod_erase (Finset.univ : Finset I)
    (fun i ↦ ‖ιₚ (a * V₁.vacElem (finVec fun _ : Unit ↦
      x_in i + ((g_f : Matrix I I (𝔸f E)).mulVec q₀.out.val) i))‖)
    (Finset.mem_univ i₁)
  have hxi1 : x_in i₁ = 0 := Pi.single_eq_of_ne hi₁_ne _
  rw [hxi1, zero_add] at h_split
  have hcard : Fintype.card I = 9 := by decide
  have h_other_le :
      ∏ i ∈ (Finset.univ : Finset I).erase i₁,
        ‖ιₚ (a * V₁.vacElem (finVec fun _ : Unit ↦
          x_in i + ((g_f : Matrix I I (𝔸f E)).mulVec q₀.out.val) i))‖ ≤ B ^ 8 := by
    calc _ ≤ ∏ _i ∈ (Finset.univ : Finset I).erase i₁, B :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ hB _
      _ = B ^ 8 := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            hcard]
  refine ⟨fun _ : Unit ↦ ((g_f : Matrix I I (𝔸f E)).mulVec q₀.out.val) i₁,
    Finset.mem_image_of_mem _ (Finset.mem_univ q₀), ?_⟩
  calc ‖ιₚ (a * V₁.vacElem (finVec x₀))‖ ^ 9
      ≤ _ := h_q₀_ge
    _ = ‖ιₚ (a * V₁.vacElem (finVec fun _ : Unit ↦
          ((g_f : Matrix I I (𝔸f E)).mulVec q₀.out.val) i₁))‖ *
          ∏ i ∈ (Finset.univ : Finset I).erase i₁,
            ‖ιₚ (a * V₁.vacElem (finVec fun _ : Unit ↦
              x_in i + ((g_f : Matrix I I (𝔸f E)).mulVec q₀.out.val) i))‖ :=
        h_split.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h_other_le (norm_nonneg _)

/-- **All-CM-field `3`-torsion content-one theorem at every prime `p ≠ 3` (including `p = 2`!),
proved purely from the `9 × 9` unitary DFT tensor square, without Mumford's theorem:**
For **any** CM field `E` with `[WeilData E]` containing a primitive `3`rd root of unity `ζ`,
**any** prime `p ≠ 3` (in particular `p = 2`), **any** `[PadicPlace p]`, and **any** `p`-integral
rank-one vacuum scalar `a : ℂ` attaining `p`-adic unit norm `1` at some finite adelic point `x₀`,
there exists a rational `3`-torsion point `γ₃ : Unit → E` (`(3 : ℕ) • γ₃ ∈ idealLattice E Unit`)
such that `‖ιₚ (ratShift γ₃ (a • (stdSpace E Unit).entireTheta (stdSpace E Unit).vacElem) 0)‖ = 1`.
Corollary of `exists_finset_threeTorsion_pow_nine_le` with `B = 1`. -/
theorem exists_threeTorsion_norm_eq_one_of_primitive
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hp3 : p ≠ 3)
    {ζ : E} (hζ : IsPrimitiveRoot ζ 3) {a : ℂ}
    (ha_int : ∀ x : Unit → 𝔸f E, ‖ιₚ (a * (stdSpace E Unit).vacElem (finVec x))‖ ≤ 1)
    (ha_unit : ∃ x₀ : Unit → 𝔸f E, ‖ιₚ (a * (stdSpace E Unit).vacElem (finVec x₀))‖ = 1) :
    ∃ γ₃ : Unit → E, (3 : ℕ) • γ₃ ∈ idealLattice E Unit ∧
      ‖ιₚ (ratShift γ₃ (a • (stdSpace E Unit).entireTheta (stdSpace E Unit).vacElem) 0)‖ = 1 := by
  obtain ⟨x₀, hx₀⟩ := ha_unit
  obtain ⟨T, hT, h⟩ := exists_finset_threeTorsion_pow_nine_le hζ
  obtain ⟨y, hy, hle⟩ := h p hp3 a x₀ 1 ha_int
  simp only [hx₀, one_pow, mul_one] at hle
  obtain ⟨γ₃, hγ₃, hval⟩ := exists_ratShift_eq_mul_vacElem_of_nsmul_mem a 3 (hT y hy)
  exact ⟨γ₃, hγ₃, by rw [hval]; exact le_antisymm (ha_int y) hle⟩

/-- **Complete all-prime `A[2] ∪ A[3]` content-one theorem (`primitive-vacuum-constructor.md` §1
Assertion 3, EVERY prime `p` including `p = 2`, ZERO Mumford's theorem):**
For **any** CM field `E` with `[WeilData E]` containing a primitive `3`rd root of unity `ζ`,
**every** prime `p` (including `p = 2`), **every** `[PadicPlace p]`, and **every** `p`-integral
rank-one vacuum scalar `a : ℂ` attaining `p`-adic unit norm `1` at some finite adelic point `x₀`,
there exists a `2`-torsion or `3`-torsion point `γ : Unit → E`
(`(2 : ℕ) • γ ∈ idealLattice E Unit ∨ (3 : ℕ) • γ ∈ idealLattice E Unit`) with
`‖ιₚ (ratShift γ (a • (stdSpace E Unit).entireTheta (stdSpace E Unit).vacElem) 0)‖ = 1`. -/
theorem exists_twoOrThreeTorsion_norm_eq_one_of_primitive
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {ζ : E} (hζ : IsPrimitiveRoot ζ 3) {a : ℂ}
    (ha_int : ∀ x : Unit → 𝔸f E, ‖ιₚ (a * (stdSpace E Unit).vacElem (finVec x))‖ ≤ 1)
    (ha_unit : ∃ x₀ : Unit → 𝔸f E, ‖ιₚ (a * (stdSpace E Unit).vacElem (finVec x₀))‖ = 1) :
    ∃ γ : Unit → E, ((2 : ℕ) • γ ∈ idealLattice E Unit ∨ (3 : ℕ) • γ ∈ idealLattice E Unit) ∧
      ‖ιₚ (ratShift γ (a • (stdSpace E Unit).entireTheta (stdSpace E Unit).vacElem) 0)‖ = 1 := by
  by_cases hp2 : p = 2
  · obtain ⟨γ₃, h3, hnorm⟩ :=
      exists_threeTorsion_norm_eq_one_of_primitive (by omega) hζ ha_int ha_unit
    exact ⟨γ₃, Or.inr h3, hnorm⟩
  · obtain ⟨γ₂, h2, hnorm⟩ :=
      exists_twoTorsion_norm_eq_one_of_primitive hp2 ha_int ha_unit
    exact ⟨γ₂, Or.inl h2, hnorm⟩

end New.Space

end
