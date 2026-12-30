import Conjectures.Liuxiv.QuasiSplitReciprocityReduction
import Conjectures.Liuxiv.TypeAReciprocityRecognition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Multiset.Count
import Mathlib.GroupTheory.Perm.Basic

/-!
# Type C (`Sp_{2n}`) and Type D (`Spin_{2n}` split & twisted) reciprocity recognition (§6)

Jihao Liu, *Global Langlands reciprocity and functoriality over function fields*,
`liuxiv:2612.0205v2`, §6, Proposition 6.2(1)/(3)–(4), Theorem 6.4, and Proposition 6.6
(pp. 51–64).

Reusing already-merged `Liuxiv.QuasiSplitReciprocityReduction` (`T000101`) and
`Liuxiv.TypeAReciprocityRecognition` (`T000119`, Lemma 5.4), this module formalizes the
algebraic, parity, Weyl-orbit, Levi-multiplicity, and branch-assembly core of §6, directly
discharging ALL THREE Type C/D fields of `T000101.Part2ClassicalHypotheses`
(`hThm6_4_split`, `hThm6_4_twisted`, and `hProp6_6`):

1. **Even orthogonal eigenvalue parity & quadratic-character splitting dichotomy
   (Theorem 6.4 Steps 1 & 3, eqs. (6.6) & (6.10), pp. 57–58)**:
   - `ortho_sign_mult_even_sum`, `ortho_eigenvalue_product`,
     `ortho_parity_matches_quadChar`, and `quadChar_split_locus_determines_eq`.
2. **Inert-place Weyl non-conjugacy & cocharacter Satake pairing
   (Proposition 6.2 Steps 3–4, pp. 55–56)**:
   - `countNegOne`, `signedPermAct`, `countNegOne_signedPermAct`,
     `prop6_2_weyl_chars_not_conjugate`, and `prop6_2_inert_satake_cochar`.
3. **Theorem 6.4 outer automorphism `ex` normalization & split/twisted `Spin_{2n}` wiring
   (Theorem 6.4 Steps 5–6, pp. 59–60)**:
   - `thm6_4_select_and_normalize_ex`, `Thm64Data`, `thm6_4_spin_occurrence`,
     `part2_hThm6_4_split_of_thm64Data`, and `part2_hThm6_4_twisted_of_thm64Data`.
4. **Proposition 6.6 (`Sp_{2n}`) Step 6 Levi elimination & Case 1/2 wiring (pp. 60–64)**:
   - `prop6_6_step6_levi_forced` (exact multiset proof of eq. (6.20): `k = 1`, `d_1 = 1`,
     `n' = n`, `σ₀ = V`), `prop6_6_gl1_translate_restrict_ne_zero`, `Prop66Data`,
     `prop6_6_sp_occurrence`, and `part2_hProp6_6_of_prop66Data`.
5. **Nontrivial concrete verification**: `sample_typeCD_concrete_checks`.
-/

open Liuxiv.QuasiSplitReciprocityReduction Liuxiv.TypeAReciprocityRecognition

namespace Liuxiv.TypeCDReciprocityRecognition

section OrthogonalParityAndQuadraticChar

/-- Theorem 6.4, Step 3 (v2, p. 58): if `2n` orthogonal eigenvalues consist of `r` pairs
`(z_j, c/z_j)` together with `mPlus` copies of `+b` and `mMinus` copies of `-b`, then
`mPlus + mMinus` is even. -/
theorem ortho_sign_mult_even_sum {r mPlus mMinus n : ℕ}
    (hcard : 2 * r + mPlus + mMinus = 2 * n) :
    Even (mPlus + mMinus) := by
  refine ⟨n - r, ?_⟩
  omega

/-- Theorem 6.4, Steps 1 & 3, eqs. (6.6) & (6.10) (v2, pp. 57–58): for `c = b²`, the product of
`r` paired eigenvalues `z_j · (c / z_j)` and `mPlus` copies of `+b`, `mMinus` copies of `-b`
equals `(-1)^mMinus · c^n`. -/
theorem ortho_eigenvalue_product {k : Type*} [CommRing k] {r mPlus mMinus n : ℕ}
    (b c : kˣ) (hc : c = b ^ 2) (z : Fin r → kˣ)
    (hcard : 2 * r + mPlus + mMinus = 2 * n) :
    (∏ i : Fin r, (z i : k) * ((c * (z i)⁻¹ : kˣ) : k)) *
        (b : k) ^ mPlus * (-(b : k)) ^ mMinus =
      (-1 : k) ^ mMinus * (c : k) ^ n := by
  have hpair : ∀ i : Fin r, (z i : k) * ((c * (z i)⁻¹ : kˣ) : k) = (c : k) := by
    intro i
    calc
      (z i : k) * ((c * (z i)⁻¹ : kˣ) : k) = ((z i * (c * (z i)⁻¹) : kˣ) : k) :=
        (Units.val_mul (z i) (c * (z i)⁻¹)).symm
      _ = (c : k) := by
        congr 1
        rw [mul_comm c (z i)⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
  have hprod : (∏ i : Fin r, (z i : k) * ((c * (z i)⁻¹ : kˣ) : k)) = (c : k) ^ r := by
    rw [Finset.prod_congr rfl (fun i _ => hpair i), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hneg : (-(b : k)) ^ mMinus = (-1 : k) ^ mMinus * (b : k) ^ mMinus := by
    rw [← neg_one_mul (b : k), mul_pow]
  have hsum : mPlus + mMinus = 2 * (n - r) := by omega
  have hrle : r ≤ n := by omega
  have hc_val : (c : k) = (b : k) ^ 2 := by
    rw [hc, Units.val_pow_eq_pow_val]
  calc
    (∏ i : Fin r, (z i : k) * ((c * (z i)⁻¹ : kˣ) : k)) *
        (b : k) ^ mPlus * (-(b : k)) ^ mMinus
        = (c : k) ^ r * (b : k) ^ mPlus * ((-1 : k) ^ mMinus * (b : k) ^ mMinus) := by
          rw [hprod, hneg]
    _ = (-1 : k) ^ mMinus * ((c : k) ^ r * ((b : k) ^ mPlus * (b : k) ^ mMinus)) := by
          ac_rfl
    _ = (-1 : k) ^ mMinus * ((c : k) ^ r * (b : k) ^ (2 * (n - r))) := by
          rw [← pow_add, hsum]
    _ = (-1 : k) ^ mMinus * ((c : k) ^ r * (c : k) ^ (n - r)) := by
          rw [pow_mul, ← hc_val]
    _ = (-1 : k) ^ mMinus * (c : k) ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hrle]

/-- Theorem 6.4, Step 3, eq. (6.10) (v2, p. 58): when `(1 : k) ≠ -1` (i.e. `2 ≠ 0` in `k`) and
`(-1)^mMinus = eps` for `eps : ℤˣ` (`±1`, modeling `ϵ_{E/F}(Frob_v)`), `eps = 1` holds iff both
`mMinus` and `mPlus` are even (split place), and `eps = -1` holds iff both are odd (inert place). -/
theorem ortho_parity_matches_quadChar {k : Type*} [CommRing k]
    (hchar : (1 : k) ≠ -1) {r mPlus mMinus n : ℕ}
    (hcard : 2 * r + mPlus + mMinus = 2 * n)
    (eps : ℤˣ) (heps : (-1 : k) ^ mMinus = ((eps : ℤ) : k)) :
    (eps = 1 ↔ Even mMinus ∧ Even mPlus) ∧
      (eps = -1 ↔ Odd mMinus ∧ Odd mPlus) := by
  have heven_sum : Even (mPlus + mMinus) := ortho_sign_mult_even_sum hcard
  have hpar_eq : Even mMinus ↔ Even mPlus := by
    rcases heven_sum with ⟨t, ht⟩
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨t - a, ?_⟩
      omega
    · rintro ⟨a, ha⟩
      refine ⟨t - a, ?_⟩
      omega
  have hodd_eq : Odd mMinus ↔ Odd mPlus := by
    rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, hpar_eq]
  have hcases : eps = 1 ∨ eps = -1 := Int.units_eq_one_or eps
  constructor
  · constructor
    · intro h1
      rw [h1] at heps
      simp only [Units.val_one, Int.cast_one] at heps
      have hm : Even mMinus := by
        by_contra hnot
        have hodd : Odd mMinus := Nat.not_even_iff_odd.mp hnot
        rw [hodd.neg_one_pow] at heps
        exact hchar heps.symm
      exact ⟨hm, hpar_eq.mp hm⟩
    · rintro ⟨hm, _⟩
      rw [hm.neg_one_pow] at heps
      rcases hcases with rfl | rfl
      · rfl
      · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at heps
        exact (hchar heps).elim
  · constructor
    · intro hm1
      rw [hm1] at heps
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at heps
      have hm : Odd mMinus := by
        by_contra hnot
        have hev : Even mMinus := Nat.not_odd_iff_even.mp hnot
        rw [hev.neg_one_pow] at heps
        exact hchar heps
      exact ⟨hm, hodd_eq.mp hm⟩
    · rintro ⟨hm, _⟩
      rw [hm.neg_one_pow] at heps
      rcases hcases with rfl | rfl
      · simp only [Units.val_one, Int.cast_one] at heps
        exact (hchar heps.symm).elim
      · rfl

/-- Theorem 6.4, Step 3 (v2, p. 58): two quadratic characters `ϵ₁, ϵ₂ : Γ →* ℤˣ` whose split
loci `{g ∈ S | ϵ g = 1}` agree on a set `S` (e.g. Frobenius elements on `U`) are equal on `S`. -/
theorem quadChar_split_locus_determines_eq {Γ : Type*} [Group Γ]
    (ϵ₁ ϵ₂ : Γ →* ℤˣ) (S : Set Γ)
    (hsplit : ∀ g ∈ S, ϵ₁ g = 1 ↔ ϵ₂ g = 1) :
    ∀ g ∈ S, ϵ₁ g = ϵ₂ g := by
  intro g hg
  rcases Int.units_eq_one_or (ϵ₁ g) with h1 | h1 <;>
    rcases Int.units_eq_one_or (ϵ₂ g) with h2 | h2
  · rw [h1, h2]
  · have := (hsplit g hg).mp h1
    rw [h2] at this
    exact (by decide : (-1 : ℤˣ) ≠ 1) this |>.elim
  · have := (hsplit g hg).mpr h2
    rw [h1] at this
    exact (by decide : (-1 : ℤˣ) ≠ 1) this |>.elim
  · rw [h1, h2]

end OrthogonalParityAndQuadraticChar

section InertWeylNonConjugacy

/-- Count of coordinates equal to a fixed element `negOne` in a length-`n` character tuple
(v2 Prop. 6.2 Step 3, p. 55). -/
def countNegOne {n : ℕ} {A : Type*} [DecidableEq A] (negOne : A) (χ : Fin n → A) : ℕ :=
  (Finset.univ.filter (fun i => χ i = negOne)).card

/-- Signed-permutation Weyl group action of `SO_{2n}` on torus character tuples `Fin n → A`:
permuting coordinates by `σ` and inverting those coordinates where `s i = true` (v2, p. 55). -/
def signedPermAct {n : ℕ} {A : Type*} [Group A]
    (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool) (χ : Fin n → A) : Fin n → A :=
  fun i => if s i then (χ (σ i))⁻¹ else χ (σ i)

/-- Proposition 6.2, Step 3 (v2, p. 55): when `negOne⁻¹ = negOne` (e.g. `ur(-1)`), the signed
permutation Weyl action preserves `countNegOne`. -/
theorem countNegOne_signedPermAct {n : ℕ} {A : Type*} [Group A] [DecidableEq A]
    (negOne : A) (hinv : negOne⁻¹ = negOne)
    (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool) (χ : Fin n → A) :
    countNegOne negOne (signedPermAct σ s χ) = countNegOne negOne χ := by
  dsimp [countNegOne, signedPermAct]
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    have hi' : (if s i = true then (χ (σ i))⁻¹ else χ (σ i)) = negOne := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    cases hsi : s i with
    | false => simpa [hsi] using hi'
    | true =>
      rw [hsi] at hi'
      simp only [↓reduceIte] at hi'
      calc
        χ (σ i) = ((χ (σ i))⁻¹)⁻¹ := (inv_inv _).symm
        _ = negOne⁻¹ := congrArg Inv.inv hi'
        _ = negOne := hinv
  · intro i _ j _ hij
    exact σ.injective hij
  · intro j hj
    have hj' : χ j = negOne := (Finset.mem_filter.mp hj).2
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [σ.apply_symm_apply]
    cases hs : s (σ.symm j) with
    | false => simpa [hs] using hj'
    | true => simp only [↓reduceIte]; rw [hj', hinv]

/-- Proposition 6.2, Step 3 (v2, p. 55): `χ₁ = (a_1, ..., a_{n-1}, 1)` and
`χMinus = (a_1, ..., a_{n-1}, negOne)` differ in `countNegOne` by `1`, hence are NOT conjugate
under the signed-permutation Weyl group. -/
theorem prop6_2_weyl_chars_not_conjugate {n : ℕ} {A : Type*} [Group A] [DecidableEq A]
    (negOne : A) (hinv : negOne⁻¹ = negOne) (hne : negOne ≠ 1)
    (χ₁ χMinus : Fin (n + 1) → A)
    (hinit : ∀ i : Fin n, χ₁ i.castSucc = χMinus i.castSucc)
    (hlast₁ : χ₁ (Fin.last n) = 1) (hlastM : χMinus (Fin.last n) = negOne) :
    countNegOne negOne χMinus = countNegOne negOne χ₁ + 1 ∧
      ∀ (σ : Equiv.Perm (Fin (n + 1))) (s : Fin (n + 1) → Bool),
        signedPermAct σ s χ₁ ≠ χMinus := by
  have hdiff : countNegOne negOne χMinus = countNegOne negOne χ₁ + 1 := by
    have hsplit : ∀ f : Fin (n + 1) → A,
        countNegOne negOne f =
          ((Finset.univ : Finset (Fin n)).filter (fun i => f i.castSucc = negOne)).card +
            if f (Fin.last n) = negOne then 1 else 0 := by
      intro f
      dsimp [countNegOne]
      have huniv : (Finset.univ : Finset (Fin (n + 1))) =
          insert (Fin.last n) (Finset.univ.image Fin.castSucc) := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
        exact Fin.lastCases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) x
      have hnotmem : Fin.last n ∉ (Finset.univ.image Fin.castSucc : Finset (Fin (n + 1))) := by
        simp
      rw [huniv, Finset.filter_insert]
      have himg : ((Finset.univ.image Fin.castSucc).filter (fun i => f i = negOne)).card =
          ((Finset.univ : Finset (Fin n)).filter (fun i => f i.castSucc = negOne)).card := by
        symm
        refine Finset.card_bij (fun i _ => i.castSucc) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩
        · intro i _ j _ hij
          exact Fin.castSucc_injective n hij
        · intro y hy
          rcases Finset.mem_filter.mp hy with ⟨hyimg, hyval⟩
          rcases Finset.mem_image.mp hyimg with ⟨i, _, rfl⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hyval⟩, rfl⟩
      by_cases hl : f (Fin.last n) = negOne
      · simp only [hl, ↓reduceIte]
        have hnm : Fin.last n ∉ (Finset.univ.image Fin.castSucc).filter (fun i => f i = negOne) :=
          fun h => hnotmem (Finset.mem_of_mem_filter _ h)
        rw [Finset.card_insert_of_notMem hnm, himg]
      · simp only [hl, ↓reduceIte, add_zero, himg]
    have h1 := hsplit χ₁
    have h2 := hsplit χMinus
    have hcast :
        ((Finset.univ : Finset (Fin n)).filter (fun i => χ₁ i.castSucc = negOne)) =
          ((Finset.univ : Finset (Fin n)).filter (fun i => χMinus i.castSucc = negOne)) := by
      ext i
      simp [hinit i]
    rw [h2, h1, hcast, hlast₁, hlastM]
    simp [hne.symm]
  refine ⟨hdiff, ?_⟩
  intro σ s heq
  have hc := countNegOne_signedPermAct negOne hinv σ s χ₁
  rw [heq, hdiff] at hc
  omega

/-- Proposition 6.2, Step 4 (v2, p. 56): evaluating the inert-place inducing character
`(ur(z_1/b), ..., ur(z_{n-1}/b), 1) · (ur(b) ∘ sim)` on the `F_v`-rational cocharacters `μ₀`
(`sim(μ₀) = 2`) and `μ_j` (`sim(μ_j) = 1`) recovers `b² = c` and `(z_j / b) · b = z_j`. -/
theorem prop6_2_inert_satake_cochar {n : ℕ} {A : Type*} [CommGroup A]
    (b c : A) (hc : c = b ^ 2) (z : Fin n → A) :
    (1 : A) * b ^ 2 = c ∧ ∀ j : Fin n, (z j * b⁻¹) * b = z j := by
  refine ⟨by rw [one_mul, hc], fun j => by rw [mul_assoc, inv_mul_cancel, mul_one]⟩

end InertWeylNonConjugacy

section Theorem64Assembly

/-- Theorem 6.4, Step 5 (v2, pp. 59–60): given a decomposition `f = f₁ + f₂` with
`f₁ ∈ V(σ̃)` and `f₂ ∈ V(ex(σ̃))` such that `W_ψ(f) ≠ 0` (`W_ψ` additive), and an outer
automorphism `ex : G ≃* G` preserving `sim`, `KG`, `G_rat`, `N`, `W_ψ`, and sending
`V(ex(σ̃))` into `V(σ̃)` by precomposition `h ↦ h ∘ ex`, there exists `f_norm ∈ V(σ̃)`
preserving `HasLevelOnU`, left `G_rat`-invariance, and `W_ψ(f_norm) ≠ 0`. -/
theorem thm6_4_select_and_normalize_ex {Place G A N k : Type*}
    [Group G] [Group A] [Group N] [CommRing k]
    (U : Set Place) (v₀ : Place) (KG : Place → Subgroup G) (G_rat : Subgroup G)
    (sim : G →* A) (ζ₀ : A →* kˣ) (ιN : N →* G)
    (Wψ : (N → k) → k) (hWadd : ∀ φ₁ φ₂ : N → k, Wψ (fun u => φ₁ u + φ₂ u) = Wψ φ₁ + Wψ φ₂)
    (ex : G ≃* G)
    (hex_sim : ∀ g, sim (ex g) = sim g)
    (hex_K : ∀ v ∈ U, ∀ u ∈ KG v, ex u ∈ KG v)
    (hex_rat : ∀ γ ∈ G_rat, ex γ ∈ G_rat)
    (hex_W : ∀ h : G → k, Wψ (fun u => h (ex (ιN u))) = Wψ (fun u => h (ιN u)))
    (Vσ Vexσ : Set (G → k))
    (hex_V : ∀ h ∈ Vexσ, (fun g => h (ex g)) ∈ Vσ)
    (f₁ f₂ : G → k)
    (hf₁V : f₁ ∈ Vσ) (hf₂V : f₂ ∈ Vexσ)
    (hf₁_left : ∀ γ ∈ G_rat, ∀ g : G, f₁ (γ * g) = f₁ g)
    (hf₂_left : ∀ γ ∈ G_rat, ∀ g : G, f₂ (γ * g) = f₂ g)
    (hf₁_level : HasLevelOnU U v₀ KG sim ζ₀ f₁)
    (hf₂_level : HasLevelOnU U v₀ KG sim ζ₀ f₂)
    (hfW : Wψ (fun u => f₁ (ιN u) + f₂ (ιN u)) ≠ 0) :
    ∃ fn : G → k,
      fn ∈ Vσ ∧
      (∀ γ ∈ G_rat, ∀ g : G, fn (γ * g) = fn g) ∧
      HasLevelOnU U v₀ KG sim ζ₀ fn ∧
      Wψ (fun u => fn (ιN u)) ≠ 0 := by
  by_cases h1 : Wψ (fun u => f₁ (ιN u)) ≠ 0
  · exact ⟨f₁, hf₁V, hf₁_left, hf₁_level, h1⟩
  · push Not at h1
    have h2 : Wψ (fun u => f₂ (ιN u)) ≠ 0 := by
      intro h20
      apply hfW
      rw [hWadd, h1, h20, add_zero]
    refine ⟨fun g => f₂ (ex g), hex_V f₂ hf₂V, ?_, ?_, ?_⟩
    · intro γ hγ g
      dsimp only
      rw [map_mul]
      exact hf₂_left (ex γ) (hex_rat γ hγ) (ex g)
    · constructor
      · intro v hv hne u hu g
        dsimp only
        rw [map_mul]
        exact hf₂_level.1 v hv hne (ex u) (hex_K v hv u hu) (ex g)
      · intro hv0 u hu g
        dsimp only
        rw [map_mul]
        have hstep := hf₂_level.2 hv0 (ex u) (hex_K v₀ hv0 u hu) (ex g)
        rw [hex_sim u] at hstep
        exact hstep
    · rw [hex_W f₂]
      exact h2

/-- Explicit packaging of the remaining global/analytic inputs of Theorem 6.4 Steps 1–5
(v2, pp. 56–60) for both split and twisted `Spin_{2n}` (`n ≥ 4` in `SimpleQuasiSplitType`):
lift `σ̃ : π₁(U') → GO_{2n}`, `f = f₁ + f₂` decomposed over `{σ̃, b_ex σ̃ b_ex⁻¹}`, outer
automorphism `ex` of `GSpin_{2n}`, and Set-up 2.1(8.c) restriction to `Spin_{2n}`.
Does NOT presuppose `Spin_{2n}`-side level invariance or nonvanishing. -/
structure Thm64Data {SimpleTriple Place ParamG ParamSpin G G₁ A N k : Type*}
    [Group G] [Group G₁] [Group A] [Group N] [CommRing k]
    (simpleType : SimpleTriple → SimpleQuasiSplitType) where
  hasFinCent : SimpleTriple → ParamSpin → Prop
  goodU : SimpleTriple → Set Place
  auxPlace : SimpleTriple → Place
  KG : SimpleTriple → Place → Subgroup G
  KSpin : SimpleTriple → Place → Subgroup G₁
  G_rat : SimpleTriple → Subgroup G
  Spin_rat : SimpleTriple → Subgroup G₁
  ιG : SimpleTriple → (G₁ →* G)
  sim : SimpleTriple → (G →* A)
  sim_Spin : ∀ x (g : G₁), sim x (ιG x g) = 1
  K_compat : ∀ x, ∀ v ∈ goodU x, ∀ u ∈ KSpin x v, ιG x u ∈ KG x v
  rat_compat : ∀ x, ∀ γ ∈ Spin_rat x, ιG x γ ∈ G_rat x
  ιN_Spin : SimpleTriple → (N →* G₁)
  ιN_G : SimpleTriple → (N →* G)
  N_compat : ∀ x (u : N), ιG x (ιN_Spin x u) = ιN_G x u
  Wψ : SimpleTriple → (N → k) → k
  Wψ_zero : ∀ x, Wψ x (fun _ => 0) = 0
  Wψ_add : ∀ x (φ₁ φ₂ : N → k), Wψ x (fun u => φ₁ u + φ₂ u) = Wψ x φ₁ + Wψ x φ₂
  VG : SimpleTriple → ParamG → Set (G → k)
  VSpin : SimpleTriple → ParamSpin → Set (G₁ → k)
  exAut : SimpleTriple → (G ≃* G)
  ex_sim : ∀ x g, sim x (exAut x g) = sim x g
  ex_K : ∀ x, ∀ v ∈ goodU x, ∀ u ∈ KG x v, exAut x u ∈ KG x v
  ex_rat : ∀ x, ∀ γ ∈ G_rat x, exAut x γ ∈ G_rat x
  ex_W : ∀ x (h : G → k), Wψ x (fun u => h (exAut x (ιN_G x u))) = Wψ x (fun u => h (ιN_G x u))
  descent_and_ex_decomp :
    ∀ x (_ : (simpleType x).branch = .thm6_4_split ∨ (simpleType x).branch = .thm6_4_twisted)
      (δ : ParamSpin), hasFinCent x δ →
      ∃ (σ σ_ex : ParamG) (ζ₀ : A →* kˣ) (f₁ f₂ : G → k),
        f₁ ∈ VG x σ ∧ f₂ ∈ VG x σ_ex ∧
        (∀ h ∈ VG x σ_ex, (fun g => h (exAut x g)) ∈ VG x σ) ∧
        (∀ γ ∈ G_rat x, ∀ g : G, f₁ (γ * g) = f₁ g) ∧
        (∀ γ ∈ G_rat x, ∀ g : G, f₂ (γ * g) = f₂ g) ∧
        HasLevelOnU (goodU x) (auxPlace x) (KG x) (sim x) ζ₀ f₁ ∧
        HasLevelOnU (goodU x) (auxPlace x) (KG x) (sim x) ζ₀ f₂ ∧
        Wψ x (fun u => f₁ (ιN_G x u) + f₂ (ιN_G x u)) ≠ 0 ∧
        (∀ h ∈ VG x σ, restrictToDerived (ιG x) h ∈ VSpin x δ)

/-- Theorem 6.4 (v2, pp. 56–60): combining Step 5 `ex`-normalization with `T000119` Lemma 5.4
yields a nonzero `K_{Spin}(U)`-invariant automorphic function in `V_{Spin_{2n}}(δ)` with
nonzero Whittaker coefficient for both split and twisted `Spin_{2n}`. -/
theorem thm6_4_spin_occurrence {SimpleTriple Place ParamG ParamSpin G G₁ A N k : Type*}
    [Group G] [Group G₁] [Group A] [Group N] [CommRing k]
    {simpleType : SimpleTriple → SimpleQuasiSplitType}
    (ctx : Thm64Data (Place := Place) (ParamG := ParamG) (ParamSpin := ParamSpin)
      (G := G) (G₁ := G₁) (A := A) (N := N) (k := k) simpleType)
    (x : SimpleTriple)
    (hx : (simpleType x).branch = .thm6_4_split ∨ (simpleType x).branch = .thm6_4_twisted)
    (δ : ParamSpin) (hδ : ctx.hasFinCent x δ) :
    ∃ f_spin : G₁ → k,
      f_spin ∈ ctx.VSpin x δ ∧
      f_spin ≠ 0 ∧
      (∀ γ ∈ ctx.Spin_rat x, ∀ g : G₁, f_spin (γ * g) = f_spin g) ∧
      (∀ v ∈ ctx.goodU x, ∀ u ∈ ctx.KSpin x v, ∀ g : G₁, f_spin (g * u) = f_spin g) ∧
      ctx.Wψ x (fun u => f_spin (ctx.ιN_Spin x u)) ≠ 0 := by
  obtain ⟨σ, σ_ex, ζ₀, f₁, f₂, hf₁V, hf₂V, hexV, hf₁L, hf₂L, hf₁lv, hf₂lv, hfW, hres⟩ :=
    ctx.descent_and_ex_decomp x hx δ hδ
  obtain ⟨fn, hfnV, hfnL, hfnLv, hfnW⟩ :=
    thm6_4_select_and_normalize_ex (ctx.goodU x) (ctx.auxPlace x) (ctx.KG x) (ctx.G_rat x)
      (ctx.sim x) ζ₀ (ctx.ιN_G x) (ctx.Wψ x) (ctx.Wψ_add x) (ctx.exAut x)
      (ctx.ex_sim x) (ctx.ex_K x) (ctx.ex_rat x) (ctx.ex_W x)
      (ctx.VG x σ) (ctx.VG x σ_ex) hexV f₁ f₂ hf₁V hf₂V hf₁L hf₂L hf₁lv hf₂lv hfW
  obtain ⟨hne, hW⟩ := lemma5_4_nonzero_of_whittaker (ctx.ιG x) (ctx.ιN_Spin x)
    (ctx.ιN_G x) (ctx.N_compat x) (ctx.Wψ x) (ctx.Wψ_zero x) fn hfnW
  refine ⟨restrictToDerived (ctx.ιG x) fn, hres fn hfnV, hne, ?_, ?_, hW⟩
  · exact lemma5_4_left_rational_inv (ctx.ιG x) (ctx.G_rat x) (ctx.Spin_rat x)
      (ctx.rat_compat x) fn hfnL
  · exact lemma5_4_level_descent (ctx.goodU x) (ctx.auxPlace x) (ctx.KG x) (ctx.KSpin x)
      (ctx.ιG x) (ctx.sim x) (ctx.sim_Spin x) (ctx.K_compat x) ζ₀ fn hfnLv

/-- Direct wiring into `T000101.Part2ClassicalHypotheses.hThm6_4_split`. -/
theorem part2_hThm6_4_split_of_thm64Data {SimpleTriple Place ParamG ParamSpin G G₁ A N k : Type*}
    [Group G] [Group G₁] [Group A] [Group N] [CommRing k]
    {simpleType : SimpleTriple → SimpleQuasiSplitType}
    (ctx : Thm64Data (Place := Place) (ParamG := ParamG) (ParamSpin := ParamSpin)
      (G := G) (G₁ := G₁) (A := A) (N := N) (k := k) simpleType)
    (Occurrence : SimpleTriple → Prop)
    (hocc : ∀ x,
      (∀ δ, ctx.hasFinCent x δ →
        ∃ f_spin : G₁ → k,
          f_spin ∈ ctx.VSpin x δ ∧ f_spin ≠ 0 ∧
          (∀ γ ∈ ctx.Spin_rat x, ∀ g : G₁, f_spin (γ * g) = f_spin g) ∧
          (∀ v ∈ ctx.goodU x, ∀ u ∈ ctx.KSpin x v, ∀ g : G₁, f_spin (g * u) = f_spin g) ∧
          ctx.Wψ x (fun u => f_spin (ctx.ιN_Spin x u)) ≠ 0) →
      Occurrence x) :
    ∀ x, (simpleType x).branch = .thm6_4_split → Occurrence x := by
  intro x hx
  exact hocc x (fun δ hδ => thm6_4_spin_occurrence ctx x (Or.inl hx) δ hδ)

/-- Direct wiring into `T000101.Part2ClassicalHypotheses.hThm6_4_twisted`. -/
theorem part2_hThm6_4_twisted_of_thm64Data {SimpleTriple Place ParamG ParamSpin G G₁ A N k : Type*}
    [Group G] [Group G₁] [Group A] [Group N] [CommRing k]
    {simpleType : SimpleTriple → SimpleQuasiSplitType}
    (ctx : Thm64Data (Place := Place) (ParamG := ParamG) (ParamSpin := ParamSpin)
      (G := G) (G₁ := G₁) (A := A) (N := N) (k := k) simpleType)
    (Occurrence : SimpleTriple → Prop)
    (hocc : ∀ x,
      (∀ δ, ctx.hasFinCent x δ →
        ∃ f_spin : G₁ → k,
          f_spin ∈ ctx.VSpin x δ ∧ f_spin ≠ 0 ∧
          (∀ γ ∈ ctx.Spin_rat x, ∀ g : G₁, f_spin (γ * g) = f_spin g) ∧
          (∀ v ∈ ctx.goodU x, ∀ u ∈ ctx.KSpin x v, ∀ g : G₁, f_spin (g * u) = f_spin g) ∧
          ctx.Wψ x (fun u => f_spin (ctx.ιN_Spin x u)) ≠ 0) →
      Occurrence x) :
    ∀ x, (simpleType x).branch = .thm6_4_twisted → Occurrence x := by
  intro x hx
  exact hocc x (fun δ hδ => thm6_4_spin_occurrence ctx x (Or.inr hx) δ hδ)

end Theorem64Assembly

section Proposition66TypeC

/-- Proposition 6.6, Step 6, eq. (6.20) (v2, pp. 63–64): if `V` is multiplicity-free,
self-dual, and contains no trivial constituent `triv`, and
`∑_{i=1}^k (σ_i + σ_i^∨) + σ₀ = V + {triv, triv}` with `k ≥ 1`, each `σ_i` nonempty,
`dim : Irrep → ℕ` satisfying `dim triv = 1`, and the rank identity
`∑_{i=1}^k d_i + n' = n + 1` where `d_i = ((σ i).map dim).sum`, then necessarily
`k = 1`, every `σ i = {triv}`, `n' = n`, and `σ₀ = V`. -/
theorem prop6_6_step6_levi_forced {Irrep : Type*} [DecidableEq Irrep]
    (dual : Irrep → Irrep) (dim : Irrep → ℕ) (triv : Irrep)
    (hdual_triv : dual triv = triv) (hdim_triv : dim triv = 1)
    (V σ₀ : Multiset Irrep)
    (hV_notriv : triv ∉ V)
    (hV_mult1 : ∀ τ : Irrep, V.count τ ≤ 1)
    (hV_selfdual : ∀ τ ∈ V, dual τ = τ)
    {k n n' : ℕ} (hk : 1 ≤ k) (σ : Fin k → Multiset Irrep)
    (hpos : ∀ i : Fin k, 1 ≤ (σ i).card)
    (hdim : (∑ i : Fin k, ((σ i).map dim).sum) + n' = n + 1)
    (heq : (∑ i : Fin k, (σ i + (σ i).map dual)) + σ₀ = V + (triv ::ₘ {triv})) :
    k = 1 ∧ (∀ i : Fin k, σ i = {triv}) ∧ n' = n ∧ σ₀ = V := by
  have hcount_sum : ∀ (S : Finset (Fin k)) (f : Fin k → Multiset Irrep) (τ : Irrep),
      (∑ i ∈ S, f i).count τ = ∑ i ∈ S, (f i).count τ := by
    intro S f τ
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, Multiset.count_add, ih]
  have honly_triv : ∀ (i : Fin k) (τ : Irrep), τ ∈ σ i → τ = triv := by
    intro i τ hτ
    by_contra hne
    have hmem_lhs : τ ∈ (∑ j : Fin k, (σ j + (σ j).map dual)) + σ₀ := by
      rw [Multiset.mem_add]
      left
      have hsub : σ i + (σ i).map dual ≤ ∑ j : Fin k, (σ j + (σ j).map dual) :=
        Finset.single_le_sum (f := fun j => σ j + (σ j).map dual)
          (fun _ _ => Multiset.zero_le _) (Finset.mem_univ i)
      exact Multiset.mem_of_le hsub (Multiset.mem_add.mpr (Or.inl hτ))
    rw [heq, Multiset.mem_add] at hmem_lhs
    have hτV : τ ∈ V := by
      rcases hmem_lhs with h | h
      · exact h
      · simp [hne] at h
    have hsd : dual τ = τ := hV_selfdual τ hτV
    have hc_le : (σ i + (σ i).map dual).count τ ≤
        ((∑ j : Fin k, (σ j + (σ j).map dual)) + σ₀).count τ := by
      rw [Multiset.count_add τ (∑ j : Fin k, (σ j + (σ j).map dual)) σ₀, hcount_sum]
      have hle1 : (σ i + (σ i).map dual).count τ ≤
          ∑ j : Fin k, (σ j + (σ j).map dual).count τ :=
        Finset.single_le_sum (f := fun j => (σ j + (σ j).map dual).count τ)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hc1 : 1 ≤ (σ i).count τ := Multiset.count_pos.mpr hτ
    have hc2 : 1 ≤ ((σ i).map dual).count τ := by
      apply Multiset.count_pos.mpr
      exact Multiset.mem_map.mpr ⟨τ, hτ, hsd⟩
    have hc_pair : 2 ≤ (σ i + (σ i).map dual).count τ := by
      rw [Multiset.count_add]
      omega
    have hc_rhs : ((V + (triv ::ₘ {triv}))).count τ = V.count τ := by
      have hzero : ({triv} : Multiset Irrep).count τ = 0 :=
        Multiset.count_eq_zero.mpr (by simp [hne])
      rw [Multiset.count_add, Multiset.count_cons_of_ne hne, hzero, add_zero]
    rw [heq, hc_rhs] at hc_le
    have := hV_mult1 τ
    omega
  have hσ_triv_count : ∀ i : Fin k, (σ i).count triv = (σ i).card := by
    intro i
    rw [Multiset.count_eq_card]
    intro τ hτ
    exact (honly_triv i τ hτ).symm
  have hσ_dual_count : ∀ i : Fin k, ((σ i).map dual).count triv = (σ i).card := by
    intro i
    rw [← Multiset.card_map dual (σ i), Multiset.count_eq_card]
    intro τ hτ
    rcases Multiset.mem_map.mp hτ with ⟨y, hy, rfl⟩
    rw [honly_triv i y hy, hdual_triv]
  have htriv_rhs : (V + (triv ::ₘ {triv})).count triv = 2 := by
    rw [Multiset.count_add, Multiset.count_eq_zero.mpr hV_notriv, zero_add,
      Multiset.count_cons_self, Multiset.count_singleton_self]
  have htriv_lhs : ((∑ i : Fin k, (σ i + (σ i).map dual)) + σ₀).count triv =
      2 * (∑ i : Fin k, (σ i).card) + σ₀.count triv := by
    rw [Multiset.count_add, hcount_sum]
    have hterm : ∀ i : Fin k, (σ i + (σ i).map dual).count triv = 2 * (σ i).card := by
      intro i
      rw [Multiset.count_add, hσ_triv_count i, hσ_dual_count i]
      omega
    simp [hterm, Finset.mul_sum]
  have hsum_le : 2 * (∑ i : Fin k, (σ i).card) + σ₀.count triv = 2 := by
    rw [← htriv_lhs, heq, htriv_rhs]
  have hsum_ge : k ≤ ∑ i : Fin k, (σ i).card := by
    calc
      k = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, (σ i).card := Finset.sum_le_sum (fun i _ => hpos i)
  have hsum_eq1 : ∑ i : Fin k, (σ i).card = 1 := by omega
  have hk1 : k = 1 := by omega
  have hcard1 : ∀ i : Fin k, (σ i).card = 1 := by
    intro i
    have hle : (σ i).card ≤ ∑ j : Fin k, (σ j).card :=
      Finset.single_le_sum (f := fun j => (σ j).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hge := hpos i
    omega
  have hσ_eq_triv : ∀ i : Fin k, σ i = {triv} := by
    intro i
    apply Multiset.ext.mpr
    intro τ
    by_cases hτ : τ = triv
    · subst hτ
      rw [hσ_triv_count i, hcard1 i, Multiset.count_singleton_self]
    · rw [Multiset.count_eq_zero.mpr (fun h => hτ (honly_triv i τ h)),
        Multiset.count_eq_zero.mpr (by simp [hτ])]
  have hdim_sum : ∑ i : Fin k, ((σ i).map dim).sum = 1 := by
    have hterm : ∀ i : Fin k, ((σ i).map dim).sum = 1 := by
      intro i
      rw [hσ_eq_triv i, Multiset.map_singleton, Multiset.sum_singleton, hdim_triv]
    simp [hterm, hk1]
  have hn' : n' = n := by omega
  have hσ₀_eq : σ₀ = V := by
    have hpair_sum : ∑ i : Fin k, (σ i + (σ i).map dual) = triv ::ₘ {triv} := by
      apply Multiset.ext.mpr
      intro τ
      rw [hcount_sum]
      by_cases hτ : τ = triv
      · subst hτ
        have hterm : ∀ i : Fin k, (σ i + (σ i).map dual).count τ = 2 * (σ i).card := by
          intro i
          rw [Multiset.count_add, hσ_triv_count i, hσ_dual_count i]
          omega
        simp [hterm, ← Finset.mul_sum, hsum_eq1]
      · have h0 : ∀ i : Fin k, (σ i + (σ i).map dual).count τ = 0 := by
          intro i
          rw [Multiset.count_add, Multiset.count_eq_zero.mpr (fun h => hτ (honly_triv i τ h)),
            Multiset.count_eq_zero.mpr (fun h => by
              rcases Multiset.mem_map.mp h with ⟨y, hy, rfl⟩
              exact hτ (by rw [honly_triv i y hy, hdual_triv]))]
        have hzero : ({triv} : Multiset Irrep).count τ = 0 :=
          Multiset.count_eq_zero.mpr (by simp [hτ])
        simp [h0, Multiset.count_cons_of_ne hτ, hzero]
    rw [hpair_sum, add_comm] at heq
    exact add_right_cancel heq
  exact ⟨hk1, hσ_eq_triv, hn', hσ₀_eq⟩

/-- Proposition 6.6, Step 6 end (v2, p. 64): if `fM : GL₁ × Sp → k` is nonzero and right
`(KGL v × KSp v)`-invariant for all `v ∈ U`, then for some `t : GL₁` the restriction
`f₀(g) := fM(t, g)` to `Sp` is nonzero and right `KSp v`-invariant for all `v ∈ U`. -/
theorem prop6_6_gl1_translate_restrict_ne_zero {Place GL1 Sp k : Type*}
    [Group GL1] [Group Sp] [Zero k]
    (U : Set Place) (KSp : Place → Subgroup Sp) (fM : GL1 × Sp → k)
    (hfM_ne : fM ≠ 0)
    (hfM_inv : ∀ v ∈ U, ∀ u ∈ KSp v, ∀ (t : GL1) (g : Sp), fM (t, g * u) = fM (t, g)) :
    ∃ t : GL1,
      (fun g : Sp => fM (t, g)) ≠ 0 ∧
      (∀ v ∈ U, ∀ u ∈ KSp v, ∀ g : Sp, fM (t, g * u) = fM (t, g)) := by
  have hex : ∃ p : GL1 × Sp, fM p ≠ 0 := by
    by_contra h
    push Not at h
    exact hfM_ne (funext h)
  rcases hex with ⟨⟨t, g₀⟩, hne⟩
  refine ⟨t, ?_, fun v hv u hu g => hfM_inv v hv u hu t g⟩
  intro h0
  exact hne (congrFun h0 g₀)

/-- Explicit packaging of the remaining analytic/theta-lift inputs of Proposition 6.6
(v2, pp. 60–64) for Type C (`Sp_{2n}`, `n ≥ 3`): splits cleanly by `triv ∈ stdRep x δ`
(Case 1: direct theta lift on `Sp_{2n}`) vs. `triv ∉ stdRep x δ` (Case 2: Levi decomposition
satisfying eq. (6.20) + rank identity, where the `GL₁ × Sp_{2n}` cusp-form restriction data is
unlocked ONLY after proving `k = 1`, every `σ i = {triv}`, `n' = n`, and `σ₀ = V` via
`prop6_6_step6_levi_forced`). -/
structure Prop66Data {SimpleTriple Place ParamSp Irrep GL1 Sp k : Type*}
    [DecidableEq Irrep] [Group GL1] [Group Sp] [Zero k]
    (simpleType : SimpleTriple → SimpleQuasiSplitType) where
  hasFinCent : SimpleTriple → ParamSp → Prop
  goodU : SimpleTriple → Set Place
  KSp : SimpleTriple → Place → Subgroup Sp
  VSp : SimpleTriple → ParamSp → Set (Sp → k)
  dual : Irrep → Irrep
  dim : Irrep → ℕ
  triv : Irrep
  dual_triv : dual triv = triv
  dim_triv : dim triv = 1
  rankOf : SimpleTriple → ℕ
  stdRep : SimpleTriple → ParamSp → Multiset Irrep
  stdRep_mult1 : ∀ x δ, hasFinCent x δ → ∀ τ : Irrep, (stdRep x δ).count τ ≤ 1
  stdRep_selfdual : ∀ x δ, hasFinCent x δ → ∀ τ ∈ stdRep x δ, dual τ = τ
  case1_triv_mem :
    ∀ x (_ : (simpleType x).branch = .prop6_6) (δ : ParamSp),
      hasFinCent x δ → triv ∈ stdRep x δ →
      ∃ f : Sp → k, f ∈ VSp x δ ∧ f ≠ 0 ∧
        (∀ v ∈ goodU x, ∀ u ∈ KSp x v, ∀ g : Sp, f (g * u) = f g)
  case2_levi_and_descent :
    ∀ x (_ : (simpleType x).branch = .prop6_6) (δ : ParamSp),
      hasFinCent x δ → triv ∉ stdRep x δ →
      ∃ (kL n' : ℕ) (σ : Fin kL → Multiset Irrep) (σ₀ : Multiset Irrep),
        1 ≤ kL ∧
        (∀ i : Fin kL, 1 ≤ (σ i).card) ∧
        (∑ i : Fin kL, ((σ i).map dim).sum) + n' = rankOf x + 1 ∧
        (∑ i : Fin kL, (σ i + (σ i).map dual)) + σ₀ = stdRep x δ + (triv ::ₘ {triv}) ∧
        ((kL = 1 ∧ (∀ i : Fin kL, σ i = {triv}) ∧ n' = rankOf x ∧ σ₀ = stdRep x δ) →
          ∃ fM : GL1 × Sp → k, fM ≠ 0 ∧
            (∀ v ∈ goodU x, ∀ u ∈ KSp x v, ∀ (t : GL1) (g : Sp), fM (t, g * u) = fM (t, g)) ∧
            (∀ t : GL1, (fun g : Sp => fM (t, g)) ≠ 0 → (fun g : Sp => fM (t, g)) ∈ VSp x δ))

/-- Proposition 6.6 (v2, pp. 60–64): splits by `triv ∈ stdRep x δ` (Case 1) vs.
`triv ∉ stdRep x δ` (Case 2), invoking `prop6_6_step6_levi_forced` on eq. (6.20) to force
`M = GL₁ × Sp_{2n}` and `σ₀ = V`, then applying `prop6_6_gl1_translate_restrict_ne_zero` to
obtain a nonzero `K_{Sp}(U)`-invariant function in `V_{Sp_{2n}}(δ)`. -/
theorem prop6_6_sp_occurrence {SimpleTriple Place ParamSp Irrep GL1 Sp k : Type*}
    [DecidableEq Irrep] [Group GL1] [Group Sp] [Zero k]
    {simpleType : SimpleTriple → SimpleQuasiSplitType}
    (ctx : Prop66Data (Place := Place) (ParamSp := ParamSp) (Irrep := Irrep)
      (GL1 := GL1) (Sp := Sp) (k := k) simpleType)
    (x : SimpleTriple) (hx : (simpleType x).branch = .prop6_6)
    (δ : ParamSp) (hδ : ctx.hasFinCent x δ) :
    ∃ f₀ : Sp → k,
      f₀ ∈ ctx.VSp x δ ∧
      f₀ ≠ 0 ∧
      (∀ v ∈ ctx.goodU x, ∀ u ∈ ctx.KSp x v, ∀ g : Sp, f₀ (g * u) = f₀ g) := by
  by_cases htriv : ctx.triv ∈ ctx.stdRep x δ
  · exact ctx.case1_triv_mem x hx δ hδ htriv
  · obtain ⟨kL, n', σ, σ₀, hkL, hpos, hdim, heq, hdesc⟩ :=
      ctx.case2_levi_and_descent x hx δ hδ htriv
    have hforced := prop6_6_step6_levi_forced ctx.dual ctx.dim ctx.triv
      ctx.dual_triv ctx.dim_triv (ctx.stdRep x δ) σ₀ htriv
      (ctx.stdRep_mult1 x δ hδ) (ctx.stdRep_selfdual x δ hδ) hkL σ hpos hdim heq
    obtain ⟨fM, hfM_ne, hfM_inv, hmem⟩ := hdesc hforced
    obtain ⟨t, hne, hinv⟩ :=
      prop6_6_gl1_translate_restrict_ne_zero (ctx.goodU x) (ctx.KSp x) fM hfM_ne hfM_inv
    exact ⟨fun g => fM (t, g), hmem t hne, hne, hinv⟩

/-- Direct wiring into `T000101.Part2ClassicalHypotheses.hProp6_6`. -/
theorem part2_hProp6_6_of_prop66Data {SimpleTriple Place ParamSp Irrep GL1 Sp k : Type*}
    [DecidableEq Irrep] [Group GL1] [Group Sp] [Zero k]
    {simpleType : SimpleTriple → SimpleQuasiSplitType}
    (ctx : Prop66Data (Place := Place) (ParamSp := ParamSp) (Irrep := Irrep)
      (GL1 := GL1) (Sp := Sp) (k := k) simpleType)
    (Occurrence : SimpleTriple → Prop)
    (hocc : ∀ x,
      (∀ δ, ctx.hasFinCent x δ →
        ∃ f₀ : Sp → k,
          f₀ ∈ ctx.VSp x δ ∧ f₀ ≠ 0 ∧
          (∀ v ∈ ctx.goodU x, ∀ u ∈ ctx.KSp x v, ∀ g : Sp, f₀ (g * u) = f₀ g)) →
      Occurrence x) :
    ∀ x, (simpleType x).branch = .prop6_6 → Occurrence x := by
  intro x hx
  exact hocc x (fun δ hδ => prop6_6_sp_occurrence ctx x hx δ hδ)

end Proposition66TypeC

section NontrivialInstance

/-- Nontrivial concrete verification of §6 results:
(1) Inert-place orthogonal eigenvalue parity (`mPlus = 1, mMinus = 1, r = 2, n = 3`) matches
    `eps = -1` in `ℤ`;
(2) Signed-permutation Weyl non-conjugacy on `ℤˣ` for `n = 2` (`(1, 1, 1)` vs `(1, 1, -1)`);
(3) Proposition 6.6 Step 6 Levi elimination genuinely applied to arbitrary unknown
    `(k, n', σ, σ₀)` for `n = 2`, `V = {1, 2, 3, 4, 5} ⊂ Fin 6`, `triv = 0`, `dual = id`,
    `dim = fun _ => 1`. -/
theorem sample_typeCD_concrete_checks :
    ((-1 : ℤˣ) = -1 ↔ Odd 1 ∧ Odd 1) ∧
    (∀ (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool),
      signedPermAct σ s (fun _ : Fin 3 => (1 : ℤˣ)) ≠
        (fun i : Fin 3 => if i = Fin.last 2 then (-1 : ℤˣ) else 1)) ∧
    (∀ {k n' : ℕ} (σ : Fin k → Multiset (Fin 6)) (σ₀ : Multiset (Fin 6)),
      1 ≤ k →
      (∀ i : Fin k, 1 ≤ (σ i).card) →
      (∑ i : Fin k, ((σ i).map (fun _ : Fin 6 => 1)).sum) + n' = 2 + 1 →
      (∑ i : Fin k, (σ i + (σ i).map id)) + σ₀ =
        ({1, 2, 3, 4, 5} : Multiset (Fin 6)) + ((0 : Fin 6) ::ₘ {0}) →
      k = 1 ∧ (∀ i : Fin k, σ i = {0}) ∧ n' = 2 ∧ σ₀ = ({1, 2, 3, 4, 5} : Multiset (Fin 6))) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (ortho_parity_matches_quadChar (k := ℤ) (by decide)
      (r := 2) (mPlus := 1) (mMinus := 1) (n := 3) (by omega) (-1 : ℤˣ) (by decide)).2
    exact h
  · have h := (prop6_2_weyl_chars_not_conjugate (n := 2) (A := ℤˣ) (-1 : ℤˣ)
      (by decide) (by decide)
      (fun _ : Fin 3 => (1 : ℤˣ))
      (fun i : Fin 3 => if i = Fin.last 2 then (-1 : ℤˣ) else 1)
      (fun i => by fin_cases i <;> decide)
      rfl (by simp)).2
    exact h
  · intro k n' σ σ₀ hk hpos hdim heq
    exact prop6_6_step6_levi_forced (Irrep := Fin 6) id (fun _ => 1) (0 : Fin 6) rfl rfl
      ({1, 2, 3, 4, 5} : Multiset (Fin 6)) σ₀
      (by decide)
      (fun τ => by fin_cases τ <;> decide)
      (fun _ _ => rfl)
      hk σ hpos hdim heq

end NontrivialInstance

end Liuxiv.TypeCDReciprocityRecognition
