import Lib.ClassField.Global.Chebotarev

/-!
# Quadratic Hilbert symbol and quadratic Hecke families over number fields

This file develops the quadratic Hilbert symbol `(a, b)_v` at finite places of a number field `K`
via local and global class field theory (`Lib.ClassField.Global.ArtinReciprocity` and
`Lib.ClassField.Global.AlbertBrauerHasseNoether`), together with the existence and reciprocity law
for quadratic Hecke families over arbitrary number fields (`quadratic-hecke-family-existence-erh-9.md`
§§1–3 and `target1-count-without-large-sieve-erh-9.md` §1 Lemma R).

## Main definitions and results

* `New.isSquare_of_v_sub_one_le`: Hensel's lemma `(H4)` for squares in `LocField v`:
  if `Valued.v (u - 1) ≤ Valued.v (4 : LocField v) * WithZero.exp (-1 : ℤ)`, then `IsSquare u`.
* `New.quadQZChar`: for `a : Kˣ`, the continuous quadratic character `Gal(Ω/K) → ℚ/ℤ` cutting out
  `K(√a)/K`, killing every complex conjugation when `IsTotallyPositive a.val`.
* `New.hilbertSymbol`: the local quadratic Hilbert symbol `(a, b)_v ∈ ℤˣ` at `v : FinPlace K`,
  defined as `1` if `abelianLift (quadQZChar a) (artinAt Gal(Ω/K) v b) = 1` and `-1` otherwise.
* `New.hilbertSymbol_eq_one_iff_ternary` & `New.hilbertSymbol_symm`: norm characterization via
  `a x² + b y² = z²` and symmetry `(a, b)_v = (b, a)_v` at every finite place `v` (including `v ∣ 2`).
* `New.hilbertSymbol_mul_right`, `New.hilbertSymbol_mul_left`, `New.hilbertSymbol_eq_one_of_even_valuation`,
  `New.hilbertSymbol_uniformizer_eq_one_iff`, `New.finprod_hilbertSymbol_eq_one`: properties `(H1)`–`(H3)`
  including the global product formula for totally positive `a : Kˣ`.
* `New.exists_sign_eq_real`, `New.AdmissibleS`, `New.exists_admissibleS`: real-place weak approximation
  and existence of a finite set `S` of finite places satisfying `(S1)`–`(S3)` (including surjectivity of
  `𝒪_Sˣ → {±1}^{r₁}`).
* `New.isSquare_of_isSquare_on_S_and_even_off_S`: Lemma 1 (an element totally positive, locally square
  on `S`, and of even valuation off `S` is a global square).
* `New.QuadraticHeckeFamily` & `New.exists_quadraticHeckeFamily`: Proposition 2 (`μ : I^S → Kˣ / Kˣ²`),
  Theorem 3 (a)–(d), and Lemma R (`reciprocity_coprime`, `reciprocity_prime`, `same_class_isSquare_on_S`)
  over every number field `K`.
-/

noncomputable section

namespace New

open NumberField QZ QZChar Cohomology Subgroup WithZero Filter Topology
open scoped Classical

/-! ## Section 1: Hensel's lemma for squares in `LocField v` `(H4)` -/

section Hensel

variable {K : Type} [Field K] [NumberField K]

/-- Hensel's lemma `(H4)` for squares in `LocField v`: if `Valued.v (u - 1) ≤ Valued.v 4 * exp (-1)`,
then `u` is a square in `LocField v` (with a square root `x` satisfying `Valued.v (x - 1) < 1`). -/
lemma isSquare_of_v_sub_one_le {v : FinPlace K} {u : LocField v}
    (hu : Valued.v (u - 1) ≤ Valued.v (4 : LocField v) * exp (-1 : ℤ)) :
    IsSquare u := by
  let q2 : WithZero (Multiplicative ℤ) := Valued.v (2 : LocField v)
  have h2_ne : (2 : LocField v) ≠ 0 := two_ne_zero
  have hq2_ne : q2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2_ne
  have hq2_le : q2 ≤ 1 := by
    dsimp only [q2]
    rw [show (2 : LocField v) = algebraMap K (LocField v) (algebraMap (𝓞 K) K (2 : 𝓞 K)) by
        rw [map_ofNat, map_ofNat],
      v_algebraMap_eq_valuation, v.valuation_of_algebraMap]
    exact v.intValuation_le_one 2
  have h4_eq : Valued.v (4 : LocField v) = q2 ^ 2 := by
    rw [show (4 : LocField v) = 2 * 2 by norm_num, map_mul, sq]
  have hq2_exp_lt : q2 * exp (-1 : ℤ) < 1 := by
    have hlt : exp (-1 : ℤ) < (1 : WithZero (Multiplicative ℤ)) := by
      rw [← exp_zero, exp_lt_exp]; omega
    exact (mul_lt_mul_of_pos_left hlt (zero_lt_iff.2 hq2_ne)).trans_le (by simpa using hq2_le)
  -- Newton iteration `x 0 = 1`, `x (n + 1) = x n - (x n ^ 2 - u) / (2 * x n)`.
  let step (x : LocField v) : LocField v := x - (x ^ 2 - u) / (2 * x)
  let seq : ℕ → LocField v := Nat.rec 1 (fun _ x ↦ step x)
  have h_inv : ∀ n : ℕ,
      Valued.v (seq n - 1) ≤ q2 * exp (-1 : ℤ) ∧
      Valued.v (seq n ^ 2 - u) ≤ q2 ^ 2 * exp (-(n + 1 : ℤ)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [seq], ?_⟩
      change Valued.v ((1 : LocField v) ^ 2 - u) ≤ q2 ^ 2 * exp (-1 : ℤ)
      rw [one_pow, ← neg_sub, Valuation.map_neg, ← h4_eq]
      exact hu
    | succ n ih =>
      obtain ⟨hx_sub, hx_sq⟩ := ih
      have hx_v1 : Valued.v (seq n) = 1 := by
        have hlt : Valued.v (seq n - 1) < Valued.v (1 : LocField v) := by
          rw [map_one]; exact hx_sub.trans_lt hq2_exp_lt
        have h1 : seq n = 1 + (seq n - 1) := by ring
        rw [h1, Valuation.map_add_eq_of_lt_left _ hlt, map_one]
      have hx_ne : seq n ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hx_v1; exact zero_ne_one hx_v1
      let δ : LocField v := (seq n ^ 2 - u) / (2 * seq n)
      have hδ_le : Valued.v δ ≤ q2 * exp (-(n + 1 : ℤ)) := by
        dsimp only [δ]
        rw [map_div₀, map_mul, hx_v1, mul_one]
        have h1 : Valued.v (seq n ^ 2 - u) / q2 ≤ (q2 ^ 2 * exp (-(n + 1 : ℤ))) / q2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hx_sq _root_.zero_le
        refine h1.trans_eq ?_
        rw [sq, mul_assoc, mul_div_cancel_left₀ _ hq2_ne]
      have hseq_succ : seq (n + 1) = seq n - δ := rfl
      constructor
      · have hsplit : seq (n + 1) - 1 = (seq n - 1) - δ := by rw [hseq_succ]; ring
        rw [hsplit]
        refine (Valued.v.map_sub _ _).trans (max_le hx_sub ?_)
        refine hδ_le.trans (mul_le_mul_of_nonneg_left ?_ _root_.zero_le)
        rw [exp_le_exp]; omega
      · have hsq_eq : seq (n + 1) ^ 2 - u = δ ^ 2 := by
          rw [hseq_succ]
          dsimp only [δ]
          field_simp [h2_ne, hx_ne]
          ring
        rw [hsq_eq, map_pow]
        have hpow : Valued.v δ ^ 2 ≤ (q2 * exp (-(n + 1 : ℤ))) ^ 2 :=
          pow_le_pow_left' hδ_le 2
        refine hpow.trans ?_
        rw [mul_pow, ← exp_nsmul]
        refine mul_le_mul_of_nonneg_left ?_ _root_.zero_le
        rw [exp_le_exp]
        simp only [nsmul_eq_mul, Nat.cast_ofNat]
        omega
  have h_step_le (n : ℕ) : Valued.v (seq (n + 1) - seq n) ≤ q2 * exp (-(n + 1 : ℤ)) := by
    have hx_v1 : Valued.v (seq n) = 1 := by
      have hlt : Valued.v (seq n - 1) < Valued.v (1 : LocField v) := by
        rw [map_one]; exact (h_inv n).1.trans_lt hq2_exp_lt
      have h1 : seq n = 1 + (seq n - 1) := by ring
      rw [h1, Valuation.map_add_eq_of_lt_left _ hlt, map_one]
    have hdiff : seq (n + 1) - seq n = -((seq n ^ 2 - u) / (2 * seq n)) := by
      change step (seq n) - seq n = _; dsimp only [step]; ring
    rw [hdiff, Valuation.map_neg, map_div₀, map_mul, hx_v1, mul_one]
    have h1 : Valued.v (seq n ^ 2 - u) / q2 ≤ (q2 ^ 2 * exp (-(n + 1 : ℤ))) / q2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (h_inv n).2 _root_.zero_le
    refine h1.trans_eq ?_
    rw [sq, mul_assoc, mul_div_cancel_left₀ _ hq2_ne]
  have h_diff_le : ∀ {m n : ℕ}, m ≤ n → Valued.v (seq n - seq m) ≤ q2 * exp (-(m + 1 : ℤ)) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have hsplit : seq (n + 1) - seq m = (seq (n + 1) - seq n) + (seq n - seq m) := by ring
      rw [hsplit]
      refine (Valued.v.map_add _ _).trans (max_le ?_ ih)
      refine (h_step_le n).trans (mul_le_mul_of_nonneg_left ?_ _root_.zero_le)
      rw [exp_le_exp]; omega
  -- `seq` is Cauchy in the complete field `LocField v`.
  have h_cauchy : CauchySeq seq := by
    rw [cauchySeq_iff]
    intro U hU
    rw [(Valued.hasBasis_uniformity (LocField v) (WithZero (Multiplicative ℤ))).mem_iff] at hU
    obtain ⟨γ, -, hγ⟩ := hU
    have hγ_ne : (MonoidWithZeroHom.ValueGroup₀.embedding γ.val : WithZero (Multiplicative ℤ)) ≠ 0 := by
      intro h0
      exact γ.ne_zero (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective (by simp [h0]))
    let N : ℕ := (-(MonoidWithZeroHom.ValueGroup₀.embedding γ.val).log).toNat + 1
    refine ⟨N, fun m hm n hn ↦ hγ ?_⟩
    change Valued.v.restrict (seq n - seq m) < γ.val
    rw [Valued.v.restrict_lt_iff_lt_embedding]
    have hle : Valued.v (seq n - seq m) ≤ q2 * exp (-(N + 1 : ℤ)) := by
      rcases le_total m n with hmn | hnm
      · refine (h_diff_le hmn).trans (mul_le_mul_of_nonneg_left ?_ _root_.zero_le)
        rw [exp_le_exp]; omega
      · rw [← neg_sub, Valuation.map_neg]
        refine (h_diff_le hnm).trans (mul_le_mul_of_nonneg_left ?_ _root_.zero_le)
        rw [exp_le_exp]; omega
    refine hle.trans_lt ?_
    calc q2 * exp (-(N + 1 : ℤ))
        ≤ 1 * exp (-(N + 1 : ℤ)) := mul_le_mul_of_nonneg_right hq2_le _root_.zero_le
      _ = exp (-(N + 1 : ℤ)) := one_mul _
      _ < MonoidWithZeroHom.ValueGroup₀.embedding γ.val := by
          rw [← exp_log hγ_ne, exp_lt_exp]
          dsimp only [N]
          omega
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete h_cauchy
  have h_sq_tendsto : Tendsto (fun n ↦ seq n ^ 2 - u) atTop (𝓝 (y ^ 2 - u)) :=
    (hy.pow 2).sub tendsto_const_nhds
  have h_sq_zero : Tendsto (fun n ↦ seq n ^ 2 - u) atTop (𝓝 0) := by
    rw [(Valued.hasBasis_nhds_zero (LocField v) (WithZero (Multiplicative ℤ))).tendsto_right_iff]
    intro γ _
    have hγ_ne : (MonoidWithZeroHom.ValueGroup₀.embedding γ.val : WithZero (Multiplicative ℤ)) ≠ 0 := by
      intro h0
      exact γ.ne_zero (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective (by simp [h0]))
    let N : ℕ := (-(MonoidWithZeroHom.ValueGroup₀.embedding γ.val).log).toNat + 1
    rw [eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    change Valued.v.restrict (seq n ^ 2 - u) < γ.val
    rw [Valued.v.restrict_lt_iff_lt_embedding]
    refine (h_inv n).2.trans_lt ?_
    calc q2 ^ 2 * exp (-(n + 1 : ℤ))
        ≤ 1 ^ 2 * exp (-(n + 1 : ℤ)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left' hq2_le 2) _root_.zero_le
      _ = exp (-(n + 1 : ℤ)) := by simp
      _ < MonoidWithZeroHom.ValueGroup₀.embedding γ.val := by
          rw [← exp_log hγ_ne, exp_lt_exp]
          have hN_le : (-(MonoidWithZeroHom.ValueGroup₀.embedding γ.val).log).toNat + 1 ≤ n := hn
          omega
  have hy_sq : y ^ 2 - u = 0 := tendsto_nhds_unique h_sq_tendsto h_sq_zero
  exact ⟨y, by rw [← sq]; exact (sub_eq_zero.1 hy_sq).symm⟩

/-- At an odd finite place (`2 ∉ v.asIdeal`), every element `u : LocField v` with
`Valued.v (u - 1) < 1` is a square in `LocField v`. -/
lemma isSquare_of_v_sub_one_lt_one {v : FinPlace K} (h2 : (2 : 𝓞 K) ∉ v.asIdeal)
    {u : LocField v} (hu : Valued.v (u - 1) < 1) :
    IsSquare u := by
  have h4 : Valued.v (4 : LocField v) = 1 := by
    have h2_unit : v.intValuation (2 : 𝓞 K) = 1 :=
      le_antisymm (v.intValuation_le_one 2) (not_lt.1 fun hlt ↦ h2 ((v.intValuation_lt_one_iff_mem 2).1 hlt))
    have h2_val : Valued.v (2 : LocField v) = 1 := by
      rw [show (2 : LocField v) = algebraMap K (LocField v) (algebraMap (𝓞 K) K (2 : 𝓞 K)) by
          rw [map_ofNat, map_ofNat],
        v_algebraMap_eq_valuation, v.valuation_of_algebraMap, h2_unit]
    rw [show (4 : LocField v) = 2 * 2 by norm_num, map_mul, h2_val, mul_one]
  refine isSquare_of_v_sub_one_le ?_
  rw [h4, one_mul]
  by_cases h0 : u - 1 = 0
  · rw [h0, map_zero]; exact _root_.zero_le
  · have hne : Valued.v (u - 1) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
    rw [← exp_log hne, ← exp_zero, exp_lt_exp] at hu
    rw [← exp_log hne, exp_le_exp]
    omega

end Hensel

/-! ## Section 2: Kummer quadratic character `quadQZChar` and local Hilbert symbol `(a, b)_v` -/

section HilbertSymbol

variable {K : Type} [Field K] [NumberField K] [Algebra K Ω]

private lemma exists_sq_eq_in_Ω {K : Type} [Field K] [Algebra K Ω] (a : Kˣ) :
    ∃ α : Ω, α ^ 2 = algebraMap K Ω a.val := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω a.val) (by norm_num : 0 < 2)
  exact ⟨α, hα⟩

/-- A chosen square root `√a ∈ Ω` of `a : Kˣ`. -/
private def sqrtInΩ {K : Type} [Field K] [Algebra K Ω] (a : Kˣ) : Ω :=
  (exists_sq_eq_in_Ω a).choose

private lemma sqrtInΩ_sq {K : Type} [Field K] [Algebra K Ω] (a : Kˣ) :
    sqrtInΩ a ^ 2 = algebraMap K Ω a.val :=
  (exists_sq_eq_in_Ω a).choose_spec

private lemma sqrtInΩ_ne_zero {K : Type} [Field K] [Algebra K Ω] (a : Kˣ) : sqrtInΩ a ≠ 0 := fun h0 ↦ by
  have h := sqrtInΩ_sq a
  rw [h0, zero_pow two_ne_zero] at h
  exact a.ne_zero ((algebraMap K Ω).injective (by simpa using h.symm))

private lemma smul_sqrtInΩ_eq_or_neg {K : Type} [Field K] [Algebra K Ω] (a : Kˣ) (g : Gal(Ω/K)) :
    g • sqrtInΩ a = sqrtInΩ a ∨ g • sqrtInΩ a = -sqrtInΩ a := by
  have hsq : (g • sqrtInΩ a) ^ 2 = sqrtInΩ a ^ 2 := by
    change g (sqrtInΩ a) ^ 2 = sqrtInΩ a ^ 2
    rw [← map_pow, sqrtInΩ_sq, AlgEquiv.commutes]
  exact sq_eq_sq_iff_eq_or_eq_neg.1 hsq

private lemma exists_algebraMap_eq_of_forall_smul_eq {x : Ω}
    (hfix : ∀ g : Gal(Ω/K), g • x = x) : ∃ c : K, algebraMap K Ω c = x := by
  have hmem : x ∈ (⊥ : IntermediateField K Ω) := by
    rw [← fixedFieldOf_fixingSubgroup (Γ := Gal(Ω/K)) (⊥ : IntermediateField K Ω)]
    exact fun ⟨g, _⟩ ↦ hfix g
  exact IntermediateField.mem_bot.1 hmem

/-- The continuous quadratic character `χ^(a) : Gal(Ω/K) → ℚ/ℤ` cutting out `K(√a) / K`.
It sends `g ↦ 0` if `g • √a = √a` and `g ↦ 1/2` (`ofZMod 2 1`) if `g • √a = -√a`. -/
def quadQZChar (a : Kˣ) : QZChar Gal(Ω/K) :=
  ⟨fun g ↦ if g • sqrtInΩ a = sqrtInΩ a then 0 else ofZMod 2 1, by
    have h_stab_open : IsOpen (MulAction.stabilizer Gal(Ω/K) (sqrtInΩ a) : Set Gal(Ω/K)) :=
      IsProGalois.isOpen_stabilizer (sqrtInΩ a)
    have h_stab_closed : IsClosed (MulAction.stabilizer Gal(Ω/K) (sqrtInΩ a) : Set Gal(Ω/K)) :=
      (MulAction.stabilizer Gal(Ω/K) (sqrtInΩ a)).isClosed_of_isOpen h_stab_open
    have h_cont : Continuous (fun g : Gal(Ω/K) ↦ if g • sqrtInΩ a = sqrtInΩ a then (0 : QZ) else ofZMod 2 1) := by
      rw [continuous_discrete_rng]
      intro y
      by_cases hy0 : y = 0
      · subst hy0
        have hpre : (fun g : Gal(Ω/K) ↦ if g • sqrtInΩ a = sqrtInΩ a then (0 : QZ) else ofZMod 2 1) ⁻¹' {0} =
            (MulAction.stabilizer Gal(Ω/K) (sqrtInΩ a) : Set Gal(Ω/K)) := by
          ext g
          simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, MulAction.mem_stabilizer_iff]
          by_cases hg : g • sqrtInΩ a = sqrtInΩ a
          · simp [hg]
          · have hne : (ofZMod 2 1 : QZ) ≠ 0 := by
              intro h0
              have := (ofZMod_injective (n := 2)) (h0.trans (map_zero _).symm)
              exact one_ne_zero this
            simp [hne]
        rw [hpre]; exact h_stab_open
      · by_cases hy1 : y = ofZMod 2 1
        · subst hy1
          have hpre : (fun g : Gal(Ω/K) ↦ if g • sqrtInΩ a = sqrtInΩ a then (0 : QZ) else ofZMod 2 1) ⁻¹' {ofZMod 2 1} =
              (MulAction.stabilizer Gal(Ω/K) (sqrtInΩ a) : Set Gal(Ω/K))ᶜ := by
            ext g
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, SetLike.mem_coe,
              MulAction.mem_stabilizer_iff]
            by_cases hg : g • sqrtInΩ a = sqrtInΩ a
            · have hne : (0 : QZ) ≠ ofZMod 2 1 := fun h0 ↦
                one_ne_zero (ofZMod_injective (n := 2) ((map_zero _).trans h0).symm)
              simp only [hg, ↓reduceIte, hne, false_iff, not_not]
            · simp only [hg, ↓reduceIte, not_false_eq_true]
          rw [hpre]; exact h_stab_closed.isOpen_compl
        · have hpre : (fun g : Gal(Ω/K) ↦ if g • sqrtInΩ a = sqrtInΩ a then (0 : QZ) else ofZMod 2 1) ⁻¹' {y} = ∅ := by
            ext g
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
            split_ifs
            · exact Ne.symm hy0
            · exact Ne.symm hy1
          rw [hpre]; exact isOpen_empty
    refine ⟨h_cont, fun g h ↦ ?_⟩
    simp only [Representation.trivial_apply]
    have h2 : ofZMod 2 (1 : ZMod 2) + ofZMod 2 (1 : ZMod 2) = (0 : QZ) := by
      rw [← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
    rcases smul_sqrtInΩ_eq_or_neg a g with hg | hg <;>
    rcases smul_sqrtInΩ_eq_or_neg a h with hh | hh
    · have hgh : (g * h) • sqrtInΩ a = sqrtInΩ a := by rw [mul_smul, hh, hg]
      simp [hg, hh, hgh]
    · have hne : -sqrtInΩ a ≠ sqrtInΩ a := fun heq ↦
        sqrtInΩ_ne_zero a (by
          have : (2 : Ω) * sqrtInΩ a = 0 := by linear_combination -heq
          exact (mul_eq_zero.1 this).resolve_left two_ne_zero)
      have hgh : (g * h) • sqrtInΩ a = -sqrtInΩ a := by rw [mul_smul, hh, smul_neg, hg]
      simp [hg, hh, hgh, hne]
    · have hne : -sqrtInΩ a ≠ sqrtInΩ a := fun heq ↦
        sqrtInΩ_ne_zero a (by
          have : (2 : Ω) * sqrtInΩ a = 0 := by linear_combination -heq
          exact (mul_eq_zero.1 this).resolve_left two_ne_zero)
      have hgh : (g * h) • sqrtInΩ a = -sqrtInΩ a := by rw [mul_smul, hh, hg]
      simp [hg, hh, hgh, hne]
    · have hne : -sqrtInΩ a ≠ sqrtInΩ a := fun heq ↦
        sqrtInΩ_ne_zero a (by
          have : (2 : Ω) * sqrtInΩ a = 0 := by linear_combination -heq
          exact (mul_eq_zero.1 this).resolve_left two_ne_zero)
      have hgh : (g * h) • sqrtInΩ a = sqrtInΩ a := by rw [mul_smul, hh, smul_neg, hg, neg_neg]
      simp [hg, hh, hgh, hne, h2]⟩

lemma mem_ker_quadQZChar_iff (a : Kˣ) (g : Gal(Ω/K)) :
    g ∈ ker (quadQZChar a) ↔ g • sqrtInΩ a = sqrtInΩ a := by
  rw [QZChar.mem_ker_iff]
  change (if g • sqrtInΩ a = sqrtInΩ a then (0 : QZ) else ofZMod 2 1) = 0 ↔ _
  by_cases hg : g • sqrtInΩ a = sqrtInΩ a
  · simp [hg]
  · have hne : (ofZMod 2 1 : QZ) ≠ 0 := fun h0 ↦
      one_ne_zero (ofZMod_injective (n := 2) (h0.trans (map_zero _).symm))
    simp [hne]

lemma quadQZChar_apply_of_sq_eq {a : Kˣ} {α : Ω} (hα : α ^ 2 = algebraMap K Ω a.val)
    (g : Gal(Ω/K)) :
    (quadQZChar a : Gal(Ω/K) → QZ) g = if g • α = α then 0 else ofZMod 2 1 := by
  have hrel : α = sqrtInΩ a ∨ α = -sqrtInΩ a :=
    sq_eq_sq_iff_eq_or_eq_neg.1 (hα.trans (sqrtInΩ_sq a).symm)
  rcases hrel with rfl | rfl
  · rfl
  · change (if g • sqrtInΩ a = sqrtInΩ a then (0 : QZ) else ofZMod 2 1) =
      if g • -sqrtInΩ a = -sqrtInΩ a then 0 else ofZMod 2 1
    simp [smul_neg]

lemma two_nsmul_quadQZChar (a : Kˣ) : (2 : ℕ) • quadQZChar a = 0 := by
  ext g
  change (2 : ℕ) • (if g • sqrtInΩ a = sqrtInΩ a then (0 : QZ) else ofZMod 2 1) = 0
  split_ifs
  · simp
  · rw [← map_nsmul, show (2 : ℕ) • (1 : ZMod 2) = 0 by decide, map_zero]

lemma quadQZChar_mul (a b : Kˣ) : quadQZChar (a * b) = quadQZChar a + quadQZChar b := by
  ext g
  have hα : (sqrtInΩ a * sqrtInΩ b) ^ 2 = algebraMap K Ω (a * b).val := by
    rw [mul_pow, sqrtInΩ_sq, sqrtInΩ_sq, Units.val_mul, map_mul]
  rw [quadQZChar_apply_of_sq_eq hα g]
  change (if g • (sqrtInΩ a * sqrtInΩ b) = sqrtInΩ a * sqrtInΩ b then (0 : QZ) else ofZMod 2 1) =
    (if g • sqrtInΩ a = sqrtInΩ a then (0 : QZ) else ofZMod 2 1) +
    (if g • sqrtInΩ b = sqrtInΩ b then (0 : QZ) else ofZMod 2 1)
  have hne (x : Ω) (hx : x ≠ 0) : -x ≠ x := fun heq ↦
    hx ((mul_eq_zero.1 (by linear_combination -heq : (2 : Ω) * x = 0)).resolve_left two_ne_zero)
  have h2 : ofZMod 2 (1 : ZMod 2) + ofZMod 2 (1 : ZMod 2) = (0 : QZ) := by
    rw [← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
  rcases smul_sqrtInΩ_eq_or_neg a g with ha | ha <;>
  rcases smul_sqrtInΩ_eq_or_neg b g with hb | hb
  · simp [smul_mul', ha, hb]
  · simp [smul_mul', ha, hb, hne _ (sqrtInΩ_ne_zero b), hne _ (mul_ne_zero (sqrtInΩ_ne_zero a) (sqrtInΩ_ne_zero b))]
  · simp [smul_mul', ha, hb, hne _ (sqrtInΩ_ne_zero a), hne _ (mul_ne_zero (sqrtInΩ_ne_zero a) (sqrtInΩ_ne_zero b))]
  · simp [smul_mul', ha, hb, hne _ (sqrtInΩ_ne_zero a), hne _ (sqrtInΩ_ne_zero b), h2]

lemma quadQZChar_eq_zero_iff_isSquare (a : Kˣ) : quadQZChar a = 0 ↔ IsSquare a := by
  constructor
  · intro h0
    have hfix : ∀ g : Gal(Ω/K), g • sqrtInΩ a = sqrtInΩ a := fun g ↦
      (mem_ker_quadQZChar_iff a g).1 (by rw [QZChar.mem_ker_iff, h0]; rfl)
    obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_forall_smul_eq hfix
    have hc_sq : c ^ 2 = a.val := (algebraMap K Ω).injective (by rw [map_pow, hc, sqrtInΩ_sq])
    have hc_ne : c ≠ 0 := fun h ↦ a.ne_zero (by rw [← hc_sq, h, zero_pow two_ne_zero])
    exact ⟨Units.mk0 c hc_ne, Units.ext (by simpa [sq] using hc_sq.symm)⟩
  · rintro ⟨c, hc⟩
    have hα : (algebraMap K Ω c.val) ^ 2 = algebraMap K Ω a.val := by
      rw [← map_pow, sq, ← Units.val_mul, ← hc]
    ext g
    rw [quadQZChar_apply_of_sq_eq hα g, smul_algebraMap]
    simp

/-- If `a : Kˣ` is totally positive, then `quadQZChar a` kills every complex conjugation. -/
lemma quadQZChar_eq_zero_of_isComplexConj {a : Kˣ} (ha : IsTotallyPositive a.val)
    {c : Gal(Ω/K)} (hc : IsComplexConj c) : (quadQZChar a : Gal(Ω/K) → QZ) c = 0 := by
  obtain ⟨j, hj⟩ := hc
  have hreal : NumberField.ComplexEmbedding.IsReal (j.comp (algebraMap K Ω)) :=
    Cohomology.isReal_comp_algebraMap hj
  let σ : K →+* ℝ :=
    { toFun := fun x ↦ (j (algebraMap K Ω x)).re
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have hx : (j (algebraMap K Ω x)).im = 0 :=
          Complex.conj_eq_iff_im.1 (RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.1 hreal) x)
        have hy : (j (algebraMap K Ω y)).im = 0 :=
          Complex.conj_eq_iff_im.1 (RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.1 hreal) y)
        simp [hx, hy]
      map_zero' := by simp
      map_add' := fun x y ↦ by simp }
  have ha_pos : 0 < (j (algebraMap K Ω a.val)).re := ha σ
  have ha_im : (j (algebraMap K Ω a.val)).im = 0 :=
    Complex.conj_eq_iff_im.1 (RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.1 hreal) a.val)
  have hsq : j (sqrtInΩ a) ^ 2 = j (algebraMap K Ω a.val) := by
    rw [← map_pow, sqrtInΩ_sq]
  have him : (j (sqrtInΩ a)).im = 0 := by
    have h1 : (j (sqrtInΩ a) ^ 2).im = 0 := by rw [hsq, ha_im]
    have h2 : (j (sqrtInΩ a) ^ 2).re > 0 := by rw [hsq]; exact ha_pos
    simp only [sq, Complex.mul_im, Complex.mul_re] at h1 h2
    have hmul : (j (sqrtInΩ a)).re * (j (sqrtInΩ a)).im = 0 := by linarith
    rcases mul_eq_zero.1 hmul with hre | him
    · nlinarith
    · exact him
  have hfix : c • sqrtInΩ a = sqrtInΩ a := j.injective (by
    rw [hj, Complex.star_def, Complex.conj_eq_iff_im.2 him])
  exact (QZChar.mem_ker_iff _).1 ((mem_ker_quadQZChar_iff a c).2 hfix)

/-- The local quadratic Hilbert symbol `(a, b)_v ∈ ℤˣ` at a finite place `v : FinPlace K`, defined
via the local Artin map: `1` if `abelianLift (quadQZChar a) (artinAt Gal(Ω/K) v b) = 1`, else `-1`. -/
def hilbertSymbol (v : FinPlace K) (a : Kˣ) (b : (LocField v)ˣ) : ℤˣ :=
  if abelianLift (quadQZChar a) (artinAt Gal(Ω/K) v b) = 1 then 1 else -1

lemma hilbertSymbol_eq_one_iff (v : FinPlace K) (a : Kˣ) (b : (LocField v)ˣ) :
    hilbertSymbol v a b = 1 ↔ abelianLift (quadQZChar a) (artinAt Gal(Ω/K) v b) = 1 := by
  dsimp only [hilbertSymbol]
  split_ifs with h
  · simp [h]
  · simp [h]

lemma abelianLift_quadQZChar_sq (a : Kˣ) (x : TopologicalAbelianization Gal(Ω/K)) :
    abelianLift (quadQZChar a) x ^ 2 = 1 := by
  have h : (abelianLift (quadQZChar a) x ^ 2).toAdd = 0 := by
    change 2 • (abelianLift (quadQZChar a) x).toAdd = 0
    obtain ⟨g, rfl⟩ := Quot.exists_rep x
    have h2 := congrFun (congrArg Subtype.val (two_nsmul_quadQZChar a)) g
    exact h2
  exact Multiplicative.toAdd.injective (by simpa using h)

private lemma mul_qz_eq_one_or_half {y : Multiplicative QZ} (hy : y ^ 2 = 1) :
    y = 1 ∨ y = Multiplicative.ofAdd (ofZMod 2 1) := by
  have h2 : (2 : ℕ) • y.toAdd = 0 := by
    rw [two_nsmul]
    simpa [sq] using congrArg Multiplicative.toAdd hy
  obtain ⟨x, hx⟩ := exists_ofZMod h2
  fin_cases x
  · left
    exact Multiplicative.toAdd.injective (by
      have h0 : ofZMod 2 (0 : ZMod 2) = y.toAdd := hx
      rw [map_zero] at h0
      exact h0.symm)
  · right
    exact Multiplicative.toAdd.injective hx.symm

private lemma sign_mul_of_sq_eq_one {y₁ y₂ : Multiplicative QZ} (hy₁ : y₁ ^ 2 = 1)
    (hy₂ : y₂ ^ 2 = 1) :
    (if y₁ * y₂ = 1 then (1 : ℤˣ) else -1) =
      (if y₁ = 1 then (1 : ℤˣ) else -1) * (if y₂ = 1 then (1 : ℤˣ) else -1) := by
  have hne : (Multiplicative.ofAdd (ofZMod 2 1) : Multiplicative QZ) ≠ 1 := fun h0 ↦
    one_ne_zero (ofZMod_injective (n := 2) ((congrArg Multiplicative.toAdd h0).trans (map_zero _).symm))
  have hsq : (Multiplicative.ofAdd (ofZMod 2 1) : Multiplicative QZ) *
      Multiplicative.ofAdd (ofZMod 2 1) = 1 := by
    apply Multiplicative.toAdd.injective
    change ofZMod 2 (1 : ZMod 2) + ofZMod 2 (1 : ZMod 2) = 0
    rw [← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
  rcases mul_qz_eq_one_or_half hy₁ with rfl | rfl <;>
  rcases mul_qz_eq_one_or_half hy₂ with rfl | rfl <;>
  simp [hne, hsq]

lemma hilbertSymbol_mul_right (v : FinPlace K) (a : Kˣ) (b₁ b₂ : (LocField v)ˣ) :
    hilbertSymbol v a (b₁ * b₂) = hilbertSymbol v a b₁ * hilbertSymbol v a b₂ := by
  dsimp only [hilbertSymbol]
  rw [map_mul, map_mul]
  exact sign_mul_of_sq_eq_one (abelianLift_quadQZChar_sq a _) (abelianLift_quadQZChar_sq a _)

lemma hilbertSymbol_mul_left (v : FinPlace K) (a₁ a₂ : Kˣ) (b : (LocField v)ˣ) :
    hilbertSymbol v (a₁ * a₂) b = hilbertSymbol v a₁ b * hilbertSymbol v a₂ b := by
  have hprod : abelianLift (quadQZChar (a₁ * a₂)) (artinAt Gal(Ω/K) v b) =
      abelianLift (quadQZChar a₁) (artinAt Gal(Ω/K) v b) *
      abelianLift (quadQZChar a₂) (artinAt Gal(Ω/K) v b) := by
    obtain ⟨g, hg⟩ := Quot.exists_rep (artinAt Gal(Ω/K) v b)
    rw [← hg]
    change Multiplicative.ofAdd ((quadQZChar (a₁ * a₂) : Gal(Ω/K) → QZ) g) =
      Multiplicative.ofAdd ((quadQZChar a₁ : Gal(Ω/K) → QZ) g) *
      Multiplicative.ofAdd ((quadQZChar a₂ : Gal(Ω/K) → QZ) g)
    rw [quadQZChar_mul]
    rfl
  dsimp only [hilbertSymbol]
  rw [hprod]
  exact sign_mul_of_sq_eq_one (abelianLift_quadQZChar_sq a₁ _) (abelianLift_quadQZChar_sq a₂ _)

lemma hilbertSymbol_one_right (v : FinPlace K) (a : Kˣ) : hilbertSymbol v a 1 = 1 := by
  simp [hilbertSymbol]

lemma hilbertSymbol_one_left (v : FinPlace K) (b : (LocField v)ˣ) : hilbertSymbol v 1 b = 1 := by
  have h1 : quadQZChar (K := K) 1 = 0 := (quadQZChar_eq_zero_iff_isSquare 1).2 ⟨1, by simp⟩
  rw [hilbertSymbol_eq_one_iff, h1]
  obtain ⟨g, hg⟩ := Quot.exists_rep (artinAt Gal(Ω/K) v b)
  rw [← hg]; rfl

lemma hilbertSymbol_sq_right (v : FinPlace K) (a : Kˣ) (b : (LocField v)ˣ) :
    hilbertSymbol v a (b ^ 2) = 1 := by
  rw [sq, hilbertSymbol_mul_right, Int.units_mul_self]

lemma hilbertSymbol_sq_left (v : FinPlace K) (a : Kˣ) (b : (LocField v)ˣ) :
    hilbertSymbol v (a ^ 2) b = 1 := by
  rw [sq, hilbertSymbol_mul_left, Int.units_mul_self]

lemma hilbertSymbol_inv_right (v : FinPlace K) (a : Kˣ) (b : (LocField v)ˣ) :
    hilbertSymbol v a b⁻¹ = hilbertSymbol v a b := by
  have h := hilbertSymbol_mul_right v a b b⁻¹
  rw [mul_inv_cancel, hilbertSymbol_one_right] at h
  have h2 := congrArg (hilbertSymbol v a b * ·) h
  simpa [← mul_assoc, Int.units_mul_self] using h2.symm

lemma hilbertSymbol_inv_left (v : FinPlace K) (a : Kˣ) (b : (LocField v)ˣ) :
    hilbertSymbol v a⁻¹ b = hilbertSymbol v a b := by
  have h := hilbertSymbol_mul_left v a a⁻¹ b
  rw [mul_inv_cancel, hilbertSymbol_one_left] at h
  have h2 := congrArg (hilbertSymbol v a b * ·) h
  simpa [← mul_assoc, Int.units_mul_self] using h2.symm

/-- **Norm characterization of the local Hilbert symbol:** `(a, b)_v = 1` if and only if
`b = x² - a z²` for some `x, z ∈ LocField v` (which includes the case where `a` is a square in
`LocField v`, since `b = ((b+1)/2)² - c² ((b-1)/(2c))²`). -/
lemma hilbertSymbol_eq_one_iff_exists_sq_sub_mul_sq (v : FinPlace K) (a : Kˣ)
    (b : (LocField v)ˣ) :
    hilbertSymbol v a b = 1 ↔
      ∃ x z : LocField v, x ^ 2 - algebraMap K (LocField v) a.val * z ^ 2 = b.val := by
  rw [hilbertSymbol_eq_one_iff]
  let χ := quadQZChar a
  let L : IntermediateField K Ω := fixedFieldOf (ker χ)
  have hker_open : Fact (ker χ).IsOpen := ⟨isOpen_ker χ⟩
  have hα_mem : sqrtInΩ a ∈ L := fun ⟨g, hg⟩ ↦ (mem_ker_quadQZChar_iff a g).1 hg
  let αL : L := ⟨sqrtInΩ a, hα_mem⟩
  have hαL_sq : αL ^ 2 = algebraMap K L a.val := Subtype.ext (sqrtInΩ_sq a)
  by_cases ha_sq : IsSquare a
  · have hχ0 : χ = 0 := (quadQZChar_eq_zero_iff_isSquare a).2 ha_sq
    have hlhs : abelianLift χ (artinAt Gal(Ω/K) v b) = 1 := by
      rw [hχ0]
      obtain ⟨g, hg⟩ := Quot.exists_rep (artinAt Gal(Ω/K) v b)
      rw [← hg]; rfl
    obtain ⟨c, hc⟩ := ha_sq
    have hc_val : (algebraMap K (LocField v) c.val) ^ 2 = algebraMap K (LocField v) a.val := by
      rw [← map_pow, sq, ← Units.val_mul, ← hc]
    have hc_ne : algebraMap K (LocField v) c.val ≠ 0 := by
      intro h0; exact c.ne_zero ((algebraMap K (LocField v)).injective (by simp [h0]))
    refine ⟨fun _ ↦ ⟨(b.val + 1) / 2, (b.val - 1) / (2 * algebraMap K (LocField v) c.val), ?_⟩,
      fun _ ↦ hlhs⟩
    rw [← hc_val]
    field_simp [two_ne_zero, hc_ne]
    ring
  · -- `¬IsSquare a`, so `[L : K] = 2` and `{1, αL}` is a `K`-basis of `L`.
    have hχ_ne : χ ≠ 0 := mt (quadQZChar_eq_zero_iff_isSquare a).1 ha_sq
    obtain ⟨g₀, hg₀⟩ : ∃ g₀ : Gal(Ω/K), g₀ • sqrtInΩ a = -sqrtInΩ a := by
      by_contra! hall
      apply hχ_ne
      ext g
      rcases smul_sqrtInΩ_eq_or_neg a g with h | h
      · exact (QZChar.mem_ker_iff _).1 ((mem_ker_quadQZChar_iff a g).2 h)
      · exact absurd h (hall g)
    -- Every `t ∈ L` equals `x + z • αL` with `x, z ∈ K` and `Algebra.norm K t = x^2 - a z^2`.
    have hL_span (t : L) : ∃ x z : K, t = algebraMap K L x + algebraMap K L z * αL := by
      have h_sum_fix (g : Gal(Ω/K)) : g • (t.val + g₀ • t.val) = t.val + g₀ • t.val := by
        have hker_norm : (ker χ).Normal := MonoidHom.normal_ker _
        rcases smul_sqrtInΩ_eq_or_neg a g with hg | hg
        · have hg_mem : g ∈ ker χ := (mem_ker_quadQZChar_iff a g).2 hg
          have h1 : g • t.val = t.val := t.2 ⟨g, hg_mem⟩
          have h2 : g • (g₀ • t.val) = g₀ • t.val := by
            have hconj : g₀⁻¹ * g * g₀ ∈ ker χ := hker_norm.conj_mem' g hg_mem g₀
            have h3 : (g₀⁻¹ * g * g₀) • t.val = t.val := t.2 ⟨_, hconj⟩
            calc g • (g₀ • t.val) = g₀ • ((g₀⁻¹ * g * g₀) • t.val) := by
                  simp [mul_smul]
              _ = g₀ • t.val := by rw [h3]
          rw [smul_add, h1, h2]
        · have hgg0 : g * g₀ ∈ ker χ := (mem_ker_quadQZChar_iff a _).2 (by
            rw [mul_smul, hg₀, smul_neg, hg, neg_neg])
          have hg02 : g₀ * g₀ ∈ ker χ := (mem_ker_quadQZChar_iff a _).2 (by
            rw [mul_smul, hg₀, smul_neg, hg₀, neg_neg])
          have h1 : g • (g₀ • t.val) = t.val := by
            rw [← mul_smul]; exact t.2 ⟨_, hgg0⟩
          have h2 : g • t.val = g₀ • t.val := by
            have hg_eq : g₀⁻¹ * g ∈ ker χ := (mem_ker_quadQZChar_iff a _).2 (by
              have hinv : g₀⁻¹ • sqrtInΩ a = -sqrtInΩ a := by
                have htmp := congrArg (g₀⁻¹ • ·) hg₀
                simp only [inv_smul_smul, smul_neg] at htmp
                exact neg_eq_iff_eq_neg.1 htmp.symm
              rw [mul_smul, hg, smul_neg, hinv, neg_neg])
            have h3 : (g₀⁻¹ * g) • t.val = t.val := t.2 ⟨_, hg_eq⟩
            calc g • t.val = g₀ • ((g₀⁻¹ * g) • t.val) := by simp [mul_smul]
              _ = g₀ • t.val := by rw [h3]
          rw [smul_add, h1, h2, add_comm]
      have h_diff_fix (g : Gal(Ω/K)) :
          g • ((t.val - g₀ • t.val) / sqrtInΩ a) = (t.val - g₀ • t.val) / sqrtInΩ a := by
        have hker_norm : (ker χ).Normal := MonoidHom.normal_ker _
        have hsmul_div : g • ((t.val - g₀ • t.val) / sqrtInΩ a) =
            (g • t.val - g • (g₀ • t.val)) / (g • sqrtInΩ a) := by
          change g ((t.val - g₀ • t.val) / sqrtInΩ a) = _
          rw [map_div₀, map_sub]; rfl
        rw [hsmul_div]
        rcases smul_sqrtInΩ_eq_or_neg a g with hg | hg
        · have hg_mem : g ∈ ker χ := (mem_ker_quadQZChar_iff a g).2 hg
          have h1 : g • t.val = t.val := t.2 ⟨g, hg_mem⟩
          have h2 : g • (g₀ • t.val) = g₀ • t.val := by
            have hconj : g₀⁻¹ * g * g₀ ∈ ker χ := hker_norm.conj_mem' g hg_mem g₀
            have h3 : (g₀⁻¹ * g * g₀) • t.val = t.val := t.2 ⟨_, hconj⟩
            calc g • (g₀ • t.val) = g₀ • ((g₀⁻¹ * g * g₀) • t.val) := by simp [mul_smul]
              _ = g₀ • t.val := by rw [h3]
          rw [h1, h2, hg]
        · have hgg0 : g * g₀ ∈ ker χ := (mem_ker_quadQZChar_iff a _).2 (by
            rw [mul_smul, hg₀, smul_neg, hg, neg_neg])
          have h1 : g • (g₀ • t.val) = t.val := by rw [← mul_smul]; exact t.2 ⟨_, hgg0⟩
          have h2 : g • t.val = g₀ • t.val := by
            have hg_eq : g₀⁻¹ * g ∈ ker χ := (mem_ker_quadQZChar_iff a _).2 (by
              have hinv : g₀⁻¹ • sqrtInΩ a = -sqrtInΩ a := by
                have htmp := congrArg (g₀⁻¹ • ·) hg₀
                simp only [inv_smul_smul, smul_neg] at htmp
                exact neg_eq_iff_eq_neg.1 htmp.symm
              rw [mul_smul, hg, smul_neg, hinv, neg_neg])
            have h3 : (g₀⁻¹ * g) • t.val = t.val := t.2 ⟨_, hg_eq⟩
            calc g • t.val = g₀ • ((g₀⁻¹ * g) • t.val) := by simp [mul_smul]
              _ = g₀ • t.val := by rw [h3]
          rw [h1, h2, hg, div_neg, ← neg_div, neg_sub]
      obtain ⟨s₁, hs₁⟩ := exists_algebraMap_eq_of_forall_smul_eq h_sum_fix
      obtain ⟨s₂, hs₂⟩ := exists_algebraMap_eq_of_forall_smul_eq h_diff_fix
      refine ⟨s₁ / 2, s₂ / 2, Subtype.ext ?_⟩
      change t.val = algebraMap K Ω (s₁ / 2) + algebraMap K Ω (s₂ / 2) * sqrtInΩ a
      rw [map_div₀, map_div₀, map_ofNat, hs₁, hs₂]
      have hne := sqrtInΩ_ne_zero a
      field_simp [two_ne_zero, hne]
      ring
    have hα_not_K : ∀ x : K, algebraMap K L x ≠ αL := fun x hx ↦
      ha_sq ⟨Units.mk0 x (fun h0 ↦ sqrtInΩ_ne_zero a (by
        have := congrArg Subtype.val hx; simpa [h0, αL] using this.symm)),
        Units.ext ((algebraMap K L).injective (by
          have h2 := congrArg (· ^ 2) hx
          rw [hαL_sq, ← map_pow, sq] at h2
          simpa [map_mul] using h2.symm))⟩
    have h_norm_L (x z : K) :
        Algebra.norm K (algebraMap K L x + algebraMap K L z * αL) = x ^ 2 - a.val * z ^ 2 := by
      have hli : LinearIndependent K ![((1 : L)), αL] := by
        rw [Fintype.linearIndependent_iff]
        intro f hf
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Algebra.smul_def, mul_one] at hf
        have hf1 : f 1 = 0 := by
          by_contra h1
          apply hα_not_K (-(f 0) / f 1)
          rw [map_div₀, map_neg]
          have h1' : algebraMap K L (f 1) ≠ 0 := by
            simpa using (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).2 h1
          field_simp [h1']
          linear_combination -hf
        have hf0 : f 0 = 0 := by
          simp only [hf1, map_zero, zero_mul, add_zero] at hf
          exact (algebraMap K L).injective (by simpa using hf)
        intro i; fin_cases i <;> assumption
      have hsp : Submodule.span K (Set.range ![((1 : L)), αL]) = ⊤ := by
        rw [eq_top_iff]
        intro t _
        obtain ⟨x', z', rfl⟩ := hL_span t
        refine Submodule.add_mem _ ?_ ?_
        · rw [show algebraMap K L x' = x' • (1 : L) by simp [Algebra.smul_def]]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
        · rw [show algebraMap K L z' * αL = z' • αL by simp [Algebra.smul_def]]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      let B : Module.Basis (Fin 2) K L := Module.Basis.mk hli (le_of_eq hsp.symm)
      rw [Algebra.norm_eq_matrix_det B, Matrix.det_fin_two]
      have hB0 : B 0 = 1 := by simp [B]
      have hB1 : B 1 = αL := by simp [B]
      have hrepr (p q : K) : B.repr (algebraMap K L p + algebraMap K L q * αL) =
          Finsupp.equivFunOnFinite.symm ![p, q] := by
        apply B.repr.symm.injective
        rw [LinearEquiv.symm_apply_apply, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
          Finsupp.sum_fintype]
        · simp [Fin.sum_univ_two, hB0, hB1, Algebra.smul_def]
        · intro _; simp
      have hM00 : Algebra.leftMulMatrix B (algebraMap K L x + algebraMap K L z * αL) 0 0 = x := by
        rw [Algebra.leftMulMatrix_eq_repr_mul, hB0, mul_one, hrepr]; rfl
      have hM10 : Algebra.leftMulMatrix B (algebraMap K L x + algebraMap K L z * αL) 1 0 = z := by
        rw [Algebra.leftMulMatrix_eq_repr_mul, hB0, mul_one, hrepr]; rfl
      have hmul1 : (algebraMap K L x + algebraMap K L z * αL) * B 1 =
          algebraMap K L (a.val * z) + algebraMap K L x * αL := by
        rw [hB1, add_mul, mul_assoc, ← sq, hαL_sq, map_mul]; ring
      have hM01 : Algebra.leftMulMatrix B (algebraMap K L x + algebraMap K L z * αL) 0 1 = a.val * z := by
        rw [Algebra.leftMulMatrix_eq_repr_mul, hmul1, hrepr]; rfl
      have hM11 : Algebra.leftMulMatrix B (algebraMap K L x + algebraMap K L z * αL) 1 1 = x := by
        rw [Algebra.leftMulMatrix_eq_repr_mul, hmul1, hrepr]; rfl
      rw [hM00, hM01, hM10, hM11]
      ring
    constructor
    · intro h1
      -- Pick a place `w` of `L` above `v` and get a local norm `y : (LocField w)ˣ` with `localNorm K w y = b`.
      obtain ⟨w, -, hwb⟩ := v.isPlaceOver_placeOver.exists_above (L := L)
      have h1' : abelianLift χ (artinAt Gal(Ω/K) (w.below K) (hwb.symm ▸ b)) = 1 := by
        subst hwb; exact h1
      obtain ⟨y, hy⟩ := exists_localNorm_of_abelianLift_artinAt (L := L) h1'
      subst hwb
      obtain ⟨hfin, hnorm⟩ := IsPlaceOver.finite_and_localNorm_eq_norm K w
      let _ : Algebra (LocField (w.below K)) (LocField w) := (locMap (algebraMap K L) rfl).toAlgebra
      have hy_norm : Algebra.norm (LocField (w.below K)) y.val = b.val := by
        have h := congrArg Units.val (hnorm y)
        rw [hy] at h
        exact h.symm
      let β : LocField w := algebraMap L (LocField w) αL
      have hβ_sq : β ^ 2 = algebraMap (LocField (w.below K)) (LocField w)
          (algebraMap K (LocField (w.below K)) a.val) := by
        dsimp only [β]
        rw [← map_pow, hαL_sq]
        exact (locMap_algebraMap (algebraMap K L) rfl a.val).symm
      by_cases hβ_in : ∃ c : LocField (w.below K), algebraMap (LocField (w.below K)) (LocField w) c = β
      · obtain ⟨c, hc⟩ := hβ_in
        have hc_sq : c ^ 2 = algebraMap K (LocField (w.below K)) a.val :=
          (algebraMap (LocField (w.below K)) (LocField w)).injective (by rw [map_pow, hc, hβ_sq])
        have hc_ne : c ≠ 0 := fun h0 ↦ a.ne_zero ((algebraMap K (LocField (w.below K))).injective
          (by rw [← hc_sq, h0, zero_pow two_ne_zero, map_zero]))
        refine ⟨(b.val + 1) / 2, (b.val - 1) / (2 * c), ?_⟩
        rw [← hc_sq]
        field_simp [two_ne_zero, hc_ne]
        ring
      · -- `β ∉ LocField (w.below K)`, so `{1, β}` is a `LocField (w.below K)`-basis of `LocField w`.
        have hli_W : LinearIndependent (LocField (w.below K)) ![((1 : LocField w)), β] := by
          rw [Fintype.linearIndependent_iff]
          intro f hf
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Algebra.smul_def, mul_one] at hf
          have hf1 : f 1 = 0 := by
            by_contra h1
            apply hβ_in
            refine ⟨-(f 0) / f 1, ?_⟩
            rw [map_div₀, map_neg]
            have h1' : algebraMap (LocField (w.below K)) (LocField w) (f 1) ≠ 0 := by
              simpa using (map_ne_zero_iff _ (algebraMap (LocField (w.below K)) (LocField w)).injective).2 h1
            field_simp [h1']
            linear_combination -hf
          have hf0 : f 0 = 0 := by
            simp only [hf1, map_zero, zero_mul, add_zero] at hf
            exact (algebraMap (LocField (w.below K)) (LocField w)).injective (by simpa using hf)
          intro i; fin_cases i <;> assumption
        -- The finite-dimensional `LocField (w.below K)`-subspace `span {1, β}` is closed in `LocField w`
        -- and contains the dense image of `L`, hence equals `⊤`.
        have hsp_W : Submodule.span (LocField (w.below K)) (Set.range ![((1 : LocField w)), β]) = ⊤ := by
          let S_sub : Submodule (LocField (w.below K)) (LocField w) :=
            Submodule.span (LocField (w.below K)) (Set.range ![((1 : LocField w)), β])
          have h_dense : DenseRange (algebraMap L (LocField w)) := w.denseRange_algebraMap L
          have h_sub_S : Set.range (algebraMap L (LocField w)) ⊆ (S_sub : Set (LocField w)) := by
            rintro _ ⟨t, rfl⟩
            obtain ⟨x', z', rfl⟩ := hL_span t
            rw [map_add, map_mul]
            refine S_sub.add_mem ?_ ?_
            · rw [← locMap_algebraMap (algebraMap K L) rfl x']
              change algebraMap (LocField (w.below K)) (LocField w) (algebraMap K (LocField (w.below K)) x') ∈ S_sub
              rw [show algebraMap (LocField (w.below K)) (LocField w) (algebraMap K (LocField (w.below K)) x') =
                  (algebraMap K (LocField (w.below K)) x') • (1 : LocField w) by simp [Algebra.smul_def]]
              exact S_sub.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩)
            · rw [← locMap_algebraMap (algebraMap K L) rfl z']
              change algebraMap (LocField (w.below K)) (LocField w) (algebraMap K (LocField (w.below K)) z') * β ∈ S_sub
              rw [show algebraMap (LocField (w.below K)) (LocField w) (algebraMap K (LocField (w.below K)) z') * β =
                  (algebraMap K (LocField (w.below K)) z') • β by simp [Algebra.smul_def]]
              exact S_sub.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩)
          let _ : NontriviallyNormedField (LocField (w.below K)) :=
            Valued.toNontriviallyNormedField (LocField (w.below K)) _
          have _ : ContinuousSMul (LocField (w.below K)) (LocField w) :=
            continuousSMul_of_algebraMap _ _ (continuous_locMap _ _)
          have _ : FiniteDimensional (LocField (w.below K)) S_sub :=
            FiniteDimensional.span_of_finite _ (Set.finite_range _)
          have h_closed : IsClosed (S_sub : Set (LocField w)) :=
            Submodule.isClosed_of_finiteDimensional S_sub
          rw [eq_top_iff]
          intro z _
          have h_univ : closure (S_sub : Set (LocField w)) = Set.univ :=
            Set.eq_univ_of_subset (closure_mono h_sub_S) h_dense.closure_eq
          rw [h_closed.closure_eq] at h_univ
          rw [← SetLike.mem_coe, h_univ]
          trivial
        let BW : Module.Basis (Fin 2) (LocField (w.below K)) (LocField w) :=
          Module.Basis.mk hli_W (le_of_eq hsp_W.symm)
        have hBW0 : BW 0 = 1 := by simp [BW]
        have hBW1 : BW 1 = β := by simp [BW]
        let x : LocField (w.below K) := BW.repr y.val 0
        let z : LocField (w.below K) := BW.repr y.val 1
        have hy_eq : y.val = algebraMap (LocField (w.below K)) (LocField w) x +
            algebraMap (LocField (w.below K)) (LocField w) z * β := by
          have := (BW.sum_repr y.val).symm
          simpa [Fin.sum_univ_two, hBW0, hBW1, Algebra.smul_def, x, z] using this
        refine ⟨x, z, ?_⟩
        rw [← hy_norm, Algebra.norm_eq_matrix_det BW, Matrix.det_fin_two]
        have hreprW (p q : LocField (w.below K)) :
            BW.repr (algebraMap (LocField (w.below K)) (LocField w) p +
              algebraMap (LocField (w.below K)) (LocField w) q * β) =
            Finsupp.equivFunOnFinite.symm ![p, q] := by
          apply BW.repr.symm.injective
          rw [LinearEquiv.symm_apply_apply, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
            Finsupp.sum_fintype]
          · simp [Fin.sum_univ_two, hBW0, hBW1, Algebra.smul_def]
          · intro _; simp
        have hM00 : Algebra.leftMulMatrix BW y.val 0 0 = x := by
          rw [Algebra.leftMulMatrix_eq_repr_mul, hBW0, mul_one, hy_eq, hreprW]; rfl
        have hM10 : Algebra.leftMulMatrix BW y.val 1 0 = z := by
          rw [Algebra.leftMulMatrix_eq_repr_mul, hBW0, mul_one, hy_eq, hreprW]; rfl
        have hmul1 : y.val * BW 1 =
            algebraMap (LocField (w.below K)) (LocField w) (algebraMap K (LocField (w.below K)) a.val * z) +
            algebraMap (LocField (w.below K)) (LocField w) x * β := by
          rw [hBW1, hy_eq, add_mul, mul_assoc, ← sq, hβ_sq, map_mul]; ring
        have hM01 : Algebra.leftMulMatrix BW y.val 0 1 = algebraMap K (LocField (w.below K)) a.val * z := by
          rw [Algebra.leftMulMatrix_eq_repr_mul, hmul1, hreprW]; rfl
        have hM11 : Algebra.leftMulMatrix BW y.val 1 1 = x := by
          rw [Algebra.leftMulMatrix_eq_repr_mul, hmul1, hreprW]; rfl
        rw [hM00, hM01, hM10, hM11]
        ring
    · rintro ⟨x, z, hxz⟩
      -- Since `K` is dense in `LocField v`, `b = x² - a z²` lies in the closure of `Algebra.norm K '' L`.
      refine abelianLift_artinAt_eq_one_of_mem_closure (L := L) ?_
      have h_dense : DenseRange (algebraMap K (LocField v)) := v.denseRange_algebraMap K
      have h_pair : (x, z) ∈ closure (Set.range fun p : K × K ↦
          (algebraMap K (LocField v) p.1, algebraMap K (LocField v) p.2)) :=
        (h_dense.prodMap h_dense) (x, z)
      let F : LocField v × LocField v → LocField v :=
        fun p ↦ p.1 ^ 2 - algebraMap K (LocField v) a.val * p.2 ^ 2
      have hF_cont : Continuous F := by fun_prop
      have h_mem : F (x, z) ∈ closure (F '' Set.range fun p : K × K ↦
          (algebraMap K (LocField v) p.1, algebraMap K (LocField v) p.2)) :=
        image_closure_subset_closure_image hF_cont ⟨(x, z), h_pair, rfl⟩
      rw [show F (x, z) = b.val from hxz] at h_mem
      refine closure_mono ?_ h_mem
      rintro _ ⟨_, ⟨⟨x', z'⟩, rfl⟩, rfl⟩
      refine ⟨algebraMap K L x' + algebraMap K L z' * αL, ?_⟩
      dsimp only [F]
      rw [h_norm_L x' z']
      simp

/-- **Ternary quadratic form characterization of the local Hilbert symbol:** `(a, b)_v = 1`
if and only if `a x² + b y² = z²` has a nontrivial solution `(x, y, z) ≠ 0` in `LocField v`. -/
lemma hilbertSymbol_eq_one_iff_ternary (v : FinPlace K) (a : Kˣ) (b : (LocField v)ˣ) :
    hilbertSymbol v a b = 1 ↔
      ∃ x y z : LocField v, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        algebraMap K (LocField v) a.val * x ^ 2 + b.val * y ^ 2 = z ^ 2 := by
  rw [hilbertSymbol_eq_one_iff_exists_sq_sub_mul_sq]
  constructor
  · rintro ⟨x, z, hxz⟩
    exact ⟨z, 1, x, Or.inr (Or.inl one_ne_zero), by linear_combination -hxz⟩
  · rintro ⟨x, y, z, hne, heq⟩
    by_cases hy : y = 0
    · subst hy
      have hx : x ≠ 0 := by
        intro hx0; subst hx0
        have hz0 : z = 0 := by simpa using heq.symm
        rcases hne with h | h | h
        · exact h rfl
        · exact h rfl
        · exact h hz0
      set c : LocField v := z / x
      have ha_sq : c ^ 2 = algebraMap K (LocField v) a.val := by
        dsimp only [c]
        field_simp [hx]
        linear_combination -heq
      have hc_ne : c ≠ 0 := fun h0 ↦ a.ne_zero ((algebraMap K (LocField v)).injective
        (by rw [← ha_sq, h0, zero_pow two_ne_zero, map_zero]))
      refine ⟨(b.val + 1) / 2, (b.val - 1) / (2 * c), ?_⟩
      rw [← ha_sq]
      field_simp [two_ne_zero, hc_ne]
      ring
    · refine ⟨z / y, x / y, ?_⟩
      field_simp [hy]
      linear_combination -heq

/-- **Symmetry of the local quadratic Hilbert symbol `(H1)`** at EVERY finite place `v`
(including `v ∣ 2`). -/
lemma hilbertSymbol_symm (v : FinPlace K) (a b : Kˣ) :
    hilbertSymbol v a (ideleAt v (principalIdele b)) =
      hilbertSymbol v b (ideleAt v (principalIdele a)) := by
  have hiff : hilbertSymbol v a (ideleAt v (principalIdele b)) = 1 ↔
      hilbertSymbol v b (ideleAt v (principalIdele a)) = 1 := by
    rw [hilbertSymbol_eq_one_iff_ternary, hilbertSymbol_eq_one_iff_ternary]
    constructor
    · rintro ⟨x, y, z, hne, heq⟩
      refine ⟨y, x, z, by tauto, ?_⟩
      change algebraMap K (LocField v) b.val * y ^ 2 + algebraMap K (LocField v) a.val * x ^ 2 = z ^ 2
      change algebraMap K (LocField v) a.val * x ^ 2 + algebraMap K (LocField v) b.val * y ^ 2 = z ^ 2 at heq
      linear_combination heq
    · rintro ⟨x, y, z, hne, heq⟩
      refine ⟨y, x, z, by tauto, ?_⟩
      change algebraMap K (LocField v) a.val * y ^ 2 + algebraMap K (LocField v) b.val * x ^ 2 = z ^ 2
      change algebraMap K (LocField v) b.val * x ^ 2 + algebraMap K (LocField v) a.val * y ^ 2 = z ^ 2 at heq
      linear_combination heq
  rcases Int.units_eq_one_or (hilbertSymbol v a (ideleAt v (principalIdele b))) with ha | ha <;>
  rcases Int.units_eq_one_or (hilbertSymbol v b (ideleAt v (principalIdele a))) with hb | hb
  · rw [ha, hb]
  · exfalso; have := hiff.1 ha; rw [hb] at this; exact absurd this (by decide)
  · exfalso; have := hiff.2 hb; rw [ha] at this; exact absurd this (by decide)
  · rw [ha, hb]

lemma hilbertSymbol_eq_one_of_isSquare_loc {v : FinPlace K} {a : Kˣ} {b : (LocField v)ˣ}
    (ha : IsSquare (algebraMap K (LocField v) a.val)) :
    hilbertSymbol v a b = 1 := by
  rw [hilbertSymbol_eq_one_iff_ternary]
  obtain ⟨c, hc⟩ := ha
  exact ⟨1, 0, c, Or.inl one_ne_zero, by simp [← hc, sq]⟩

lemma hilbertSymbol_eq_one_of_isSquare_right {v : FinPlace K} {a : Kˣ} {b : (LocField v)ˣ}
    (hb : IsSquare b.val) :
    hilbertSymbol v a b = 1 := by
  obtain ⟨c, hc⟩ := hb
  have hc_ne : c ≠ 0 := fun h0 ↦ b.ne_zero (by rw [hc, h0, mul_zero])
  have hb_eq : b = (Units.mk0 c hc_ne) ^ 2 := Units.ext (by simpa [sq] using hc)
  rw [hb_eq, hilbertSymbol_sq_right]

/-- At an odd finite place `v` (`2 ∉ v.asIdeal`), if `v(a)` is even then `quadQZChar a` is
unramified at `v` (kills every inertia group above `v`). -/
lemma inertiaGroup_le_ker_quadQZChar {v : FinPlace K} (h2 : (2 : 𝓞 K) ∉ v.asIdeal)
    {a : Kˣ} (heven : Even (v.valuation K a.val).log) {A : ClosurePlace} (hA : IsPlaceOver A v) :
    inertiaGroup Gal(Ω/K) A ≤ ker (quadQZChar a) := by
  obtain ⟨k, hk⟩ := heven
  obtain ⟨π, hπ_val⟩ := v.valuation_exists_uniformizer K
  have hπ_ne : π ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hπ_val; exact exp_ne_zero hπ_val.symm
  let u : K := a.val * π ^ (2 * k)
  have hu_val : v.valuation K u = 1 := by
    dsimp only [u]
    have ha_ne : v.valuation K a.val ≠ 0 := (Valuation.ne_zero_iff _).2 a.ne_zero
    rw [map_mul, map_zpow₀, hπ_val, ← exp_log ha_ne, ← exp_zsmul, ← exp_add, hk,
      zsmul_eq_mul, mul_neg_one]
    have hexp : (k + k : ℤ) + -(2 * k) = 0 := by ring
    simp [hexp]
  let β : Ω := sqrtInΩ a * algebraMap K Ω π ^ k
  have hβ_sq : β ^ 2 = algebraMap K Ω u := by
    dsimp only [β, u]
    rw [mul_pow, sqrtInΩ_sq, ← zpow_natCast, ← zpow_mul,
      show k * (2 : ℕ) = 2 * k by push_cast; ring, map_mul, map_zpow₀]
  have hβ_val : A.valuation β = 1 := by
    have hsq_val : A.valuation (β ^ 2) = 1 := by
      rw [hβ_sq]
      exact (Valuation.IsEquiv.eq_one_iff_eq_one hA.isEquiv).2 hu_val
    rw [map_pow] at hsq_val
    rcases lt_trichotomy (A.valuation β) 1 with hlt | heq | hgt
    · exfalso
      have h2lt : A.valuation β ^ 2 < 1 := by
        rw [sq]; exact (mul_le_mul_of_nonneg_right hlt.le _root_.zero_le).trans_lt (by simpa using hlt)
      exact h2lt.ne hsq_val
    · exact heq
    · exfalso
      have h2gt : 1 < A.valuation β ^ 2 := by
        rw [sq]; exact hgt.trans_le (by simpa using mul_le_mul_of_nonneg_right hgt.le _root_.zero_le)
      exact h2gt.ne' hsq_val
  have hβ_mem : β ∈ A := (A.valuation_le_one_iff β).1 hβ_val.le
  have h2_not_lt : ¬A.valuation (2 : Ω) < 1 := fun hlt ↦ by
    have hlt_K : v.valuation K (2 : K) < 1 :=
      (Valuation.IsEquiv.lt_one_iff_lt_one hA.isEquiv).1
        (by change A.valuation (algebraMap K Ω 2) < 1; rw [map_ofNat]; exact hlt)
    rw [show (2 : K) = algebraMap (𝓞 K) K (2 : 𝓞 K) by rw [map_ofNat],
      v.valuation_of_algebraMap] at hlt_K
    exact h2 ((v.intValuation_lt_one_iff_mem 2).1 hlt_K)
  intro g hg
  rw [mem_ker_quadQZChar_iff]
  rcases smul_sqrtInΩ_eq_or_neg a g with hfix | hneg
  · exact hfix
  · exfalso
    have hgβ : g • β = -β := by
      dsimp only [β]
      have hsmul : g • (sqrtInΩ a * algebraMap K Ω π ^ k) =
          (g • sqrtInΩ a) * (algebraMap K Ω π) ^ k := by
        change g (sqrtInΩ a * algebraMap K Ω π ^ k) = _
        rw [map_mul, map_zpow₀, AlgEquiv.commutes]; rfl
      rw [hsmul, hneg, neg_mul]
    have hlt : A.valuation (g • β - β) < 1 := by
      simpa [pow_one] using hg.2 β hβ_val.le
    rw [hgβ, show -β - β = -(2 * β) by ring, Valuation.map_neg, map_mul, hβ_val, mul_one] at hlt
    exact h2_not_lt hlt

/-- **`(H2)` part 1:** at an odd finite place `v` (`2 ∉ v.asIdeal`), if `v(a)` and `v(b)` are both
even then `(a, b)_v = 1`. -/
lemma hilbertSymbol_eq_one_of_even_valuation {v : FinPlace K} (h2 : (2 : 𝓞 K) ∉ v.asIdeal)
    {a : Kˣ} (ha : Even (v.valuation K a.val).log)
    {b : (LocField v)ˣ} (hb : Even (Valued.v b.val).log) :
    hilbertSymbol v a b = 1 := by
  obtain ⟨k, hk⟩ := hb
  let u : (LocField v)ˣ := b * (uniformizer v) ^ (2 * k)
  have hu_val : Valued.v u.val = 1 := by
    dsimp only [u]
    have hb_ne : Valued.v b.val ≠ 0 := (Valuation.ne_zero_iff _).2 b.ne_zero
    rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, v_uniformizer,
      ← exp_log hb_ne, ← exp_zsmul, ← exp_add, hk, zsmul_eq_mul, mul_neg_one]
    simp [show (k + k : ℤ) + -(2 * k) = 0 by ring]
  have hb_eq : b = u * ((uniformizer v) ^ (-k)) ^ 2 := by
    dsimp only [u]
    rw [mul_assoc, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    have hexp : (2 * k : ℤ) + -k * (2 : ℕ) = 0 := by push_cast; ring
    rw [hexp, zpow_zero, mul_one]
  rw [hb_eq, hilbertSymbol_mul_right, hilbertSymbol_sq_right, mul_one, hilbertSymbol_eq_one_iff]
  exact (v.isPlaceOver_placeOver.artinAt_units_trivial_iff_inertiaGroup_le (quadQZChar a)).2
    (inertiaGroup_le_ker_quadQZChar h2 ha v.isPlaceOver_placeOver) u hu_val

/-- **`(H2)` part 2:** at an odd finite place `v` (`2 ∉ v.asIdeal`), if `v(a)` is even then
`(a, ϖ_v)_v = 1` if and only if `a` is a square in `LocField v`. -/
lemma hilbertSymbol_uniformizer_eq_one_iff {v : FinPlace K} (h2 : (2 : 𝓞 K) ∉ v.asIdeal)
    {a : Kˣ} (ha : Even (v.valuation K a.val).log) :
    hilbertSymbol v a (uniformizer v) = 1 ↔ IsSquare (algebraMap K (LocField v) a.val) := by
  constructor
  · intro h1
    rw [hilbertSymbol_eq_one_iff_exists_sq_sub_mul_sq] at h1
    obtain ⟨x, z, hxz⟩ := h1
    obtain ⟨k, hk⟩ := ha
    let π : LocField v := (uniformizer v : LocField v)
    have hπ_ne : π ≠ 0 := (uniformizer v).ne_zero
    let a_unit : LocField v := algebraMap K (LocField v) a.val * π ^ (2 * k)
    have ha_unit_val : Valued.v a_unit = 1 := by
      dsimp only [a_unit, π]
      have ha_ne : v.valuation K a.val ≠ 0 := (Valuation.ne_zero_iff _).2 a.ne_zero
      rw [map_mul, map_zpow₀, v_uniformizer, v_algebraMap_eq_valuation,
        ← exp_log ha_ne, ← exp_zsmul, ← exp_add, hk, zsmul_eq_mul, mul_neg_one]
      simp [show (k + k : ℤ) + -(2 * k) = 0 by ring]
    have ha_unit_ne : a_unit ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at ha_unit_val; exact zero_ne_one ha_unit_val
    let z' : LocField v := z * π ^ (-k)
    have h_eq : x ^ 2 - a_unit * z' ^ 2 = π := by
      have hmul : a_unit * z' ^ 2 = algebraMap K (LocField v) a.val * z ^ 2 := by
        dsimp only [a_unit, z']
        rw [mul_pow, ← zpow_natCast (π ^ (-k)) 2, ← zpow_mul]
        calc algebraMap K (LocField v) a.val * π ^ (2 * k) * (z ^ 2 * π ^ (-k * (2 : ℕ)))
            = algebraMap K (LocField v) a.val * z ^ 2 * (π ^ (2 * k) * π ^ (-k * (2 : ℕ))) := by ring
          _ = algebraMap K (LocField v) a.val * z ^ 2 * π ^ ((2 * k : ℤ) + -k * (2 : ℕ)) := by
              rw [← zpow_add₀ hπ_ne]
          _ = algebraMap K (LocField v) a.val * z ^ 2 := by
              have : (2 * k : ℤ) + -k * (2 : ℕ) = 0 := by push_cast; ring
              rw [this, zpow_zero, mul_one]
      rw [hmul]; exact hxz
    have hv_eq : Valued.v (x ^ 2) = Valued.v (a_unit * z' ^ 2) := by
      by_contra hne
      have hmax : Valued.v (x ^ 2 - a_unit * z' ^ 2) = max (Valued.v (x ^ 2)) (Valued.v (a_unit * z' ^ 2)) := by
        rw [sub_eq_add_neg]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg, max_eq_right hlt.le]
        · rw [Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg]), max_eq_left hgt.le]
      rw [h_eq, v_uniformizer] at hmax
      rcases le_total (Valued.v (x ^ 2)) (Valued.v (a_unit * z' ^ 2)) with hle | hle
      · rw [max_eq_right hle] at hmax
        have hz'_ne : z' ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero, mul_zero, map_zero] at hmax; exact exp_ne_zero hmax
        have hzv_ne : Valued.v z' ≠ 0 := (Valuation.ne_zero_iff _).2 hz'_ne
        rw [map_mul, ha_unit_val, one_mul, map_pow, ← exp_log hzv_ne, ← exp_nsmul, exp_inj] at hmax
        simp only [nsmul_eq_mul, Nat.cast_ofNat] at hmax
        omega
      · rw [max_eq_left hle] at hmax
        have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero, map_zero] at hmax; exact exp_ne_zero hmax
        have hxv_ne : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx_ne
        rw [map_pow, ← exp_log hxv_ne, ← exp_nsmul, exp_inj] at hmax
        simp only [nsmul_eq_mul, Nat.cast_ofNat] at hmax
        omega
    have hz'_ge : 1 ≤ Valued.v (z' ^ 2) := by
      have hle : exp (-1 : ℤ) ≤ Valued.v (a_unit * z' ^ 2) := by
        rw [← v_uniformizer (w := v)]
        change Valued.v π ≤ _
        rw [← h_eq]
        exact (Valued.v.map_sub _ _).trans (max_le hv_eq.le le_rfl)
      rw [map_mul, ha_unit_val, one_mul] at hle
      have hz'_ne : z' ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow two_ne_zero, map_zero] at hle
        exact not_lt_of_ge hle (zero_lt_iff.2 exp_ne_zero)
      have hzv_ne : Valued.v z' ≠ 0 := (Valuation.ne_zero_iff _).2 hz'_ne
      rw [map_pow, ← exp_log hzv_ne, ← exp_nsmul, exp_le_exp] at hle
      rw [map_pow, ← exp_log hzv_ne, ← exp_nsmul, ← exp_zero, exp_le_exp]
      simp only [nsmul_eq_mul, Nat.cast_ofNat] at hle ⊢
      omega
    have hz'_ne : z' ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero, map_zero] at hz'_ge
      exact not_lt_of_ge hz'_ge zero_lt_one
    have h_close : Valued.v ((x / z') ^ 2 / a_unit - 1) < 1 := by
      have hsub : (x / z') ^ 2 / a_unit - 1 = π / (a_unit * z' ^ 2) := by
        field_simp [hz'_ne, ha_unit_ne]
        linear_combination h_eq
      rw [hsub, map_div₀, map_mul, ha_unit_val, one_mul, v_uniformizer]
      have hlt : exp (-1 : ℤ) < (1 : WithZero (Multiplicative ℤ)) := by
        rw [← exp_zero, exp_lt_exp]; omega
      calc exp (-1 : ℤ) / Valued.v (z' ^ 2)
          ≤ exp (-1 : ℤ) / 1 := div_le_div_of_nonneg_left _root_.zero_le zero_lt_one hz'_ge
        _ = exp (-1 : ℤ) := div_one _
        _ < 1 := hlt
    obtain ⟨w, hw⟩ := isSquare_of_v_sub_one_lt_one h2 h_close
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hw
      have hx0 : x = 0 := by
        have h1 : (x / z') ^ 2 = 0 := (div_eq_zero_iff.1 hw).resolve_right ha_unit_ne
        exact (div_eq_zero_iff.1 (eq_zero_of_pow_eq_zero h1)).resolve_right hz'_ne
      rw [hx0, zero_pow two_ne_zero, map_zero, map_mul, ha_unit_val, one_mul] at hv_eq
      rw [← hv_eq] at hz'_ge
      exact not_lt_of_ge hz'_ge zero_lt_one
    refine ⟨(x / z') / w * π ^ (-k), ?_⟩
    have ha_unit_eq : a_unit = ((x / z') / w) ^ 2 := by
      have : a_unit * (w * w) = (x / z') ^ 2 := by
        rw [← hw, mul_div_cancel₀ _ ha_unit_ne]
      rw [div_pow, sq w]
      exact eq_div_of_mul_eq (mul_ne_zero hw_ne hw_ne) this
    have ha_eq : algebraMap K (LocField v) a.val = a_unit * (π ^ (-k)) ^ 2 := by
      dsimp only [a_unit]
      rw [mul_assoc, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hπ_ne]
      have : (2 * k : ℤ) + -k * (2 : ℕ) = 0 := by push_cast; ring
      rw [this, zpow_zero, mul_one]
    rw [ha_eq, ha_unit_eq, ← mul_pow, sq]
  · exact fun hsq ↦ hilbertSymbol_eq_one_of_isSquare_loc hsq

/-- **Product formula `(H3)` for totally positive `a : Kˣ`:** for every totally positive `a : Kˣ`
and every `b : Kˣ`, `∏ᶠ v : FinPlace K, (a, b)_v = 1`. -/
lemma finprod_hilbertSymbol_eq_one {a : Kˣ} (ha : IsTotallyPositive a.val) (b : Kˣ) :
    ∏ᶠ v : FinPlace K, hilbertSymbol v a (ideleAt v (principalIdele b)) = 1 := by
  have h_global : abelianLift (quadQZChar a) (artinMap Gal(Ω/K) (principalIdele b)) = 1 :=
    abelianLift_artinMap_principalIdele_eq_one (quadQZChar a) b
      fun c hc ↦ quadQZChar_eq_zero_of_isComplexConj ha hc
  rw [abelianLift_artinMap_eq_finprod] at h_global
  have h_fin : (Function.mulSupport fun v : FinPlace K ↦
      abelianLift (quadQZChar a) (artinAt Gal(Ω/K) v (ideleAt v (principalIdele b)))).Finite :=
    finite_mulSupport_abelianLift_artinAt (quadQZChar a) b
  -- Induct on the finite support `h_fin.toFinset` using `sign_mul_of_sq_eq_one`.
  let f (v : FinPlace K) : Multiplicative QZ :=
    abelianLift (quadQZChar a) (artinAt Gal(Ω/K) v (ideleAt v (principalIdele b)))
  have h_prod_sign : ∀ s : Finset (FinPlace K),
      (∏ v ∈ s, if f v = 1 then (1 : ℤˣ) else -1) = if (∏ v ∈ s, f v) = 1 then 1 else -1 := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert v s hvs ih =>
      rw [Finset.prod_insert hvs, Finset.prod_insert hvs, ih]
      have hsq_s : (∏ w ∈ s, f w) ^ 2 = 1 := by
        rw [← Finset.prod_pow]
        exact Finset.prod_eq_one fun w _ ↦ abelianLift_quadQZChar_sq a _
      exact (sign_mul_of_sq_eq_one (abelianLift_quadQZChar_sq a _) hsq_s).symm
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := h_fin.toFinset) (fun v hv ↦ by
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro h1
    apply hv
    rw [hilbertSymbol_eq_one_iff]
    exact h1)]
  change (∏ v ∈ h_fin.toFinset, if f v = 1 then (1 : ℤˣ) else -1) = 1
  rw [h_prod_sign, ← finprod_eq_prod f h_fin]
  simp [f, h_global]

end HilbertSymbol

/-! ## Section 3: Real-place weak approximation, admissible `S` `(S1)`–`(S3)`, and Lemma 1 -/

section AdmissibleSAndLemma1

/-- **Real-place weak approximation:** for any number field `K` and any prescribed sign pattern
`ε : (K →+* ℝ) → ℤˣ` at the real embeddings of `K`, there exists `u : Kˣ` such that
`0 < (ε σ : ℝ) * σ u` for every `σ : K →+* ℝ`. -/
lemma exists_sign_eq_real {K : Type} [Field K] [NumberField K] (ε : (K →+* ℝ) → ℤˣ) :
    ∃ u : Kˣ, ∀ σ : K →+* ℝ, 0 < (ε σ : ℝ) * σ u.val := by
  by_cases hne : IsEmpty (K →+* ℝ)
  · exact ⟨1, fun σ ↦ (hne.false σ).elim⟩
  rw [not_isEmpty_iff] at hne
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have hfin_emb : Finite (K →+* ℝ) := by
    have hinj : Function.Injective (fun σ : K →+* ℝ ↦ Complex.ofRealHom.comp σ) := fun σ₁ σ₂ h ↦ by
      ext x
      have hx := RingHom.congr_fun h x
      exact Complex.ofReal_injective hx
    exact Finite.of_injective _ hinj
  let _ : Fintype (K →+* ℝ) := Fintype.ofFinite (K →+* ℝ)
  have h_inj_α : Set.InjOn (fun σ : K →+* ℝ ↦ σ α) (Finset.univ : Finset (K →+* ℝ)) := by
    intro σ₁ _ σ₂ _ heq
    let E : IntermediateField ℚ K :=
      { (RingHom.eqLocus σ₁ σ₂) with
        inv_mem' := fun x hx ↦ by
          change σ₁ x⁻¹ = σ₂ x⁻¹
          rw [map_inv₀, map_inv₀]
          exact congrArg Inv.inv hx
        algebraMap_mem' := fun r ↦ by
          change σ₁ (algebraMap ℚ K r) = σ₂ (algebraMap ℚ K r)
          simp }
    have hE_top : E = ⊤ := eq_top_iff.2 (hα ▸ IntermediateField.adjoin_simple_le_iff.2 heq)
    ext x
    have hx : x ∈ E := by rw [hE_top]; trivial
    exact hx
  let P : Polynomial ℝ := Lagrange.interpolate Finset.univ (fun σ : K →+* ℝ ↦ σ α) (fun σ ↦ (ε σ : ℝ))
  have hP_eval (σ : K →+* ℝ) : P.eval (σ α) = (ε σ : ℝ) :=
    Lagrange.eval_interpolate_at_node (fun σ ↦ (ε σ : ℝ)) h_inj_α (Finset.mem_univ σ)
  let d : ℕ := P.natDegree + 1
  let M : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun σ : K →+* ℝ ↦
      max (1 : ℝ) |σ α|) ^ d
  have hM_pos : 0 < M := by
    dsimp only [M]
    have h1 : (1 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty fun σ : K →+* ℝ ↦ max (1 : ℝ) |σ α| := by
      obtain ⟨σ₀⟩ := hne
      exact (le_max_left 1 |σ₀ α|).trans (Finset.le_sup' (fun σ : K →+* ℝ ↦ max (1 : ℝ) |σ α|) (Finset.mem_univ σ₀))
    positivity
  have h_pow_le (σ : K →+* ℝ) (i : ℕ) (hi : i < d) : |σ α| ^ i ≤ M := by
    let B : ℝ := Finset.univ.sup' Finset.univ_nonempty fun τ : K →+* ℝ ↦ max (1 : ℝ) |τ α|
    have h1B : 1 ≤ B := by
      exact (le_max_left 1 |σ α|).trans (Finset.le_sup' (fun τ : K →+* ℝ ↦ max (1 : ℝ) |τ α|) (Finset.mem_univ σ))
    have hσB : |σ α| ≤ B :=
      (le_max_right 1 |σ α|).trans (Finset.le_sup' (fun τ : K →+* ℝ ↦ max (1 : ℝ) |τ α|) (Finset.mem_univ σ))
    calc |σ α| ^ i ≤ B ^ i := pow_le_pow_left₀ (abs_nonneg _) hσB i
      _ ≤ B ^ d := pow_le_pow_right₀ h1B hi.le
  -- Approximate each coefficient `P.coeff i` by a rational `q i` within `1 / (2 * d * M)`.
  have h_rat (i : ℕ) : ∃ q : ℚ, |(q : ℝ) - P.coeff i| < 1 / (2 * (d : ℝ) * M) := by
    have hδ : (0 : ℝ) < 1 / (2 * (d : ℝ) * M) := by positivity
    obtain ⟨q, hq⟩ := Metric.denseRange_iff.1 Rat.denseRange_cast (P.coeff i) (1 / (2 * (d : ℝ) * M)) hδ
    rw [Real.dist_eq, abs_sub_comm] at hq
    exact ⟨q, hq⟩
  choose q hq using h_rat
  let Q : Polynomial ℚ := ∑ i ∈ Finset.range d, Polynomial.C (q i) * Polynomial.X ^ i
  let y : K := Polynomial.aeval α Q
  have hy_eval (σ : K →+* ℝ) : σ y = ∑ i ∈ Finset.range d, (q i : ℝ) * (σ α) ^ i := by
    dsimp only [y, Q]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_ratCast]
  have h_close (σ : K →+* ℝ) : |σ y - (ε σ : ℝ)| < 1 / 2 := by
    rw [hy_eval σ, ← hP_eval σ]
    have hP_sum : P.eval (σ α) = ∑ i ∈ Finset.range d, P.coeff i * (σ α) ^ i := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self P.natDegree)]
    rw [hP_sum, ← Finset.sum_sub_distrib]
    calc |∑ i ∈ Finset.range d, ((q i : ℝ) * (σ α) ^ i - P.coeff i * (σ α) ^ i)|
        ≤ ∑ i ∈ Finset.range d, |((q i : ℝ) - P.coeff i) * (σ α) ^ i| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [sub_mul]
      _ < ∑ _i ∈ Finset.range d, (1 / (2 * (d : ℝ) * M)) * M := by
          refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero _)) fun i hi ↦ ?_
          rw [abs_mul, abs_pow]
          calc |(q i : ℝ) - P.coeff i| * |σ α| ^ i
              ≤ |(q i : ℝ) - P.coeff i| * M :=
                mul_le_mul_of_nonneg_left (h_pow_le σ i (Finset.mem_range.1 hi)) (abs_nonneg _)
            _ < (1 / (2 * (d : ℝ) * M)) * M := mul_lt_mul_of_pos_right (hq i) hM_pos
      _ = 1 / 2 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
          field_simp [hd_ne, hM_pos.ne']
  have h_pos (σ : K →+* ℝ) : 0 < (ε σ : ℝ) * σ y := by
    have h1 := abs_lt.1 (h_close σ)
    rcases Int.units_eq_one_or (ε σ) with hε | hε <;> rw [hε] at h1 ⊢ <;> norm_num at h1 ⊢ <;> linarith
  have hy_ne : y ≠ 0 := by
    obtain ⟨σ₀⟩ := hne
    intro h0
    have h := h_pos σ₀
    rw [h0, map_zero, mul_zero] at h
    exact lt_irrefl 0 h
  exact ⟨Units.mk0 y hy_ne, h_pos⟩

/-- An admissible finite set `S` of finite places of `K` containing a given set `T` and satisfying
`(S1)`–`(S3)` of `quadratic-hecke-family-existence-erh-9.md` §1:
- `(S1)`: `S` contains all places dividing `2`;
- `(S2)`: `principalIdele.range ⊔ idelesUnitOff S = ⊤` (equivalently `𝒪_S` is principal);
- `(S3)`: `𝒪_Sˣ → ∏_{σ : K →+* ℝ} {±1}` is surjective. -/
structure AdmissibleS (K : Type) [Field K] [NumberField K] (T : Finset (FinPlace K)) where
  S : Finset (FinPlace K)
  subset_S : T ⊆ S
  two_mem : ∀ v : FinPlace K, (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S
  pid : principalIdele.range ⊔ idelesUnitOff (S : Set (FinPlace K)) = ⊤
  sign_surj : ∀ ε : (K →+* ℝ) → ℤˣ, ∃ u : Kˣ,
    (∀ v : FinPlace K, v ∉ S → v.valuation K u.val = 1) ∧
    ∀ σ : K →+* ℝ, 0 < (ε σ : ℝ) * σ u.val

/-- Every finite set `T` of finite places of a number field `K` is contained in an admissible `S`
satisfying `(S1)`–`(S3)`. -/
lemma exists_admissibleS {K : Type} [Field K] [NumberField K] (T : Finset (FinPlace K)) :
    Nonempty (AdmissibleS K T) := by
  have hfin_emb : Finite (K →+* ℝ) :=
    Finite.of_injective (fun σ : K →+* ℝ ↦ Complex.ofRealHom.comp σ) fun σ₁ σ₂ h ↦ by
      ext x; exact Complex.ofReal_injective (RingHom.congr_fun h x)
  let _ : Fintype (K →+* ℝ) := Fintype.ofFinite (K →+* ℝ)
  let _ : Fintype ((K →+* ℝ) → ℤˣ) := inferInstance
  choose y hy using fun ε : (K →+* ℝ) → ℤˣ ↦ exists_sign_eq_real (K := K) ε
  have h2_fin : {v : FinPlace K | (2 : 𝓞 K) ∈ v.asIdeal}.Finite := by
    have h2_ne : (2 : 𝓞 K) ≠ 0 := two_ne_zero
    have h_sub : {v : FinPlace K | (2 : 𝓞 K) ∈ v.asIdeal} ⊆
        ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(2 : 𝓞 K)})).toFinset.preimage
          IsDedekindDomain.HeightOneSpectrum.asIdeal
          (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn) : Set (FinPlace K)) := by
      intro v hv
      rw [Finset.mem_coe, Finset.mem_preimage, Multiset.mem_toFinset]
      have hdvd : v.asIdeal ∣ Ideal.span {(2 : 𝓞 K)} := Ideal.dvd_span_singleton.2 hv
      have hv_prim : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
      obtain ⟨P, hP_mem, hP_ass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
        (Ideal.span_singleton_eq_bot.not.2 h2_ne) hv_prim.irreducible hdvd
      rwa [associated_iff_eq.1 hP_ass]
    exact (Finset.finite_toSet _).subset h_sub
  have hy_fin : (⋃ ε : (K →+* ℝ) → ℤˣ, {v : FinPlace K | Valued.v ((principalIdele (y ε)).val v) ≠ 1}).Finite :=
    Set.finite_iUnion fun ε ↦ finite_setOf_valued_val_ne_one (principalIdele (y ε))
  let T₀ : Set (FinPlace K) := (T : Set (FinPlace K)) ∪ {v : FinPlace K | (2 : 𝓞 K) ∈ v.asIdeal} ∪
    ⋃ ε : (K →+* ℝ) → ℤˣ, {v : FinPlace K | Valued.v ((principalIdele (y ε)).val v) ≠ 1}
  have hT₀_fin : T₀.Finite := ((T.finite_toSet).union h2_fin).union hy_fin
  obtain ⟨S_set, hS_fin, hT₀_sub, hS_pid⟩ := exists_superset_sup_idelesUnitOff_eq_top hT₀_fin
  let S : Finset (FinPlace K) := hS_fin.toFinset
  have hS_coe : (S : Set (FinPlace K)) = S_set := Set.Finite.coe_toFinset hS_fin
  refine ⟨⟨S, ?_, ?_, ?_, ?_⟩⟩
  · intro v hv
    rw [← Finset.mem_coe, hS_coe]
    exact hT₀_sub (Or.inl (Or.inl hv))
  · intro v hv
    rw [← Finset.mem_coe, hS_coe]
    exact hT₀_sub (Or.inl (Or.inr hv))
  · rwa [hS_coe]
  · intro ε
    refine ⟨y ε, fun v hv ↦ ?_, hy ε⟩
    have hv_not : v ∉ {w : FinPlace K | Valued.v ((principalIdele (y ε)).val w) ≠ 1} := fun hmem ↦ by
      apply hv
      rw [← Finset.mem_coe, hS_coe]
      exact hT₀_sub (Or.inr (Set.mem_iUnion.2 ⟨ε, hmem⟩))
    simp only [Set.mem_ofPred_eq, not_not] at hv_not
    rwa [← v_algebraMap_eq_valuation (y ε).val]

/-- Using `(S2)` and `(S3)`, every divisor `f : FinPlace K →₀ ℤ` is the off-`S` divisor of a
**totally positive** element `m : Kˣ`. -/
lemma AdmissibleS.exists_totPos_gen_off_S {K : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} (A : AdmissibleS K T) (f : FinPlace K →₀ ℤ) :
    ∃ m : Kˣ, IsTotallyPositive m.val ∧
      ∀ v : FinPlace K, v ∉ A.S → v.valuation K m.val = exp (-(f v)) := by
  let a : (𝔸f K)ˣ := ∏ v ∈ f.support, locIdele v (uniformizer v ^ f v)
  have ha_eval (v : FinPlace K) : a.val v = (uniformizer v : LocField v) ^ f v := by
    have h_hom : a.val v = ∏ w ∈ f.support, ((locIdele w (uniformizer w ^ f w)).val v) := by
      change (ideleAt v a).val = _
      rw [map_prod]
      change (Units.coeHom (LocField v)) _ = _
      rw [map_prod]
      rfl
    rw [h_hom]
    by_cases hv : v ∈ f.support
    · rw [Finset.prod_eq_single v]
      · change (ideleAt v (locIdele v (uniformizer v ^ f v))).val = _
        rw [ideleAt_locIdele, Units.val_zpow_eq_zpow_val]
      · intro w _ hwv
        change (ideleAt v (locIdele w (uniformizer w ^ f w))).val = 1
        rw [ideleAt_locIdele_of_ne hwv.symm, Units.val_one]
      · intro h; exact absurd hv h
    · have hf0 : f v = 0 := Finsupp.notMem_support_iff.1 hv
      rw [hf0, zpow_zero]
      refine Finset.prod_eq_one fun w hw ↦ ?_
      have hwv : w ≠ v := fun heq ↦ hv (heq ▸ hw)
      change (ideleAt v (locIdele w (uniformizer w ^ f w))).val = 1
      rw [ideleAt_locIdele_of_ne hwv.symm, Units.val_one]
  have ha_mem : a ∈ principalIdele.range ⊔ idelesUnitOff (A.S : Set (FinPlace K)) := by
    rw [A.pid]; trivial
  rw [Subgroup.mem_sup] at ha_mem
  obtain ⟨_, ⟨m₀, rfl⟩, u, hu, h_eq⟩ := ha_mem
  let ε : (K →+* ℝ) → ℤˣ := fun σ ↦ if 0 < σ m₀.val then 1 else -1
  obtain ⟨η, hη_unit, hη_sign⟩ := A.sign_surj ε
  refine ⟨m₀ * η, ?_, fun v hv ↦ ?_⟩
  · intro σ
    have h1 := hη_sign σ
    have hm₀_ne : σ m₀.val ≠ 0 := map_ne_zero_iff σ σ.injective |>.2 m₀.ne_zero
    rw [Units.val_mul, map_mul]
    dsimp only [ε] at h1
    split_ifs at h1 with hpos
    · simp only [Units.val_one, Int.cast_one, one_mul] at h1
      exact mul_pos hpos h1
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h1
      have hneg : σ m₀.val < 0 := lt_of_le_of_ne (not_lt.1 hpos) hm₀_ne
      nlinarith
  · rw [Units.val_mul, map_mul, hη_unit v hv, mul_one]
    have h_at_v : (principalIdele m₀).val v * u.val v = a.val v :=
      congrArg (fun z : (𝔸f K)ˣ ↦ z.val v) h_eq
    have h_v := congrArg Valued.v h_at_v
    rw [map_mul, mem_idelesUnitOff.1 hu v hv, mul_one, ha_eval v, map_zpow₀, v_uniformizer,
      ← exp_zsmul, zsmul_eq_mul, mul_neg_one] at h_v
    rw [← v_algebraMap_eq_valuation m₀.val]
    exact h_v

/-- **Lemma 1 (`quadratic-hecke-family-existence-erh-9.md` §2):**
Let `A : AdmissibleS K T` and let `t : Kˣ` be totally positive, a local square in `LocField v`
for every `v ∈ A.S`, and of even valuation at every `v ∉ A.S`. Then `t` is a square in `Kˣ`. -/
lemma isSquare_of_isSquare_on_S_and_even_off_S {K : Type} [Field K] [NumberField K] [Algebra K Ω]
    {T : Finset (FinPlace K)} (A : AdmissibleS K T) {t : Kˣ}
    (ht_pos : IsTotallyPositive t.val)
    (ht_S : ∀ v ∈ A.S, IsSquare (algebraMap K (LocField v) t.val))
    (ht_off : ∀ v : FinPlace K, v ∉ A.S → Even (v.valuation K t.val).log) :
    IsSquare t := by
  rw [← quadQZChar_eq_zero_iff_isSquare]
  by_contra hχ_ne
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : Gal(Ω/K), g₀ ∉ ker (quadQZChar t) := by
    by_contra! hall
    apply hχ_ne
    ext g
    exact (QZChar.mem_ker_iff _).1 (hall g)
  let W : Set Gal(Ω/K) := (ker (quadQZChar t) : Set Gal(Ω/K))ᶜ
  have hW_open : IsOpen W := (QZChar.isClosed_ker (quadQZChar t)).isOpen_compl
  have hW_ne : W.Nonempty := ⟨g₀, hg₀⟩
  obtain ⟨w, hw_notS, -, P, hP_over, σ, hσ_W, hσ_frob, -⟩ :=
    chebotarev hW_open hW_ne A.S.finite_toSet
  -- Pick `y : Kˣ` with `v_w(y) = exp (-1)` and `v_v(y) = 1` for all `v ∉ A.S ∪ {w}`.
  obtain ⟨y, -, hy_val⟩ := A.exists_totPos_gen_off_S (Finsupp.single w 1)
  -- Apply the global product formula `(H3)` to `(t, y)`: every place except `w` contributes `1`.
  have hprod := finprod_hilbertSymbol_eq_one ht_pos y
  have h_other (v : FinPlace K) (hvw : v ≠ w) :
      hilbertSymbol v t (ideleAt v (principalIdele y)) = 1 := by
    by_cases hvS : v ∈ A.S
    · exact hilbertSymbol_eq_one_of_isSquare_loc (ht_S v hvS)
    · have h2 : (2 : 𝓞 K) ∉ v.asIdeal := fun h2_in ↦ hvS (A.two_mem v h2_in)
      have hy1 : Valued.v ((ideleAt v (principalIdele y)).val) = 1 := by
        change Valued.v (algebraMap K (LocField v) y.val) = 1
        rw [v_algebraMap_eq_valuation, hy_val v hvS, Finsupp.single_eq_of_ne hvw, neg_zero, exp_zero]
      exact hilbertSymbol_eq_one_of_even_valuation h2 (ht_off v hvS) (by rw [hy1]; simp)
  have hw_sym : hilbertSymbol w t (ideleAt w (principalIdele y)) = 1 := by
    rw [finprod_eq_single _ w h_other] at hprod
    exact hprod
  -- Write `ideleAt w (principalIdele y) = uniformizer w * u` with `u` a unit, so `(t, ϖ_w)_w = 1`.
  have h2w : (2 : 𝓞 K) ∉ w.asIdeal := fun h2_in ↦ hw_notS (A.two_mem w h2_in)
  let u : (LocField w)ˣ := ideleAt w (principalIdele y) * (uniformizer w)⁻¹
  have hu_val : Valued.v u.val = 1 := by
    dsimp only [u]
    rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, v_uniformizer]
    change Valued.v (algebraMap K (LocField w) y.val) * (exp (-1 : ℤ))⁻¹ = 1
    rw [v_algebraMap_eq_valuation, hy_val w hw_notS, Finsupp.single_eq_same,
      mul_inv_cancel₀ exp_ne_zero]
  have hw_unif : hilbertSymbol w t (uniformizer w) = 1 := by
    have hsplit : ideleAt w (principalIdele y) = uniformizer w * u := by simp [u]
    have hu_sym : hilbertSymbol w t u = 1 :=
      hilbertSymbol_eq_one_of_even_valuation h2w (ht_off w hw_notS) (by rw [hu_val]; simp)
    rw [hsplit, hilbertSymbol_mul_right, hu_sym, mul_one] at hw_sym
    exact hw_sym
  -- By `(H2)` part 2, `t` is a square in `LocField w`, so `decompGroup P ≤ ker (quadQZChar t)`,
  -- contradicting `σ ∈ decompGroup P` and `σ ∉ ker (quadQZChar t)`.
  have ht_sq_w : IsSquare (algebraMap K (LocField w) t.val) :=
    (hilbertSymbol_uniformizer_eq_one_iff h2w (ht_off w hw_notS)).1 hw_unif
  have h_decomp_le : decompGroup Gal(Ω/K) P ≤ ker (quadQZChar t) :=
    (hP_over.artinAt_trivial_iff_decompGroup_le (quadQZChar t)).1 fun x ↦
      (hilbertSymbol_eq_one_iff w t x).1 (hilbertSymbol_eq_one_of_isSquare_loc ht_sq_w)
  exact hσ_W (h_decomp_le hσ_frob.1)

end AdmissibleSAndLemma1

/-! ## Section 4: Proposition 2 (`μ : I^S → Kˣ / Kˣ²`), Theorem 3, and Lemma R -/

section Proposition2AndLemmaR

/-- The additive group `I^S` of fractional ideals of `K` prime to `S`, represented as finitely
supported integer-valued functions on `{v : FinPlace K // v ∉ S}`. -/
abbrev IdealOffS {K : Type} [Field K] (S : Finset (FinPlace K)) : Type :=
  {v : FinPlace K // v ∉ S} →₀ ℤ

/-- The prime divisor in `I^S` corresponding to a single finite place `v ∉ S`. -/
def singlePlace {K : Type} [Field K] {S : Finset (FinPlace K)}
    (v : FinPlace K) (hv : v ∉ S) : IdealOffS S :=
  Finsupp.single ⟨v, hv⟩ 1

/-- The narrow congruence subgroup `U_𝔠 ≤ Kˣ` of totally positive elements `x ∈ Kˣ` with
`v(x - 1) ≤ v(4) * exp (-1)` at every finite place `v ∈ S`. By Hensel `(H4)`, every `x ∈ U_𝔠`
is a square in `LocField v` for all `v ∈ S`. -/
def narrowCongSubgroup {K : Type} [Field K] [NumberField K] (S : Finset (FinPlace K)) :
    Subgroup Kˣ where
  carrier := {x : Kˣ | IsTotallyPositive x.val ∧
    ∀ v ∈ S, Valued.v (algebraMap K (LocField v) x.val - 1) ≤
      Valued.v (4 : LocField v) * exp (-1 : ℤ)}
  one_mem' := ⟨fun σ ↦ by simp, fun v _ ↦ by simp⟩
  mul_mem' := by
    rintro a b ⟨ha_pos, ha_c⟩ ⟨hb_pos, hb_c⟩
    refine ⟨fun σ ↦ by simpa [map_mul] using mul_pos (ha_pos σ) (hb_pos σ), fun v hv ↦ ?_⟩
    have h4_le : Valued.v (4 : LocField v) * exp (-1 : ℤ) < 1 := by
      have h2_le : Valued.v (2 : LocField v) ≤ 1 := by
        rw [show (2 : LocField v) = algebraMap K (LocField v) (algebraMap (𝓞 K) K (2 : 𝓞 K)) by
            rw [map_ofNat, map_ofNat],
          v_algebraMap_eq_valuation, v.valuation_of_algebraMap]
        exact v.intValuation_le_one 2
      have h4 : Valued.v (4 : LocField v) ≤ 1 := by
        rw [show (4 : LocField v) = 2 * 2 by norm_num, map_mul]
        exact (mul_le_mul_of_nonneg_right h2_le _root_.zero_le).trans (by simp [h2_le])
      have hexp : exp (-1 : ℤ) < (1 : WithZero (Multiplicative ℤ)) := by
        rw [← exp_zero, exp_lt_exp]; omega
      exact (mul_le_mul_of_nonneg_right h4 _root_.zero_le).trans_lt (by simp [hexp])
    have hb_v1 : Valued.v (algebraMap K (LocField v) b.val) = 1 := by
      have hlt : Valued.v (algebraMap K (LocField v) b.val - 1) < Valued.v (1 : LocField v) := by
        rw [map_one]; exact (hb_c v hv).trans_lt h4_le
      have h1 : algebraMap K (LocField v) b.val = 1 + (algebraMap K (LocField v) b.val - 1) := by ring
      rw [h1, Valuation.map_add_eq_of_lt_left _ hlt, map_one]
    have hsplit : algebraMap K (LocField v) (a * b).val - 1 =
        (algebraMap K (LocField v) a.val - 1) * algebraMap K (LocField v) b.val +
        (algebraMap K (LocField v) b.val - 1) := by
      rw [Units.val_mul, map_mul]; ring
    rw [hsplit]
    refine (Valued.v.map_add _ _).trans (max_le ?_ (hb_c v hv))
    rw [map_mul, hb_v1, mul_one]
    exact ha_c v hv
  inv_mem' := by
    rintro a ⟨ha_pos, ha_c⟩
    refine ⟨fun σ ↦ by simpa [map_inv₀] using inv_pos.2 (ha_pos σ), fun v hv ↦ ?_⟩
    have h4_le : Valued.v (4 : LocField v) * exp (-1 : ℤ) < 1 := by
      have h2_le : Valued.v (2 : LocField v) ≤ 1 := by
        rw [show (2 : LocField v) = algebraMap K (LocField v) (algebraMap (𝓞 K) K (2 : 𝓞 K)) by
            rw [map_ofNat, map_ofNat],
          v_algebraMap_eq_valuation, v.valuation_of_algebraMap]
        exact v.intValuation_le_one 2
      have h4 : Valued.v (4 : LocField v) ≤ 1 := by
        rw [show (4 : LocField v) = 2 * 2 by norm_num, map_mul]
        exact (mul_le_mul_of_nonneg_right h2_le _root_.zero_le).trans (by simp [h2_le])
      have hexp : exp (-1 : ℤ) < (1 : WithZero (Multiplicative ℤ)) := by
        rw [← exp_zero, exp_lt_exp]; omega
      exact (mul_le_mul_of_nonneg_right h4 _root_.zero_le).trans_lt (by simp [hexp])
    have ha_v1 : Valued.v (algebraMap K (LocField v) a.val) = 1 := by
      have hlt : Valued.v (algebraMap K (LocField v) a.val - 1) < Valued.v (1 : LocField v) := by
        rw [map_one]; exact (ha_c v hv).trans_lt h4_le
      have h1 : algebraMap K (LocField v) a.val = 1 + (algebraMap K (LocField v) a.val - 1) := by ring
      rw [h1, Valuation.map_add_eq_of_lt_left _ hlt, map_one]
    have ha_ne : algebraMap K (LocField v) a.val ≠ 0 :=
      fun h0 ↦ by rw [h0, map_zero] at ha_v1; exact zero_ne_one ha_v1
    have hsplit : algebraMap K (LocField v) a⁻¹.val - 1 =
        -((algebraMap K (LocField v) a.val)⁻¹ * (algebraMap K (LocField v) a.val - 1)) := by
      rw [Units.val_inv_eq_inv_val, map_inv₀]
      field_simp [ha_ne]
      ring
    rw [hsplit, Valuation.map_neg, map_mul, map_inv₀, ha_v1, inv_one, one_mul]
    exact ha_c v hv

lemma isSquare_loc_of_mem_narrowCongSubgroup {K : Type} [Field K] [NumberField K]
    {S : Finset (FinPlace K)} {x : Kˣ} (hx : x ∈ narrowCongSubgroup S) {v : FinPlace K} (hv : v ∈ S) :
    IsSquare (algebraMap K (LocField v) x.val) :=
  isSquare_of_v_sub_one_le (hx.2 v hv)

/-- The off-`S` principal divisor homomorphism `Kˣ →+ IdealOffS S`, sending `x` to
`v ↦ -(v.valuation K x).log`. -/
def divOffS {K : Type} [Field K] [NumberField K] (S : Finset (FinPlace K)) :
    Additive Kˣ →+ IdealOffS S where
  toFun x :=
    let fin : Set.Finite {v : FinPlace K | Valued.v ((principalIdele x.toMul).val v) ≠ 1} :=
      finite_setOf_valued_val_ne_one (principalIdele x.toMul)
    Finsupp.onFinset (fin.toFinset.subtype (· ∉ S))
      (fun v ↦ -(v.1.valuation K x.toMul.val).log) fun v hv ↦ by
        rw [Finset.mem_subtype, Set.Finite.mem_toFinset]
        intro h1
        apply hv
        have h1' : v.1.valuation K x.toMul.val = 1 := by
          rw [← v_algebraMap_eq_valuation]; exact h1
        rw [h1']; simp
  map_zero' := by
    ext v
    change -(v.1.valuation K (1 : K)).log = 0
    simp
  map_add' x y := by
    ext v
    change -(v.1.valuation K (x.toMul * y.toMul).val).log =
      -(v.1.valuation K x.toMul.val).log + -(v.1.valuation K y.toMul.val).log
    have hx_ne : v.1.valuation K x.toMul.val ≠ 0 := (Valuation.ne_zero_iff _).2 x.toMul.ne_zero
    have hy_ne : v.1.valuation K y.toMul.val ≠ 0 := (Valuation.ne_zero_iff _).2 y.toMul.ne_zero
    rw [Units.val_mul, map_mul, log_mul hx_ne hy_ne, neg_add]

@[simp]
lemma divOffS_apply {K : Type} [Field K] [NumberField K] (S : Finset (FinPlace K))
    (x : Kˣ) (v : {v : FinPlace K // v ∉ S}) :
    divOffS S (Additive.ofMul x) v = -(v.1.valuation K x.val).log := rfl

/-- The subgroup `P_𝔠 + 2 • I^S ≤ I^S` defining the elementary abelian 2-group `R_𝔠`. -/
def rayTwoSubgroup {K : Type} [Field K] [NumberField K] (S : Finset (FinPlace K)) :
    AddSubgroup (IdealOffS S) where
  carrier := {f : IdealOffS S |
    ∃ x ∈ narrowCongSubgroup S, ∃ g : IdealOffS S, f = divOffS S (Additive.ofMul x) + (2 : ℤ) • g}
  zero_mem' := ⟨1, one_mem _, 0, by simp⟩
  add_mem' := by
    rintro f₁ f₂ ⟨x₁, hx₁, g₁, rfl⟩ ⟨x₂, hx₂, g₂, rfl⟩
    refine ⟨x₁ * x₂, mul_mem hx₁ hx₂, g₁ + g₂, ?_⟩
    rw [ofMul_mul, map_add, smul_add]
    abel
  neg_mem' := by
    rintro f ⟨x, hx, g, rfl⟩
    refine ⟨x⁻¹, inv_mem hx, -g, ?_⟩
    rw [ofMul_inv, map_neg, smul_neg, neg_add]

/-- The finite elementary abelian 2-group `R_𝔠 = I^S / (P_𝔠 + 2 • I^S)`. -/
abbrev RayTwoGroup {K : Type} [Field K] [NumberField K] (S : Finset (FinPlace K)) : Type :=
  IdealOffS S ⧸ rayTwoSubgroup S

/-- The quotient `R_𝔠 = I^S / (P_𝔠 + 2 • I^S)` is finite. -/
lemma finite_rayTwoGroup {K : Type} [Field K] [NumberField K] (S : Finset (FinPlace K)) :
    Finite (RayTwoGroup S) := by
  -- Build the open narrow congruence subgroup `W_S ≤ idelesUnitOff ∅`.
  let W_S : Subgroup (𝔸f K)ˣ :=
    { carrier := {u | u ∈ idelesUnitOff ∅ ∧
        ∀ v ∈ S, Valued.v (u.val v - 1) ≤ Valued.v (4 : LocField v) * exp (-1 : ℤ)}
      one_mem' := ⟨one_mem _, fun v _ ↦ by simp⟩
      mul_mem' := by
        rintro a b ⟨ha_u, ha_c⟩ ⟨hb_u, hb_c⟩
        refine ⟨mul_mem ha_u hb_u, fun v hv ↦ ?_⟩
        have hb_v : Valued.v (b.val v) = 1 := mem_idelesUnitOff.1 hb_u v (Set.notMem_empty v)
        have hmul : (a * b).val v - 1 = (a.val v - 1) * b.val v + (b.val v - 1) := by
          change a.val v * b.val v - 1 = _; ring
        rw [hmul]
        refine (Valued.v.map_add _ _).trans (max_le ?_ (hb_c v hv))
        rw [map_mul, hb_v, mul_one]
        exact ha_c v hv
      inv_mem' := by
        rintro a ⟨ha_u, ha_c⟩
        refine ⟨inv_mem ha_u, fun v hv ↦ ?_⟩
        have ha_v : Valued.v (a.val v) = 1 := mem_idelesUnitOff.1 ha_u v (Set.notMem_empty v)
        have ha_inv : Valued.v (a⁻¹.val v) = 1 := by
          have h1 : Valued.v (a.val v) * Valued.v (a⁻¹.val v) = 1 := by
            rw [← map_mul]; change Valued.v ((a * a⁻¹).val v) = 1; simp
          rwa [ha_v, one_mul] at h1
        have hinv : a⁻¹.val v - 1 = -(a⁻¹.val v * (a.val v - 1)) := by
          have h1 : a⁻¹.val v * a.val v = 1 := by change (a⁻¹ * a).val v = 1; simp
          calc a⁻¹.val v - 1 = a⁻¹.val v - a⁻¹.val v * a.val v := by rw [h1]
            _ = -(a⁻¹.val v * (a.val v - 1)) := by ring
        rw [hinv, Valuation.map_neg, map_mul, ha_inv, one_mul]
        exact ha_c v hv }
  have hWS_open : W_S.IsOpen := by
    have h_eq : (W_S : Set (𝔸f K)ˣ) =
        ((idelesUnitOff (K := K) ∅ : Subgroup (𝔸f K)ˣ) : Set (𝔸f K)ˣ) ∩
          ⋂ v ∈ (S : Set (FinPlace K)), {u : (𝔸f K)ˣ |
            Valued.v (u.val v - 1) ≤ Valued.v (4 : LocField v) * exp (-1 : ℤ)} := by
      ext u; simp [W_S]
    refine W_S.isOpen_of_mem_nhds (g := 1) ?_
    rw [h_eq]
    refine Filter.inter_mem ((isOpen_idelesUnitOff (K := K) ∅).mem_nhds (one_mem _)) ?_
    refine (Filter.biInter_mem S.finite_toSet).2 fun v _ ↦ ?_
    let r_loc : LocField v := (4 : LocField v) * (uniformizer v : LocField v)
    have hr_val : Valued.v r_loc = Valued.v (4 : LocField v) * exp (-1 : ℤ) := by
      dsimp only [r_loc]; rw [map_mul, v_uniformizer]
    have hr_ne : Valued.v.restrict r_loc ≠ 0 := fun h0 ↦ by
      have h0' : Valued.v r_loc = 0 := Valued.v.restrict_eq_zero_iff.1 h0
      rw [hr_val] at h0'
      exact mul_ne_zero ((Valuation.ne_zero_iff _).2 (by norm_num : (4 : LocField v) ≠ 0)) exp_ne_zero h0'
    have h_ball_open : IsOpen {x : LocField v | Valued.v (x - 1) ≤ Valued.v (4 : LocField v) * exp (-1 : ℤ)} := by
      have h_eq_pre : {x : LocField v | Valued.v (x - 1) ≤ Valued.v (4 : LocField v) * exp (-1 : ℤ)} =
          (fun x : LocField v ↦ x - 1) ⁻¹' {y : LocField v | Valued.v.restrict y ≤ Valued.v.restrict r_loc} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Valued.v.restrict_le_iff, hr_val]
      rw [h_eq_pre]
      exact (Valued.isOpen_closedBall _ hr_ne).preimage (continuous_id.sub continuous_const)
    have h_cont : Continuous (fun u : (𝔸f K)ˣ ↦ (ideleAt v u).val) :=
      Units.continuous_val.comp (continuous_ideleAt v)
    exact (h_cont.continuousAt (x := (1 : (𝔸f K)ˣ))).preimage_mem_nhds
      (by simpa using h_ball_open.mem_nhds (by simp))
  let P_pos : Subgroup (𝔸f K)ˣ :=
    ({ carrier := {x : Kˣ | IsTotallyPositive x.val}
       one_mem' := fun σ ↦ by simp
       mul_mem' := fun ha hb σ ↦ by simpa [map_mul] using mul_pos (ha σ) (hb σ)
       inv_mem' := fun ha σ ↦ by simpa [map_inv₀] using inv_pos.2 (ha σ) } : Subgroup Kˣ).map principalIdele
  let W : Subgroup (𝔸f K)ˣ := P_pos ⊔ W_S
  have hW_open : W.IsOpen := Subgroup.isOpen_mono le_sup_right hWS_open
  have hW_pos : ∀ x : Kˣ, IsTotallyPositive x.val → principalIdele x ∈ W :=
    fun x hx ↦ (le_sup_left : P_pos ≤ W) ⟨x, hx, rfl⟩
  have h_fin_W : W.FiniteIndex := finiteIndex_idele_subgroup_of_isOpen W hW_open hW_pos
  have _ : Finite ((𝔸f K)ˣ ⧸ W) := Subgroup.finite_quotient_of_finiteIndex
  -- Map `f : IdealOffS S` to `⟦∏ v, locIdele v (uniformizer v ^ f v)⟧ ∈ (𝔸f K)ˣ ⧸ W`.
  let toIdele (f : IdealOffS S) : (𝔸f K)ˣ :=
    ∏ v ∈ f.support, locIdele v.1 (uniformizer v.1 ^ f v)
  have h_toIdele_eval (f : IdealOffS S) (w : FinPlace K) :
      (toIdele f).val w = if hw : w ∉ S then (uniformizer w : LocField w) ^ f ⟨w, hw⟩ else 1 := by
    have h_hom : (toIdele f).val w =
        ∏ v ∈ f.support, ((locIdele v.1 (uniformizer v.1 ^ f v)).val w) := by
      change (ideleAt w (toIdele f)).val = _
      rw [map_prod]
      change (Units.coeHom (LocField w)) _ = _
      rw [map_prod]
      rfl
    rw [h_hom]
    by_cases hw : w ∉ S
    · rw [dite_eq_left hw]
      by_cases hmem : (⟨w, hw⟩ : {v : FinPlace K // v ∉ S}) ∈ f.support
      · rw [Finset.prod_eq_single ⟨w, hw⟩]
        · change (ideleAt w (locIdele w (uniformizer w ^ f ⟨w, hw⟩))).val = _
          rw [ideleAt_locIdele, Units.val_zpow_eq_zpow_val]
        · intro v _ hv_ne
          have hne : v.1 ≠ w := fun heq ↦ hv_ne (Subtype.ext heq)
          change (ideleAt w (locIdele v.1 (uniformizer v.1 ^ f v))).val = 1
          rw [ideleAt_locIdele_of_ne hne.symm, Units.val_one]
        · intro h; exact absurd hmem h
      · have hf0 : f ⟨w, hw⟩ = 0 := Finsupp.notMem_support_iff.1 hmem
        rw [hf0, zpow_zero]
        refine Finset.prod_eq_one fun v hv ↦ ?_
        have hne : v.1 ≠ w := fun heq ↦ by
          have hveq : v = ⟨w, hw⟩ := Subtype.ext heq
          exact hmem (hveq ▸ hv)
        change (ideleAt w (locIdele v.1 (uniformizer v.1 ^ f v))).val = 1
        rw [ideleAt_locIdele_of_ne hne.symm, Units.val_one]
    · rw [dite_eq_right hw]
      refine Finset.prod_eq_one fun v _ ↦ ?_
      have hne : v.1 ≠ w := fun heq ↦ hw (heq ▸ v.2)
      change (ideleAt w (locIdele v.1 (uniformizer v.1 ^ f v))).val = 1
      rw [ideleAt_locIdele_of_ne hne.symm, Units.val_one]
  let ψ : IdealOffS S →+ Additive ((𝔸f K)ˣ ⧸ W) :=
    { toFun := fun f ↦ Additive.ofMul (QuotientGroup.mk (toIdele f))
      map_zero' := by
        change Additive.ofMul (QuotientGroup.mk (s := W) (toIdele 0)) = 0
        have h0 : toIdele 0 = 1 := by simp [toIdele]
        rw [h0, QuotientGroup.mk_one, ofMul_one]
      map_add' := fun f₁ f₂ ↦ by
        change Additive.ofMul (QuotientGroup.mk (s := W) (toIdele (f₁ + f₂))) =
          Additive.ofMul (QuotientGroup.mk (s := W) (toIdele f₁)) +
          Additive.ofMul (QuotientGroup.mk (s := W) (toIdele f₂))
        rw [← ofMul_mul, ← QuotientGroup.mk_mul]
        congr 1
        apply congrArg (QuotientGroup.mk (s := W))
        apply Units.ext
        refine Subtype.ext (funext fun w ↦ ?_)
        change (toIdele (f₁ + f₂)).val w = (toIdele f₁).val w * (toIdele f₂).val w
        rw [h_toIdele_eval, h_toIdele_eval, h_toIdele_eval]
        by_cases hw : w ∉ S
        · rw [dite_eq_left hw, dite_eq_left hw, dite_eq_left hw, Finsupp.add_apply,
            zpow_add₀ (uniformizer w).ne_zero]
        · rw [dite_eq_right hw, dite_eq_right hw, dite_eq_right hw, mul_one] }
  -- `ker ψ ≤ rayTwoSubgroup S`, so `IdealOffS S ⧸ ker ψ` (which embeds in the finite group
  -- `(𝔸f K)ˣ ⧸ W`) surjects onto `RayTwoGroup S`, making `RayTwoGroup S` finite!
  have hker_le : ψ.ker ≤ rayTwoSubgroup S := by
    intro f hf
    have hW_mem : toIdele f ∈ W := by
      rw [AddMonoidHom.mem_ker] at hf
      have h1 : (QuotientGroup.mk (s := W) (toIdele f)) = 1 := ofMul_eq_zero.1 hf
      exact (QuotientGroup.eq_one_iff _).1 h1
    rw [Subgroup.mem_sup] at hW_mem
    obtain ⟨_, ⟨x, hx_pos, rfl⟩, u, hu_WS, h_eq⟩ := hW_mem
    have hx_cong : x ∈ narrowCongSubgroup S := by
      refine ⟨hx_pos, fun v hv ↦ ?_⟩
      have h_at_v : (principalIdele x).val v * u.val v = 1 := by
        have h1 := congrArg (fun z : (𝔸f K)ˣ ↦ z.val v) h_eq
        rw [h_toIdele_eval f v, dite_eq_right (not_not.2 hv)] at h1
        exact h1
      have hx_v : Valued.v (algebraMap K (LocField v) x.val) = 1 := by
        have hv1 := congrArg Valued.v h_at_v
        rw [map_mul, mem_idelesUnitOff.1 hu_WS.1 v (Set.notMem_empty v), mul_one, map_one] at hv1
        exact hv1
      have hdiff : algebraMap K (LocField v) x.val - 1 = -(algebraMap K (LocField v) x.val * (u.val v - 1)) := by
        have h1 : algebraMap K (LocField v) x.val * u.val v = 1 := h_at_v
        calc algebraMap K (LocField v) x.val - 1
            = algebraMap K (LocField v) x.val - algebraMap K (LocField v) x.val * u.val v := by rw [h1]
          _ = -(algebraMap K (LocField v) x.val * (u.val v - 1)) := by ring
      rw [hdiff, Valuation.map_neg, map_mul, hx_v, one_mul]
      exact hu_WS.2 v hv
    refine ⟨x, hx_cong, 0, ?_⟩
    rw [smul_zero, add_zero]
    ext v
    rw [divOffS_apply]
    have h_at_v : (principalIdele x).val v.1 * u.val v.1 = (uniformizer v.1 : LocField v.1) ^ f v := by
      have h1 := congrArg (fun z : (𝔸f K)ˣ ↦ z.val v.1) h_eq
      rw [h_toIdele_eval f v.1, dite_eq_left v.2] at h1
      exact h1
    have hv_eq := congrArg Valued.v h_at_v
    rw [map_mul, mem_idelesUnitOff.1 hu_WS.1 v.1 (Set.notMem_empty v.1), mul_one,
      map_zpow₀, v_uniformizer, ← exp_zsmul, zsmul_eq_mul, mul_neg_one] at hv_eq
    have hv_val : v.1.valuation K x.val = exp (-(f v)) := by
      rw [← v_algebraMap_eq_valuation]; exact hv_eq
    rw [hv_val, log_exp, neg_neg]
  have hfin_quot : Finite (IdealOffS S ⧸ ψ.ker) :=
    Finite.of_injective _ (QuotientAddGroup.kerLift_injective ψ)
  refine Finite.of_surjective
    (QuotientAddGroup.map ψ.ker (rayTwoSubgroup S) (AddMonoidHom.id _) (by simpa using hker_le))
    fun r ↦ ?_
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective (rayTwoSubgroup S) r
  exact ⟨QuotientAddGroup.mk f, rfl⟩

/-- Canonical `ZMod 2`-vector space structure on `RayTwoGroup S`. -/
@[instance_reducible]
def instModuleZModTwoRayTwoGroup {K : Type} [Field K] [NumberField K] (S : Finset (FinPlace K)) :
    Module (ZMod 2) (RayTwoGroup S) :=
  have h2 (r : RayTwoGroup S) : (2 : ℕ) • r = 0 := by
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective _ r
    change QuotientAddGroup.mk ((2 : ℕ) • f) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨1, one_mem _, f, by simp [← natCast_zsmul]⟩
  { smul := fun c r ↦ c.val • r
    one_smul := fun r ↦ by change (1 : ℕ) • r = r; simp
    mul_smul := fun a b r ↦ by
      have h0 : (0 : ZMod 2).val = 0 := rfl
      have h1 : (1 : ZMod 2).val = 1 := rfl
      fin_cases a <;> fin_cases b
      · change ((0 : ZMod 2) * 0).val • r = (0 : ZMod 2).val • ((0 : ZMod 2).val • r)
        rw [zero_mul, h0, zero_smul, zero_smul]
      · change ((0 : ZMod 2) * 1).val • r = (0 : ZMod 2).val • ((1 : ZMod 2).val • r)
        rw [zero_mul, h0, zero_smul, zero_smul]
      · change ((1 : ZMod 2) * 0).val • r = (1 : ZMod 2).val • ((0 : ZMod 2).val • r)
        rw [mul_zero, h0, h1, zero_smul, one_smul]
      · change ((1 : ZMod 2) * 1).val • r = (1 : ZMod 2).val • ((1 : ZMod 2).val • r)
        rw [mul_one, h1, one_smul, one_smul]
    smul_zero := fun a ↦ by change a.val • (0 : RayTwoGroup S) = 0; simp
    smul_add := fun a r₁ r₂ ↦ by change a.val • (r₁ + r₂) = a.val • r₁ + a.val • r₂; simp
    add_smul := fun a b r ↦ by
      have h0 : (0 : ZMod 2).val = 0 := rfl
      have h1 : (1 : ZMod 2).val = 1 := rfl
      fin_cases a <;> fin_cases b
      · change ((0 : ZMod 2) + 0).val • r = (0 : ZMod 2).val • r + (0 : ZMod 2).val • r
        rw [add_zero, h0, zero_smul, add_zero]
      · change ((0 : ZMod 2) + 1).val • r = (0 : ZMod 2).val • r + (1 : ZMod 2).val • r
        rw [zero_add, h0, h1, zero_smul, zero_add]
      · change ((1 : ZMod 2) + 0).val • r = (1 : ZMod 2).val • r + (0 : ZMod 2).val • r
        rw [add_zero, h0, h1, zero_smul, add_zero]
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        change ((1 : ZMod 2) + 1).val • r = (1 : ZMod 2).val • r + (1 : ZMod 2).val • r
        rw [h11, h0, h1, zero_smul, one_smul, ← two_nsmul, h2]
    zero_smul := fun r ↦ by change (0 : ℕ) • r = 0; simp }

/-- **Quadratic Hecke family data & reciprocity law (`quadratic-hecke-family-existence-erh-9.md`
Proposition 2 & Theorem 3; `target1-count-without-large-sieve-erh-9.md` §1 Lemma R):**
for any admissible set `A : AdmissibleS K T`, provides:
- the homomorphism `μ : I^S → Kˣ / Kˣ²` via chosen totally positive representatives `muRep 𝔞 : Kˣ`;
- local square-class representatives `mOfClass : R_𝔠 → Kˣ` depending only on `[𝔞] ∈ R_𝔠`;
- the symmetric bimultiplicative reciprocity sign `reciprocitySign : R_𝔠 × R_𝔠 → ℤˣ`;
- general coprime reciprocity (`reciprocity_coprime`), prime reciprocity **Lemma R**
  (`reciprocity_prime`), and same-class `S`-unramifiedness (`same_class_isSquare_on_S`). -/
structure QuadraticHeckeFamily (K : Type) [Field K] [NumberField K] [Algebra K Ω]
    {T : Finset (FinPlace K)} (A : AdmissibleS K T) where
  classProj : IdealOffS A.S →+ RayTwoGroup A.S
  mOfClass : RayTwoGroup A.S → Kˣ
  muRep : IdealOffS A.S → Kˣ
  reciprocitySign : RayTwoGroup A.S → RayTwoGroup A.S → ℤˣ
  muRep_totPos : ∀ 𝔞 : IdealOffS A.S, IsTotallyPositive (muRep 𝔞).val
  muRep_val_parity : ∀ (𝔞 : IdealOffS A.S) (v : FinPlace K) (hv : v ∉ A.S),
    Even (-(v.valuation K (muRep 𝔞).val).log - 𝔞 ⟨v, hv⟩)
  muRep_add : ∀ 𝔞 𝔟 : IdealOffS A.S, IsSquare (muRep (𝔞 + 𝔟) * (muRep 𝔞 * muRep 𝔟)⁻¹)
  muRep_principal : ∀ {x : Kˣ}, x ∈ narrowCongSubgroup A.S →
    IsSquare (muRep (divOffS A.S (Additive.ofMul x)) * x⁻¹)
  muRep_loc_eq_mOfClass : ∀ (𝔞 : IdealOffS A.S) (v : FinPlace K), v ∈ A.S →
    IsSquare (algebraMap K (LocField v) ((muRep 𝔞 * (mOfClass (classProj 𝔞))⁻¹).val))
  reciprocitySign_symm : ∀ r₁ r₂ : RayTwoGroup A.S, reciprocitySign r₁ r₂ = reciprocitySign r₂ r₁
  reciprocitySign_add_left : ∀ r₁ r₁' r₂ : RayTwoGroup A.S,
    reciprocitySign (r₁ + r₁') r₂ = reciprocitySign r₁ r₂ * reciprocitySign r₁' r₂
  reciprocitySign_add_right : ∀ r₁ r₂ r₂' : RayTwoGroup A.S,
    reciprocitySign r₁ (r₂ + r₂') = reciprocitySign r₁ r₂ * reciprocitySign r₁ r₂'
  /-- **Theorem 3 (c):** general coprime reciprocity for any coprime `𝔞, 𝔟 ∈ I^S`. -/
  reciprocity_coprime : ∀ {𝔞 𝔟 : IdealOffS A.S},
    (∀ v : {v : FinPlace K // v ∉ A.S}, 𝔞 v = 0 ∨ 𝔟 v = 0) →
    (∏ w ∈ 𝔟.support, hilbertSymbol w.1 (muRep 𝔞) (uniformizer w.1) ^ 𝔟 w) *
      (∏ w ∈ 𝔞.support, hilbertSymbol w.1 (muRep 𝔟) (uniformizer w.1) ^ 𝔞 w) =
      reciprocitySign (classProj 𝔞) (classProj 𝔟)
  /-- **Lemma R (`target1-count-without-large-sieve-erh-9.md` §1):** for any prime `v ∉ A.S` and
  any `𝔟 ∈ I^S` prime to `v`, `χ_v(𝔟) = C([v], [𝔟]) · X_𝔟(v)`. -/
  reciprocity_prime : ∀ {v : FinPlace K} (hv : v ∉ A.S) {𝔟 : IdealOffS A.S},
    𝔟 ⟨v, hv⟩ = 0 →
    (∏ w ∈ 𝔟.support, hilbertSymbol w.1 (muRep (singlePlace v hv)) (uniformizer w.1) ^ 𝔟 w) =
      reciprocitySign (classProj (singlePlace v hv)) (classProj 𝔟) *
        hilbertSymbol v (muRep 𝔟) (uniformizer v)
  /-- **Theorem 3 (d):** if `[𝔞] = [𝔟]` in `R_𝔠`, then `muRep 𝔞 * muRep 𝔟` is a local square
  at every `v ∈ A.S` (so `χ_𝔞 χ_𝔟` is trivial at every place of `A.S`). -/
  same_class_isSquare_on_S : ∀ {𝔞 𝔟 : IdealOffS A.S},
    classProj 𝔞 = classProj 𝔟 → ∀ v ∈ A.S,
      IsSquare (algebraMap K (LocField v) ((muRep 𝔞 * muRep 𝔟).val))

/-- **Existence of a quadratic Hecke family over EVERY number field `K`** (`quadratic-hecke-family-existence-erh-9.md`
Proposition 2 & Theorem 3; `target1-count-without-large-sieve-erh-9.md` §1 Lemma R). -/
theorem exists_quadraticHeckeFamily {K : Type} [Field K] [NumberField K] [Algebra K Ω]
    {T : Finset (FinPlace K)} (A : AdmissibleS K T) :
    Nonempty (QuadraticHeckeFamily K A) := by
  let _ : Module (ZMod 2) (RayTwoGroup A.S) := instModuleZModTwoRayTwoGroup A.S
  have _ : Finite (RayTwoGroup A.S) := finite_rayTwoGroup A.S
  let _ : Fintype (RayTwoGroup A.S) := Fintype.ofFinite _
  let B := Module.Basis.ofVectorSpace (ZMod 2) (RayTwoGroup A.S)
  have _ : Finite (Module.Basis.ofVectorSpaceIndex (ZMod 2) (RayTwoGroup A.S)) := inferInstance
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod 2) (RayTwoGroup A.S)) := Fintype.ofFinite _
  let proj : IdealOffS A.S →+ RayTwoGroup A.S := QuotientAddGroup.mk' (rayTwoSubgroup A.S)
  -- Lift each basis vector `B i` to `E i : IdealOffS A.S` and choose a totally positive `S`-generator `m i : Kˣ`.
  choose E hE using fun i ↦ QuotientAddGroup.mk'_surjective (rayTwoSubgroup A.S) (B i)
  let liftFinsupp (f : IdealOffS A.S) : FinPlace K →₀ ℤ :=
    f.embDomain ⟨Subtype.val, Subtype.val_injective⟩
  have h_lift_apply (f : IdealOffS A.S) (v : FinPlace K) (hv : v ∉ A.S) :
      liftFinsupp f v = f ⟨v, hv⟩ := by
    let w : {w : FinPlace K // w ∉ A.S} := ⟨v, hv⟩
    change (f.embDomain ⟨Subtype.val, Subtype.val_injective⟩) w.val = f w
    exact Finsupp.embDomain_apply_self ⟨Subtype.val, Subtype.val_injective⟩ f w
  choose m hm_pos hm_val using fun i ↦ A.exists_totPos_gen_off_S (liftFinsupp (E i))
  have hm_div (i) : divOffS A.S (Additive.ofMul (m i)) = E i := by
    ext v
    rw [divOffS_apply, hm_val i v.1 v.2, h_lift_apply (E i) v.1 v.2, log_exp, neg_neg]
  -- For each class `r ∈ R_𝔠`, define `EOfClass r` and `mOfClass r`.
  let EOfClass (r : RayTwoGroup A.S) : IdealOffS A.S :=
    ∑ i, if B.repr r i = 1 then E i else 0
  let mOfClass (r : RayTwoGroup A.S) : Kˣ :=
    ∏ i, if B.repr r i = 1 then m i else 1
  have hmOfClass_pos (r : RayTwoGroup A.S) : IsTotallyPositive (mOfClass r).val := by
    dsimp only [mOfClass]
    intro σ
    rw [show (∏ i, if B.repr r i = 1 then m i else 1 : Kˣ).val =
        ∏ i, (if B.repr r i = 1 then m i else 1 : Kˣ).val from map_prod (Units.coeHom K) _ _, map_prod]
    refine Finset.prod_pos fun i _ ↦ ?_
    split_ifs
    · exact hm_pos i σ
    · simp
  have hmOfClass_div (r : RayTwoGroup A.S) : divOffS A.S (Additive.ofMul (mOfClass r)) = EOfClass r := by
    dsimp only [mOfClass, EOfClass]
    have h_hom (s : Finset _) :
        divOffS A.S (Additive.ofMul (∏ i ∈ s, if B.repr r i = 1 then m i else 1)) =
          ∑ i ∈ s, if B.repr r i = 1 then E i else 0 := by
      induction s using Finset.induction with
      | empty => simp
      | insert i s his ih =>
        rw [Finset.prod_insert his, Finset.sum_insert his, ofMul_mul, map_add, ih]
        congr 1
        split_ifs
        · exact hm_div i
        · simp
    exact h_hom Finset.univ
  have hEOfClass_proj (r : RayTwoGroup A.S) : proj (EOfClass r) = r := by
    dsimp only [EOfClass]
    rw [map_sum]
    conv_rhs => rw [← B.sum_repr r]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc : B.repr r i = 0 ∨ B.repr r i = 1 := by
      generalize B.repr r i = c
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hc with h0 | h1
    · rw [h0, zero_smul, ite_eq_right zero_ne_one, map_zero]
    · rw [h1, one_smul, ite_eq_left rfl, hE i]
  -- For every `𝔞 ∈ I^S`, `𝔞 - EOfClass (proj 𝔞) ∈ rayTwoSubgroup A.S`, giving a decomposition
  -- `𝔞 = divOffS x + EOfClass (proj 𝔞) + 2 • 𝔤` with `x ∈ narrowCongSubgroup A.S`.
  have h_decomp (𝔞 : IdealOffS A.S) :
      ∃ x ∈ narrowCongSubgroup A.S, ∃ g : IdealOffS A.S,
        𝔞 = divOffS A.S (Additive.ofMul x) + EOfClass (proj 𝔞) + (2 : ℤ) • g := by
    have hmem : 𝔞 - EOfClass (proj 𝔞) ∈ rayTwoSubgroup A.S := by
      rw [← QuotientAddGroup.eq_zero_iff]
      change proj (𝔞 - EOfClass (proj 𝔞)) = 0
      rw [map_sub, hEOfClass_proj, sub_self]
    obtain ⟨x, hx, g, hfg⟩ := hmem
    refine ⟨x, hx, g, ?_⟩
    have h1 := eq_add_of_sub_eq hfg
    conv_lhs => rw [h1]
    abel
  choose xOf hxOf gOf h_decomp_eq using h_decomp
  let muRep (𝔞 : IdealOffS A.S) : Kˣ := xOf 𝔞 * mOfClass (proj 𝔞)
  have hmu_totPos (𝔞 : IdealOffS A.S) : IsTotallyPositive (muRep 𝔞).val := fun σ ↦ by
    dsimp only [muRep]
    rw [Units.val_mul, map_mul]
    exact mul_pos ((hxOf 𝔞).1 σ) (hmOfClass_pos (proj 𝔞) σ)
  have hmu_div (𝔞 : IdealOffS A.S) :
      divOffS A.S (Additive.ofMul (muRep 𝔞)) + (2 : ℤ) • gOf 𝔞 = 𝔞 := by
    dsimp only [muRep]
    rw [ofMul_mul, map_add, hmOfClass_div]
    exact (h_decomp_eq 𝔞).symm
  have hmu_parity (𝔞 : IdealOffS A.S) (v : FinPlace K) (hv : v ∉ A.S) :
      Even (-(v.valuation K (muRep 𝔞).val).log - 𝔞 ⟨v, hv⟩) := by
    have h1 := congrArg (fun f : IdealOffS A.S ↦ f ⟨v, hv⟩) (hmu_div 𝔞)
    simp only [Finsupp.add_apply, divOffS_apply, Finsupp.smul_apply, smul_eq_mul] at h1
    refine ⟨-(gOf 𝔞 ⟨v, hv⟩), ?_⟩
    omega
  -- Key uniqueness corollary of Lemma 1: if `m₁, m₂` are totally positive, locally equal mod squares
  -- on `A.S`, and have the same off-`S` valuation parity, then `m₁ * m₂⁻¹` is a square in `Kˣ`.
  have h_sq_of_loc_and_parity {u₁ u₂ : Kˣ}
      (h1_pos : IsTotallyPositive u₁.val) (h2_pos : IsTotallyPositive u₂.val)
      (h_loc : ∀ v ∈ A.S, IsSquare (algebraMap K (LocField v) (u₁ * u₂⁻¹).val))
      (h_par : ∀ (v : FinPlace K), v ∉ A.S →
        Even ((v.valuation K u₁.val).log - (v.valuation K u₂.val).log)) :
      IsSquare (u₁ * u₂⁻¹) := by
    refine isSquare_of_isSquare_on_S_and_even_off_S A ?_ h_loc fun v hv ↦ ?_
    · intro σ
      rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
      exact mul_pos (h1_pos σ) (inv_pos.2 (h2_pos σ))
    · have h1_ne : v.valuation K u₁.val ≠ 0 := (Valuation.ne_zero_iff _).2 u₁.ne_zero
      have h2_ne : v.valuation K u₂.val ≠ 0 := (Valuation.ne_zero_iff _).2 u₂.ne_zero
      rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
        log_mul h1_ne (inv_ne_zero h2_ne), log_inv, ← sub_eq_add_neg]
      exact h_par v hv
  -- Multiplicativity of `mOfClass` modulo squares (`mOfClass (r₁ + r₂) ≡ mOfClass r₁ * mOfClass r₂ mod Kˣ²`).
  have hmOfClass_add (r₁ r₂ : RayTwoGroup A.S) :
      IsSquare (mOfClass (r₁ + r₂) * (mOfClass r₁ * mOfClass r₂)⁻¹) := by
    dsimp only [mOfClass]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    suffices h : ∀ s : Finset _,
        IsSquare (∏ i ∈ s, (if B.repr (r₁ + r₂) i = 1 then m i else 1) *
          ((if B.repr r₁ i = 1 then m i else 1) * (if B.repr r₂ i = 1 then m i else 1))⁻¹) from
      h Finset.univ
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨1, by simp⟩
    | insert i s his ih =>
      rw [Finset.prod_insert his]
      refine IsSquare.mul ?_ ih
      rw [map_add, Finsupp.add_apply]
      have h1 : B.repr r₁ i = 0 ∨ B.repr r₁ i = 1 := by
        generalize B.repr r₁ i = c; fin_cases c; exact Or.inl rfl; exact Or.inr rfl
      have h2 : B.repr r₂ i = 0 ∨ B.repr r₂ i = 1 := by
        generalize B.repr r₂ i = c; fin_cases c; exact Or.inl rfl; exact Or.inr rfl
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        simp only [h1, h2, h11, zero_ne_one, ↓reduceIte, one_mul, mul_inv_rev]
        exact ⟨(m i)⁻¹, rfl⟩
  have hmu_loc (𝔞 : IdealOffS A.S) (v : FinPlace K) (hv : v ∈ A.S) :
      IsSquare (algebraMap K (LocField v) ((muRep 𝔞 * (mOfClass (proj 𝔞))⁻¹).val)) := by
    have heq : muRep 𝔞 * (mOfClass (proj 𝔞))⁻¹ = xOf 𝔞 := by
      dsimp only [muRep]; simp
    rw [heq]
    exact isSquare_loc_of_mem_narrowCongSubgroup (hxOf 𝔞) hv
  have hmu_add (𝔞 𝔟 : IdealOffS A.S) :
      IsSquare (muRep (𝔞 + 𝔟) * (muRep 𝔞 * muRep 𝔟)⁻¹) := by
    refine h_sq_of_loc_and_parity (hmu_totPos _)
      (fun σ ↦ by rw [Units.val_mul, map_mul]; exact mul_pos (hmu_totPos 𝔞 σ) (hmu_totPos 𝔟 σ))
      (fun v hv ↦ ?_) (fun v hv ↦ ?_)
    · have hfac : muRep (𝔞 + 𝔟) * (muRep 𝔞 * muRep 𝔟)⁻¹ =
          (xOf (𝔞 + 𝔟) * (xOf 𝔞)⁻¹ * (xOf 𝔟)⁻¹) *
            (mOfClass (proj 𝔞 + proj 𝔟) * (mOfClass (proj 𝔞) * mOfClass (proj 𝔟))⁻¹) := by
        dsimp only [muRep]
        rw [map_add]
        simp only [mul_inv_rev]
        ac_rfl
      rw [hfac, Units.val_mul, map_mul]
      refine IsSquare.mul ?_ ?_
      · exact isSquare_loc_of_mem_narrowCongSubgroup
          (mul_mem (mul_mem (hxOf (𝔞 + 𝔟)) (inv_mem (hxOf 𝔞))) (inv_mem (hxOf 𝔟))) hv
      · obtain ⟨c, hc⟩ := hmOfClass_add (proj 𝔞) (proj 𝔟)
        exact ⟨algebraMap K (LocField v) c.val, by rw [hc, Units.val_mul, map_mul]⟩
    · have ha_ne : v.valuation K (muRep 𝔞).val ≠ 0 := (Valuation.ne_zero_iff _).2 (muRep 𝔞).ne_zero
      have hb_ne : v.valuation K (muRep 𝔟).val ≠ 0 := (Valuation.ne_zero_iff _).2 (muRep 𝔟).ne_zero
      have h_mul_log : (v.valuation K (muRep 𝔞 * muRep 𝔟).val).log =
          (v.valuation K (muRep 𝔞).val).log + (v.valuation K (muRep 𝔟).val).log := by
        rw [Units.val_mul, map_mul, log_mul ha_ne hb_ne]
      rw [h_mul_log]
      obtain ⟨k₁, hk₁⟩ := hmu_parity (𝔞 + 𝔟) v hv
      obtain ⟨k₂, hk₂⟩ := hmu_parity 𝔞 v hv
      obtain ⟨k₃, hk₃⟩ := hmu_parity 𝔟 v hv
      refine ⟨k₂ + k₃ - k₁, ?_⟩
      simp only [Finsupp.add_apply] at hk₁
      omega
  have hmu_principal {x : Kˣ} (hx : x ∈ narrowCongSubgroup A.S) :
      IsSquare (muRep (divOffS A.S (Additive.ofMul x)) * x⁻¹) := by
    have hproj0 : proj (divOffS A.S (Additive.ofMul x)) = 0 := by
      change QuotientAddGroup.mk (divOffS A.S (Additive.ofMul x)) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨x, hx, 0, by simp⟩
    have hm0 : mOfClass 0 = 1 := by
      dsimp only [mOfClass]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      simp
    refine h_sq_of_loc_and_parity (hmu_totPos _) hx.1 (fun v hv ↦ ?_) (fun v hv ↦ ?_)
    · have hmu_eq : muRep (divOffS A.S (Additive.ofMul x)) * x⁻¹ = xOf (divOffS A.S (Additive.ofMul x)) * x⁻¹ := by
        dsimp only [muRep]
        rw [hproj0, hm0, mul_one]
      rw [hmu_eq]
      exact isSquare_loc_of_mem_narrowCongSubgroup (mul_mem (hxOf _) (inv_mem hx)) hv
    · obtain ⟨k, hk⟩ := hmu_parity (divOffS A.S (Additive.ofMul x)) v hv
      rw [divOffS_apply] at hk
      dsimp only at hk
      refine ⟨-k, ?_⟩
      omega
  -- Define the reciprocity sign `C(r₁, r₂) = ∏_{v ∈ A.S} (mOfClass r₁, mOfClass r₂)_v`.
  let recSign (r₁ r₂ : RayTwoGroup A.S) : ℤˣ :=
    ∏ v ∈ A.S, hilbertSymbol v (mOfClass r₁) (ideleAt v (principalIdele (mOfClass r₂)))
  have hrec_symm (r₁ r₂ : RayTwoGroup A.S) : recSign r₁ r₂ = recSign r₂ r₁ := by
    dsimp only [recSign]
    exact Finset.prod_congr rfl fun v _ ↦ hilbertSymbol_symm v (mOfClass r₁) (mOfClass r₂)
  have hrec_add_left (r₁ r₁' r₂ : RayTwoGroup A.S) :
      recSign (r₁ + r₁') r₂ = recSign r₁ r₂ * recSign r₁' r₂ := by
    dsimp only [recSign]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    obtain ⟨c, hc⟩ := hmOfClass_add r₁ r₁'
    have hmul : mOfClass (r₁ + r₁') = c ^ 2 * (mOfClass r₁ * mOfClass r₁') := by
      rw [sq, ← hc]; group
    rw [hmul, hilbertSymbol_mul_left, hilbertSymbol_sq_left, one_mul, hilbertSymbol_mul_left]
  have hrec_add_right (r₁ r₂ r₂' : RayTwoGroup A.S) :
      recSign r₁ (r₂ + r₂') = recSign r₁ r₂ * recSign r₁ r₂' := by
    rw [hrec_symm, hrec_add_left, hrec_symm r₂ r₁, hrec_symm r₂' r₁]
  -- Helper: evaluate `(a, b)_w` at an odd place `w ∉ A.S` when `v_w(a)` is even.
  have h_odd_eval {w : FinPlace K} (hw : w ∉ A.S) {a b : Kˣ}
      (ha_even : Even (w.valuation K a.val).log) :
      hilbertSymbol w a (ideleAt w (principalIdele b)) =
        hilbertSymbol w a (uniformizer w) ^ (-(w.valuation K b.val).log) := by
    have h2w : (2 : 𝓞 K) ∉ w.asIdeal := fun h2 ↦ hw (A.two_mem w h2)
    set n : ℤ := -(w.valuation K b.val).log
    let u : (LocField w)ˣ := ideleAt w (principalIdele b) * (uniformizer w) ^ (-n)
    have hu_val : Valued.v u.val = 1 := by
      dsimp only [u, n]
      have hb_ne : w.valuation K b.val ≠ 0 := (Valuation.ne_zero_iff _).2 b.ne_zero
      rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, v_uniformizer]
      change Valued.v (algebraMap K (LocField w) b.val) * exp (-1 : ℤ) ^ (- -(w.valuation K b.val).log) = 1
      rw [v_algebraMap_eq_valuation, neg_neg, ← exp_log hb_ne, ← exp_zsmul, ← exp_add]
      simp
    have hsplit : ideleAt w (principalIdele b) = uniformizer w ^ n * u := by
      dsimp only [u]
      rw [mul_comm (uniformizer w ^ n), mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    have h_zpow : ∀ m : ℤ, hilbertSymbol w a (uniformizer w ^ m) = hilbertSymbol w a (uniformizer w) ^ m := by
      intro m
      let φ : (LocField w)ˣ →* ℤˣ :=
        { toFun := fun x ↦ hilbertSymbol w a x
          map_one' := hilbertSymbol_one_right w a
          map_mul' := fun x₁ x₂ ↦ hilbertSymbol_mul_right w a x₁ x₂ }
      exact φ.map_zpow (uniformizer w) m
    have hu_sym : hilbertSymbol w a u = 1 :=
      hilbertSymbol_eq_one_of_even_valuation h2w ha_even (by rw [hu_val]; simp)
    rw [hsplit, hilbertSymbol_mul_right, h_zpow n, hu_sym, mul_one]
  -- **Theorem 3 (c):** general coprime reciprocity.
  have h_rec_coprime {𝔞 𝔟 : IdealOffS A.S}
      (hcop : ∀ v : {v : FinPlace K // v ∉ A.S}, 𝔞 v = 0 ∨ 𝔟 v = 0) :
      (∏ w ∈ 𝔟.support, hilbertSymbol w.1 (muRep 𝔞) (uniformizer w.1) ^ 𝔟 w) *
        (∏ w ∈ 𝔞.support, hilbertSymbol w.1 (muRep 𝔟) (uniformizer w.1) ^ 𝔞 w) =
        recSign (proj 𝔞) (proj 𝔟) := by
    let a := muRep 𝔞
    let b := muRep 𝔟
    have hprod := finprod_hilbertSymbol_eq_one (hmu_totPos 𝔞) b
    -- Support of `v ↦ (a, b)_v` lies inside `A.S ∪ 𝔞.support.map val ∪ 𝔟.support.map val`.
    let suppA : Finset (FinPlace K) := 𝔞.support.map ⟨Subtype.val, Subtype.val_injective⟩
    let suppB : Finset (FinPlace K) := 𝔟.support.map ⟨Subtype.val, Subtype.val_injective⟩
    have hdisj_SA : Disjoint A.S suppA := by
      rw [Finset.disjoint_left]
      intro v hvS hvA
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.1 hvA
      exact w.2 hvS
    have hdisj_SB : Disjoint A.S suppB := by
      rw [Finset.disjoint_left]
      intro v hvS hvB
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.1 hvB
      exact w.2 hvS
    have hdisj_AB : Disjoint suppA suppB := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_map.1 hvA
      obtain ⟨w₂, hw₂, heq⟩ := Finset.mem_map.1 hvB
      have hweq : w₁ = w₂ := Subtype.ext heq.symm
      subst hweq
      rcases hcop w₁ with h0 | h0
      · exact (Finsupp.mem_support_iff.1 hw₁) h0
      · exact (Finsupp.mem_support_iff.1 hw₂) h0
    have hsupp_sub : Function.mulSupport (fun v : FinPlace K ↦ hilbertSymbol v a (ideleAt v (principalIdele b))) ⊆
        (A.S ∪ suppA ∪ suppB : Finset (FinPlace K)) := by
      intro v hv
      by_contra hnot
      rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union] at hnot
      push Not at hnot
      obtain ⟨⟨hvS, hvA⟩, hvB⟩ := hnot
      have ha0 : 𝔞 ⟨v, hvS⟩ = 0 := by
        by_contra hne
        exact hvA (Finset.mem_map.2 ⟨⟨v, hvS⟩, Finsupp.mem_support_iff.2 hne, rfl⟩)
      have hb0 : 𝔟 ⟨v, hvS⟩ = 0 := by
        by_contra hne
        exact hvB (Finset.mem_map.2 ⟨⟨v, hvS⟩, Finsupp.mem_support_iff.2 hne, rfl⟩)
      have ha_even : Even (v.valuation K a.val).log := by
        obtain ⟨k, hk⟩ := hmu_parity 𝔞 v hvS
        rw [ha0, sub_zero] at hk
        exact ⟨-k, by dsimp only [a]; omega⟩
      have hb_even : Even (Valued.v ((ideleAt v (principalIdele b)).val)).log := by
        change Even (Valued.v (algebraMap K (LocField v) b.val)).log
        rw [v_algebraMap_eq_valuation]
        obtain ⟨k, hk⟩ := hmu_parity 𝔟 v hvS
        rw [hb0, sub_zero] at hk
        exact ⟨-k, by dsimp only [b]; omega⟩
      have h2v : (2 : 𝓞 K) ∉ v.asIdeal := fun h2 ↦ hvS (A.two_mem v h2)
      exact hv (hilbertSymbol_eq_one_of_even_valuation h2v ha_even hb_even)
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp_sub,
      Finset.prod_union (Finset.disjoint_union_left.2 ⟨hdisj_SB, hdisj_AB⟩),
      Finset.prod_union hdisj_SA] at hprod
    -- Evaluate each of the 3 products (`A.S`, `suppA`, `suppB`).
    have h_on_S : (∏ v ∈ A.S, hilbertSymbol v a (ideleAt v (principalIdele b))) =
        recSign (proj 𝔞) (proj 𝔟) := by
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have ha_eq : a = (a * (mOfClass (proj 𝔞))⁻¹) * mOfClass (proj 𝔞) := by group
      have hb_eq : b = (b * (mOfClass (proj 𝔟))⁻¹) * mOfClass (proj 𝔟) := by group
      rw [ha_eq, hilbertSymbol_mul_left,
        hilbertSymbol_eq_one_of_isSquare_loc (hmu_loc 𝔞 v hv), one_mul]
      rw [hb_eq, map_mul, map_mul, hilbertSymbol_mul_right,
        hilbertSymbol_eq_one_of_isSquare_right (hmu_loc 𝔟 v hv), one_mul]
    have h_on_B : (∏ v ∈ suppB, hilbertSymbol v a (ideleAt v (principalIdele b))) =
        ∏ w ∈ 𝔟.support, hilbertSymbol w.1 a (uniformizer w.1) ^ 𝔟 w := by
      rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun w hw ↦ ?_
      dsimp only [Function.Embedding.coeFn_mk]
      have ha0 : 𝔞 w = 0 := (hcop w).resolve_right (Finsupp.mem_support_iff.1 hw)
      have ha_even : Even (w.1.valuation K a.val).log := by
        obtain ⟨k, hk⟩ := hmu_parity 𝔞 w.1 w.2
        rw [ha0, sub_zero] at hk
        exact ⟨-k, by dsimp only [a]; omega⟩
      rw [h_odd_eval w.2 ha_even]
      obtain ⟨k, hk⟩ := hmu_parity 𝔟 w.1 w.2
      have hexp : -(w.1.valuation K b.val).log = 𝔟 w + 2 * k := by
        dsimp only [b]
        rw [show (⟨w.1, w.2⟩ : {v : FinPlace K // v ∉ A.S}) = w from rfl] at hk
        omega
      rw [hexp, zpow_add, zpow_mul, zpow_two, Int.units_mul_self, one_zpow, mul_one]
    have h_on_A : (∏ v ∈ suppA, hilbertSymbol v a (ideleAt v (principalIdele b))) =
        ∏ w ∈ 𝔞.support, hilbertSymbol w.1 b (uniformizer w.1) ^ 𝔞 w := by
      rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun w hw ↦ ?_
      dsimp only [Function.Embedding.coeFn_mk]
      rw [hilbertSymbol_symm]
      have hb0 : 𝔟 w = 0 := (hcop w).resolve_left (Finsupp.mem_support_iff.1 hw)
      have hb_even : Even (w.1.valuation K b.val).log := by
        obtain ⟨k, hk⟩ := hmu_parity 𝔟 w.1 w.2
        rw [hb0, sub_zero] at hk
        exact ⟨-k, by dsimp only [b]; omega⟩
      rw [h_odd_eval w.2 hb_even]
      obtain ⟨k, hk⟩ := hmu_parity 𝔞 w.1 w.2
      have hexp : -(w.1.valuation K a.val).log = 𝔞 w + 2 * k := by
        dsimp only [a]
        rw [show (⟨w.1, w.2⟩ : {v : FinPlace K // v ∉ A.S}) = w from rfl] at hk
        omega
      rw [hexp, zpow_add, zpow_mul, zpow_two, Int.units_mul_self, one_zpow, mul_one]
    rw [h_on_S, h_on_A, h_on_B] at hprod
    -- `recSign * prodA * prodB = 1` in `ℤˣ` implies `prodB * prodA = recSign`!
    have hmul := congrArg (recSign (proj 𝔞) (proj 𝔟) * ·) hprod
    simp only [mul_one, ← mul_assoc, Int.units_mul_self, one_mul] at hmul
    rw [mul_comm]
    exact hmul
  -- **Lemma R:** specialize `h_rec_coprime` to `𝔞 = singlePlace v hv`.
  have h_rec_prime {v : FinPlace K} (hv : v ∉ A.S) {𝔟 : IdealOffS A.S} (h𝔟v : 𝔟 ⟨v, hv⟩ = 0) :
      (∏ w ∈ 𝔟.support, hilbertSymbol w.1 (muRep (singlePlace v hv)) (uniformizer w.1) ^ 𝔟 w) =
        recSign (proj (singlePlace v hv)) (proj 𝔟) *
          hilbertSymbol v (muRep 𝔟) (uniformizer v) := by
    have hcop : ∀ w : {w : FinPlace K // w ∉ A.S}, singlePlace v hv w = 0 ∨ 𝔟 w = 0 := fun w ↦ by
      by_cases hw : w = ⟨v, hv⟩
      · subst hw; exact Or.inr h𝔟v
      · left; exact Finsupp.single_eq_of_ne hw
    have h1 := h_rec_coprime hcop
    have hsupp : (singlePlace v hv).support = {⟨v, hv⟩} :=
      Finsupp.support_single (a := (⟨v, hv⟩ : {w : FinPlace K // w ∉ A.S})) one_ne_zero
    have heval : singlePlace v hv ⟨v, hv⟩ = 1 := Finsupp.single_eq_same
    rw [hsupp, Finset.prod_singleton, heval, zpow_one] at h1
    have h2 := congrArg (· * hilbertSymbol v (muRep 𝔟) (uniformizer v)) h1
    simpa [mul_assoc, Int.units_mul_self] using h2
  -- **Theorem 3 (d):** same class in `R_𝔠` ⇒ local square at every `v ∈ A.S`.
  have h_same_class {𝔞 𝔟 : IdealOffS A.S} (hcls : proj 𝔞 = proj 𝔟) (v : FinPlace K) (hv : v ∈ A.S) :
      IsSquare (algebraMap K (LocField v) ((muRep 𝔞 * muRep 𝔟).val)) := by
    have hfac : muRep 𝔞 * muRep 𝔟 = (xOf 𝔞 * xOf 𝔟) * (mOfClass (proj 𝔞)) ^ 2 := by
      dsimp only [muRep]
      rw [hcls, sq]
      exact mul_mul_mul_comm _ _ _ _
    rw [hfac, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
    exact IsSquare.mul (isSquare_loc_of_mem_narrowCongSubgroup (mul_mem (hxOf 𝔞) (hxOf 𝔟)) hv)
      ⟨algebraMap K (LocField v) (mOfClass (proj 𝔞)).val, sq _⟩
  exact ⟨⟨proj, mOfClass, muRep, recSign, hmu_totPos, hmu_parity, hmu_add, hmu_principal,
    hmu_loc, hrec_symm, hrec_add_left, hrec_add_right, h_rec_coprime, h_rec_prime, h_same_class⟩⟩

end Proposition2AndLemmaR

end New
