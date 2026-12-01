import New.UpperBound.Divisibility.HeckeEdges
import New.UpperBound.Divisibility.MarkedPrimes

/-!
# Elementary divisors of one scaled Hecke operator on the integral source forms

Let `l` be a place of a marked set `Λ` above a prime `p`, and write `o₀ = D.o₀ p`. This file
applies the theorem on elementary divisors, `New.FrobeniusCycle.elementary_divisors`, to the
normalised Hecke operator `New.Data.IsMarked.scaledHeckeOperator` at `l`, acting on the integral
source forms `New.Data.integralSourceForms`. The a-places that induce `l` or its conjugate form one
orbit under the place named by `-p ^ o₀` (`New.Data.exists_orbit_of_mem_aPlaces`), where the place
named by an integer acts on infinite places by multiplication. This orbit gives a Frobenius cycle.

## Main definitions and results

* `New.Data.isLargeDegree_of_le_card`: discharges `T.IsLargeDegree` directly via
  `New.FrobeniusCycle.IsLargeDegree.of_family_scales` (sharpened PR `#1258` §§5 & 7 eq. (11), valid
  directly on `b ≥ x₁ ^ 4` with quadratic `(2 f² k a)² ≤ 2^m`, linear `1/θ`, zero `towerExp`,
  zero `x₁ ^ (3 * l₀ ^ 2) ≤ √b`, and zero rational-companion wrapper).
* `New.Data.exists_frobeniusCycle_of_orbit`: general-CM alternating `FrobeniusCycle N` assembly
  from an alternating `ZMod N`-orbit with `p ^ h`-Frobenius congruence (R11 §3 eq. (5)); together
  with `ERH.NativeCMCompositumData.exists_alternating_cycle` (`MarkedPrimes.lean`), strictly
  supersedes the retired single-step helper `exists_intrinsic_frobeniusCycle_of_period_and_return`
  (removing the step-alternation and `P.K` / `chiK` assumptions).
* `ERH.CycleContract`: the R11 exceptional-cycle contract (exact collisions at `e = h * (2 * j + 1)`,
  marked-pair cardinality bound `#Λ * m ≤ f`, even alternating `FrobeniusCycle N` at every `l ∈ Λ`,
  and source-index cost `≤ (2 f a / p + 1 / m²) / h` per dimension).
* `ERH.cycleContract_of_nativeCMCompositum`: PR `#1258` §§2–3 & §5 general-CM / intrinsic-host
  discharge of `ERH.CycleContract` directly from `ERH.NativeCMCompositumData` (joint-restriction
  injectivity only; zero `P.K`, `chiK`, Galoisness, or linear-disjointness assumptions) and
  `New.Columns.isOntoUpToColength_prod_scaledHeckeOperator_of_cycles` (arbitrary off-cycle weights);
  strictly supersedes the retired `ERH.cycleContract_of_intrinsic` (removing step-alternation
  `hF_g`, `P.K`, and `chiK`, handling arbitrary intermediate CM words and odd `t`, and proving the
  first-return colength bound `(2 * f * a / p + 1 / m²) / h`).
* `ERH.CycleContract.isOntoUpToColength_ramified`: general selected-cycle colength pushed onto the
  saturated integral ramified source `M_U = M₀ ∩ U = Δ M₀` (`upper-source-colength.md` §6
  eqs. (11)–(12)), instantiated by `New.Data.IsMarked.isOntoUpToColength_ramified_four`.
* `ERH.cycleContract_of_isMarked`: live `Main`-path discharge of `ERH.CycleContract` from
  `D.IsMarked Λ`, routed directly through `ERH.cycleContract_of_nativeCMCompositum` and
  `ERH.nativeCMCompositumData_of_quadChar` (zero `isConjugatePartner`, zero `chiK`), consumed in
  `LocalDivisibility`.

Notions from other files:
* `New.IsOntoUpToColength`: The endomorphism `y` keeps `M`, and for some natural number `i ≤ c` the
  sum `y (M) + p ^ j₀ • M` has index dividing `p ^ i` in `M` (in the sense of `New.ColengthDvd`):
  `y` is onto on `M` modulo `p ^ j₀` up to an index `p ^ i`.
* `New.Data.IsMarked`: a marked set `Λ` of primes of `E` is disjoint from its complex conjugate,
  each of its primes is induced by an a-place (an element of `D.aPlaces`), `p` is exceptional
  (`New.Data.IsExceptional`), and `p` is below `D.x₁` and not split in the imaginary quadratic
  field.
* `New.Data.integralSourceForms`: the module of the elements of `D.SourceForm` of gauge at most `1`.
* `New.FrobeniusCycle`: ring maps `T.embedding i : W → R` for `i` in `ℤ/N`, alternately even and
  odd, with `T.embedding (i + 1) ≡ T.embedding i ^ P` modulo `p`, where `P = p ^ frobExp` and the
  residue field of `W` has `P ^ N` elements.

## Relation to the literature

An integrally scaled Hecke operator above p, acting on forms at a-places linked in a circle by
Frobenius and conjugation, has elementary divisors of small mean exponent outside a small share. So
using it once per theta lift, to keep divisibility when the partner of an a-place is an a-place,
costs little colength. Slopes of T_p of at most about k/(p+1) for GL(2) over Q and regular p, and
integral scalings of Hecke operators, are known. Related work: Arsovski, Limiting measures of
supersingularities, 2019; Liu–Truong–Xiao–Zhao, Slopes of modular forms and geometry of eigencurves,
2023; Fakhruddin–Pilloni, Hecke operators and the coherent cohomology of Shimura varieties, 2021.
-/

namespace New.Data

open Finset ZMod Nat Columns Parameters RingHom Module Real IsLocalization AtPrime NumberField

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]

/-- Let `T` be a Frobenius cycle with `N` letters: a cycle of `N` ring maps from a local ring `W`,
each congruent modulo the prime `p = T.p` to the `P`-th power of the one before, with
`P = p ^ T.frobExp`; put `q = P ^ N`, the size of the residue field. Let `p < D.x₁`, let
`0 < T.frobExp ≤ r`, where `r = D.ceilLogLifts p` is the least natural number with `D.m ≤ p ^ r`,
let `N` be at most the number of infinite places, and let `D.m ≤ T.frobExp * N`. With `k = D.k`,
`a = D.a` and `θ = 1 / (m ^ 2 f)` for the numerical parameters `m = D.m`, `f = D.f` of the data, the
size conditions `IsLargeDegree` then hold directly via
`New.FrobeniusCycle.IsLargeDegree.of_family_scales` (no `x₁ ^ (3 * l₀ ^ 2) ≤ √b`, no `towerExp`,
and no rational-companion wrapper). -/
theorem isLargeDegree_of_le_card {P : Parameters kBase} (D : Data P) {N : ℕ} {W O : Type}
    [CommRing W] [IsLocalRing W] [CommRing O] (T : FrobeniusCycle N W O)
    (hp : (T.p : ℝ) ≤ D.x₁) (hfrobExp_le : T.frobExp ≤ D.ceilLogLifts T.p)
    (hN_le : N ≤ Fintype.card D.Φ) (hm_le : D.m ≤ T.frobExp * N) :
    T.IsLargeDegree D.k D.a (D.ceilLogLifts T.p) (1 / (D.m ^ 2 * D.f)) := by
  have h_m_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  have h_m_one : (1 : ℝ) ≤ D.m := D.le_of_hasLogBound
  have h_logm_nn : 0 ≤ Real.log D.m := Real.log_nonneg h_m_one
  have h_logm_le : Real.log D.m ≤ D.logX₁ :=
    (Real.log_le_iff_le_exp h_m_pos).2 (D.le_of_hasLogBound : (D.m : ℝ) ≤ D.x₁)
  have h_logX₁_pos : 0 < D.logX₁ := HasLogBound.pos D
  have h_two_pow : (2 * D.f ^ 2 * D.k * D.a) ^ 2 ≤ 2 ^ D.m := by
    have h_log2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h_exp_le : D.logB * 5 ≤ D.m * Real.log 2 := by
      have h10 : D.logB * 10 ≤ D.m := D.le_of_hasLogBound
      have hlogB_pos : 0 < D.logB := HasLogBound.pos D
      nlinarith
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    calc ((2 : ℝ) * D.f ^ 2 * D.k * D.a) ^ 2 ≤ exp (D.logB * 5) := D.le_of_hasLogBound
      _ ≤ exp (D.m * Real.log 2) := exp_le_exp.2 h_exp_le
      _ = 2 ^ D.m := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, mul_comm]
  have h2r_le : 2 * Nat.clog 2 D.m ≤ D.k := by
    have h_clog : Nat.clog 2 D.m ≤ D.m :=
      Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := D.m)).le
    have h100 : 100 * D.m ≤ D.k := D.hundred_mul_m_le_k
    omega
  have hm_log : 8 * (1 + 2 * Real.log D.m) * Real.log D.m ≤ Real.log D.b := by
    rw [Data.b, Real.log_exp]
    calc 8 * (1 + 2 * Real.log D.m) * Real.log D.m
        ≤ 8 * (1 + 2 * D.logX₁) * D.logX₁ := by gcongr
      _ ≤ D.logB := D.le_of_hasLogBound
  have hpoly_le_sqrt :
      18 * (D.f : ℝ) ^ 3 * D.k ^ 3 * (1 + 2 * Real.log D.m) / (1 / (D.m ^ 2 * D.f)) ≤ √D.b := by
    calc 18 * (D.f : ℝ) ^ 3 * D.k ^ 3 * (1 + 2 * Real.log D.m) / (1 / (D.m ^ 2 * D.f))
        ≤ 18 * (D.f : ℝ) ^ 3 * D.k ^ 3 * (1 + 2 * D.logX₁) / (1 / (D.m ^ 2 * D.f)) := by
          have hθ : (0 : ℝ) < 1 / (D.m ^ 2 * D.f) := one_div_pos.2 (HasLogBound.pos D)
          gcongr
      _ ≤ √D.b := D.le_of_hasLogBound
  exact FrobeniusCycle.IsLargeDegree.of_family_scales hp hfrobExp_le
    hN_le hm_le h2r_le (one_div_pos.2 (HasLogBound.pos D)) D.le_of_hasLogBound
    h_two_pow D.le_of_hasLogBound hm_log hpoly_le_sqrt D.le_of_hasLogBound

section Ring

open ComplexConjugate

section ArbitraryCM

variable {E : Type} [Field E] [CMType E] {p : ℕ} [Fact p.Prime] [PadicPlace p] {l : FinPlace E}

open scoped Classical in
/-- The embedding at the infinite place `σ`, composed with conjugation if `σ` does not induce the
prime `l`. -/
noncomputable def embeddingToward (l : FinPlace E) (σ : InfinitePlace E) : E →+* ℂ :=
  if placeOfEmb (ιₚ.comp (Φ σ)) = l then Φ σ else (Φ σ).comp conj

/-- If `σ` induces `l` or its conjugate, then `embeddingToward l σ` induces `l`. -/
lemma placeOfEmb_embeddingToward {σ : InfinitePlace E}
    (hσ : placeOfEmb (ιₚ.comp (Φ σ)) = l ∨ placeOfEmb (ιₚ.comp (Φ σ)) = star l) :
    placeOfEmb (ιₚ.comp (embeddingToward l σ)) = l := by
  rw [embeddingToward]
  split_ifs with h
  · exact h
  · rw [← comp_assoc, placeOfEmb_comp_star]
    exact star_eq_iff_star_eq.1 (hσ.resolve_left h).symm

/-- If `σ` induces `l` or its conjugate, then `embeddingToward l σ` maps the valuation ring of `l`
into `embValRing`. -/
lemma embeddingToward_mem_embValRing {σ : InfinitePlace E}
    (hσ : placeOfEmb (ιₚ.comp (Φ σ)) = l ∨ placeOfEmb (ιₚ.comp (Φ σ)) = star l)
    {x : E} (hx : x ∈ l.valuationSubringAtPrime E) : embeddingToward l σ x ∈ embValRing := by
  rw [l.valuationSubringAtPrime_eq_valuationSubring, Valuation.mem_valuationSubring_iff,
    ← placeOfEmb_embeddingToward hσ] at hx
  exact (isEquiv_placeOfEmb (ιₚ.comp (embeddingToward l σ))).le_one_iff_le_one.2 hx

/-- For an infinite place `σ` that induces `l` or its conjugate, `embeddingToward l σ` as a map
from the valuation ring of `l` to `embValRing`. -/
noncomputable def letterEmbedding (σ : InfinitePlace E)
    (hσ : placeOfEmb (ιₚ.comp (Φ σ)) = l ∨ placeOfEmb (ιₚ.comp (Φ σ)) = star l) :
    l.valuationSubringAtPrime E →+* embValRing :=
  (embeddingToward l σ).restrict _ _ fun _ ↦ embeddingToward_mem_embValRing hσ

omit [Field E] [CMType E] in
lemma not_isUnit_natCast_embValRing : ¬IsUnit (p : embValRing) := by
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, Valuation.mem_maximalIdeal_iff]
  change ‖ιₚ (p : ℂ)‖ < 1
  simpa using norm_p_lt_one

/-- For an arbitrary CM field `E`, let `l` be a split finite place of `E` and let `σ, σ'` be
infinite places inducing `l` or `star l` such that
`‖ιₚ (Φ σ a ^ p ^ e - conj (Φ σ' a))‖ ≤ ‖ιₚ p‖` for all `a ∈ 𝓞 E`. Then for every `x` in the
valuation ring of `l`, `letterEmbedding σ' x` is congruent modulo `p` to
`(letterEmbedding σ x) ^ p ^ e`. -/
lemma dvd_letterEmbedding_sub_pow (hl : l.IsSplit) {e : ℕ} {σ σ' : InfinitePlace E}
    (h_norm : ∀ a : 𝓞 E, ‖ιₚ (Φ σ a ^ p ^ e - conj (Φ σ' a))‖ ≤ ‖ιₚ (p : ℂ)‖)
    (hσ : placeOfEmb (ιₚ.comp (Φ σ)) = l ∨ placeOfEmb (ιₚ.comp (Φ σ)) = star l)
    (hσ' : placeOfEmb (ιₚ.comp (Φ σ')) = l ∨ placeOfEmb (ιₚ.comp (Φ σ')) = star l)
    (x : l.valuationSubringAtPrime E) :
    (p : embValRing) ∣ letterEmbedding σ' hσ' x - letterEmbedding σ hσ x ^ p ^ e := by
  -- Reduce modulo `p`. By `ringHom_ext` it suffices to compare the two ring maps on `𝓞 E`,
  -- where `h_norm` gives both the conjugate-prime relation and divisibility by `p`.
  have h_conj : placeOfEmb (ιₚ.comp (Φ σ')) = star (placeOfEmb (ιₚ.comp (Φ σ))) :=
    placeOfEmb_eq_star_of_norm_pow_sub_conj_lt_one fun a ↦
      (by simpa [map_sub, map_pow] using h_norm a : _ ≤ ‖ιₚ (p : ℂ)‖).trans_lt
        (by simpa using norm_p_lt_one (p := p))
  have : CharP (embValRing ⧸ Ideal.span {(p : embValRing)}) p :=
    CharP.quotient _ p not_isUnit_natCast_embValRing
  let red : embValRing →+* embValRing ⧸ Ideal.span {(p : embValRing)} := Ideal.Quotient.mk _
  let j : 𝓞 E →+* l.valuationSubringAtPrime E := algebraMap _ _
  have h_dvd_of_norm {z : embValRing} (hz : ‖ιₚ (z : ℂ)‖ ≤ ‖ιₚ (p : ℂ)‖) :
      (p : embValRing) ∣ z := by
    have hp_pos : (0 : ℝ) < ‖ιₚ (p : ℂ)‖ := by
      rw [map_natCast, norm_p_eq_inv]
      exact inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)
    refine ⟨⟨(z : ℂ) / p, ?_⟩, Subtype.ext ?_⟩
    · change ‖ιₚ ((z : ℂ) / p)‖ ≤ 1
      rw [map_div₀, norm_div, div_le_one hp_pos]
      exact hz
    · change (z : ℂ) = p * ((z : ℂ) / p)
      exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).symm
  have h_int (a : 𝓞 E) :
      (p : embValRing) ∣ letterEmbedding σ' hσ' (j a) - letterEmbedding σ hσ (j a) ^ p ^ e := by
    refine h_dvd_of_norm ?_
    have h_coe : ((letterEmbedding σ' hσ' (j a) - letterEmbedding σ hσ (j a) ^ p ^ e :
        embValRing) : ℂ) =
        embeddingToward l σ' (a : E) - embeddingToward l σ (a : E) ^ p ^ e := rfl
    rw [h_coe, map_sub, map_pow, norm_sub_rev]
    have hl_ne : star l ≠ l := hl
    obtain h | h := hσ
    · -- `σ` induces `l`, `σ'` induces `star l`
      have h_eq1 : embeddingToward l σ (a : E) = Φ σ a := by
        simp [embeddingToward, h]
      have h_eq2 : embeddingToward l σ' (a : E) = conj (Φ σ' a) := by
        rw [embeddingToward, h_conj, h, ite_eq_right hl_ne]
        change Φ σ' (star (a : E)) = _
        rw [map_star_complex]
        rfl
      rw [h_eq1, h_eq2]
      simpa [map_sub, map_pow] using h_norm a
    · -- `σ` induces `star l`, `σ'` induces `l`
      have h_eq1 : embeddingToward l σ (a : E) = Φ σ (star a : 𝓞 E) := by
        rw [embeddingToward, h, ite_eq_right hl_ne]
        rfl
      have h_eq2 : embeddingToward l σ' (a : E) = conj (Φ σ' (star a : 𝓞 E)) := by
        rw [embeddingToward, h_conj, h, star_star, ite_eq_left rfl]
        change Φ σ' (a : E) = starRingEnd ℂ (Φ σ' (star (a : E)))
        rw [map_star_complex, starRingEnd_apply, star_star]
      rw [h_eq1, h_eq2]
      simpa [map_sub, map_pow] using h_norm (star a)
  have h_hom : red.comp (letterEmbedding σ' hσ') =
      (iterateFrobenius _ p e).comp (red.comp (letterEmbedding σ hσ)) := by
    refine ringHom_ext l.asIdeal.primeCompl (RingHom.ext fun a ↦ ?_)
    exact Ideal.mk_span_eq_iff_dvd_sub.2 (h_int a)
  exact Ideal.mk_span_eq_iff_dvd_sub.1 (RingHom.congr_fun h_hom x)

/-- **General-CM Frobenius cycle from an alternating orbit (R11 §3 eq. (5)).** For an arbitrary CM
field `E`, a prime `p` and exponent `h > 0` with `3 ≤ p ^ h`, a split finite place `l` with
`l.q = p ^ (h * N)`, and a `ZMod N`-indexed orbit `t : ZMod N → InfinitePlace E` inducing `l` or
`star l` that satisfies the `p ^ h`-Frobenius congruence
`‖ιₚ (Φ (t i) a ^ p ^ h - conj (Φ (t (i + 1)) a))‖ ≤ ‖ιₚ p‖` on `𝓞 E` (which automatically forces
alternation between `l` and `star l`), the restricted embeddings `letterEmbedding (t i)` form a
`FrobeniusCycle N (l.valuationSubringAtPrime E) embValRing` with `T.p = p` and `T.frobExp = h`. -/
theorem exists_frobeniusCycle_of_orbit (hl : l.IsSplit) {h N : ℕ} (hp3 : 3 ≤ p ^ h)
    (hl_q : l.q = p ^ (h * N))
    {t : ZMod N → InfinitePlace E}
    (ht_ind : ∀ i : ZMod N,
      placeOfEmb (ιₚ.comp (Φ (t i))) = l ∨ placeOfEmb (ιₚ.comp (Φ (t i))) = star l)
    (ht_norm : ∀ (i : ZMod N) (a : 𝓞 E),
      ‖ιₚ (Φ (t i) a ^ p ^ h - conj (Φ (t (i + 1)) a))‖ ≤ ‖ιₚ (p : ℂ)‖) :
    ∃ T : FrobeniusCycle N (l.valuationSubringAtPrime E) embValRing,
      T.p = p ∧
      T.frobExp = h ∧
      (∀ i : ZMod N, T.isEven i ↔ placeOfEmb (ιₚ.comp (Φ (t i))) = l) ∧
      ∀ i : ZMod N, T.embedding i = letterEmbedding (t i) (ht_ind i) := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : ℂ, p = w ^ 2 := (Complex.isSquare p).exists_sq
  have hw_mem : w ∈ embValRing := by simpa [hw, pow_le_one_iff] using natCast_mem embValRing p
  refine ⟨{
    p := p
    frobExp := h
    embedding i := letterEmbedding (t i) (ht_ind i)
    isEven i := decide (placeOfEmb (ιₚ.comp (Φ (t i))) = l)
    sqrtPrime := ⟨w, hw_mem⟩
    prime := Fact.out
    three_le_P := hp3
    sqrtPrime_sq := Subtype.ext hw.symm
    frobenius_congr i := dvd_letterEmbedding_sub_pow hl (ht_norm i) _ _
    isEven_succ i := ?_
    card_residueField := ?_ }, rfl, rfl, fun i ↦ decide_eq_true_iff, fun i ↦ rfl⟩
  · have h_conj : placeOfEmb (ιₚ.comp (Φ (t (i + 1)))) = star (placeOfEmb (ιₚ.comp (Φ (t i)))) :=
      placeOfEmb_eq_star_of_norm_pow_sub_conj_lt_one fun a ↦
        (by simpa [map_sub, map_pow] using ht_norm i a : _ ≤ ‖ιₚ (p : ℂ)‖).trans_lt
          (by simpa using norm_p_lt_one (p := p))
    rw [h_conj]
    obtain h_eq | h_eq := ht_ind i <;> simp [h_eq, hl]
  · calc Nat.card (IsLocalRing.ResidueField (l.valuationSubringAtPrime E))
        = l.q := by
          rw [FinPlace.q, Ideal.absNorm_apply]
          exact (Nat.card_congr (equivQuotMaximalIdeal l.asIdeal _).toEquiv).symm
      _ = (p ^ h) ^ N := by rw [hl_q, pow_mul]

end ArbitraryCM

end Ring

end New.Data

/-! ## Exceptional-cycle contract (`ERH.CycleContract`, R11 / PR `#1258`) -/

namespace ERH

open New New.Data Finset ZMod Nat Columns Parameters RingHom Module Real IsLocalization AtPrime
  NumberField

/-- **Exceptional-Cycle Contract (`ERH.CycleContract`, R11 / Contract #2, `GoldbachResearch`
PR `#1258` `determinant-next-obstacle.md` eqs. (1)–(10), `#1073` 14:00 UTC).**

For a totally real base field `k`, admissible data `D : New.Data P`, an odd exceptional prime `p`
with `p`-adic reading `[New.PadicPlace p]`, an odd first-return step `h`, a Frobenius-conjugation
permutation `F : Equiv.Perm D.Φ`, a marked set `Λ : Finset (New.FinPlace D.E)` of split places
above `p`, and a family of scaled Hecke endomorphisms `T_op : Λ → End embValRing D.SourceForm`:
1. **Exact odd-step collisions at `e = h * (2 * j + 1)` (eqs. (1)–(2)):** `Odd h`,
   `h ≤ D.ceilLogLifts p`, and for every `τ ∈ D.aPlaces` with `inducedPlace τ ∈ Λ` and every
   `e : ℕ`, `Odd e ∧ F^[e] τ ∈ D.aPlaces ↔ ∃ j : ℕ, e = h * (2 * j + 1)`.
2. **Even alternating `FrobeniusCycle N` at every `l ∈ Λ` (eqs. (4)–(5)):** `l.IsSplit`, and there
   exist an even cycle length `N > 0` (`Even N`, `N ≤ D.f`, `D.m ≤ h * N`, `l.q = p ^ (h * N)`),
   an injective `ZMod N`-orbit `t : ZMod N → D.Φ` stepping by `F^[h]` and enumerating precisely
   `{σ ∈ D.aPlaces | inducedPlace σ = l ∨ inducedPlace σ = star l}`, and an alternating
   `T : New.FrobeniusCycle N (l.valuationSubringAtPrime D.E) embValRing` with `T.p = p`,
   `T.frobExp = h`, `T.isEven i ↔ inducedPlace (t i) = l`, `T.embedding i = letterEmbedding (t i)`,
   and `T.IsLargeDegree D.k D.a (D.ceilLogLifts p) (1 / (D.m ^ 2 * D.f))`.
3. **Source-index / colength cost per dimension (eq. (10)):**
   `IsOntoUpToColength ↑p D.integralSourceForms (D.collisionExponent p)
     ((Λ.attach.toList.map T_op).prod ^ D.m) (((2 * D.f * D.a / p + 1 / D.m ^ 2) / h) * finrank ℂ D.SourceForm)`.

**Live on `Main`'s proof path:** produced directly from `ERH.NativeCMCompositumData` by
`ERH.cycleContract_of_nativeCMCompositum` (zero `P.K`, `chiK`, Galois, or linear-disjointness
assumptions; calls `New.Columns.isOntoUpToColength_prod_scaledHeckeOperator_of_cycles` and
`New.FrobeniusCycle.IsLargeDegree.of_family_scales`) and instantiated on `D.IsMarked Λ` by
`ERH.cycleContract_of_isMarked`, consumed directly by
`ERH.CycleContract.isOntoUpToColength_sourceColengthCost` →
`IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow` → `exists_colengthDvd_gaugeLe_compositeLift`
→ `ShortAndEnough` → Theorem A → `MainInequality` → `ERH.main` → `Main.lean`.

**Explicit scope exclusions (PR `#1258` §6, `ERH-RESULTS.md` §§R11–R12):**
* Covers odd exceptional primes `13 ≤ p < D.x₁` with `p ∤ disc(F) Q` and `h ≤ ⌈log_p m⌉`; does NOT
  cover the auxiliary ramified prime `P = Norm(δ)` (Contract #5 / `ERH.AuxPrimeUpperContract`).
* Does NOT replace long-row collisions by digit-only divisibility of the full source, and does NOT
  discharge the light-weight character-unit / spherical-Hecke inputs (Contract #3 / R12). -/
structure CycleContract {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (h : ℕ) (F : Equiv.Perm D.Φ) (Λ : Finset (New.FinPlace D.E))
    (T_op : Λ → Module.End (New.embValRing (p := p)) D.SourceForm) : Prop where
  /-- The first-return step `h` is odd (eq. (2)). -/
  odd_step : Odd h
  /-- The first-return step `h` lies inside the exceptional cutoff `⌈log_p m⌉` (eq. (6)). -/
  step_le_ceilLogLifts : h ≤ D.ceilLogLifts p
  /-- Marked-pair cardinality bound `#Λ * m ≤ f` (`upper-source-colength.md` §5 eq. (8)). -/
  card_mul_m_le : #Λ * D.m ≤ D.f
  /-- Exact odd-step collision classification `e = h * (2 * j + 1)` (eq. (2)). -/
  collision_iff : ∀ τ ∈ D.aPlaces, New.Data.inducedPlace τ ∈ Λ → ∀ e : ℕ,
    (Odd e ∧ F^[e] τ ∈ D.aPlaces) ↔ ∃ j : ℕ, e = h * (2 * j + 1)
  /-- Even alternating `FrobeniusCycle N` at every marked prime `l ∈ Λ` (eqs. (4)–(5)). -/
  even_alternating_cycle : ∀ l ∈ Λ,
    l.IsSplit ∧
    ∃ (N : ℕ) (_ : NeZero N) (t : ZMod N → D.Φ)
      (ht_ind : ∀ i : ZMod N,
        New.placeOfEmb (New.ιₚ.comp (New.Φ (t i))) = l ∨
          New.placeOfEmb (New.ιₚ.comp (New.Φ (t i))) = star l)
      (T : New.FrobeniusCycle N (l.valuationSubringAtPrime D.E) (New.embValRing (p := p))),
      Even N ∧ N ≤ Fintype.card D.Φ ∧ D.m ≤ h * N ∧ l.q = p ^ (h * N) ∧
      t.Injective ∧
      (∀ i : ZMod N, t (i + 1) = F^[h] (t i)) ∧
      (∀ σ : D.Φ, σ ∈ Set.range t ↔
        σ ∈ D.aPlaces ∧ (New.Data.inducedPlace σ = l ∨ New.Data.inducedPlace σ = star l)) ∧
      T.p = p ∧ T.frobExp = h ∧
      (∀ i : ZMod N, T.isEven i ↔ New.Data.inducedPlace (t i) = l) ∧
      (∀ i : ZMod N, T.embedding i = New.Data.letterEmbedding (t i) (ht_ind i)) ∧
      T.IsLargeDegree D.k D.a (D.ceilLogLifts p) (1 / (D.m ^ 2 * D.f))
  /-- The exact first return divides the exceptional source-colength cost. -/
  isOntoUpToColength_firstReturn :
    New.IsOntoUpToColength (p : New.embValRing (p := p)) D.integralSourceForms
      (D.collisionExponent p) ((Λ.attach.toList.map T_op).prod ^ D.m)
      (((2 * D.f * D.a / p + 1 / D.m ^ 2) / h) * Module.finrank ℂ D.SourceForm)

private theorem uniformColength_of_firstReturn
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} {D : New.Data P} {p h : ℕ} [Fact p.Prime] [PadicPlace p]
    {M : Submodule (embValRing (p := p)) D.SourceForm}
    {Y : Module.End (embValRing (p := p)) D.SourceForm} (hh_odd : Odd h)
    (H : IsOntoUpToColength (p : embValRing (p := p)) M (D.collisionExponent p) Y
      (((2 * D.f * D.a / p + 1 / D.m ^ 2) / h) * Module.finrank ℂ D.SourceForm)) :
    IsOntoUpToColength (p : embValRing (p := p)) M (D.collisionExponent p) Y
      ((4 * D.f * D.a / p + 1 / D.m) * Module.finrank ℂ D.SourceForm) := by
  have hh : (1 : ℝ) ≤ h := by exact_mod_cast hh_odd.pos
  have hm : (1 : ℝ) ≤ D.m := D.le_of_hasLogBound
  have h_inv : 1 / (D.m : ℝ) ^ 2 ≤ 1 / D.m :=
    one_div_le_one_div_of_le (HasLogBound.pos D) (by nlinarith)
  have hmain : 2 * (D.f : ℝ) * D.a / p ≤ 4 * D.f * D.a / p := by gcongr; norm_num
  have hcost : (2 * (D.f : ℝ) * D.a / p + 1 / D.m ^ 2) / h ≤
      4 * D.f * D.a / p + 1 / D.m :=
    (div_le_self (by positivity) hh).trans (_root_.add_le_add hmain h_inv)
  obtain ⟨v, d, hd, hv⟩ := H
  exact ⟨v, d, hd.trans (mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg _)), hv⟩

/-- The uniform estimate used by the downstream source-colength ledger. -/
theorem CycleContract.isOntoUpToColength_four
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} {D : New.Data P} {p h : ℕ} [Fact p.Prime] [PadicPlace p]
    {F : Equiv.Perm D.Φ} {Λ : Finset (FinPlace D.E)}
    {T_op : Λ → Module.End (embValRing (p := p)) D.SourceForm}
    (H : CycleContract D p h F Λ T_op) :
    IsOntoUpToColength (p : embValRing (p := p)) D.integralSourceForms
      (D.collisionExponent p) ((Λ.attach.toList.map T_op).prod ^ D.m)
      ((4 * D.f * D.a / p + 1 / D.m) * Module.finrank ℂ D.SourceForm) :=
  uniformColength_of_firstReturn H.odd_step H.isOntoUpToColength_firstReturn

private lemma mk_comp_star {E : Type} [Field E] [CMType E] (ψ : E →+* ℂ) :
    InfinitePlace.mk (ψ.comp (starRingEnd E)) = InfinitePlace.mk ψ :=
  InfinitePlace.mk_eq_iff.2 (.inr (RingHom.ext fun x ↦ by
    change starRingEnd ℂ (ψ (star x)) = ψ x
    rw [map_star_complex, starRingEnd_apply, star_star]))

private lemma eq_or_comp_star_of_mk_eq {E : Type} [Field E] [CMType E] {ψ₁ ψ₂ : E →+* ℂ}
    (h : InfinitePlace.mk ψ₁ = InfinitePlace.mk ψ₂) :
    ψ₁ = ψ₂ ∨ ψ₁ = ψ₂.comp (starRingEnd E) :=
  (InfinitePlace.mk_eq_iff.1 h).imp_right fun h' ↦ RingHom.ext fun x ↦ by
    have hx := RingHom.congr_fun h' (star x)
    change starRingEnd ℂ (ψ₁ (star x)) = ψ₂ (star x) at hx
    rw [map_star_complex, starRingEnd_apply, star_star] at hx
    exact hx

/-- **PR `#1258` §§2–3: canonical Frobenius permutation induced on `InfinitePlace E` by `C.g`.**
Because `C.g` commutes with `starRingEnd E`, it descends unconditionally to a permutation
`σ ↦ InfinitePlace.mk (C.g (Φ σ))` on `InfinitePlace E` — for **every** intermediate CM word
(including arbitrary odd return time `t ≥ 3` and mixed-splitting primes in `F/k`), with zero
sign-alternation assumption on individual steps of `C.g`. -/
noncomputable def NativeCMCompositumData.gInf {E : Type} [Field E] [CMType E]
    {p q₀ Q u s : ℕ} [Fact p.Prime] [PadicPlace p] [NeZero q₀] [NeZero Q]
    (C : NativeCMCompositumData E p q₀ Q u s) : Equiv.Perm (InfinitePlace E) := by
  have h_symm_conj (ψ : E →+* ℂ) :
      C.g.symm (ψ.comp (starRingEnd E)) = (C.g.symm ψ).comp (starRingEnd E) :=
    C.g.injective (by rw [Equiv.apply_symm_apply, C.g_conj, Equiv.apply_symm_apply])
  have h_mk_map (g' : Equiv.Perm (E →+* ℂ))
      (hg' : ∀ ψ : E →+* ℂ, g' (ψ.comp (starRingEnd E)) = (g' ψ).comp (starRingEnd E))
      (ψ : E →+* ℂ) :
      InfinitePlace.mk (g' (Φ (InfinitePlace.mk ψ))) = InfinitePlace.mk (g' ψ) := by
    rcases eq_or_comp_star_of_mk_eq (mk_Φ (InfinitePlace.mk ψ)) with h | h
    · rw [h]
    · rw [h, hg', mk_comp_star]
  exact
    { toFun σ := InfinitePlace.mk (C.g (Φ σ))
      invFun σ := InfinitePlace.mk (C.g.symm (Φ σ))
      left_inv σ := by dsimp only; rw [h_mk_map C.g.symm h_symm_conj, Equiv.symm_apply_apply, mk_Φ]
      right_inv σ := by dsimp only; rw [h_mk_map C.g C.g_conj, Equiv.apply_symm_apply, mk_Φ] }

lemma NativeCMCompositumData.gInf_iterate {E : Type} [Field E] [CMType E]
    {p q₀ Q u s : ℕ} [Fact p.Prime] [PadicPlace p] [NeZero q₀] [NeZero Q]
    (C : NativeCMCompositumData E p q₀ Q u s) (e : ℕ) (σ : InfinitePlace E) :
    C.gInf^[e] σ = InfinitePlace.mk (C.g^[e] (Φ σ)) := by
  induction e with
  | zero => exact (mk_Φ σ).symm
  | succ e ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    change InfinitePlace.mk (C.g (Φ (InfinitePlace.mk (C.g^[e] (Φ σ))))) =
      InfinitePlace.mk (C.g (C.g^[e] (Φ σ)))
    rcases eq_or_comp_star_of_mk_eq (mk_Φ (InfinitePlace.mk (C.g^[e] (Φ σ)))) with h | h
    · rw [h]
    · rw [h, C.g_conj, mk_comp_star]

/-- A Frobenius cycle together with the infinite places giving its embeddings and their
orientation over a split pair. `A` and `B` are the two sets of marked infinite places. -/
structure MarkedFrobeniusCycle {E : Type} [Field E] [CMType E] (p : ℕ)
    [Fact p.Prime] [PadicPlace p] (A B : Finset (InfinitePlace E))
    (g : Equiv.Perm (E →+* ℂ)) (l : FinPlace E) (h N : ℕ) where
  letter : ZMod N ↪ InfinitePlace E
  length_pos : 0 < N
  even_length : Even N
  split : l.IsSplit
  norm_eq : l.q = p ^ (h * N)
  sides (i : ZMod N) : placeOfEmb (ιₚ.comp (Φ (letter i))) = l ∨
    placeOfEmb (ιₚ.comp (Φ (letter i))) = star l
  cycle : FrobeniusCycle N (l.valuationSubringAtPrime E) (embValRing (p := p))
  step (i : ZMod N) : Φ (letter (i + 1)) = (g^[h] (Φ (letter i))).comp (starRingEnd E)
  range_iff (σ : InfinitePlace E) : σ ∈ Set.range letter ↔
    σ ∈ A ∧ (placeOfEmb (ιₚ.comp (Φ σ)) = l ∨ placeOfEmb (ιₚ.comp (Φ σ)) = star l)
  excludes_B (σ : InfinitePlace E) :
    placeOfEmb (ιₚ.comp (Φ σ)) = l ∨ placeOfEmb (ιₚ.comp (Φ σ)) = star l → σ ∉ B
  prime_eq : cycle.p = p
  exponent_eq : cycle.frobExp = h
  even_side (i : ZMod N) : cycle.isEven i ↔ placeOfEmb (ιₚ.comp (Φ (letter i))) = l
  even_index (i : ZMod N) : cycle.isEven i ↔ Even i.val
  embedding_eq (i : ZMod N) : cycle.embedding i = letterEmbedding (letter i) (sides i)

open scoped Classical in
/-- Exactly half the letters induce the chosen prime. This is the even-letter count in
the elementary-divisor theorem. -/
theorem MarkedFrobeniusCycle.card_inducing {E : Type} [Field E] [CMType E] {p h N : ℕ}
    [Fact p.Prime] [PadicPlace p] [NeZero N] {A B : Finset (InfinitePlace E)}
    {g : Equiv.Perm (E →+* ℂ)} {l : FinPlace E} (S : MarkedFrobeniusCycle p A B g l h N) :
    #{σ ∈ A | placeOfEmb (ιₚ.comp (Φ σ)) = l} = #{i : ZMod N | S.cycle.isEven i} ∧
      #{σ ∈ A | placeOfEmb (ιₚ.comp (Φ σ)) = l} = N / 2 := by
  classical
  have himage : {σ ∈ A | placeOfEmb (ιₚ.comp (Φ σ)) = l} =
      image S.letter {i : ZMod N | S.cycle.isEven i} := by
    ext σ
    simp only [mem_filter, mem_image, mem_univ, true_and, S.even_side]
    constructor
    · rintro ⟨hA, hl⟩
      obtain ⟨i, rfl⟩ := (S.range_iff σ).2 ⟨hA, Or.inl hl⟩
      exact ⟨i, hl, rfl⟩
    · rintro ⟨i, hl, rfl⟩
      exact ⟨((S.range_iff _).1 ⟨i, rfl⟩).1, hl⟩
  rw [himage, card_image_of_injective _ S.letter.injective]
  exact ⟨rfl, by have := S.cycle.card_isEven_add_self; omega⟩

/-- The native return and the cyclotomic return give an oriented restricted-embedding
cycle of length `C.D / C.h` over each prime induced by an A-place. -/
noncomputable def NativeCMCompositumData.intrinsicExceptionalFrobeniusCycle
    {E : Type} [Field E] [CMType E] {p q₀ Q u s : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] [NeZero q₀] [NeZero Q]
    (C : NativeCMCompositumData E p q₀ Q u s) (ht : Odd C.t) (ho : Odd C.o₀)
    {τ : InfinitePlace E} (hτ : τ ∈ C.A) :
    MarkedFrobeniusCycle p C.A C.B C.g (placeOfEmb (ιₚ.comp (Φ τ))) C.h C.N :=
  Classical.choice <| by
    classical
    obtain ⟨_, _, h_even, hmul, hpos, _⟩ := C.two_mul_h_dvd_D_and_pow_u_dvd_D ht ho
    have : NeZero C.N := .of_pos hpos
    have h_odd : Odd C.h := Odd.of_dvd_nat (ht.mul ho) (Nat.lcm_dvd_mul C.t C.o₀)
    have hp3 : 3 ≤ p ^ C.h := by
      have hp_ne_two : p ≠ 2 := fun h2 ↦ by
        have h2Q : 2 ∣ Q := (by norm_num : 2 ∣ 4).trans (C.h4.trans C.hq₀Q)
        have hcop2 : (2 : ℕ).Coprime 2 := (h2 ▸ C.hcop).coprime_dvd_right h2Q
        norm_num at hcop2
      have h3 : 3 ≤ p := by have := hp.out.two_le; omega
      exact h3.trans (Nat.le_self_pow h_odd.pos.ne' p)
    have hsplit := C.isSplit_of_mem_A hτ
    have hl_q : (placeOfEmb (ιₚ.comp (Φ τ))).q = p ^ (C.h * C.N) := by
      rw [hmul]
      exact (C.q_inducedPlace_and_orbit hτ).1
    obtain ⟨t, ht_inj, ht_place, ht_range, ht_step, ht_congr⟩ := C.exists_alternating_cycle ht ho hτ
    have hsides (i : ZMod C.N) := ((ht_range (t i)).1 ⟨i, rfl⟩).2
    obtain ⟨T, hTp, hTh, hTeven, hTemb⟩ :=
      exists_frobeniusCycle_of_orbit hsplit hp3 hl_q hsides ht_congr
    refine ⟨{ letter := ⟨t, ht_inj⟩
              length_pos := hpos
              even_length := h_even
              split := hsplit
              norm_eq := hl_q
              sides := hsides
              cycle := T
              step := ht_step
              range_iff := ht_range
              excludes_B := fun _ ↦ C.notMem_B_of_inducedPlace ht ho hτ
              prime_eq := hTp
              exponent_eq := hTh
              even_side := hTeven
              even_index := ?_
              embedding_eq := hTemb }⟩
    · intro i
      rw [hTeven, ht_place]
      by_cases he : Even i.val
      · simp [he]
      · simpa [he] using hsplit

/-- The exceptional-prime specialization, indexed by the actual arithmetic orbit length
and first return of the datum. It requires only an exceptional prime and a marked A-place. -/
noncomputable def _root_.New.Data.IsExceptional.intrinsicExceptionalFrobeniusCycle
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} {D : New.Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp : D.IsExceptional p) {τ : D.Φ} (hτ : τ ∈ D.aPlaces) :
    let C := nativeCMCompositumData_of_quadChar hp.quadChar_eq_neg_one hp.not_isPlusMinusOneModLifts
    MarkedFrobeniusCycle p D.aPlaces D.bPlaces C.g (inducedPlace τ)
      (D.firstReturnStep p) (D.aOrbitLength p / D.firstReturnStep p) := by
  let C := nativeCMCompositumData_of_quadChar hp.quadChar_eq_neg_one hp.not_isPlusMinusOneModLifts
  have ht : Odd C.t := Odd.of_dvd_nat hp.odd_firstReturnStep (Nat.dvd_lcm_left _ _)
  have ho : Odd C.o₀ := by
    rw [nativeCMCompositumData_of_quadChar_o₀]
    exact hp.odd_o₀
  have hh : C.h = D.firstReturnStep p :=
    nativeCMCompositumData_of_quadChar_h hp.quadChar_eq_neg_one hp.not_isPlusMinusOneModLifts
  have hd : C.D = D.aOrbitLength p :=
    nativeCMCompositumData_of_quadChar_D hp.quadChar_eq_neg_one hp.not_isPlusMinusOneModLifts ht hp.odd_o₀
  change MarkedFrobeniusCycle p C.A C.B C.g _ (D.firstReturnStep p) (_ / _)
  rw [← hh, ← hd]
  exact C.intrinsicExceptionalFrobeniusCycle ht ho hτ

/-- **PR `#1258` §§2–3 & §5 General-CM / Intrinsic-Host Discharge of `ERH.CycleContract`.**
Produces `ERH.CycleContract D p C.h C.gInf Λ T_op` directly from any
`C : ERH.NativeCMCompositumData D.E p q₀ Q u s` (joint-restriction injectivity only — **arbitrary
intermediate CM word, arbitrary odd return step `t`, arbitrary mixed splitting in `F/k`**, zero
`P.K`, `chiK`, Galoisness, linear-disjointness, or step-alternation assumptions):
* exact odd-step collisions `e = C.h * (2 * j + 1)` on `C.gInf` from `C.collision_iff` and
  `New.native_orbit_fix_iff` (even-only non-conjugate returns);
* splitting `l.IsSplit`, `2 * C.h ∣ C.D`, `2 ^ u ∣ C.D`, `Even C.N`, `l.q = p ^ (C.h * C.N)`, and
  the alternating `ZMod C.N`-cycle stepping by `C.gInf^[C.h]` from `C.isSplit_of_mem_A`,
  `C.two_mul_h_dvd_D_and_pow_u_dvd_D`, `C.q_inducedPlace_and_orbit`, and `C.exists_alternating_cycle`;
* direct `IsLargeDegree` from `New.Data.isLargeDegree_of_le_card` →
  `New.FrobeniusCycle.IsLargeDegree.of_family_scales` (no rational-companion wrapper);
* multi-prime colength cost `≤ ((2 f a / p + 1 / m²) / h) * dim`: each marked pair uses local
  degree `h*N` and has `N/2` A-places over its chosen side. Since `h` is odd, `2^u ∣ N`, so
  both terms in `New.Columns.isOntoUpToColength_prod_scaledHeckeOperator_of_cycles` gain `1/h`. -/
theorem cycleContract_of_nativeCMCompositum {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : New.Parameters k} {D : New.Data P}
    {p q₀ Q u s : ℕ} [hp : Fact p.Prime] [New.PadicPlace p] [NeZero q₀] [NeZero Q]
    (C : NativeCMCompositumData D.E p q₀ Q u s)
    (hA : C.A = D.aPlaces) (hm_le_pow : D.m ≤ 2 ^ u)
    (ht_odd : Odd C.t) (ho_odd : Odd C.o₀) (h_le : C.h ≤ D.ceilLogLifts p)
    (hp_le : (p : ℝ) ≤ D.x₁)
    {Λ : Finset (New.FinPlace D.E)}
    (hΛ_disj : ∀ l ∈ Λ, star l ∉ Λ)
    (hΛ_ind : ∀ l ∈ Λ, ∃ τ ∈ D.aPlaces, inducedPlace τ = l)
    (hp_val : ∀ l ∈ Λ, l.valuation D.E p = WithZero.exp (-1 : ℤ))
    (hK : ∀ l ∈ Λ, maxCompactAt (D.X 0) l ≤ D.levelX 0)
    {T_op : Λ → Module.End (New.embValRing (p := p)) D.SourceForm}
    (hT_op : ∀ l : Λ,
      T_op l =
        (LinearMap.restrictScalars embValRing <|
          (p : ℂ) ^ D.heckeScalingExponent l.1 •
            (heckeSplit (algFormRep D.columnCount (D.lastEntry 0))
              (by obtain ⟨τ, hτ, hτl⟩ := hΛ_ind l.1 l.2; exact hτl ▸ C.isSplit_of_mem_A (hA.symm ▸ hτ))
              (D.ceilLogLifts p)).restrict
              fun _ hv ↦ heckeSplit_mem_levelSpace _ (D.ceilLogLifts p)
                (levelSpace_anti (hK l.1 l.2) hv) IsLevel.le hv))
    (cycleAt : (τ : D.Φ) → τ ∈ C.A →
        MarkedFrobeniusCycle p C.A C.B C.g (inducedPlace τ) C.h C.N :=
      fun _ hτ ↦ C.intrinsicExceptionalFrobeniusCycle ht_odd ho_odd hτ) :
    CycleContract D p C.h C.gInf Λ T_op := by
  classical
  have h_odd : Odd C.h := Odd.of_dvd_nat (ht_odd.mul ho_odd) (Nat.lcm_dvd_mul C.t C.o₀)
  obtain ⟨-, hpow, -, hmul, hN_pos, hm_u_le⟩ := C.two_mul_h_dvd_D_and_pow_u_dvd_D ht_odd ho_odd
  have hN_nz : NeZero C.N := .of_pos hN_pos
  have hm_le : D.m ≤ C.h * C.N := hm_le_pow.trans hm_u_le
  have hl_split (l : FinPlace D.E) (hl : l ∈ Λ) : l.IsSplit := by
    obtain ⟨τ, hτ, rfl⟩ := hΛ_ind l hl
    exact C.isSplit_of_mem_A (hA.symm ▸ hτ)
  have h_coll : ∀ τ ∈ D.aPlaces, inducedPlace τ ∈ Λ → ∀ e : ℕ,
      (Odd e ∧ C.gInf^[e] τ ∈ D.aPlaces) ↔ ∃ j : ℕ, e = C.h * (2 * j + 1) := by
    intro τ hτ _ e
    have hτA : τ ∈ C.A := hA.symm ▸ hτ
    constructor
    · rintro ⟨he_odd, hFe⟩
      have hFeA : C.gInf^[e] τ ∈ C.A := hA.symm ▸ hFe
      rcases eq_or_comp_star_of_mk_eq ((mk_Φ (C.gInf^[e] τ)).trans (C.gInf_iterate e τ)) with h | h
      · -- Non-conjugate return `C.g^[e] (Φ τ) = Φ (C.gInf^[e] τ)` forces `2 * C.t ∣ e`, impossible for odd `e`.
        exfalso
        have hτF : C.resF (Φ τ) = C.i₀ := ((C.mem_A_iff τ).1 hτA).1
        have hFeF : C.resF (Φ (C.gInf^[e] τ)) = C.i₀ := ((C.mem_A_iff _).1 hFeA).1
        have h_fix : C.gF^[e] C.i₀ = C.i₀ := by
          calc C.gF^[e] C.i₀ = C.gF^[e] (C.resF (Φ τ)) := by rw [hτF]
            _ = C.resF (C.g^[e] (Φ τ)) := (C.resF_iterate e (Φ τ)).symm
            _ = C.resF (Φ (C.gInf^[e] τ)) := by rw [← h]
            _ = C.i₀ := hFeF
        have h2t : 2 * C.t ∣ e :=
          (New.native_orbit_fix_iff C.gF C.cF C.gF_comm_cF C.cF_invol (C.cF_ne C.i₀)
            C.ht_pos C.ht_hit C.ht_min e).1 h_fix
        exact (Nat.not_even_iff_odd.2 he_odd) (even_iff_two_dvd.2 ((dvd_mul_right 2 C.t).trans h2t))
      · obtain ⟨-, -, j, hj⟩ := (C.collision_iff hτA e).1 ⟨C.gInf^[e] τ, hFeA, h⟩
        exact ⟨j, hj⟩
    · rintro ⟨j, rfl⟩
      have he_odd : Odd (C.h * (2 * j + 1)) := h_odd.mul ⟨j, rfl⟩
      obtain ⟨σ, hσA, hσ_eq⟩ := (C.collision_iff hτA _).2 ⟨ht_odd, ho_odd, j, rfl⟩
      have h_eq : σ = C.gInf^[C.h * (2 * j + 1)] τ := by
        rw [← mk_Φ σ, hσ_eq, mk_comp_star, ← C.gInf_iterate]
      exact ⟨he_odd, hA ▸ h_eq ▸ hσA⟩
  -- Build the alternating `FrobeniusCycle C.N` and `IsLargeDegree` witness at every `l ∈ Λ`.
  have h_cycle_each (l : FinPlace D.E) (hl : l ∈ Λ) :
      ∃ S : MarkedFrobeniusCycle p D.aPlaces C.B C.g l C.h C.N,
        C.N ≤ Fintype.card D.Φ ∧ S.cycle.IsLargeDegree D.k D.a (D.ceilLogLifts p)
          (1 / (D.m ^ 2 * D.f)) := by
    obtain ⟨τ, hτ, rfl⟩ := hΛ_ind l hl
    let S : MarkedFrobeniusCycle p D.aPlaces C.B C.g (inducedPlace τ) C.h C.N :=
      hA ▸ cycleAt τ (hA.symm ▸ hτ)
    have hN_le_card : C.N ≤ Fintype.card D.Φ := by
      simpa [ZMod.card C.N] using Fintype.card_le_of_injective S.letter S.letter.injective
    refine ⟨S, hN_le_card, ?_⟩
    have h_exp : S.cycle.frobExp ≤ D.ceilLogLifts S.cycle.p := by
      simpa only [S.exponent_eq, S.prime_eq] using h_le
    have h_m : D.m ≤ S.cycle.frobExp * C.N := by rwa [S.exponent_eq]
    have h_p : (S.cycle.p : ℝ) ≤ D.x₁ := by rwa [S.prime_eq]
    simpa only [S.prime_eq] using D.isLargeDegree_of_le_card S.cycle h_p h_exp hN_le_card h_m
  -- A split pair uses the full local degree h*N on each side.
  have h_degree_budget : #Λ * (C.h * C.N) ≤ D.f := by
    have hp_mem (l : FinPlace D.E) (hl : l ∈ Λ) : (p : 𝓞 D.E) ∈ l.asIdeal :=
      natCast_mem_of_valuation_eq (hp_val l hl)
    have h_star_mem (l : FinPlace D.E) (hl : l ∈ Λ) : (p : 𝓞 D.E) ∈ (star l).asIdeal := by
      rw [mem_star_place, star_natCast]
      exact hp_mem l hl
    have h_disj : Disjoint Λ (Λ.image star) :=
      Finset.disjoint_left.2 fun _ hl hl' ↦ by
        obtain ⟨l', hl'mem, rfl⟩ := Finset.mem_image.1 hl'
        exact hΛ_disj l' hl'mem hl
    have h_sub : Λ ∪ Λ.image star ⊆ finPlacesAbove D.E p :=
      Finset.union_subset
        (fun l hl ↦ (mem_finPlacesAbove_iff hp.out).2 (hp_mem l hl))
        (fun w hw ↦ by
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hw
          exact (mem_finPlacesAbove_iff hp.out).2 (h_star_mem l hl))
    have h_deg_ge (l : FinPlace D.E) (hl : l ∈ Λ) :
        C.h * C.N ≤ l.localDeg ∧ C.h * C.N ≤ (star l).localDeg := by
      obtain ⟨S, _, _⟩ := h_cycle_each l hl
      have h_in : l.asIdeal.inertiaDeg ℤ = C.h * C.N := Nat.pow_right_injective hp.out.two_le <| by
        dsimp only
        rw [← l.q_eq_pow_inertiaDeg (hp_mem l hl), S.norm_eq]
      have h_sin : (star l).asIdeal.inertiaDeg ℤ = C.h * C.N :=
        Nat.pow_right_injective hp.out.two_le <| by
          dsimp only
          rw [← (star l).q_eq_pow_inertiaDeg (h_star_mem l hl), q_star, S.norm_eq]
      exact ⟨h_in ▸ Nat.le_mul_of_pos_left _ (l.asIdeal.ramificationIdx_pos ℤ),
        h_sin ▸ Nat.le_mul_of_pos_left _ ((star l).asIdeal.ramificationIdx_pos ℤ)⟩
    have h_card_star : #(Λ.image star) = #Λ :=
      Finset.card_image_of_injective Λ star_involutive.injective
    have h_two : 2 * (#Λ * (C.h * C.N)) ≤ 2 * D.f := by
      calc 2 * (#Λ * (C.h * C.N))
          = ∑ _l ∈ Λ, (C.h * C.N) + ∑ _w ∈ Λ.image star, (C.h * C.N) := by
              rw [sum_const, sum_const, h_card_star, smul_eq_mul, two_mul]
        _ ≤ ∑ l ∈ Λ, l.localDeg + ∑ w ∈ Λ.image star, w.localDeg := by
              refine Nat.add_le_add (sum_le_sum fun l hl ↦ (h_deg_ge l hl).1)
                (sum_le_sum fun w hw ↦ ?_)
              obtain ⟨l, hl, rfl⟩ := mem_image.1 hw
              exact (h_deg_ge l hl).2
        _ = ∑ w ∈ Λ ∪ Λ.image star, w.localDeg := (sum_union h_disj).symm
        _ ≤ ∑ w ∈ finPlacesAbove D.E p, w.localDeg := sum_le_sum_of_subset h_sub
        _ = Module.finrank ℚ D.E := sum_localDeg_eq_finrank D.E hp.out
        _ = 2 * D.f := finrank_eq_two_mul_card_infinitePlace D.E
    omega
  have hm_le_N : D.m ≤ C.N := by
    have hcop : (2 ^ u).Coprime C.h := h_odd.coprime_two_left.pow_left u
    have hdvd : 2 ^ u ∣ C.h * C.N := hmul.symm ▸ hpow
    exact hm_le_pow.trans (Nat.le_of_dvd hN_pos (hcop.dvd_of_dvd_mul_left hdvd))
  have h_mark_budget : (#Λ * C.h) * D.m ≤ D.f := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm_le_N)).trans h_degree_budget
  have hΛ_mul_m : #Λ * D.m ≤ D.f := (Nat.mul_le_mul_left _ hm_le).trans h_degree_budget
  have h_double (l : Λ) : 2 * D.heckeScalingExponent l.1 = D.a * C.N := by
    obtain ⟨S, _, _⟩ := h_cycle_each l.1 l.2
    change 2 * (D.a * #{σ ∈ D.aPlaces | placeOfEmb (ιₚ.comp (Φ σ)) = l.1}) = _
    rw [S.card_inducing.2, Nat.mul_left_comm, Nat.mul_div_cancel' (even_iff_two_dvd.1 S.even_length)]
  have h_sum_e : 2 * (C.h * ∑ l : Λ, D.heckeScalingExponent l.1) ≤ D.a * D.f := by
    calc
      _ = C.h * ∑ l : Λ, 2 * D.heckeScalingExponent l.1 := by rw [← Finset.mul_sum]; ring
      _ = D.a * (#Λ * (C.h * C.N)) := by simp_rw [h_double]; simp; ring
      _ ≤ _ := Nat.mul_le_mul_left _ h_degree_budget
  have h_exponent : (D.collisionExponent p : ℝ) ≤ 2 * D.m * D.f * D.a / p + 1 := by
    rw [collisionExponent]
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans_eq (by ring)
  have q_equiv : D.X 0 ≃ Fin D.k := Fintype.equivFinOfCardEq (by simp [D.card_X 0, Data.n])
  have hκ_full : ∀ τ : D.Φ, ∀ i > 0, i < Fintype.card (D.X 0) →
      D.columnCount τ i = if i = 1 then (if τ ∈ D.aPlaces then D.a else 0) else 0 := by
    have h_card : Fintype.card (D.X 0) = D.k := by simpa using Fintype.card_congr q_equiv
    grind only [columnCount]
  have h_onto_raw := Columns.isOntoUpToColength_prod_scaledHeckeOperator_of_cycles
    (p := p) (a := D.a) (m := D.m) (j_p := D.collisionExponent p)
    (θ := 1 / ((D.m : ℝ) ^ 2 * D.f))
    q_equiv (κ := D.columnCount) (c := D.lastEntry 0) (K := D.levelX 0)
    D.classAut_levelX_zero_eq_bot
    (Nat.cast_pos.1 (HasLogBound.pos D))
    hl_split hp_val hK
    (fun _ ↦ D.ceilLogLifts p) (fun l ↦ D.heckeScalingExponent l.1)
    (fun _ ↦ le_pow_clog hp.out.one_lt D.m)
    (fun _ ↦ D.le_of_hasLogBound)
    (fun l ↦ by
      obtain ⟨S, _, h_large⟩ := h_cycle_each l.1 l.2
      refine ⟨C.N, hN_nz, l.1.valuationSubringAtPrime D.E, (· ∈ Set.range S.letter),
        Equiv.ofInjective S.letter S.letter.injective, S.cycle,
        l.1.valuationSubringAtPrime_eq_valuationSubring, S.prime_eq, ?_, ?_,
        (fun _ _ ↦ rfl), ?_, congrArg (D.a * ·) S.card_inducing.1, h_large⟩
      · intro i j hj hj_lt
        have hA := ((S.range_iff (S.letter i)).1 ⟨i, rfl⟩).1
        simpa [hA] using hκ_full (S.letter i) j hj hj_lt
      · intro τ hτ_not h_ind i hi hi_lt
        have hτ_not_a : τ ∉ D.aPlaces := fun hτa ↦ hτ_not ((S.range_iff τ).2 ⟨hτa, h_ind⟩)
        simpa [hτ_not_a] using hκ_full τ i hi hi_lt
      · intro i x
        rw [S.embedding_eq i]
        change embeddingToward l.1 (S.letter i) x = _
        simp only [embeddingToward, S.even_side i]
        rfl)
  have hT_eq : (fun l : Λ ↦
      LinearMap.restrictScalars embValRing <|
        (p : ℂ) ^ D.heckeScalingExponent l.1 •
          (heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) (hl_split l.1 l.2)
            (D.ceilLogLifts p)).restrict
            fun _ hv ↦ heckeSplit_mem_levelSpace _ (D.ceilLogLifts p)
              (levelSpace_anti (hK l.1 l.2) hv) IsLevel.le hv) = T_op :=
    funext fun l ↦ (hT_op l).symm
  dsimp only at h_onto_raw
  rw [hT_eq] at h_onto_raw
  let weightedSum : ℝ := (C.h : ℝ) * ∑ l : Λ, (D.heckeScalingExponent l.1 : ℝ)
  let weightedCard : ℝ := (#Λ : ℝ) * C.h
  have h_cost_le_two :
      (1 + 1 / ((D.m : ℝ) ^ 2 * D.f) / 60) *
          (3 * weightedSum / p) +
        (D.m : ℝ) * weightedCard * (1 / ((D.m : ℝ) ^ 2 * D.f)) * (D.collisionExponent p : ℝ) ≤
        2 * D.f * D.a / p + 1 / D.m ^ 2 := by
    have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
    have hf_pos : (0 : ℝ) < D.f := HasLogBound.pos D
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
    have hθ_le : (1 : ℝ) / ((D.m : ℝ) ^ 2 * D.f) ≤ 1 := D.le_of_hasLogBound
    have h_sum_real : weightedSum ≤ (D.a : ℝ) * D.f / 2 := by
      have h2 : 2 * weightedSum ≤ (D.a : ℝ) * D.f := by
        dsimp only [weightedSum]; exact_mod_cast h_sum_e
      linarith
    have hΛm_real : (D.m : ℝ) * weightedCard ≤ D.f := by
      have h1 : weightedCard * D.m ≤ D.f := by
        dsimp only [weightedCard]; exact_mod_cast h_mark_budget
      linarith
    have h_term1 :
        (1 + 1 / ((D.m : ℝ) ^ 2 * D.f) / 60) *
            (3 * weightedSum / p) ≤
          (61 / 40 : ℝ) * (D.f * D.a / p) := by
      have h1 : 1 + 1 / ((D.m : ℝ) ^ 2 * D.f) / 60 ≤ 61 / 60 := by linarith
      have h2 : 3 * weightedSum / p ≤
          (3 / 2 : ℝ) * (D.f * D.a / p) := by
        have : 3 * weightedSum ≤ (3 / 2 : ℝ) * (D.f * D.a) := by
          linarith
        calc 3 * weightedSum / p
            ≤ (3 / 2 : ℝ) * (D.f * D.a) / p := by gcongr
          _ = (3 / 2 : ℝ) * (D.f * D.a / p) := by ring
      calc (1 + 1 / ((D.m : ℝ) ^ 2 * D.f) / 60) *
              (3 * weightedSum / p)
          ≤ (61 / 60 : ℝ) * ((3 / 2 : ℝ) * (D.f * D.a / p)) := by gcongr
        _ = (61 / 40 : ℝ) * (D.f * D.a / p) := by ring
    have h_term2 :
        (D.m : ℝ) * weightedCard * (1 / ((D.m : ℝ) ^ 2 * D.f)) * (D.collisionExponent p : ℝ) ≤
          (2 / (D.m : ℝ)) * (D.f * D.a / p) + 1 / (D.m : ℝ) ^ 2 := by
      calc (D.m : ℝ) * weightedCard * (1 / ((D.m : ℝ) ^ 2 * D.f)) * (D.collisionExponent p : ℝ)
          ≤ (D.f : ℝ) * (1 / ((D.m : ℝ) ^ 2 * D.f)) * (2 * D.m * D.f * D.a / p + 1) := by gcongr
        _ = (2 / (D.m : ℝ)) * (D.f * D.a / p) + 1 / (D.m : ℝ) ^ 2 := by field
    have hm_ge5 : (5 : ℝ) ≤ D.m := le_trans (by norm_num) (Nat.cast_le.2 D.ten_thousand_le_m)
    have h_two_div : (2 : ℝ) / D.m ≤ 2 / 5 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 5)]
      linarith
    have h_fa_nn : 0 ≤ (D.f : ℝ) * D.a / p := by positivity
    calc (1 + 1 / ((D.m : ℝ) ^ 2 * D.f) / 60) *
            (3 * weightedSum / p) +
          (D.m : ℝ) * weightedCard * (1 / ((D.m : ℝ) ^ 2 * D.f)) * (D.collisionExponent p : ℝ)
        ≤ (61 / 40 : ℝ) * (D.f * D.a / p) +
            ((2 / (D.m : ℝ)) * (D.f * D.a / p) + 1 / (D.m : ℝ) ^ 2) :=
          _root_.add_le_add h_term1 h_term2
      _ ≤ (61 / 40 : ℝ) * (D.f * D.a / p) +
            ((2 / 5 : ℝ) * (D.f * D.a / p) + 1 / (D.m : ℝ) ^ 2) := by
          gcongr
      _ ≤ 2 * (D.f : ℝ) * D.a / p + 1 / (D.m : ℝ) ^ 2 := by
          have h2eq : (2 : ℝ) * D.f * D.a / p = 2 * (D.f * D.a / p) := by ring
          have : (61 / 40 + 2 / 5 : ℝ) ≤ 2 := by norm_num
          have hmul : (61 / 40 + 2 / 5 : ℝ) * (D.f * D.a / p) ≤ 2 * (D.f * D.a / p) :=
            mul_le_mul_of_nonneg_right this h_fa_nn
          linarith
  have h_cost_le :
      (1 + 1 / ((D.m : ℝ) ^ 2 * D.f) / 60) *
          (3 * (∑ l : Λ, (D.heckeScalingExponent l.1 : ℝ)) / p) +
        (D.m : ℝ) * (#Λ : ℝ) * (1 / ((D.m : ℝ) ^ 2 * D.f)) * (D.collisionExponent p : ℝ) ≤
        (2 * D.f * D.a / p + 1 / D.m ^ 2) / C.h := by
    apply (le_div_iff₀ (Nat.cast_pos.2 h_odd.pos : (0 : ℝ) < C.h)).2
    convert h_cost_le_two using 1
    dsimp only [weightedSum, weightedCard]
    ring
  obtain ⟨h_keep, d, hd, h_col⟩ := h_onto_raw
  have h_onto_prod :
      IsOntoUpToColength (p : embValRing (p := p)) D.integralSourceForms (D.collisionExponent p)
        ((Λ.attach.toList.map T_op).prod ^ D.m)
        (((2 * D.f * D.a / p + 1 / D.m ^ 2) / C.h) * Module.finrank ℂ D.SourceForm) :=
    ⟨h_keep, d, hd.trans (mul_le_mul_of_nonneg_right h_cost_le (Nat.cast_nonneg _)), h_col⟩
  exact
    { odd_step := h_odd
      step_le_ceilLogLifts := h_le
      card_mul_m_le := hΛ_mul_m
      collision_iff := h_coll
      even_alternating_cycle := fun l hl ↦ by
        obtain ⟨S, hcard, hlarge⟩ := h_cycle_each l hl
        have hstep (i : ZMod C.N) : S.letter (i + 1) = C.gInf^[C.h] (S.letter i) := by
          rw [← mk_Φ (S.letter (i + 1)), S.step i, mk_comp_star, ← C.gInf_iterate]
        exact ⟨S.split, C.N, hN_nz, S.letter, S.sides, S.cycle, S.even_length, hcard, hm_le, S.norm_eq,
          S.letter.injective, hstep, S.range_iff, S.prime_eq, S.exponent_eq, S.even_side,
          S.embedding_eq, hlarge⟩
      isOntoUpToColength_firstReturn := h_onto_prod }

/-- **Unconditional live `Main`-path discharge of `ERH.CycleContract` for EVERY totally real `k`**
from any marked prime set `hΛ : D.IsMarked Λ` above an exceptional non-split prime `p < D.x₁`,
wired directly through `ERH.cycleContract_of_nativeCMCompositum` and
`ERH.nativeCMCompositumData_of_quadChar` (zero `isConjugatePartner`, zero `chiK`, zero duplicated
cycle arithmetic, zero userless declarations). -/
theorem cycleContract_of_isMarked {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : New.Parameters k} {p : ℕ} {D : New.Data P}
    [hp : Fact p.Prime] [New.PadicPlace p] {Λ : Finset (New.FinPlace D.E)}
    (hΛ : D.IsMarked Λ) :
    CycleContract D p (D.firstReturnStep p)
      (nativeCMCompositumData_of_quadChar hΛ.isExceptional.quadChar_eq_neg_one
        hΛ.isExceptional.not_isPlusMinusOneModLifts).gInf Λ hΛ.scaledHeckeOperator := by
  set C := nativeCMCompositumData_of_quadChar hΛ.isExceptional.quadChar_eq_neg_one
    hΛ.isExceptional.not_isPlusMinusOneModLifts
  have h_h : C.h = D.firstReturnStep p :=
    nativeCMCompositumData_of_quadChar_h hΛ.isExceptional.quadChar_eq_neg_one
      hΛ.isExceptional.not_isPlusMinusOneModLifts
  have h_o₀ : C.o₀ = D.o₀ p :=
    nativeCMCompositumData_of_quadChar_o₀ hΛ.isExceptional.quadChar_eq_neg_one
      hΛ.isExceptional.not_isPlusMinusOneModLifts
  have hm_eq : D.m = 2 ^ Nat.log 2 D.m := by
    obtain ⟨e, hm, -⟩ := D.exists_m_eq_two_pow
    rw [hm, Nat.log_pow (by norm_num : 1 < 2)]
  have ht_odd : Odd C.t :=
    Odd.of_dvd_nat hΛ.isExceptional.odd_firstReturnStep (Nat.dvd_lcm_left _ _)
  have ho_odd : Odd C.o₀ := h_o₀ ▸ hΛ.isExceptional.odd_o₀
  rw [← h_h]
  exact cycleContract_of_nativeCMCompositum C rfl hm_eq.le ht_odd ho_odd
    (h_h.symm ▸ hΛ.isExceptional.2.2.2.2)
    hΛ.isSmallNonsplit.1.le hΛ.star_notMem hΛ.induced_by_aPlace
    (fun _ hl ↦ hΛ.valuation_natCast_eq_exp_neg_one hl)
    (fun _ hl ↦ hΛ.maxCompactAt_le_levelX hl)
    (fun _ ↦ rfl) (fun τ hτ ↦ by
      have hD : C.D = D.aOrbitLength p :=
        nativeCMCompositumData_of_quadChar_D hΛ.isExceptional.quadChar_eq_neg_one
          hΛ.isExceptional.not_isPlusMinusOneModLifts ht_odd hΛ.isExceptional.odd_o₀
      change MarkedFrobeniusCycle p D.aPlaces D.bPlaces C.g (inducedPlace τ)
        C.h (C.D / C.h)
      rw [h_h, hD]
      exact hΛ.isExceptional.intrinsicExceptionalFrobeniusCycle hτ)

end ERH

/-! ## Integral trace-kernel identity on the actual physical source (`upper-source-colength.md` §6 eq. (12)) -/

namespace New.Data

open Finset ZMod Columns Parameters Module NumberField DoubleCoset

section IntegralTraceKernel

private lemma natCast_val_eq_finEquiv {d : ℕ} [NeZero d] (j : Fin d) :
    ((j.val : ℕ) : ZMod d) = (ZMod.finEquiv d) j := by
  apply ZMod.val_injective d
  rw [ZMod.val_natCast_of_lt j.2]
  cases d with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ d' => rfl

private def partialSumStep {ι M : Type*} [DecidableEq ι] {d : ℕ} [NeZero d] [AddCommGroup M]
    (w : ι) (f : (ι → ZMod d) → M) (c : ι → ZMod d) : M :=
  -∑ j ∈ Finset.range (c w).val, f (Function.update c w (j : ZMod d))

private lemma partialSumStep_sub_shift {ι M : Type*} [DecidableEq ι] {d : ℕ} [NeZero d]
    [AddCommGroup M] (w : ι) {f : (ι → ZMod d) → M}
    (hf : ∀ c : ι → ZMod d, ∑ i : ZMod d, f (c + Pi.single w i) = 0) (c : ι → ZMod d) :
    partialSumStep w f c - partialSumStep w f (c + Pi.single w 1) = f c := by
  have h_upd (j : ℕ) :
      Function.update (c + Pi.single w 1) w (j : ZMod d) = Function.update c w (j : ZMod d) := by
    ext u
    by_cases hu : u = w
    · subst hu; simp
    · simp [Function.update_of_ne hu, Pi.single_eq_of_ne hu]
  have h_cw : (c + Pi.single w 1 : ι → ZMod d) w = c w + 1 := by simp
  have hlt : (c w).val < d := ZMod.val_lt (c w)
  have h_self : Function.update c w ((c w).val : ZMod d) = c := by
    rw [ZMod.natCast_zmod_val, Function.update_eq_self]
  dsimp only [partialSumStep]
  simp_rw [h_cw, h_upd]
  by_cases h_last : (c w).val + 1 < d
  · have h_val : (c w + 1).val = (c w).val + 1 := by
      have h1 : (c w + 1 : ZMod d) = (((c w).val + 1 : ℕ) : ZMod d) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [h1, ZMod.val_natCast_of_lt h_last]
    rw [h_val, Finset.sum_range_succ, h_self]
    abel
  · have h_eq_d : (c w).val + 1 = d := by omega
    have h_zero : (c w + 1 : ZMod d) = 0 := by
      have h1 : (c w + 1 : ZMod d) = (((c w).val + 1 : ℕ) : ZMod d) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [h1, h_eq_d, ZMod.natCast_self]
    have h_sum_zero : ∑ j ∈ Finset.range d, f (Function.update c w (j : ZMod d)) = 0 := by
      have h_fin :
          ∑ j ∈ Finset.range d, f (Function.update c w (j : ZMod d)) =
            ∑ i : ZMod d, f (Function.update c w i) := by
        rw [← Fin.sum_univ_eq_sum_range (fun j ↦ f (Function.update c w (j : ZMod d))) d]
        refine Fintype.sum_equiv (ZMod.finEquiv d).toEquiv
          (fun j : Fin d ↦ f (Function.update c w (j.val : ZMod d)))
          (fun i : ZMod d ↦ f (Function.update c w i)) fun j ↦ ?_
        rw [natCast_val_eq_finEquiv j]
        rfl
      rw [h_fin]
      have h_reindex :
          ∑ i : ZMod d, f (Function.update c w i) = ∑ i : ZMod d, f (c + Pi.single w i) := by
        refine Fintype.sum_equiv (Equiv.addLeft (-c w)) _ _ fun i ↦ ?_
        congr 1
        ext u
        by_cases hu : u = w
        · subst hu; simp
        · simp [Function.update_of_ne hu, Pi.single_eq_of_ne hu]
      rw [h_reindex, hf c]
    have h_split :
        ∑ j ∈ Finset.range d, f (Function.update c w (j : ZMod d)) =
          ∑ j ∈ Finset.range (c w).val, f (Function.update c w (j : ZMod d)) + f c := by
      have h1 := Finset.sum_range_succ (fun j ↦ f (Function.update c w (j : ZMod d))) (c w).val
      rw [h_eq_d, h_self] at h1
      exact h1
    rw [h_zero, ZMod.val_zero, Finset.range_zero, Finset.sum_empty, neg_zero, sub_zero]
    rw [h_split] at h_sum_zero
    exact neg_eq_of_add_eq_zero_right h_sum_zero

private lemma partialSumStep_sum_ne {ι M : Type*} [DecidableEq ι] {d : ℕ} [NeZero d]
    [AddCommGroup M] {w u : ι} (huw : u ≠ w) {f : (ι → ZMod d) → M}
    (hf : ∀ c : ι → ZMod d, ∑ i : ZMod d, f (c + Pi.single u i) = 0) (c : ι → ZMod d) :
    ∑ i : ZMod d, partialSumStep w f (c + Pi.single u i) = 0 := by
  have h_w (i : ZMod d) : (c + Pi.single u i : ι → ZMod d) w = c w := by
    simp [Pi.single_eq_of_ne huw.symm]
  have h_upd (i : ZMod d) (j : ℕ) :
      Function.update (c + Pi.single u i) w (j : ZMod d) =
        Function.update c w (j : ZMod d) + Pi.single u i := by
    ext x
    by_cases hx : x = w
    · subst hx; simp [Pi.single_eq_of_ne huw.symm]
    · simp [Function.update_of_ne hx]
  simp_rw [partialSumStep, h_w, h_upd, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  simp [hf]

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]

private lemma centralRep_scalingGenerator_mem_integralSourceForms
    {P : Parameters kBase} (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (w : D.piNPlaces) {φ : D.SourceForm} (hφ : φ ∈ D.integralSourceForms) :
    D.centralRep (D.scalingGenerator w) φ ∈ D.integralSourceForms := by
  refine ⟨(D.centralRep (D.scalingGenerator w) φ).2, fun g ↦ ?_⟩
  have h_int : scalarFin (D.X 0) (D.scalingGenerator w) ∈ integralAbove (D.X 0) p :=
    stdLevel_le_localLevel (levelOf_le_stdLevel (D.scalarFin_scalingGenerator_mem_chosenLevel w))
  change weylGauge D.columnCount (D.lastEntry 0) (g * 1)
    (φ.val.val (g * scalarFin (D.X 0) (D.scalingGenerator w))) ≤ 1
  rw [mul_one, ← weylGauge_mul_of_mem_integralAbove g h_int]
  simpa using hφ.2 (g * scalarFin (D.X 0) (D.scalingGenerator w))

private lemma ramifyingOp_mem_integralSourceForms
    {P : Parameters kBase} (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (s : Finset D.piNPlaces) {φ : D.SourceForm} (hφ : φ ∈ D.integralSourceForms) :
    D.ramifyingOp s φ ∈ D.integralSourceForms := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa [D.ramifyingOp_empty] using hφ
  | cons w s hw ih =>
    rw [D.ramifyingOp_cons w hw, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self]
    exact sub_mem ih (D.centralRep_scalingGenerator_mem_integralSourceForms w ih)

/-- **Integral trace-kernel identity on the actual physical source (`upper-source-colength.md`
§6 eq. (12)).** For every admissible datum `D : Data P` over any totally real field `kBase` and
every prime `p` with `[PadicPlace p]` (including primes `p ∣ D.N - 1` where `N - 1` is not a
unit in `embValRing`), the saturated integral trace-zero source lattice
`M₀ ∩ U = D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing` equals the
exact image `Δ M₀` of `D.integralSourceForms` under `Δ = D.ramifyingOp Finset.univ`:
the terminal scaling group `C = D.piNPlaces → ZMod (D.N - 1)` lies in the free overlevel
`D.chosenLevel`, acts freely on `StdClasses (D.levelX 0)` by integral central translations, and
each cyclic factor splits integrally over `embValRing` via explicit partial sums. -/
theorem integralSourceForms_inf_ramifiedSourceForms_eq_map_ramifyingOp
    {P : Parameters kBase} (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p] :
    D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing =
      D.integralSourceForms.map ((D.ramifyingOp Finset.univ).restrictScalars embValRing) := by
  classical
  refine le_antisymm ?_ ?_
  swap
  · rintro _ ⟨φ, hφ, rfl⟩
    exact ⟨D.ramifyingOp_mem_integralSourceForms Finset.univ hφ,
      D.ramifiedSourceForms_eq_range.symm ▸ LinearMap.mem_range_self _ φ⟩
  -- Build the free central action of `C = D.piNPlaces → ZMod (D.N - 1)` on `StdClasses (D.levelX 0)`.
  let d : ℕ := D.N - 1
  have : NeZero d := ⟨Nat.sub_ne_zero_of_lt D.N_prime.one_lt⟩
  let z : D.piNPlaces → Gf D.E (D.X 0) := fun w ↦ scalarFin (D.X 0) (D.scalingGenerator w)
  have hz_chosen (w : D.piNPlaces) : z w ∈ D.chosenLevel :=
    D.scalarFin_scalingGenerator_mem_chosenLevel w
  have hz_pow_d (w : D.piNPlaces) : z w ^ d ∈ D.levelX 0 :=
    (D.scalarFin_scalingGenerator_pow_mem_levelX_iff w d).2 dvd_rfl
  let uC : (D.piNPlaces → ZMod d) → unitary (𝔸f D.E) :=
    fun c ↦ ∏ w : D.piNPlaces, D.scalingGenerator w ^ (c w).val
  let ιC : (D.piNPlaces → ZMod d) → Gf D.E (D.X 0) := fun c ↦ scalarFin (D.X 0) (uC c)
  have hιC_comm (c : D.piNPlaces → ZMod d) (g : Gf D.E (D.X 0)) : Commute (ιC c) g :=
    Seesaw.commute_scalarFin g
  have hιC_chosen (c : D.piNPlaces → ZMod d) : ιC c ∈ D.chosenLevel :=
    Subgroup.prod_mem (D.chosenLevel.comap (scalarFin (D.X 0))) fun w _ ↦
      Subgroup.pow_mem (D.chosenLevel.comap (scalarFin (D.X 0))) (hz_chosen w) _
  have hιC_zero : ιC 0 = 1 := by simp [ιC, uC]
  have hιC_mul (c₁ c₂ : D.piNPlaces → ZMod d) :
      ∃ k ∈ D.levelX 0, ιC c₁ * ιC c₂ = ιC (c₁ + c₂) * k := by
    let u_q : D.piNPlaces → unitary (𝔸f D.E) :=
      fun w ↦ (D.scalingGenerator w ^ d) ^ (((c₁ w).val + (c₂ w).val) / d)
    refine ⟨scalarFin (D.X 0) (∏ w : D.piNPlaces, u_q w),
      Subgroup.prod_mem ((D.levelX 0).comap (scalarFin (D.X 0))) fun w _ ↦
        Subgroup.pow_mem ((D.levelX 0).comap (scalarFin (D.X 0)))
          (by simpa [z, map_pow] using hz_pow_d w) _, ?_⟩
    dsimp only [ιC]
    rw [← map_mul, ← map_mul]
    congr 1
    dsimp only [uC, u_q]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have h_mod : ((c₁ w).val + (c₂ w).val) % d = (c₁ w + c₂ w).val := by
      rw [ZMod.val_add]
    have h_div := (Nat.div_add_mod ((c₁ w).val + (c₂ w).val) d).symm
    rw [h_mod] at h_div
    rw [← pow_add, ← pow_mul, ← pow_add]
    congr 1
    exact h_div.trans (add_comm _ _)
  have hιC_single_one (w : D.piNPlaces) :
      ∃ k ∈ D.levelX 0, z w = ιC (Pi.single w 1) * k := by
    have h_eq : ιC (Pi.single w 1) = z w ^ (1 : ZMod d).val := by
      dsimp only [ιC, uC, z]
      rw [Finset.prod_eq_single w]
      · simp [map_pow]
      · intro u _ huw
        simp [Pi.single_eq_of_ne huw]
      · intro hw; exact (hw (Finset.mem_univ w)).elim
    by_cases hd1 : d = 1
    · refine ⟨z w, by
        simpa [z] using (D.scalarFin_scalingGenerator_pow_mem_levelX_iff (j := 0) w 1).2 (by
          change d ∣ 1; rw [hd1]), ?_⟩
      have h10 : (1 : ZMod d).val = 0 :=
        Nat.lt_one_iff.1 (hd1 ▸ ZMod.val_lt (1 : ZMod d))
      rw [h_eq, h10, pow_zero, one_mul]
    · have : Fact (1 < d) := ⟨by have := NeZero.ne d; omega⟩
      refine ⟨1, (D.levelX 0).one_mem, ?_⟩
      rw [h_eq, ZMod.val_one, pow_one, mul_one]
  have hιC_mem_levelX_iff (c : D.piNPlaces → ZMod d) : ιC c ∈ D.levelX 0 ↔ c = 0 := by
    constructor
    · intro hc
      ext w
      have h_at : (uC c).val w = (D.scalingGenerator w).val w ^ (c w).val := by
        have h_eval (s : Finset D.piNPlaces) (g : D.piNPlaces → unitary (𝔸f D.E)) :
            (∏ u ∈ s, g u).val w = ∏ u ∈ s, (g u).val w := by
          induction s using Finset.cons_induction with
          | empty => rfl
          | cons a s ha ih =>
            rw [Finset.prod_cons, Finset.prod_cons]
            exact congrArg ((g a).val w * ·) ih
        dsimp only [uC]
        rw [h_eval, Finset.prod_eq_single w]
        · rfl
        · intro u _ huw
          have h_star : star (w : FinPlace D.E) ≠ u := fun h_eq ↦
            D.isSplitLevel_piNPlaces.star_notMem w w.property (h_eq ▸ u.property)
          have h1 : (D.scalingGenerator u).val w = 1 :=
            (D.isScalingAt_scalingGenerator u).2 w (Subtype.coe_ne_coe.2 huw.symm) h_star
          change (D.scalingGenerator u).val w ^ (c u).val = 1
          rw [h1, one_pow]
        · intro hw; exact (hw (Finset.mem_univ w)).elim
      have h_cong := (D.mem_levelX.1 hc).2 w w.property (.inr ())
      have h_entry :
          ((ιC c).atPlace w).val (.inr ()) (.inr ()) =
            (D.scalingGenerator w).val w ^ (c w).val := by
        simp [ιC, scalarFin_atPlace, h_at]
      have h_lt :
          Valued.v ((D.scalingGenerator w).val w ^ (c w).val - 1) < 1 := by
        have h_le : Valued.v ((D.scalingGenerator w).val w ^ (c w).val - 1) ≤ .exp (-1) := by
          simpa [h_entry] using h_cong
        exact h_le.trans_lt (by simp)
      have h_dvd : d ∣ (c w).val :=
        (D.valuation_scalingGenerator_pow_sub_one_lt_one_iff w (c w).val).1 h_lt
      have h_val_zero : (c w).val = 0 :=
        Nat.eq_zero_of_dvd_of_lt h_dvd (ZMod.val_lt (c w))
      exact (ZMod.val_eq_zero (c w)).1 h_val_zero
    · rintro rfl
      rw [hιC_zero]
      exact (D.levelX 0).one_mem
  -- Define the free action of `C` on `StdClasses (D.levelX 0)`.
  let act : (D.piNPlaces → ZMod d) → StdClasses (D.levelX 0) → StdClasses (D.levelX 0) :=
    fun c x ↦ Quotient.liftOn x (fun g ↦ DoubleCoset.mk stdRatPoints (D.levelX 0) (g * ιC c))
      fun g₁ g₂ hrel ↦ by
        obtain ⟨γ, hγ, k, hk, rfl⟩ := DoubleCoset.rel_iff.1 hrel
        exact Quotient.sound (DoubleCoset.rel_iff.2 ⟨γ, hγ, k, hk, by
          rw [mul_assoc, (hιC_comm c k).eq.symm, ← mul_assoc, ← mul_assoc]⟩)
  have act_mk (c : D.piNPlaces → ZMod d) (g : Gf D.E (D.X 0)) :
      act c (DoubleCoset.mk stdRatPoints (D.levelX 0) g) =
        DoubleCoset.mk stdRatPoints (D.levelX 0) (g * ιC c) := rfl
  have act_zero (x : StdClasses (D.levelX 0)) : act 0 x = x := by
    refine Quotient.inductionOn x fun g ↦ ?_
    rw [act_mk, hιC_zero, mul_one]
  have act_add (c₁ c₂ : D.piNPlaces → ZMod d) (x : StdClasses (D.levelX 0)) :
      act c₁ (act c₂ x) = act (c₁ + c₂) x := by
    refine Quotient.inductionOn x fun g ↦ ?_
    obtain ⟨k, hk, hmul⟩ := hιC_mul c₂ c₁
    rw [act_mk, act_mk, act_mk, mul_assoc, hmul, add_comm c₂ c₁]
    exact Quotient.sound (DoubleCoset.rel_iff.2 ⟨1, (stdRatPoints).one_mem, k⁻¹,
      Subgroup.inv_mem _ hk, by simp [mul_assoc]⟩)
  have h_rank : Fintype.card (D.X 0) ≤ 2 * D.n D.m := by
    rw [card_X]
    exact (D.n_mono D.m.zero_le).trans (Nat.le_mul_of_pos_left _ two_pos)
  have h_chosen_free : ∀ g : Gf D.E (D.X 0), classAut stdRatPoints D.chosenLevel g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl h_rank
  have act_free (c : D.piNPlaces → ZMod d) (x : StdClasses (D.levelX 0))
      (h : act c x = x) : c = 0 := by
    refine Quotient.inductionOn x (fun g hg ↦ ?_) h
    rw [act_mk] at hg
    obtain ⟨γ, hγ, k, hk, h_eq⟩ := DoubleCoset.rel_iff.1 (Quotient.exact hg)
    have hγ_mem : γ ∈ classAut stdRatPoints D.chosenLevel g := by
      refine ⟨hγ, ?_⟩
      have h_conj : g⁻¹ * γ * g = (ιC c * k)⁻¹ := by
        have h1 : γ * (g * (ιC c * k)) = g := by simpa [mul_assoc] using h_eq.symm
        calc g⁻¹ * γ * g = g⁻¹ * (γ * (g * (ιC c * k))) * (ιC c * k)⁻¹ := by
              group
          _ = g⁻¹ * g * (ιC c * k)⁻¹ := by rw [h1]
          _ = (ιC c * k)⁻¹ := by group
      have h_mem_chosen : g⁻¹ * γ * g ∈ D.chosenLevel := by
        rw [h_conj]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _ (hιC_chosen c) (D.mem_levelX.1 hk).1)
      exact h_mem_chosen
    have hγ_one : γ = 1 := Subgroup.mem_bot.1 (h_chosen_free g ▸ hγ_mem)
    subst hγ_one
    rw [one_mul, mul_assoc] at h_eq
    have h_inv : ιC c * k = 1 :=
      mul_left_cancel (a := g) (by simpa [mul_one] using h_eq.symm)
    have h_in_level : ιC c ∈ D.levelX 0 := by
      have : ιC c = k⁻¹ := eq_inv_of_mul_eq_one_left h_inv
      rw [this]
      exact Subgroup.inv_mem _ hk
    exact (hιC_mem_levelX_iff c).1 h_in_level
  -- Choose `C`-equivariant class representatives `ρ x` that are integral above `p`.
  let orbSetoid : Setoid (StdClasses (D.levelX 0)) :=
    { r := fun x y ↦ ∃ c, act c x = y
      iseqv :=
        ⟨fun x ↦ ⟨0, act_zero x⟩,
         fun ⟨c, hc⟩ ↦ ⟨-c, by rw [← hc, act_add, neg_add_cancel, act_zero]⟩,
         fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₂ + c₁, by rw [← act_add, h₁, h₂]⟩⟩ }
  let Orb := Quotient orbSetoid
  have h_orb_rep (o : Orb) :
      ∃ g : Gf D.E (D.X 0),
        DoubleCoset.mk stdRatPoints (D.levelX 0) g = o.out ∧ g ∈ integralAbove (D.X 0) p := by
    obtain ⟨γ, hγ, -⟩ := exists_mul_mem_integralAbove p o.out.out 1
    refine ⟨(stdSpace D.E (D.X 0)).embFin γ * o.out.out, ?_, hγ⟩
    exact (o.out.eq_mk_iff_out.2 (DoubleCoset.rel_iff.2 ⟨_, ⟨γ, rfl⟩, 1, (D.levelX 0).one_mem,
      by simp⟩)).symm
  choose r₀ hr₀_mk hr₀_int using h_orb_rep
  have h_coord (x : StdClasses (D.levelX 0)) :
      ∃ c : D.piNPlaces → ZMod d, act c (Quotient.mk orbSetoid x).out = x :=
    Quotient.exact (Quotient.out_eq (Quotient.mk orbSetoid x))
  choose coord hcoord using h_coord
  have hcoord_act (c : D.piNPlaces → ZMod d) (x : StdClasses (D.levelX 0)) :
      Quotient.mk orbSetoid (act c x) = Quotient.mk orbSetoid x ∧
        coord (act c x) = c + coord x := by
    have hq : Quotient.mk orbSetoid (act c x) = Quotient.mk orbSetoid x :=
      (Quotient.sound (show orbSetoid.r x (act c x) from ⟨c, rfl⟩)).symm
    refine ⟨hq, ?_⟩
    have h1 : act (coord (act c x)) (Quotient.mk orbSetoid x).out =
        act (c + coord x) (Quotient.mk orbSetoid x).out := by
      rw [← hq, hcoord (act c x), hq, ← act_add, hcoord x]
    have h2 : act (coord (act c x) - (c + coord x)) (Quotient.mk orbSetoid x).out =
        (Quotient.mk orbSetoid x).out := by
      calc act (coord (act c x) - (c + coord x)) (Quotient.mk orbSetoid x).out
          = act (-(c + coord x)) (act (coord (act c x)) (Quotient.mk orbSetoid x).out) := by
            rw [act_add, sub_eq_add_neg, add_comm]
        _ = act (-(c + coord x)) (act (c + coord x) (Quotient.mk orbSetoid x).out) := by rw [h1]
        _ = (Quotient.mk orbSetoid x).out := by rw [act_add, neg_add_cancel, act_zero]
    exact sub_eq_zero.1 (act_free _ _ h2)
  let ρ : StdClasses (D.levelX 0) → Gf D.E (D.X 0) :=
    fun x ↦ r₀ (Quotient.mk orbSetoid x) * ιC (coord x)
  have hρ_mk (x : StdClasses (D.levelX 0)) :
      DoubleCoset.mk stdRatPoints (D.levelX 0) (ρ x) = x := by
    dsimp only [ρ]
    rw [← act_mk, hr₀_mk, hcoord x]
  have hρ_int (x : StdClasses (D.levelX 0)) : ρ x ∈ integralAbove (D.X 0) p :=
    Subgroup.mul_mem _ (hr₀_int _)
      (stdLevel_le_localLevel (levelOf_le_stdLevel (hιC_chosen _)))
  have hρ_central (φ : D.SourceForm) (w : D.piNPlaces) (x : StdClasses (D.levelX 0)) :
      (D.centralRep (D.scalingGenerator w) φ).val.val (ρ x) =
        φ.val.val (ρ (act (Pi.single w 1) x)) := by
    obtain ⟨hq, hc⟩ := hcoord_act (Pi.single w 1) x
    obtain ⟨k₁, hk₁, hk₁_eq⟩ := hιC_single_one w
    obtain ⟨k₂, hk₂, hk₂_eq⟩ := hιC_mul (coord x) (Pi.single w 1)
    have h_eq :
        ρ x * z w = ρ (act (Pi.single w 1) x) * (k₂ * k₁) := by
      dsimp only [ρ]
      rw [hq, hc, add_comm (Pi.single w 1), mul_assoc, hk₁_eq, ← mul_assoc (ιC (coord x)),
        hk₂_eq, mul_assoc, mul_assoc]
    change φ.val.val (ρ x * z w) = _
    rw [h_eq]
    have := levelSpace_smoothFormRep_apply φ.2 (1 : U (stdSpace D.E (D.X 0)).J)
      (ρ (act (Pi.single w 1) x)) ⟨k₂ * k₁, Subgroup.mul_mem _ hk₂ hk₁⟩
    simpa using this
  have hρ_central_pow (φ : D.SourceForm) (w : D.piNPlaces) (i : ℕ) (x : StdClasses (D.levelX 0)) :
      ((D.centralRep (D.scalingGenerator w) ^ i) φ).val.val (ρ x) =
        φ.val.val (ρ (act (Pi.single w (i : ZMod d)) x)) := by
    induction i generalizing x with
    | zero =>
      simp [act_zero]
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp, hρ_central, ih, act_add, ← Pi.single_add,
        Nat.cast_succ, add_comm (i : ZMod d) 1]
  have h_sum_eq (φ : D.SourceForm) (w : D.piNPlaces) (x : StdClasses (D.levelX 0)) :
      ((∑ i ∈ Finset.range d, D.centralRep (D.scalingGenerator w) ^ i) φ).val.val (ρ x) =
        ∑ i : ZMod d, φ.val.val (ρ (act (Pi.single w i) x)) := by
    have h1 :
        ((∑ i ∈ Finset.range d, D.centralRep (D.scalingGenerator w) ^ i) φ).val.val (ρ x) =
          ∑ i ∈ Finset.range d, φ.val.val (ρ (act (Pi.single w (i : ZMod d)) x)) := by
      simp [LinearMap.sum_apply, hρ_central_pow]
    rw [h1, ← Fin.sum_univ_eq_sum_range
      (fun i ↦ φ.val.val (ρ (act (Pi.single w (i : ZMod d)) x))) d]
    refine Fintype.sum_equiv (ZMod.finEquiv d).toEquiv
      (fun j : Fin d ↦ φ.val.val (ρ (act (Pi.single w (j.val : ZMod d)) x)))
      (fun i : ZMod d ↦ φ.val.val (ρ (act (Pi.single w i) x))) fun j ↦ ?_
    rw [natCast_val_eq_finEquiv j]
    rfl
  -- Induct on `s : Finset D.piNPlaces`: every integral form killed by `N_w` for `w ∈ s` lies in `Δ_s M₀`.
  have h_ind (s : Finset D.piNPlaces) :
      ∀ φ ∈ D.integralSourceForms,
        (∀ w ∈ s, (∑ i ∈ Finset.range d, D.centralRep (D.scalingGenerator w) ^ i) φ = 0) →
        ∃ ψ ∈ D.integralSourceForms, D.ramifyingOp s ψ = φ := by
    induction s using Finset.cons_induction with
    | empty =>
      intro φ hφ _
      exact ⟨φ, hφ, by simp [D.ramifyingOp_empty]⟩
    | cons w s hw ih =>
      intro φ hφ h_ker
      -- Pull `φ` back to integral class values `F` via `HeckeEdges.range_sourceFormOfValues`.
      have h_mem_range : φ ∈ (sourceFormOfValues (p := p) (κ := D.columnCount)
          (c := D.lastEntry 0) D.classAut_levelX_zero_eq_bot hρ_mk).range := by
        rw [range_sourceFormOfValues D.classAut_levelX_zero_eq_bot hρ_mk hρ_int]
        exact hφ
      obtain ⟨F, rfl⟩ := h_mem_range
      -- Construct the 1-step integral partial-sum preimage `G` along each `C`-orbit.
      let G : StdClasses (D.levelX 0) → WeylIndex (D.X 0) D.columnCount → embValRing :=
        fun x ↦
          partialSumStep w
            (fun c : D.piNPlaces → ZMod d ↦ F (act c (Quotient.mk orbSetoid x).out))
            (coord x)
      let ψ₁ : D.SourceForm :=
        sourceFormOfValues (p := p) (κ := D.columnCount) (c := D.lastEntry 0)
          D.classAut_levelX_zero_eq_bot hρ_mk G
      have hψ₁_int : ψ₁ ∈ D.integralSourceForms := by
        change ψ₁ ∈ (integralFormsAt D.SourceForm 1).comap
          (D.SourceForm.subtype.restrictScalars embValRing)
        rw [← range_sourceFormOfValues (p := p) (κ := D.columnCount) (c := D.lastEntry 0)
          D.classAut_levelX_zero_eq_bot hρ_mk hρ_int]
        exact LinearMap.mem_range_self _ G
      have hF_sum (u : D.piNPlaces) (hu : u ∈ Finset.cons w s hw) (o : Orb)
          (c : D.piNPlaces → ZMod d) :
          ∑ i : ZMod d, F (act (c + Pi.single u i) o.out) = 0 := by
        ext α
        have h_eval := congrFun (congrArg (fun ξ : D.SourceForm ↦ ξ.val.val (ρ (act c o.out)))
          (h_ker u hu)) α
        rw [h_sum_eq] at h_eval
        have h_each (i : ZMod d) :
            (sourceFormOfValues (p := p) (κ := D.columnCount) (c := D.lastEntry 0)
              D.classAut_levelX_zero_eq_bot hρ_mk F).val.val
              (ρ (act (Pi.single u i) (act c o.out))) α =
              (F (act (c + Pi.single u i) o.out) α : ℂ) := by
          rw [act_add, add_comm (Pi.single u i) c, sourceFormOfValues_apply_rep]
        simp only [Finset.sum_apply, Submodule.coe_zero, Pi.zero_apply, h_each] at h_eval
        simp only [Finset.sum_apply, Pi.zero_apply]
        push_cast
        exact h_eval
      have h_one_sub : (1 - D.centralRep (D.scalingGenerator w)) ψ₁ =
          sourceFormOfValues (p := p) (κ := D.columnCount) (c := D.lastEntry 0)
            D.classAut_levelX_zero_eq_bot hρ_mk F := by
        refine levelSpace_ext_doubleCosets hρ_mk fun x ↦ ?_
        rw [LinearMap.sub_apply, one_apply_eq_self]
        change ψ₁.val.val (ρ x) - (D.centralRep (D.scalingGenerator w) ψ₁).val.val (ρ x) = _
        rw [hρ_central ψ₁ w x, sourceFormOfValues_apply_rep, sourceFormOfValues_apply_rep,
          sourceFormOfValues_apply_rep]
        obtain ⟨hq, hc⟩ := hcoord_act (Pi.single w 1) x
        ext α
        have h_step := congrFun (partialSumStep_sub_shift w
          (f := fun c : D.piNPlaces → ZMod d ↦ F (act c (Quotient.mk orbSetoid x).out))
          (hF_sum w (Finset.mem_cons_self w s) (Quotient.mk orbSetoid x)) (coord x)) α
        have h_rhs :
            G x α - G (act (Pi.single w 1) x) α = F x α := by
          dsimp only [G]
          rw [hq, hc, add_comm (Pi.single w 1)]
          simpa [hcoord x] using h_step
        change (G x α : ℂ) - (G (act (Pi.single w 1) x) α : ℂ) = (F x α : ℂ)
        exact_mod_cast h_rhs
      have hψ₁_ker (u : D.piNPlaces) (hu : u ∈ s) :
          (∑ i ∈ Finset.range d, D.centralRep (D.scalingGenerator u) ^ i) ψ₁ = 0 := by
        refine levelSpace_ext_doubleCosets hρ_mk fun x ↦ ?_
        rw [h_sum_eq]
        ext α
        have huw : u ≠ w := fun h_eq ↦ hw (h_eq ▸ hu)
        have h_sum_G := congrFun (partialSumStep_sum_ne huw
          (f := fun c : D.piNPlaces → ZMod d ↦ F (act c (Quotient.mk orbSetoid x).out))
          (hF_sum u (Finset.mem_cons_of_mem hu) (Quotient.mk orbSetoid x)) (coord x)) α
        have h_each (i : ZMod d) :
            ψ₁.val.val (ρ (act (Pi.single u i) x)) α =
              (partialSumStep w
                (fun c ↦ F (act c (Quotient.mk orbSetoid x).out))
                (coord x + Pi.single u i) α : ℂ) := by
          rw [sourceFormOfValues_apply_rep]
          dsimp only [G]
          obtain ⟨hq, hc⟩ := hcoord_act (Pi.single u i) x
          rw [hq, hc, add_comm (Pi.single u i : D.piNPlaces → ZMod d) (coord x)]
        simp only [Finset.sum_apply, ZeroMemClass.coe_zero, Pi.zero_apply, h_each]
        have h_cast :
            ((∑ i : ZMod d, partialSumStep w
              (fun c ↦ F (act c (Quotient.mk orbSetoid x).out))
              (coord x + Pi.single u i) α : embValRing) : ℂ) = 0 := by
          simpa only [Finset.sum_apply, Pi.zero_apply, ZeroMemClass.coe_zero] using
            congrArg Subtype.val h_sum_G
        simpa using h_cast
      obtain ⟨ψ, hψ_int, hψ_eq⟩ := ih ψ₁ hψ₁_int hψ₁_ker
      refine ⟨ψ, hψ_int, ?_⟩
      rw [D.ramifyingOp_cons w hw, mul_apply_eq_comp, hψ_eq, h_one_sub]
  intro φ ⟨hφ_int, hφ_ram⟩
  obtain ⟨ψ, hψ_int, hψ_eq⟩ := h_ind Finset.univ φ hφ_int fun w _ ↦
    (Submodule.mem_iInf _).1 hφ_ram w
  exact ⟨ψ, hψ_int, hψ_eq⟩

/-- **Hecke-ramifying commutativity on the actual source:** every scaled Hecke operator
`hΛ.scaledHeckeOperator l` commutes with every central scaling operator `D.centralRep z` and hence
with `D.ramifyingOp s` (because `scalarFin` is central in `Gf D.E (D.X 0)`). -/
lemma IsMarked.commute_scaledHeckeOperator_ramifyingOp
    {P : Parameters kBase} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) (l : Λ) (s : Finset D.piNPlaces)
    (φ : D.SourceForm) :
    hΛ.scaledHeckeOperator l (D.ramifyingOp s φ) = D.ramifyingOp s (hΛ.scaledHeckeOperator l φ) := by
  have h_comm_central (w : D.piNPlaces) (ψ : D.SourceForm) :
      hΛ.scaledHeckeOperator l (D.centralRep (D.scalingGenerator w) ψ) =
        D.centralRep (D.scalingGenerator w) (hΛ.scaledHeckeOperator l ψ) := by
    apply Subtype.ext
    change (p : ℂ) ^ D.heckeScalingExponent l.1 •
        heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) (hΛ.isSplit l.2) (D.ceilLogLifts p)
          (algFormRep D.columnCount (D.lastEntry 0) (scalarFin (D.X 0) (D.scalingGenerator w))
            ψ.val) =
      algFormRep D.columnCount (D.lastEntry 0) (scalarFin (D.X 0) (D.scalingGenerator w))
        ((p : ℂ) ^ D.heckeScalingExponent l.1 •
          heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) (hΛ.isSplit l.2) (D.ceilLogLifts p)
            ψ.val)
    rw [_root_.map_smul]
    congr 1
    exact (map_heckeSplit (hΛ.isSplit l.2) (D.ceilLogLifts p)
      (algFormRep D.columnCount (D.lastEntry 0) (scalarFin (D.X 0) (D.scalingGenerator w)))
      fun g _ ↦ by
        rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
          (Seesaw.commute_scalarFin g).eq]).symm
  induction s using Finset.cons_induction generalizing φ with
  | empty => simp [D.ramifyingOp_empty]
  | cons w s hw ih =>
    rw [D.ramifyingOp_cons w hw, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
      map_sub, h_comm_central, ih]
    simp

/-- **General selected-cycle colength on the saturated integral ramified source
`M_U = M₀ ∩ U = Δ M₀` (`upper-source-colength.md` §6 eqs. (11)–(12)):**
for any exceptional-cycle contract `hC : ERH.CycleContract D p h F Λ T_op` whose operators `T_op l`
commute with `Δ = D.ramifyingOp Finset.univ`, pushing `hC.isOntoUpToColength_firstReturn` forward along
the integral surjection `Δ : M₀ ↠ M_U` (`integralSourceForms_inf_ramifiedSourceForms_eq_map_ramifyingOp`)
proves that `Y^m M_U + p^{j_p} M_U` itself has colength dividing `p^l` in `M_U` with
`l ≤ ((2 f a / p + 1 / m²) / h) * dim_ℂ D.SourceForm`, at every exceptional prime `p` including `p ∣ D.N - 1`. -/
theorem _root_.ERH.CycleContract.isOntoUpToColength_ramified_firstReturn
    {P : Parameters kBase} {D : Data P} {p h : ℕ} [Fact p.Prime] [PadicPlace p]
    {F : Equiv.Perm D.Φ} {Λ : Finset (FinPlace D.E)}
    {T_op : Λ → Module.End (embValRing (p := p)) D.SourceForm}
    (hC : ERH.CycleContract D p h F Λ T_op)
    (h_comm : ∀ (l : Λ) (φ : D.SourceForm),
      T_op l (D.ramifyingOp Finset.univ φ) = D.ramifyingOp Finset.univ (T_op l φ)) :
    IsOntoUpToColength (p : embValRing (p := p))
      (D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing)
      (D.collisionExponent p)
      ((Λ.attach.toList.map T_op).prod ^ D.m)
      (((2 * D.f * D.a / p + 1 / D.m ^ 2) / h) * finrank ℂ D.SourceForm) := by
  let Δ : Module.End (embValRing (p := p)) D.SourceForm :=
    (D.ramifyingOp Finset.univ).restrictScalars embValRing
  let Y : Module.End (embValRing (p := p)) D.SourceForm :=
    (Λ.attach.toList.map T_op).prod ^ D.m
  have h_comm_list (L : List Λ) (φ : D.SourceForm) :
      (L.map T_op).prod (Δ φ) = Δ ((L.map T_op).prod φ) := by
    induction L generalizing φ with
    | nil => rfl
    | cons l L ih =>
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
      rw [ih]
      exact h_comm l _
  have h_comm_Y (φ : D.SourceForm) : Y (Δ φ) = Δ (Y φ) := by
    dsimp only [Y]
    induction D.m generalizing φ with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, h_comm_list]
      rfl
  obtain ⟨hY_keep, l, hl, hY_col⟩ := hC.isOntoUpToColength_firstReturn
  have h_eq : D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing =
      D.integralSourceForms.map Δ :=
    D.integralSourceForms_inf_ramifiedSourceForms_eq_map_ramifyingOp
  have hY_comp : Y.comp Δ = Δ.comp Y := LinearMap.ext h_comm_Y
  have h_map_Y (M : Submodule (embValRing (p := p)) D.SourceForm) :
      (M.map Δ).map Y = (M.map Y).map Δ := by
    rw [← Submodule.map_comp, ← Submodule.map_comp, hY_comp]
  refine ⟨?_, l, hl, ?_⟩
  · rw [h_eq, h_map_Y]
    exact Submodule.map_mono hY_keep
  · refine hY_col.map Δ (by rw [h_eq]; exact le_sup_left) ?_
    rw [Submodule.map_sup, ← h_map_Y, Submodule.map_pointwise_smul, ← h_eq]

/-- Uniform colength bound on the integral ramified source. -/
theorem _root_.ERH.CycleContract.isOntoUpToColength_ramified
    {P : Parameters kBase} {D : Data P} {p h : ℕ} [Fact p.Prime] [PadicPlace p]
    {F : Equiv.Perm D.Φ} {Λ : Finset (FinPlace D.E)}
    {T_op : Λ → Module.End (embValRing (p := p)) D.SourceForm}
    (hC : ERH.CycleContract D p h F Λ T_op)
    (h_comm : ∀ (l : Λ) (φ : D.SourceForm),
      T_op l (D.ramifyingOp Finset.univ φ) = D.ramifyingOp Finset.univ (T_op l φ)) :
    IsOntoUpToColength (p : embValRing (p := p))
      (D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing)
      (D.collisionExponent p)
      ((Λ.attach.toList.map T_op).prod ^ D.m)
      ((4 * D.f * D.a / p + 1 / D.m) * finrank ℂ D.SourceForm) :=
  ERH.uniformColength_of_firstReturn hC.odd_step (hC.isOntoUpToColength_ramified_firstReturn h_comm)

/-- **Selected-cycle colength directly on the saturated integral ramified source
`M_U = M₀ ∩ U = Δ M₀` (`upper-source-colength.md` §6 eqs. (11)–(12)):**
instantiates `ERH.CycleContract.isOntoUpToColength_ramified_firstReturn` on `ERH.cycleContract_of_isMarked hΛ`
via `IsMarked.commute_scaledHeckeOperator_ramifyingOp`. -/
theorem IsMarked.isOntoUpToColength_ramified_firstReturn
    {P : Parameters kBase} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) :
    IsOntoUpToColength (p : embValRing (p := p))
      (D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing)
      (D.collisionExponent p)
      ((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m)
      (((2 * D.f * D.a / p + 1 / D.m ^ 2) / D.firstReturnStep p) * finrank ℂ D.SourceForm) :=
  (ERH.cycleContract_of_isMarked hΛ).isOntoUpToColength_ramified_firstReturn fun l φ ↦
    hΛ.commute_scaledHeckeOperator_ramifyingOp l Finset.univ φ

/-- Uniform bound used by the marked source-colength ledger. -/
theorem IsMarked.isOntoUpToColength_ramified_four
    {P : Parameters kBase} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) :
    IsOntoUpToColength (p : embValRing (p := p))
      (D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing)
      (D.collisionExponent p)
      ((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m)
      ((4 * D.f * D.a / p + 1 / D.m) * finrank ℂ D.SourceForm) :=
  ERH.uniformColength_of_firstReturn hΛ.isExceptional.odd_firstReturnStep
    hΛ.isOntoUpToColength_ramified_firstReturn

end IntegralTraceKernel

end New.Data
