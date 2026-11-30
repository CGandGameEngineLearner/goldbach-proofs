import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import New.Derivatives.Field.PrimeDecomposition
import New.Reduction.Data.AdmissibleData
import New.Reduction.Data.FixedRayLevelWindow
import New.Reduction.Data.PrincipalCMNorm
import New.Reduction.Zeros.SplitPrimeWindows

/-!
# Admissible data exist at every large x

For every large integer `x`, this file constructs the data `New.Data`. It builds the ranks and the
field, the places, the scales and the primes in turn.

## Main definitions and results

* `New.Parameters.IsAdmissibleData`: admissible data, with explicit values of the ranks and scales
  and any `b`-places and primes that have the required properties.
* `New.eventually_exists_data_of_isAdmissibleData`: at every large `x` such data are the fields
  (`New.Data.HasFields`) of the data `New.Data`.
* `New.eventually_exists_data_subpower`: unconditional `ε`-independent subpower-log admissible data
  existence at every large `x` (`W x = exp (C √(log x log log x))`, zero `h_scale` and zero
  `h_window`), consumed live by `OneSidedBound.eventually_primeRemainderRay_natCast_le → ERH.main`.
* `New.eventually_exists_data`: unconditional power-scale admissible data existence at every large
  `x` (`W x = x ^ (ε / 6)`, zero `h_scale` and zero `h_window`).

## Superseded transitional declarations

The former public parameterized helper `New.eventually_exists_data_of_scale` (which carried
`h_scale` and `h_window`) is strictly superseded by the two unconditional public endpoints
`New.eventually_exists_data_subpower` and `New.eventually_exists_data`: `h_window` is discharged
unconditionally from `h_scale` alone via `New.exists_split_prime_modEq_one_log_mem_explicit`
(`IsLargeScale.mul_two_pow_le` forces `n x ≤ 2 log (W x)` and hence
`C₀ (log (q U) + 1)² ≤ 361 C₀ (log (W x))⁴ ≤ W x` as `W x → ∞`), and `h_scale` is discharged at
both concrete scale endpoints (for an arbitrary free sequence `(n, W)`, `h_scale` is mathematically
necessary since e.g. `W = 0` cannot satisfy `D.logB ∈ [W^6, W^6+1]` and `D.constantBound_le`).

Notions from other files:
* `P : Parameters` fixes `q₀` and the prime `d` with `K = ℚ(√-d)`; at the exponent `s` it gives
  `P.q₁ s = q₀ * towerDeg s`, where `towerDeg s = 3 l₀ 2 ^ s` and `l₀ = 3 ^ (⌊log₃ s⌋ + 4)` is, for
  `s ≥ 1`, the least power of `3` above `27 s`.
* `P.Φ s` is the set of infinite places of the field `E_k = P.E s`, with row `P.placeRow s`,
  cyclotomic coordinate `P.placeCoord s : P.Φ s → (ℤ/q₁)ˣ`, and reduction `P.placeClass` modulo
  a divisor of `q₁`.
* `P.IsSparse s L T`: no places `σ, τ, ρ` in `T` have `τ / σ ≡ ± ℓ ^ i` and `ρ / σ ≡ ± ℓ ^ j` modulo
  the part of `q₁` prime to `ℓ`, for a prime `ℓ ≤ L` and `0 < i < j < l₀`.
* `P.q₂ s = (q₀ d) ^ (s + 6)`; its square, written `q₂²`, is the modulus of the primes to be found.
* `P.logLevelMin s m κ M L` is `log N₋`, where `N₋ = κ̄ ^ m (M rd_E / 2π) ^ (m - 1) b ^ (-15 / 2)`,
  `κ̄` being the geometric mean of the weights `κ`, `rd_E` the root discriminant and `L = log b`.

## Relation to the literature

Known result: Behrend's construction for several equations at once. Source: Shapira, Behrend-type
constructions for sets of linear equations, Acta Arith. 2006 (after Behrend, PNAS 32, 1946); compare
Alon–Shapira, A characterization of easily testable induced subgraphs (2006), Lemma 4.1 (preprint
numbering). Form here: all weights up to a given bound are avoided at once, modulo an
integer, with a fixed number of digits and the explicit count of points on a sphere. This concerns
`exists_three_term_free`.
-/

/-!
## Existence of admissible data at every large integer x

The ranks `m`, `r`, the exponent `s`, the field and the scales `x₁`, `b` come from `x`. The places
of weight `b` are `-g ^ e` with `g = 1 + 3 l₀ q₀` and `e` in a set of Behrend's type. The primes
`p₀`, `p₁` and `N` come from windows for primes in progressions, the element of norm `p₀ p₁` from
a pigeonhole argument in the class group of `K`, and the element of norm `N` from a sum of two
squares. The windows are those of `exists_prime_modEq_one_log_mem`, a consequence of the
Siegel–Walfisz theorem. That lemma needs an upper bound for the start of a window, so the upper
bound for `log N₋` is used as well.
-/

namespace New

open Finset Behrend Real Filter NumberField ClassGroup NeZero

/-- A sphere is strictly convex: if three integer vectors of equal squared length satisfy
`(α + α') v = α u + α' w` with `α, α' > 0`, they are equal. -/
lemma eq_of_add_mul_eq_of_sum_sq_eq {ι : Type*} [Fintype ι] {α α' : ℕ} {u v w : ι → ℕ}
    (hα : 0 < α) (hα' : 0 < α') (h_coord : ∀ l : ι, ((α : ℤ) + α') * v l = α * u l + α' * w l)
    (huv_sq : ∑ l : ι, u l ^ 2 = ∑ l : ι, v l ^ 2)
    (hvw_sq : ∑ l : ι, v l ^ 2 = ∑ l : ι, w l ^ 2) : u = v ∧ v = w := by
  -- the three squared lengths agree, so `α α' ∑ (u l - w l) ^ 2 = 0`
  have h_sq : ∑ l, (α * α' : ℤ) * (u l - w l : ℤ) ^ 2 = 0 := by
    zify at huv_sq hvw_sq
    calc _ = ∑ l, ((α + α') * (α * (u l : ℤ) ^ 2 + α' * (w l : ℤ) ^ 2) -
            ((α + α') * v l) ^ 2) := sum_congr rfl fun l _ ↦ by grind [h_coord l]
      _ = 0 := by
          simp only [mul_pow, sum_sub_distrib, sum_add_distrib, ← mul_sum, huv_sq, ← hvw_sq]
          ring
  obtain rfl : u = w := funext fun l ↦ by
    simpa [hα.ne', hα'.ne', sub_eq_zero] using
      (sum_eq_zero_iff_of_nonneg fun l _ ↦ by positivity).1 h_sq l (mem_univ l)
  have h_eq : u = v := funext fun l ↦ by nlinarith [h_coord l]
  exact ⟨h_eq, h_eq.symm⟩

/-- **Behrend's sets.** If `0 < L` and `(L H) ^ n ≤ o`, there is a set `S` of at least
`H ^ n / (n H ^ 2)` integers in `[0, o)` such that a congruence `(α + α') e₂ ≡ α e₁ + α' e₃`
modulo `o`, with `e₁, e₂, e₃ ∈ S`, `α, α' > 0` and `α + α' ≤ L`, forces `e₁ = e₂ = e₃`. -/
lemma exists_three_term_free {n H L o : ℕ} (hL : 0 < L) (ho : (L * H) ^ n ≤ o) :
    ∃ S : Finset ℕ,
      (∀ e ∈ S, e < o) ∧
      (H ^ n / (n * H ^ 2) : ℝ) ≤ #S ∧
      ∀ e₁ ∈ S, ∀ e₂ ∈ S, ∀ e₃ ∈ S, ∀ α α' : ℕ, 0 < α → 0 < α' → α + α' ≤ L →
        (α + α') * e₂ ≡ α * e₁ + α' * e₃ [MOD o] → e₁ = e₂ ∧ e₂ = e₃ := by
  -- Take the integers whose digits in base `L * H` form a vector on a large sphere in
  -- `{0, …, H - 1} ^ n`. A congruence between three of them is an equation between digit vectors,
  -- which makes one a mean of the other two; on a sphere this forces equality.
  obtain ⟨k, hk⟩ := exists_large_sphere n H
  -- `map (L * H) v` is the number with digits `v` in base `L * H`
  have h_lt (v : Fin n → ℕ) (hv : ∀ l : Fin n, v l < L * H) : map (L * H) v < o :=
    calc ∑ l : Fin n, v l * (L * H) ^ (l : ℕ) < (L * H) ^ n :=
          (finFunctionFinEquiv fun l : Fin n ↦ ⟨v l, hv l⟩).isLt
      _ ≤ o := ho
  have h_sphere {v : Fin n → ℕ} :
      v ∈ sphere n H k ↔ (∀ l : Fin n, v l < H) ∧ ∑ l : Fin n, v l ^ 2 = k := by
    simp [sphere, Behrend.mem_box]
  have h_digit (v : Fin n → ℕ) (hv : v ∈ sphere n H k) (l : Fin n) : v l < L * H :=
    ((h_sphere.1 hv).1 l).trans_le (Nat.le_mul_of_pos_left H hL)
  refine ⟨(sphere n H k).image (map (L * H)), forall_mem_image.2 fun v hv ↦ h_lt v (h_digit v hv),
    by simpa [card_image_of_injOn fun u hu v hv h ↦ map_injOn (h_digit u hu) (h_digit v hv) h] using
      hk, ?_⟩
  simp only [forall_mem_image, h_sphere]
  rintro u ⟨hu, hu_sq⟩ v ⟨hv, hv_sq⟩ w ⟨hw, hw_sq⟩ α α' hα hα' h_sum h_cong
  -- both sides of the congruence have digits below `L * H`, so they are equal digit by digit
  have h_left (l : Fin n) : ((α + α') • v) l < L * H :=
    show (α + α') * v l < L * H by nlinarith [hv l]
  have h_right (l : Fin n) : (α • u + α' • w) l < L * H :=
    show α * u l + α' * w l < L * H by nlinarith [hu l, hw l]
  have h_mean : (α + α') • v = α • u + α' • w := by
    refine map_injOn h_left h_right (Nat.ModEq.eq_of_lt_of_lt ?_ (h_lt _ h_left) (h_lt _ h_right))
    simpa only [map_add, map_nsmul, smul_eq_mul] using h_cong
  exact (eq_of_add_mul_eq_of_sum_sq_eq hα hα' (fun l ↦ mod_cast congrFun h_mean l)
    (hu_sq.trans hv_sq.symm) (hv_sq.trans hw_sq.symm)).imp (congrArg _) (congrArg _)

/-- Pure `ZMod` unit-group form of the order of `g = 1 + 3 l₀ q₀`: if `4 ∣ q₀` and `q₀ ≠ 0`, then
`g = 1 + 3 l₀ q₀` is a unit modulo `q₁ = q₀ * towerDeg s` whose reduction modulo some power
`2 ^ (s + v) ∣ q₁` has order `2 ^ s`. -/
lemma exists_orderOf_unitsMap_eq {q₀ : ℕ} [NeZero q₀] (h_four : 4 ∣ q₀) (s : ℕ) :
    ∃ (v : ℕ) (hv : 2 ^ (s + v) ∣ q₀ * towerDeg s) (g : (ZMod (q₀ * towerDeg s))ˣ),
      (g : ZMod (q₀ * towerDeg s)) = (3 * l₀ s * q₀ + 1 : ℕ) ∧
      orderOf (ZMod.unitsMap hv g) = 2 ^ s := by
  -- Write `q₀ = 2 ^ v u` with `u` odd and `v ≥ 2`; then `g = 1 + 2 ^ v (3 l₀ u)`.
  obtain ⟨v, u, hu, hq₀⟩ : ∃ v u : ℕ, Odd u ∧ q₀ = 2 ^ v * u :=
    Nat.exists_eq_two_pow_mul_odd (ne q₀)
  have h_four' : 2 ^ 2 ∣ 2 ^ v * u := h_four.trans hq₀.dvd
  have h_two_le : 2 ≤ v := (Nat.pow_dvd_pow_iff_le_right one_lt_two).1
    ((hu.coprime_two_left.pow_left 2).dvd_of_dvd_mul_right h_four')
  set a : ℕ := 3 * l₀ s * u with ha
  have ha_odd : Odd a := by simp [ha, l₀, Nat.odd_mul, Nat.odd_pow_iff, hu, Nat.odd_iff.2]
  have h_order : orderOf (1 + 2 ^ v * (a : ℤ) : ZMod (2 ^ (s + v))) = 2 ^ s :=
    ZMod.orderOf_one_add_mul_prime_pow Nat.prime_two v (by omega) a
      (mod_cast ha_odd.not_two_dvd_nat) s
  have h_cop_q₀ : Nat.Coprime (3 * l₀ s * q₀ + 1) q₀ := by simp
  have h_cop_two : Nat.Coprime (3 * l₀ s * q₀ + 1) 2 :=
    h_cop_q₀.coprime_dvd_right (dvd_trans (by norm_num) h_four)
  have h_cop_three : Nat.Coprime (3 * l₀ s * q₀ + 1) 3 := by
    rw [show 3 * l₀ s * q₀ + 1 = 1 + 3 * (l₀ s * q₀) by ring]
    simp
  have h_cop_q₁ : Nat.Coprime (3 * l₀ s * q₀ + 1) (q₀ * towerDeg s) := by
    rw [towerDeg]
    exact h_cop_q₀.mul_right ((h_cop_three.pow_right _).mul_right (h_cop_two.pow_right _))
  let g : (ZMod (q₀ * towerDeg s))ˣ := ZMod.unitOfCoprime _ h_cop_q₁
  refine ⟨v, ⟨a, by grind [towerDeg_eq]⟩, g, ZMod.coe_unitOfCoprime _ h_cop_q₁, ?_⟩
  rw [← orderOf_units, ZMod.unitsMap_val, ZMod.coe_unitOfCoprime,
    ZMod.cast_natCast ⟨a, by grind [towerDeg_eq]⟩, ← h_order, hq₀, ha]
  push_cast
  ring_nf

/-- Pure `ZMod` form: if `u ∈ (ℤ/q₁)ˣ` has reduction `± ℓ ^ i` modulo the part of `q₁` prime to
the prime `ℓ`, then the square of its reduction modulo any divisor `q ∣ q₁` prime to `ℓ` is
`ℓ ^ (2 i)`. -/
lemma unitsMap_sq_eq {q₁ ℓ i q : ℕ} (hℓ : ℓ.Prime)
    {u : (ZMod q₁)ˣ} {ε : ℤˣ}
    (hu : (ZMod.unitsMap (Nat.ordCompl_dvd q₁ ℓ) u).val = (ε : ℤ) * ℓ ^ i)
    (hq : q ∣ q₁) (h_coprime : ℓ.Coprime q) :
    (ZMod.unitsMap hq u).val ^ 2 = (ℓ : ZMod q) ^ (2 * i) := by
  have h_dvd : q ∣ ordCompl[ℓ] q₁ :=
    Nat.dvd_ordCompl_of_dvd_not_dvd hq (hℓ.coprime_iff_not_dvd.1 h_coprime)
  have h_val : (ZMod.unitsMap hq u).val =
      ZMod.castHom h_dvd (ZMod q) (ZMod.unitsMap (Nat.ordCompl_dvd q₁ ℓ) u).val := by
    rw [← ZMod.unitsMap_comp h_dvd (Nat.ordCompl_dvd q₁ ℓ)]
    simp [ZMod.unitsMap_def]
  rw [h_val, hu, map_mul, map_pow, map_intCast, map_natCast, mul_pow, ← Int.cast_pow,
    Int.isUnit_sq ε.isUnit, Int.cast_one, one_mul, ← pow_mul']

/-- The infinite place of `P.E s` in `row(ς₀)` with cyclotomic coordinate `g = 1 + 3 l₀ q₀` has
order `2 ^ s` modulo some power `2 ^ (s + v)` that divides `q₁ = P.q₁ s`. -/
lemma Parameters.exists_orderOf_placeClass_eq {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : Parameters k) (s : ℕ) :
    ∃ (v : ℕ) (hv : 2 ^ (s + v) ∣ P.q₁ s) (p : P.Φ s),
      P.placeRow s p = P.basePlace ∧
      (P.placeCoord s p : ZMod (P.q₁ s)) = (3 * l₀ s * P.q₀ + 1 : ℕ) ∧
      orderOf (P.placeClass hv p) = 2 ^ s := by
  obtain ⟨v, hv, g, hg_val, hg_ord⟩ :=
    exists_orderOf_unitsMap_eq ((by norm_num : 4 ∣ 18480).trans P.dvd_18480) s
  have hg_q₀ : ZMod.unitsMap (P.q₀.dvd_mul_right (towerDeg s)) g = 1 := by
    apply Units.ext
    rw [ZMod.unitsMap_val, hg_val, ZMod.cast_natCast (P.q₀.dvd_mul_right (towerDeg s)),
      Nat.cast_succ, (ZMod.natCast_eq_zero_iff _ P.q₀).2 (dvd_mul_left P.q₀ (3 * l₀ s)),
      zero_add, Units.val_one]
  let p : P.Φ s := (⟨g, P.mem_galSubgroup_of_modEq_one s hg_q₀⟩ : P.galSubgroup s) • P.basePlaceE s
  refine ⟨v, hv, p, ?_, ?_, ?_⟩
  · simp [p, Parameters.placeRow_basePlaceE]
  · simp [p, hg_val]
  · simpa only [p, Parameters.placeClass, Parameters.placeCoord_smul, Parameters.placeCoord_basePlaceE,
      mul_one] using hg_ord

/-- Let `y` be a place whose class modulo the part of `q₁` prime to the prime `ℓ` is `± ℓ ^ i`.
Then the square of its class modulo every divisor of `q₁` prime to `ℓ` is `ℓ ^ (2 i)`. -/
lemma Parameters.placeClass_sq_eq {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) {s ℓ i q : ℕ} (hℓ : ℓ.Prime) {y : P.Φ s} {ε : ℤˣ}
    (hy : (P.placeClass (Nat.ordCompl_dvd (P.q₁ s) ℓ) y).val = (ε : ℤ) * ℓ ^ i) (hq : q ∣ P.q₁ s)
    (h_coprime : ℓ.Coprime q) : (P.placeClass hq y).val ^ 2 = (ℓ : ZMod q) ^ (2 * i) :=
  have : NeZero q := ⟨ne_zero_of_dvd_ne_zero (ne (P.q₁ s)) hq⟩
  unitsMap_sq_eq hℓ hy hq h_coprime

private lemma mem_galSubgroup_of_unitsMap_eq_neg_one {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : Parameters k) (s : ℕ) {u : (ZMod (P.q₁ s))ˣ}
    (hu : ZMod.unitsMap (P.q₀.dvd_mul_right (towerDeg s)) u = -1) :
    u ∈ P.galSubgroup s := by
  have h_neg : ZMod.unitsMap (P.q₀.dvd_mul_right (towerDeg s)) (-u) = 1 := by
    rw [show -u = (-1) * u by simp, map_mul, hu]
    apply Units.ext
    simp [ZMod.unitsMap_val]
  simpa using (P.galSubgroup s).mul_mem (P.neg_one_mem_galSubgroup s)
    (P.mem_galSubgroup_of_modEq_one s h_neg)

/-- A prime `p ≡ 1 [MOD P.q₂ s ^ 2]` that splits completely in the fixed Galois closure
`galoisClosureC P.F` splits completely in `P.E s` for every `s`. -/
lemma Parameters.splitsCompletely_E_of_modEq_one {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : Parameters k) {s p : ℕ} (hp : p.Prime)
    (h_mod : p ≡ 1 [MOD P.q₂ s ^ 2]) (h_gal : SplitsCompletely (galoisClosureC P.F) p) :
    SplitsCompletely (P.E s) p := by
  have h_mod_q₁d : p ≡ 1 [MOD P.q₁ s * P.d] :=
    h_mod.of_dvd (P.q₁_mul_d_dvd_q₂.pow two_ne_zero)
  have h_mod_q₁ : p ≡ 1 [MOD P.q₁ s] := h_mod_q₁d.of_dvd (dvd_mul_right _ _)
  have h_F : SplitsCompletely P.F p := by
    have hle : P.F ≤ galoisClosureC P.F := fun x hx ↦
      mem_galoisClosureC P.F P.F.val.toRingHom ⟨x, hx⟩
    exact h_gal.of_algHom hp (IntermediateField.inclusion hle)
  exact h_F.of_isCyclotomicExtension hp h_mod_q₁

/-- In a commutative group, `(g ^ e₂ / g ^ e₁) ^ (a + b) = (g ^ e₃ / g ^ e₁) ^ b` forces
`(a + b) e₂ ≡ a e₁ + b e₃` modulo the order of `g`. -/
lemma modEq_orderOf_of_div_pow_eq {G : Type*} [CommGroup G] {g : G} {e₁ e₂ e₃ a b : ℕ}
    (h_eq : (g ^ e₂ / g ^ e₁) ^ (a + b) = (g ^ e₃ / g ^ e₁) ^ b) :
    (a + b) * e₂ ≡ a * e₁ + b * e₃ [MOD orderOf g] := by
  refine Nat.ModEq.add_right_cancel' (e₁ * b) (pow_eq_pow_iff_modEq.1 ?_)
  rw [div_pow, div_pow, div_eq_div_iff_mul_eq_mul] at h_eq
  calc g ^ ((a + b) * e₂ + e₁ * b) = g ^ (e₃ * b + e₁ * (a + b)) := by
        simpa only [← pow_mul, ← pow_add, mul_comm e₂] using h_eq
    _ = g ^ (a * e₁ + b * e₃ + e₁ * b) := by ring_nf

/-- Pure `(ℤ/q₁)ˣ` Behrend sparse set, independent of the base field `k` and of any group structure
on infinite places: if `4 ∣ q₀` (`q₀ ≠ 0`), `(2 l₀ H) ^ n ≤ 2 ^ s` and `2 l₀ (L + 1) < 2 ^ s`,
there is a set `U ⊆ (ℤ/q₁)ˣ` (`q₁ = q₀ * towerDeg s`) of at least `H ^ n / (n H ^ 2)` units
congruent to `-1` modulo `q₀` that has no `σ, τ, ρ ∈ U` with `τ / σ ≡ ± ℓ ^ i` and
`ρ / σ ≡ ± ℓ ^ j` (`0 < i < j < l₀`) modulo `ordCompl[ℓ] q₁` for any prime `ℓ ≤ L`. -/
lemma exists_large_sparse_units {q₀ : ℕ} [NeZero q₀] (h_four : 4 ∣ q₀) {s n H L : ℕ}
    (h_room : (2 * l₀ s * H) ^ n ≤ 2 ^ s) (hL : 2 * l₀ s * (L + 1) < 2 ^ s) :
    ∃ U : Finset (ZMod (q₀ * towerDeg s))ˣ,
      (∀ u ∈ U, ZMod.unitsMap (q₀.dvd_mul_right (towerDeg s)) u = -1) ∧
      (H ^ n / (n * H ^ 2) : ℝ) ≤ #U ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ L → ∀ i j : ℕ, 0 < i → i < j → j < l₀ s →
        let φ : (ZMod (q₀ * towerDeg s))ˣ →*
            (ZMod (ordCompl[ℓ] (q₀ * towerDeg s)))ˣ :=
          ZMod.unitsMap (Nat.ordCompl_dvd (q₀ * towerDeg s) ℓ)
        ¬∃ σ ∈ U, ∃ τ ∈ U, ∃ ρ ∈ U, ∃ ε ε' : ℤˣ,
          (φ (τ / σ)).val = (ε : ℤ) * ℓ ^ i ∧ (φ (ρ / σ)).val = (ε' : ℤ) * ℓ ^ j := by
  -- Take the units `-g ^ e`, with `g = 1 + 3 l₀ q₀` and `e` in Behrend's set to base `2 l₀ H`.
  obtain ⟨v, hv, g, hg_val, h_order_g⟩ := exists_orderOf_unitsMap_eq h_four s
  let ψ : (ZMod (q₀ * towerDeg s))ˣ →* (ZMod (2 ^ (s + v)))ˣ := ZMod.unitsMap hv
  obtain ⟨S, h_lt, h_card, h_free⟩ := exists_three_term_free (o := orderOf (ψ g))
    (by linarith [mul_lt_l₀ s]) (h_room.trans h_order_g.ge)
  let unitOf (e : ℕ) : (ZMod (q₀ * towerDeg s))ˣ := (-1) * g ^ e
  have h_inj : Set.InjOn unitOf S := fun e he e' he' h ↦
    pow_injOn_Iio_orderOf (x := ψ g) (h_lt e he) (h_lt e' he')
      (by simpa only [map_pow] using congrArg ψ (mul_left_cancel h))
  have h_class {q : ℕ} [NeZero q] (hq : q ∣ q₀ * towerDeg s) (hq' : q ∣ 3 * l₀ s * q₀) (e : ℕ) :
      ZMod.unitsMap hq (unitOf e) = -1 := by
    rw [Units.ext_iff, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
    have hg_map : ((ZMod.unitsMap hq g : (ZMod q)ˣ) : ZMod q) = 1 := by
      rw [ZMod.unitsMap_val, hg_val, ZMod.cast_natCast hq, Nat.cast_succ,
        (ZMod.natCast_eq_zero_iff _ q).2 hq', zero_add]
    have hneg_map : ((ZMod.unitsMap hq (-1) : (ZMod q)ˣ) : ZMod q) = -1 := by
      rw [ZMod.unitsMap_val, Units.val_neg, Units.val_one,
        show (-1 : ZMod (q₀ * towerDeg s)) = ((-1 : ℤ) : ZMod (q₀ * towerDeg s)) by simp,
        ZMod.cast_intCast hq]
      simp
    simp [hg_map, hneg_map]
  have h_two_pow : 2 ^ (s + 1) ∣ q₀ * towerDeg s :=
    (dvd_of_eq (pow_succ' 2 s)).trans
      (mul_dvd_mul (dvd_trans (by norm_num) h_four) (dvd_mul_left _ _))
  refine ⟨S.image unitOf, forall_mem_image.2 fun e _ ↦ h_class _ (dvd_mul_left q₀ (3 * l₀ s)) e,
    by rwa [card_image_of_injOn h_inj], ?_⟩
  rintro ℓ hℓ hℓL i j hi hij hj φ ⟨σ, hσ, τ, hτ, ρ, hρ, ε, ε', h_ratio_i, h_ratio_j⟩
  obtain ⟨e₁, he₁, rfl⟩ := mem_image.1 hσ
  obtain ⟨e₂, he₂, rfl⟩ := mem_image.1 hτ
  obtain ⟨e₃, he₃, rfl⟩ := mem_image.1 hρ
  obtain rfl | h_odd := hℓ.eq_two_or_odd'
  · -- `ℓ = 2`: modulo `3 l₀ = 3 ^ c` the ratio is `1`, so `4 ^ i ≡ 1`; but `4` has order `l₀ > i`
    set c : ℕ := Nat.log 3 s + 5
    have h_dvd : 3 ^ c ∣ q₀ * towerDeg s := Dvd.dvd.mul_left (dvd_mul_right ..) q₀
    have h_dvd' : 3 ^ c ∣ 3 * l₀ s * q₀ := ⟨q₀, by rw [l₀, ← pow_succ']⟩
    have h_four' : (1 + 3 : ZMod (3 ^ c)) ^ i = 1 := by
      have h_sq := unitsMap_sq_eq hℓ h_ratio_i h_dvd (.pow_right c (by norm_num))
      norm_num [map_div, h_class h_dvd h_dvd', pow_mul] at h_sq ⊢
      exact h_sq.symm
    have h_order : orderOf (1 + 3 : ZMod (3 ^ c)) = l₀ s :=
      ZMod.orderOf_one_add_prime Nat.prime_three (by norm_num) _
    linarith [orderOf_le_of_pow_eq_one hi h_four']
  · -- `ℓ` odd: modulo `2 ^ (s + v)`, the `2 j`-th power of the first ratio and the `2 i`-th
    -- power of the second are both `ℓ ^ (2 i j)`
    have h_coprime_two (k : ℕ) : ℓ.Coprime (2 ^ k) := .pow_right _ (by simpa using h_odd)
    have h_sq_i : (ψ (unitOf e₂ / unitOf e₁)).val ^ 2 = (ℓ : ZMod (2 ^ (s + v))) ^ (2 * i) :=
      unitsMap_sq_eq hℓ h_ratio_i hv (h_coprime_two _)
    have h_sq_j : (ψ (unitOf e₃ / unitOf e₁)).val ^ 2 = (ℓ : ZMod (2 ^ (s + v))) ^ (2 * j) :=
      unitsMap_sq_eq hℓ h_ratio_j hv (h_coprime_two _)
    have h_rel : ψ (unitOf e₂ / unitOf e₁) ^ (2 * j) = ψ (unitOf e₃ / unitOf e₁) ^ (2 * i) := by
      simp only [Units.ext_iff, Units.val_pow_eq_pow_val, pow_mul _ 2, h_sq_i, h_sq_j]
      ring
    -- compare exponents of `g`: `2 j e₂ ≡ 2 (j - i) e₁ + 2 i e₃`
    obtain ⟨a, ha, rfl⟩ : ∃ a > 0, a + i = j := ⟨j - i, by omega, by omega⟩
    have h_cong : (2 * a + 2 * i) * e₂ ≡ 2 * a * e₁ + 2 * i * e₃ [MOD orderOf (ψ g)] := by
      have h_ψ (e : ℕ) : ψ (unitOf e / unitOf e₁) = ψ g ^ e / ψ g ^ e₁ := by
        simp only [unitOf, mul_div_mul_left_eq_div, map_div, map_pow]
      exact modEq_orderOf_of_div_pow_eq (by rwa [← h_ψ e₂, ← h_ψ e₃, ← mul_add])
    obtain ⟨rfl, -⟩ : e₁ = e₂ ∧ e₂ = e₃ :=
      h_free e₁ he₁ e₂ he₂ e₃ he₃ (2 * a) (2 * i) (by omega) (by omega) (by omega) h_cong
    -- so `2 ^ (s + 1) ∣ ℓ ^ (2 i) - 1`, and the order of `ℓ` is too large for that
    have h_pow : (ℓ : ZMod (2 ^ (s + 1))) ^ (2 * i) = 1 := by
      simpa using (unitsMap_sq_eq hℓ h_ratio_i h_two_pow (h_coprime_two _)).symm
    have h_order : 2 ^ s ≤ (ℓ + 1) * (2 * i) :=
      two_pow_le_of_pow_eq_one (q := ℓ) hℓ.one_lt (by omega) (by simpa using h_pow)
    have h_small : (ℓ + 1) * (2 * i) ≤ (L + 1) * (2 * l₀ s) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [h_order, h_small, hL]

/-- If `(2 l₀ H) ^ n ≤ 2 ^ s` and `2 l₀ (L + 1) < 2 ^ s`, there is a set of at least
`H ^ n / (n H ^ 2)` places in `row(ς₀)` of class `-1` modulo `q₀` that is sparse for the primes
`ℓ ≤ L`: it has no places `σ, τ, ρ` with `c(τ) / c(σ) ≡ ± ℓ ^ i` and `c(ρ) / c(σ) ≡ ± ℓ ^ j`,
`0 < i < j < l₀`, modulo the part of `q₁` prime to `ℓ`. -/
lemma Parameters.exists_large_isSparse {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) {s n H L : ℕ}
    (h_room : (2 * l₀ s * H) ^ n ≤ 2 ^ s) (hL : 2 * l₀ s * (L + 1) < 2 ^ s) :
    ∃ T : Finset (P.Φ s),
      (∀ σ ∈ T, P.placeRow s σ = P.basePlace) ∧
      (∀ σ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ = -1) ∧
      (H ^ n / (n * H ^ 2) : ℝ) ≤ #T ∧
      P.IsSparse s L T := by
  classical
  obtain ⟨U, hU_class, hU_card, hU_sparse⟩ :=
    exists_large_sparse_units ((by norm_num : 4 ∣ 18480).trans P.dvd_18480) h_room hL
  let emb (u : (ZMod (P.q₁ s))ˣ) : P.Φ s :=
    if h : u ∈ P.galSubgroup s then (⟨u, h⟩ : P.galSubgroup s) • P.basePlaceE s else P.basePlaceE s
  have h_mem (u : (ZMod (P.q₁ s))ˣ) (hu : u ∈ U) : u ∈ P.galSubgroup s :=
    mem_galSubgroup_of_unitsMap_eq_neg_one P s (hU_class u hu)
  have h_row (u : (ZMod (P.q₁ s))ˣ) (hu : u ∈ U) : P.placeRow s (emb u) = P.basePlace := by
    simp [emb, h_mem u hu, Parameters.placeRow_basePlaceE]
  have h_coord (u : (ZMod (P.q₁ s))ˣ) (hu : u ∈ U) : P.placeCoord s (emb u) = u := by
    simp [emb, h_mem u hu]
  have h_inj : Set.InjOn emb U := fun u₁ hu₁ u₂ hu₂ h ↦ by
    have := congrArg (P.placeCoord s) h
    rwa [h_coord u₁ hu₁, h_coord u₂ hu₂] at this
  refine ⟨U.image emb, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hσ
    exact h_row u hu
  · intro σ hσ
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hσ
    simpa [Parameters.placeClass, h_coord u hu] using hU_class u hu
  · rwa [card_image_of_injOn h_inj]
  · rintro ℓ hℓ hℓL i j hi hij hj φ ⟨σ, hσ, τ, hτ, ρ, hρ, ε, ε', h_i, h_j⟩
    obtain ⟨u₁, hu₁, rfl⟩ := mem_image.1 hσ
    obtain ⟨u₂, hu₂, rfl⟩ := mem_image.1 hτ
    obtain ⟨u₃, hu₃, rfl⟩ := mem_image.1 hρ
    exact hU_sparse ℓ hℓ hℓL i j hi hij hj
      ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, ε, ε',
        by simpa [φ, h_coord u₁ hu₁, h_coord u₂ hu₂] using h_i,
        by simpa [φ, h_coord u₁ hu₁, h_coord u₃ hu₃] using h_j⟩

/-- Pure `(ℤ/q₁)ˣ` version of `Parameters.exists_isSparse`, independent of the base field `k` and of
any group structure on infinite places. -/
lemma exists_sparse_units {q₀ : ℕ} [NeZero q₀] (h_four : 4 ∣ q₀) {s n L : ℕ} {W : ℝ}
    (hn : 0 < n) (hW : 1 ≤ W) (h_lower : W ≤ 2 ^ s) (h_upper : 2 ^ s ≤ W ^ n)
    (h_room : (2 * l₀ s) ^ n ≤ W) (h_count : 3 * l₀ s * n * 2 ^ n ≤ W ^ 3)
    (hL : 2 * l₀ s * (L + 1) < 2 ^ s) :
    ∃ U : Finset (ZMod (q₀ * towerDeg s))ˣ,
      (∀ u ∈ U, ZMod.unitsMap (q₀.dvd_mul_right (towerDeg s)) u = -1) ∧
      towerDeg s ≤ #U * W ^ 6 ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ L → ∀ i j : ℕ, 0 < i → i < j → j < l₀ s →
        let φ : (ZMod (q₀ * towerDeg s))ˣ →*
            (ZMod (ordCompl[ℓ] (q₀ * towerDeg s)))ˣ :=
          ZMod.unitsMap (Nat.ordCompl_dvd (q₀ * towerDeg s) ℓ)
        ¬∃ σ ∈ U, ∃ τ ∈ U, ∃ ρ ∈ U, ∃ ε ε' : ℤˣ,
          (φ (τ / σ)).val = (ε : ℤ) * ℓ ^ i ∧ (φ (ρ / σ)).val = (ε' : ℤ) * ℓ ^ j := by
  have hW_pos : 0 < W := one_pos.trans_le hW
  -- the side `H = 2 ^ k` of Behrend's cube has `H ^ n ≤ 2 ^ s / W < (2 H) ^ n`, so `H ≤ W`
  obtain ⟨k, hk_lower, hk_upper⟩ :
      ∃ k : ℕ, (2 ^ n) ^ k ≤ 2 ^ s / W ∧ 2 ^ s / W < (2 ^ n) ^ (k + 1) :=
    exists_nat_pow_near ((one_le_div hW_pos).2 h_lower) (one_lt_pow₀ one_lt_two hn.ne')
  rw [pow_right_comm, le_div_iff₀ hW_pos] at hk_lower
  rw [pow_right_comm, div_lt_iff₀ hW_pos, pow_succ', mul_pow] at hk_upper
  have hH : 2 ^ k ≤ W :=
    le_of_pow_le_pow_left₀ hn.ne' hW_pos.le (by grw [← h_upper, ← hk_lower, ← hW, mul_one])
  have h_fit : (2 * l₀ s * 2 ^ k) ^ n ≤ 2 ^ s := by
    rify
    grw [mul_pow _ (2 ^ k), h_room, ← hk_lower, mul_comm]
  obtain ⟨U, h_class, h_card, h_sparse⟩ := exists_large_sparse_units h_four h_fit hL
  refine ⟨U, h_class, ?_, h_sparse⟩
  push_cast at h_card
  calc (towerDeg s : ℝ) = 3 * l₀ s * 2 ^ s := by simp [towerDeg_eq]
    _ ≤ 3 * l₀ s * (2 ^ n * (2 ^ k) ^ n * W) := by grw [hk_upper]
    _ = (2 ^ k) ^ n / (n * (2 ^ k) ^ 2) * (3 * l₀ s * n * 2 ^ n * W * (2 ^ k) ^ 2) := by field
    _ ≤ #U * (W ^ 3 * W * W ^ 2) := by gcongr
    _ = #U * W ^ 6 := by ring

/-- **A large sparse set of places.** Let `0 < n`, `1 ≤ W ≤ 2 ^ s ≤ W ^ n`, `(2 l₀) ^ n ≤ W`,
`3 l₀ n 2 ^ n ≤ W ^ 3` and `2 l₀ (L + 1) < 2 ^ s`. There is a set of at least `towerDeg s / W ^ 6`
places in `row(ς₀)` of class `-1` modulo `q₀` that is sparse for the primes `ℓ ≤ L`
(`Parameters.IsSparse`). -/
lemma Parameters.exists_isSparse {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) {s n L : ℕ} {W : ℝ} (hn : 0 < n) (hW : 1 ≤ W)
    (h_lower : W ≤ 2 ^ s) (h_upper : 2 ^ s ≤ W ^ n) (h_room : (2 * l₀ s) ^ n ≤ W)
    (h_count : 3 * l₀ s * n * 2 ^ n ≤ W ^ 3) (hL : 2 * l₀ s * (L + 1) < 2 ^ s) :
    ∃ T : Finset (P.Φ s),
      (∀ σ ∈ T, P.placeRow s σ = P.basePlace) ∧
      (∀ σ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ = -1) ∧
      towerDeg s ≤ #T * W ^ 6 ∧
      P.IsSparse s L T := by
  classical
  obtain ⟨U, hU_class, hU_card, hU_sparse⟩ :=
    exists_sparse_units ((by norm_num : 4 ∣ 18480).trans P.dvd_18480) hn hW h_lower h_upper h_room
      h_count hL
  let emb (u : (ZMod (P.q₁ s))ˣ) : P.Φ s :=
    if h : u ∈ P.galSubgroup s then (⟨u, h⟩ : P.galSubgroup s) • P.basePlaceE s else P.basePlaceE s
  have h_mem (u : (ZMod (P.q₁ s))ˣ) (hu : u ∈ U) : u ∈ P.galSubgroup s :=
    mem_galSubgroup_of_unitsMap_eq_neg_one P s (hU_class u hu)
  have h_row (u : (ZMod (P.q₁ s))ˣ) (hu : u ∈ U) : P.placeRow s (emb u) = P.basePlace := by
    simp [emb, h_mem u hu, Parameters.placeRow_basePlaceE]
  have h_coord (u : (ZMod (P.q₁ s))ˣ) (hu : u ∈ U) : P.placeCoord s (emb u) = u := by
    simp [emb, h_mem u hu]
  have h_inj : Set.InjOn emb U := fun u₁ hu₁ u₂ hu₂ h ↦ by
    have := congrArg (P.placeCoord s) h
    rwa [h_coord u₁ hu₁, h_coord u₂ hu₂] at this
  refine ⟨U.image emb, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hσ
    exact h_row u hu
  · intro σ hσ
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hσ
    simpa [Parameters.placeClass, h_coord u hu] using hU_class u hu
  · rwa [card_image_of_injOn h_inj]
  · rintro ℓ hℓ hℓL i j hi hij hj φ ⟨σ, hσ, τ, hτ, ρ, hρ, ε, ε', h_i, h_j⟩
    obtain ⟨u₁, hu₁, rfl⟩ := mem_image.1 hσ
    obtain ⟨u₂, hu₂, rfl⟩ := mem_image.1 hτ
    obtain ⟨u₃, hu₃, rfl⟩ := mem_image.1 hρ
    exact hU_sparse ℓ hℓ hℓL i j hi hij hj
      ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, ε, ε',
        by simpa [φ, h_coord u₁ hu₁, h_coord u₂ hu₂] using h_i,
        by simpa [φ, h_coord u₁ hu₁, h_coord u₃ hu₃] using h_j⟩

/-- Pigeonhole in the class group: given `h + 1` pairs `(I i, J i)` of finite places with
`I i * J i` principal, `h` the class number, there are `i ≠ j` with `I i * J j` principal. -/
lemma exists_ne_isPrincipal_mul {K : Type*} [Field K] [NumberField K]
    {I J : Fin (classNumber K + 1) → FinPlace K}
    (h_principal : ∀ i : Fin (classNumber K + 1), ((I i).asIdeal * (J i).asIdeal).IsPrincipal) :
    ∃ i j : Fin (classNumber K + 1), i ≠ j ∧ ((I i).asIdeal * (J j).asIdeal).IsPrincipal := by
  -- two of the `I i` have the same class, and the class of `J j` is the inverse of that of `I j`
  let c (v : FinPlace K) : ClassGroup (𝓞 K) :=
    mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  have h_iff (v w : FinPlace K) : (v.asIdeal * w.asIdeal).IsPrincipal ↔ c v * c w = 1 := by
    simp only [c, ← map_mul, MulMemClass.mk_mul_mk, mk0_eq_one_iff]
  obtain ⟨i, j, hij, h_same : c (I i) = c (I j)⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (c ∘ I) (by simp [← classNumber.eq_1])
  exact ⟨i, j, hij, by simpa only [h_iff, h_same] using h_principal j⟩

/-- The conditions on each of the two primes `p₀`, `p₁` of admissible data, whose product
`M = p₀ p₁` is called the principal level: `p` is a prime `≡ 1` modulo `q₂² = P.q₂ s ^ 2` that
splits completely in `P.E s` and lies in `[b ^ 10, b ^ 11]`, where `b = exp L`. -/
structure Parameters.IsPrincipalLevelPrime {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (L : ℝ) (p : ℕ) : Prop where
  /-- `p` is prime. -/
  prime : p.Prime
  /-- `p ≡ 1` modulo `q₂²`. -/
  modEq_one : p ≡ 1 [MOD P.q₂ s ^ 2]
  /-- `p` splits completely in `P.E s`. -/
  splitsCompletely : SplitsCompletely (P.E s) p
  /-- `p` lies in `[b ^ 10, b ^ 11]`. -/
  mem_Icc : (p : ℝ) ∈ Set.Icc (exp L ^ 10) (exp L ^ 11)

/-- The product `M = p₀ p₁` of the two primes of the principal level lies in `[b ^ 20, b ^ 22]`,
where `b = exp L`. -/
lemma Parameters.IsPrincipalLevelPrime.mul_mem_Icc {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] {P : Parameters k} {s p₀ p₁ : ℕ} {L : ℝ}
    (hp₀ : P.IsPrincipalLevelPrime s L p₀) (hp₁ : P.IsPrincipalLevelPrime s L p₁) :
    ((p₀ * p₁ : ℕ) : ℝ) ∈ Set.Icc (exp L ^ 20) (exp L ^ 22) :=
  ⟨by grw [Nat.cast_mul, ← hp₀.mem_Icc.1, ← hp₁.mem_Icc.1, ← pow_add],
    by grw [Nat.cast_mul, hp₀.mem_Icc.2, hp₁.mem_Icc.2, ← pow_add]⟩

/-- Pigeonhole bound for producing a prime pair `p₀ ≠ p₁` and `α : 𝓞 F` with `α * star α = p₀ * p₁`
in any CM number field `F` (`erh-32` C3 / `ExactNormPigeonhole`):
`classNumber F * (Nat.card (torsion F) * 2 ^ rank F + 1)`. -/
noncomputable def cmPairCount (F : Type) [Field F] [NumberField F] : ℕ :=
  classNumber F * (Nat.card (NumberField.Units.torsion F) * 2 ^ NumberField.Units.rank F + 1)

/-- Among more than `#torsion · 2 ^ rank` units of a number field `K`, two differ by a square
(Dirichlet's unit theorem; `erh-32` C3). -/
private lemma exists_units_eq_mul_sq (K : Type) [Field K] [NumberField K] {ι : Type}
    (s : Finset ι) (u : ι → (𝓞 K)ˣ)
    (hs : Nat.card (NumberField.Units.torsion K) * 2 ^ NumberField.Units.rank K < #s) :
    ∃ j ∈ s, ∃ l ∈ s, j ≠ l ∧ ∃ w : (𝓞 K)ˣ, u j = u l * w ^ 2 := by
  classical
  have : Fintype (NumberField.Units.torsion K) := Fintype.ofFinite _
  have hcard : Fintype.card (NumberField.Units.torsion K × (Fin (NumberField.Units.rank K) → ZMod 2)) =
      Nat.card (NumberField.Units.torsion K) * 2 ^ NumberField.Units.rank K := by
    rw [Fintype.card_prod, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      ZMod.card 2]
  choose f hf using fun x : (𝓞 K)ˣ ↦ (NumberField.Units.exist_unique_eq_mul_prod K x).exists
  let F : (𝓞 K)ˣ → NumberField.Units.torsion K × (Fin (NumberField.Units.rank K) → ZMod 2) :=
    fun x ↦ ((f x).1, fun i ↦ (((f x).2 i : ℤ) : ZMod 2))
  obtain ⟨j, hj, l, hl, hjl, hF⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := s) (t := Finset.univ) (f := fun a ↦ F (u a)) (by rwa [Finset.card_univ, hcard])
    (fun a _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
  refine ⟨j, hj, l, hl, hjl, ?_⟩
  have h1 : (f (u j)).1 = (f (u l)).1 :=
    congrArg (fun z : NumberField.Units.torsion K × (Fin (NumberField.Units.rank K) → ZMod 2) ↦ z.1) hF
  have h3 : ∀ i, ∃ c : ℤ, (f (u j)).2 i = (f (u l)).2 i + 2 * c := fun i ↦ by
    have h2 : (((f (u j)).2 i : ℤ) : ZMod 2) = (((f (u l)).2 i : ℤ) : ZMod 2) :=
      congrFun (congrArg Prod.snd hF) i
    obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp h2
    refine ⟨-d, ?_⟩
    push_cast at hd
    linarith
  choose c hc using h3
  refine ⟨∏ i, NumberField.Units.fundSystem K i ^ c i, ?_⟩
  rw [hf (u j), hf (u l), h1, ← Finset.prod_pow, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hc i, zpow_add, ← zpow_natCast (NumberField.Units.fundSystem K i ^ c i) 2, ← zpow_mul,
    mul_comm (c i)]
  rfl

/-- **Exact-norm pigeonhole in any CM field (`erh-32` C3):** given more than `cmPairCount F`
ideals `I i` of `𝓞 F` with `I i * conj(I i) = (p i)` (`p i ≠ 0`), there exist `i ≠ j` and
`π : 𝓞 F` such that `I i * conj(I j) = (π)` and `π * star π = p i * p j` **exactly** (not merely
up to a unit of `F⁺`). -/
lemma exists_mul_star_eq_of_card_lt (F : Type) [Field F] [NumberField F] [IsCMField F]
    {ι : Type} [Fintype ι] (I : ι → Ideal (𝓞 F)) (p : ι → ℕ) (hp : ∀ i, p i ≠ 0)
    (hI : ∀ i, I i * (I i).map (starRingEnd (𝓞 F)) = Ideal.span {(p i : 𝓞 F)})
    (hcard : cmPairCount F < Fintype.card ι) :
    ∃ i j : ι, i ≠ j ∧ ∃ ϖ : 𝓞 F,
      I i * (I j).map (starRingEnd (𝓞 F)) = Ideal.span {ϖ} ∧
      ϖ * star ϖ = (p i : 𝓞 F) * (p j : 𝓞 F) := by
  classical
  let conjIdeal (J : Ideal (𝓞 F)) : Ideal (𝓞 F) := J.map (starRingEnd (𝓞 F))
  have conjIdeal_mul (J₁ J₂ : Ideal (𝓞 F)) :
      conjIdeal (J₁ * J₂) = conjIdeal J₁ * conjIdeal J₂ := Ideal.map_mul _ _ _
  have conjIdeal_span (a : 𝓞 F) : conjIdeal (Ideal.span {a}) = Ideal.span {star a} := by
    dsimp only [conjIdeal]
    rw [Ideal.map_span, Set.image_singleton]; rfl
  have conjIdeal_conjIdeal (J : Ideal (𝓞 F)) : conjIdeal (conjIdeal J) = J := by
    have h : (starRingEnd (𝓞 F)).comp (starRingEnd (𝓞 F)) = RingHom.id _ := RingHom.ext star_star
    dsimp only [conjIdeal]
    rw [Ideal.map_map, h, Ideal.map_id]
  have natCast_eq_zero_of_neg {x : 𝓞 F} {m : ℕ} (h : x * star x = -(m : 𝓞 F)) : m = 0 := by
    obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
    have h1 : φ (x : F) * (starRingEnd ℂ) (φ (x : F)) = -(m : ℂ) := by
      have h2 := congrArg (fun y : 𝓞 F ↦ φ (y : F)) h
      simp only [map_mul, map_neg, map_natCast] at h2
      rw [← h2, ← IsCMField.complexEmbedding_complexConj F φ (x : F)]; rfl
    rw [Complex.mul_conj] at h1
    have h3 : (Complex.normSq (φ (x : F)) : ℝ) = -(m : ℝ) := by exact_mod_cast h1
    have h5 : (m : ℝ) ≤ 0 := by linarith [Complex.normSq_nonneg (φ (x : F))]
    exact_mod_cast le_antisymm h5 (Nat.cast_nonneg m)
  set q : ℕ := Nat.card (NumberField.Units.torsion F) * 2 ^ NumberField.Units.rank F
  have hp0 (i : ι) : (p i : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (hp i)
  have hI0 (i : ι) : I i ≠ ⊥ := fun h ↦ hp0 i (by
    have h1 := hI i; rw [h, Ideal.bot_mul] at h1; exact Ideal.span_singleton_eq_bot.mp h1.symm)
  have hJ0 (i : ι) : conjIdeal (I i) ≠ ⊥ := fun h ↦ hp0 i (by
    have h1 : I i * conjIdeal (I i) = Ideal.span {(p i : 𝓞 F)} := hI i
    rw [h, Ideal.mul_bot] at h1; exact Ideal.span_singleton_eq_bot.mp h1.symm)
  let c (i : ι) : ClassGroup (𝓞 F) := ClassGroup.mk0 ⟨I i, mem_nonZeroDivisors_of_ne_zero (hI0 i)⟩
  let c' (i : ι) : ClassGroup (𝓞 F) :=
    ClassGroup.mk0 ⟨conjIdeal (I i), mem_nonZeroDivisors_of_ne_zero (hJ0 i)⟩
  have h_iff (i j : ι) : (I i * conjIdeal (I j)).IsPrincipal ↔ c i * c' j = 1 := by
    simp only [c, c', ← map_mul, MulMemClass.mk_mul_mk, ClassGroup.mk0_eq_one_iff]
  have h_inv (i : ι) : c i * c' i = 1 := (h_iff i i).mp ⟨⟨_, hI i⟩⟩
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := c) (n := q + 1) (by
    simpa only [cmPairCount, classNumber.eq_1, Fintype.card_eq_nat_card] using hcard)
  set S : Finset ι := {i | c i = y} with hS
  obtain ⟨i₀, hi₀⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have hc (j : ι) (hj : j ∈ S) : c j = c i₀ := by
    rw [(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hi₀).2]
  have h_gen (j : ι) : ∃ ϖ : 𝓞 F, j ∈ S → I i₀ * conjIdeal (I j) = Ideal.span {ϖ} := by
    by_cases hj : j ∈ S
    · obtain ⟨⟨ϖ, hϖ⟩⟩ := (h_iff i₀ j).mpr (by rw [← hc j hj]; exact h_inv j)
      exact ⟨ϖ, fun _ ↦ hϖ⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose ϖ hϖ using h_gen
  have h_norm (j : ι) (hj : j ∈ S) :
      Ideal.span {ϖ j * star (ϖ j)} = Ideal.span {(p i₀ : 𝓞 F) * (p j : 𝓞 F)} := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← conjIdeal_span, ← hϖ j hj, conjIdeal_mul,
      conjIdeal_conjIdeal, ← Ideal.span_singleton_mul_span_singleton, ← hI i₀, ← hI j,
      mul_mul_mul_comm, mul_comm (conjIdeal (I j)) (I j)]
  have h_unit (j : ι) : ∃ u : (𝓞 F)ˣ, j ∈ S →
      ϖ j * star (ϖ j) * (u : 𝓞 F) = (p i₀ : 𝓞 F) * (p j : 𝓞 F) := by
    by_cases hj : j ∈ S
    · obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (h_norm j hj)
      exact ⟨u, fun _ ↦ hu⟩
    · exact ⟨1, fun h ↦ absurd h hj⟩
  choose u hu using h_unit
  have h_ne (j : ι) (hj : j ∈ S) : ϖ j * star (ϖ j) ≠ 0 := fun h ↦ by
    have h1 := hu j hj; rw [h, zero_mul] at h1
    exact mul_ne_zero (hp0 i₀) (hp0 j) h1.symm
  have hu_star (j : ι) (hj : j ∈ S) : star (u j : 𝓞 F) = (u j : 𝓞 F) := by
    have h1 := congrArg star (hu j hj)
    rw [star_mul', star_mul', star_star, star_mul', star_natCast, star_natCast, ← hu j hj,
      mul_comm (star (ϖ j)) (ϖ j)] at h1
    exact mul_left_cancel₀ (h_ne j hj) h1
  obtain ⟨j, hj, l, hl, hjl, w, hw⟩ := exists_units_eq_mul_sq F (S.erase i₀) u (by
    rw [Finset.card_erase_of_mem hi₀]; omega)
  have hjS : j ∈ S := Finset.mem_of_mem_erase hj
  have hlS : l ∈ S := Finset.mem_of_mem_erase hl
  have hw' : (u j : 𝓞 F) = (u l : 𝓞 F) * (w : 𝓞 F) ^ 2 := by rw [hw]; push_cast; rfl
  have h_ideal : Ideal.span {star (ϖ j) * ϖ l} =
      Ideal.span {(p i₀ : 𝓞 F)} * (I j * conjIdeal (I l)) := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← conjIdeal_span, ← hϖ j hjS, ← hϖ l hlS,
      conjIdeal_mul, conjIdeal_conjIdeal, ← hI i₀, mul_mul_mul_comm,
      mul_comm (conjIdeal (I i₀)) (I i₀)]
  obtain ⟨α, hα⟩ : (p i₀ : 𝓞 F) ∣ star (ϖ j) * ϖ l := by
    have h_mem : star (ϖ j) * ϖ l ∈ (I j * conjIdeal (I l)) * Ideal.span {(p i₀ : 𝓞 F)} := by
      rw [mul_comm, ← h_ideal]; exact Ideal.mem_span_singleton_self _
    exact Ideal.mem_span_singleton.mp (Ideal.mul_le_right h_mem)
  have hα_span : I j * conjIdeal (I l) = Ideal.span {α} := by
    have h1 : Ideal.span {(p i₀ : 𝓞 F)} * (I j * conjIdeal (I l)) =
        Ideal.span {(p i₀ : 𝓞 F)} * Ideal.span {α} := by
      rw [← h_ideal, hα, Ideal.span_singleton_mul_span_singleton]
    exact mul_left_cancel₀ (fun h ↦ hp0 i₀ (Ideal.span_singleton_eq_bot.mp h)) h1
  have hα_norm : α * star α * ((u l : 𝓞 F) * (w : 𝓞 F)) ^ 2 = (p j : 𝓞 F) * (p l : 𝓞 F) := by
    have h1 : ((p i₀ : 𝓞 F) * α) * star ((p i₀ : 𝓞 F) * α) =
        (ϖ j * star (ϖ j)) * (ϖ l * star (ϖ l)) := by
      rw [← hα, star_mul', star_star]; ring
    have h2 : (p i₀ : 𝓞 F) ^ 2 * (α * star α * ((u l : 𝓞 F) * (w : 𝓞 F)) ^ 2) =
        (p i₀ : 𝓞 F) ^ 2 * ((p j : 𝓞 F) * (p l : 𝓞 F)) := by
      rw [star_mul', star_natCast] at h1
      calc (p i₀ : 𝓞 F) ^ 2 * (α * star α * ((u l : 𝓞 F) * (w : 𝓞 F)) ^ 2)
          = ((p i₀ : 𝓞 F) * α * ((p i₀ : 𝓞 F) * star α)) *
              ((u l : 𝓞 F) * ((u l : 𝓞 F) * (w : 𝓞 F) ^ 2)) := by ring
        _ = (ϖ j * star (ϖ j) * (u j : 𝓞 F)) * (ϖ l * star (ϖ l) * (u l : 𝓞 F)) := by
            rw [h1, ← hw']; ring
        _ = (p i₀ : 𝓞 F) ^ 2 * ((p j : 𝓞 F) * (p l : 𝓞 F)) := by
            rw [hu j hjS, hu l hlS]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 (hp0 i₀)) h2
  have hw_sq : star (w : 𝓞 F) ^ 2 = (w : 𝓞 F) ^ 2 := by
    have h1 := congrArg star hw'
    rw [star_mul', star_pow, hu_star j hjS, hu_star l hlS, hw'] at h1
    exact (mul_left_cancel₀ (u l).ne_zero h1).symm
  have hw_cases : star (w : 𝓞 F) = (w : 𝓞 F) ∨ star (w : 𝓞 F) = -(w : 𝓞 F) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hw_sq
  refine ⟨j, l, hjl, α * ((u l : 𝓞 F) * (w : 𝓞 F)), ?_, ?_⟩
  · rw [hα_span]
    exact (Ideal.span_singleton_mul_right_unit ((u l).isUnit.mul w.isUnit) α).symm
  · have h_star : star (α * ((u l : 𝓞 F) * (w : 𝓞 F))) =
        star α * ((u l : 𝓞 F) * star (w : 𝓞 F)) := by
      rw [star_mul', star_mul', hu_star l hlS]
    rcases hw_cases with h | h
    · rw [h_star, h, ← hα_norm]; ring
    · exfalso
      have h_neg : (α * ((u l : 𝓞 F) * (w : 𝓞 F))) * star (α * ((u l : 𝓞 F) * (w : 𝓞 F))) =
          -((p j * p l : ℕ) : 𝓞 F) := by
        rw [h_star, h, Nat.cast_mul, ← hα_norm]; ring
      exact mul_ne_zero (hp j) (hp l) (natCast_eq_zero_of_neg h_neg)

/-- Partition of a finite set invariant under a fixed-point-free involution into two halves. -/
private lemma exists_half_of_involution {α : Type*} [DecidableEq α] (f : α → α)
    (A : Finset α) (h_mem : ∀ a ∈ A, f a ∈ A) (h_inv : ∀ a ∈ A, f (f a) = a)
    (h_ne : ∀ a ∈ A, f a ≠ a) :
    ∃ S : Finset α, S ⊆ A ∧ Disjoint S (S.image f) ∧ S ∪ S.image f = A := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨∅, subset_refl _, by simp, by simp⟩
    · set A' : Finset α := (A.erase a).erase (f a)
      have hfa : f a ∈ A := h_mem a ha
      have hfa_ne : f a ≠ a := h_ne a ha
      have hfa_er : f a ∈ A.erase a := mem_erase.2 ⟨hfa_ne, hfa⟩
      have hcard' : A'.card < n := by
        rw [← hn, card_erase_of_mem hfa_er, card_erase_of_mem ha]
        have : 2 ≤ A.card := Finset.one_lt_card.2 ⟨a, ha, f a, hfa, hfa_ne.symm⟩
        omega
      have hA'_sub : A' ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
      have h_mem' : ∀ x ∈ A', f x ∈ A' := fun x hx ↦ by
        have hxA : x ∈ A := hA'_sub hx
        have hxf : x ≠ f a := (mem_erase.1 hx).1
        have hxa : x ≠ a := (mem_erase.1 (mem_erase.1 hx).2).1
        refine mem_erase.2 ⟨fun h ↦ hxa ?_, mem_erase.2 ⟨fun h ↦ hxf ?_, h_mem x hxA⟩⟩
        · have := congrArg f h; rw [h_inv x hxA, h_inv a ha] at this; exact this
        · have := congrArg f h; rw [h_inv x hxA] at this; exact this
      obtain ⟨S', hS'_sub, hS'_disj, hS'_union⟩ :=
        ih A'.card hcard' A' h_mem' (fun x hx ↦ h_inv x (hA'_sub hx))
          (fun x hx ↦ h_ne x (hA'_sub hx)) rfl
      have ha_not_S' : a ∉ S' := fun h ↦ (mem_erase.1 (mem_erase.1 (hS'_sub h)).2).1 rfl
      have hfa_not_S' : f a ∉ S' := fun h ↦ (mem_erase.1 (hS'_sub h)).1 rfl
      have ha_not_im : a ∉ S'.image f := fun h ↦ by
        obtain ⟨x, hx, hfx⟩ := mem_image.1 h
        have := congrArg f hfx
        rw [h_inv x (hA'_sub (hS'_sub hx))] at this
        exact hfa_not_S' (this ▸ hx)
      have hfa_not_im : f a ∉ S'.image f := fun h ↦ by
        obtain ⟨x, hx, hfx⟩ := mem_image.1 h
        have := congrArg f hfx
        rw [h_inv x (hA'_sub (hS'_sub hx)), h_inv a ha] at this
        exact ha_not_S' (this ▸ hx)
      refine ⟨insert a S', insert_subset ha (hS'_sub.trans hA'_sub), ?_, ?_⟩
      · rw [image_insert, disjoint_insert_left, disjoint_insert_right, mem_insert]
        exact ⟨not_or.2 ⟨hfa_ne.symm, ha_not_im⟩, hfa_not_S', hS'_disj⟩
      · ext x
        simp only [image_insert, mem_union, mem_insert]
        constructor
        · rintro ((rfl | hx) | (rfl | hx))
          exacts [ha, hA'_sub (hS'_sub hx), hfa, hA'_sub (hS'_union ▸ mem_union_right _ hx)]
        · intro hx
          by_cases hxa : x = a
          · exact Or.inl (Or.inl hxa)
          · by_cases hxfa : x = f a
            · exact Or.inr (Or.inl hxfa)
            · have hxA' : x ∈ A' := mem_erase.2 ⟨hxfa, mem_erase.2 ⟨hxa, hx⟩⟩
              rw [← hS'_union, mem_union] at hxA'
              rcases hxA' with h1 | h2
              · exact Or.inl (Or.inr h1)
              · exact Or.inr (Or.inr h2)

/-- In any CM number field `F`, every completely split rational prime `p` factors as
`I * conj(I) = (p)` for an ideal `I` of `𝓞 F`. -/
lemma exists_ideal_mul_conj_eq_span_of_splitsCompletely (F : Type) [Field F] [NumberField F]
    [IsCMField F] {p : ℕ} (hp : p.Prime) (hsplit : SplitsCompletely F p) :
    ∃ I : Ideal (𝓞 F), I * I.map (starRingEnd (𝓞 F)) = Ideal.span {(p : 𝓞 F)} := by
  classical
  -- Step 1: `star w ≠ w` for every `w ∈ finPlacesAbove F p`, by counting fibers over `F⁺`.
  let Fp : Subfield F := NumberField.maximalRealSubfield F
  have hsplit_p : SplitsCompletely Fp p :=
    hsplit.of_algHom hp (Subfield.subtype Fp).toRatAlgHom
  have hcard_F : #(finPlacesAbove F p) = Module.finrank ℚ F := hsplit.card_finPlacesAbove hp
  have hcard_Fp : #(finPlacesAbove Fp p) = Module.finrank ℚ Fp := hsplit_p.card_finPlacesAbove hp
  have hdeg : Module.finrank ℚ F = 2 * Module.finrank ℚ Fp := by
    have h2 : Module.finrank Fp F = 2 := Algebra.IsQuadraticExtension.finrank_eq_two Fp F
    rw [← Module.finrank_mul_finrank ℚ Fp F, h2, mul_comm]
  let restrict (w : FinPlace F) : FinPlace Fp :=
    { asIdeal := w.asIdeal.comap (algebraMap (𝓞 Fp) (𝓞 F))
      isPrime := Ideal.comap_isPrime _ _
      ne_bot := fun hbot ↦ by
        obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
        have hnorm : x * star x ∈ w.asIdeal := Ideal.mul_mem_right _ _ hx_mem
        have hreal : ((x * star x : 𝓞 F) : F) ∈ Fp := by
          change ((x * star x : 𝓞 F) : F) ∈ NumberField.maximalRealSubfield F
          rw [mem_maximalRealSubfield_iff_star_eq]
          simp [mul_comm]
        have hint : IsIntegral ℤ (⟨((x * star x : 𝓞 F) : F), hreal⟩ : Fp) :=
          isIntegral_algebraMap_iff.1 (x * star x).2
        let y : 𝓞 Fp := ⟨⟨((x * star x : 𝓞 F) : F), hreal⟩, hint⟩
        have hy_map : algebraMap (𝓞 Fp) (𝓞 F) y = x * star x := Subtype.ext rfl
        have hy_mem : y ∈ w.asIdeal.comap (algebraMap (𝓞 Fp) (𝓞 F)) := by
          rwa [Ideal.mem_comap, hy_map]
        rw [hbot, Ideal.mem_bot] at hy_mem
        have h0 : x * star x = 0 := by rw [← hy_map, hy_mem, _root_.map_zero]
        rcases mul_eq_zero.1 h0 with h | h
        · exact hx_ne h
        · exact hx_ne (by simpa using congrArg star h) }
  have h_restrict_mem (w : FinPlace F) (hw : w ∈ finPlacesAbove F p) :
      restrict w ∈ finPlacesAbove Fp p := by
    rw [mem_finPlacesAbove_iff hp] at hw ⊢
    change algebraMap (𝓞 Fp) (𝓞 F) (p : 𝓞 Fp) ∈ w.asIdeal
    simpa only [map_natCast] using hw
  have h_fiber_pair {w₁ w₂ : FinPlace F} (h : restrict w₁ = restrict w₂) :
      w₁ = w₂ ∨ w₁ = star w₂ := by
    have hcomap : w₁.asIdeal.comap (algebraMap (𝓞 Fp) (𝓞 F)) =
        w₂.asIdeal.comap (algebraMap (𝓞 Fp) (𝓞 F)) :=
      congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h
    have hsub : ∀ x ∈ w₁.asIdeal, x ∈ w₂.asIdeal ∨ x ∈ (star w₂).asIdeal := fun x hx ↦ by
      have hnorm : x * star x ∈ w₁.asIdeal := Ideal.mul_mem_right _ _ hx
      have hreal : ((x * star x : 𝓞 F) : F) ∈ Fp := by
        change ((x * star x : 𝓞 F) : F) ∈ NumberField.maximalRealSubfield F
        rw [mem_maximalRealSubfield_iff_star_eq]; simp [mul_comm]
      have hint : IsIntegral ℤ (⟨((x * star x : 𝓞 F) : F), hreal⟩ : Fp) :=
        isIntegral_algebraMap_iff.1 (x * star x).2
      let y : 𝓞 Fp := ⟨⟨((x * star x : 𝓞 F) : F), hreal⟩, hint⟩
      have hy_map : algebraMap (𝓞 Fp) (𝓞 F) y = x * star x := Subtype.ext rfl
      have hy₁ : y ∈ w₁.asIdeal.comap (algebraMap (𝓞 Fp) (𝓞 F)) := by
        rwa [Ideal.mem_comap, hy_map]
      rw [hcomap, Ideal.mem_comap, hy_map] at hy₁
      exact (w₂.isPrime.mem_or_mem hy₁).imp_right fun hs ↦ mem_star_place.2 hs
    have hle : w₁.asIdeal ≤ w₂.asIdeal ∨ w₁.asIdeal ≤ (star w₂).asIdeal := by
      by_contra hnot
      rw [not_or, IsConcreteLE.not_le_iff_exists, IsConcreteLE.not_le_iff_exists] at hnot
      obtain ⟨⟨x, hx₁, hx₂⟩, ⟨y, hy₁, hy₂⟩⟩ := hnot
      have hxs : x ∈ (star w₂).asIdeal := (hsub x hx₁).resolve_left hx₂
      have hyw : y ∈ w₂.asIdeal := (hsub y hy₁).resolve_right hy₂
      rcases hsub (x + y) (w₁.asIdeal.add_mem hx₁ hy₁) with hxy | hxy
      · exact hx₂ (by simpa using w₂.asIdeal.sub_mem hxy hyw)
      · exact hy₂ (by simpa using (star w₂).asIdeal.sub_mem hxy hxs)
    rcases hle with h1 | h1
    · exact Or.inl (IsDedekindDomain.HeightOneSpectrum.ext (w₁.isMaximal.eq_of_le w₂.isPrime.ne_top h1))
    · exact Or.inr (IsDedekindDomain.HeightOneSpectrum.ext
        (w₁.isMaximal.eq_of_le (star w₂).isPrime.ne_top h1))
  have h_star_ne (w₀ : FinPlace F) (hw₀ : w₀ ∈ finPlacesAbove F p) : star w₀ ≠ w₀ := by
    intro heq
    have h_card_fiber (v : FinPlace Fp) :
        #((finPlacesAbove F p).filter fun w ↦ restrict w = v) ≤ 2 := by
      rcases ((finPlacesAbove F p).filter fun w ↦ restrict w = v).eq_empty_or_nonempty with
        h_emp | ⟨w₁, hw₁⟩
      · simp [h_emp]
      · have hsub : (finPlacesAbove F p).filter (fun w ↦ restrict w = v) ⊆ {w₁, star w₁} := by
          intro w hw
          have h1 : restrict w = restrict w₁ :=
            (mem_filter.1 hw).2.trans (mem_filter.1 hw₁).2.symm
          rcases h_fiber_pair h1 with rfl | rfl <;> simp
        exact (card_le_card hsub).trans (card_le_two)
    have h_card_w₀ :
        #((finPlacesAbove F p).filter fun w ↦ restrict w = restrict w₀) ≤ 1 := by
      have hsub : (finPlacesAbove F p).filter (fun w ↦ restrict w = restrict w₀) ⊆ {w₀} := by
        intro w hw
        rcases h_fiber_pair (mem_filter.1 hw).2 with rfl | rfl
        · simp
        · simp [heq]
      exact (card_le_card hsub).trans (by simp)
    have h_sum : #(finPlacesAbove F p) =
        ∑ v ∈ finPlacesAbove Fp p, #((finPlacesAbove F p).filter fun w ↦ restrict w = v) :=
      Finset.card_eq_sum_card_fiberwise (fun w hw ↦ h_restrict_mem w hw)
    have h_lt : ∑ v ∈ finPlacesAbove Fp p,
        #((finPlacesAbove F p).filter fun w ↦ restrict w = v) <
        ∑ _v ∈ finPlacesAbove Fp p, 2 :=
      Finset.sum_lt_sum (fun v _ ↦ h_card_fiber v)
        ⟨restrict w₀, h_restrict_mem w₀ hw₀, by omega⟩
    rw [Finset.sum_const, smul_eq_mul, mul_comm, hcard_Fp, ← hdeg, ← hcard_F, ← h_sum] at h_lt
    exact lt_irrefl _ h_lt
  have h_star_mem (w : FinPlace F) (hw : w ∈ finPlacesAbove F p) : star w ∈ finPlacesAbove F p := by
    rw [mem_finPlacesAbove_iff hp] at hw ⊢
    exact mem_star_place.2 (by simpa using hw)
  obtain ⟨S, -, hS_disj, hS_union⟩ :=
    exists_half_of_involution (star : FinPlace F → FinPlace F) (finPlacesAbove F p)
      h_star_mem (fun w _ ↦ star_star w) h_star_ne
  -- Step 2: `I = ∏ w ∈ S, w.asIdeal` satisfies `I * conj(I) = ∏ w ∈ finPlacesAbove F p, w.asIdeal = (p)`.
  refine ⟨∏ w ∈ S, w.asIdeal, ?_⟩
  have h_map_prod (T : Finset (FinPlace F)) : (∏ w ∈ T, w.asIdeal).map (starRingEnd (𝓞 F)) =
      ∏ w ∈ T.image star, w.asIdeal := by
    rw [Finset.prod_image (fun a _ b _ h ↦ by simpa using congrArg star h)]
    induction T using Finset.induction with
    | empty => simp [Ideal.one_eq_top, Ideal.map_top]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Ideal.map_mul, ih, Finset.prod_insert ha]
      congr 1
      ext x
      constructor
      · intro hx
        refine Ideal.span_le.2 (fun y hy ↦ ?_) hx
        obtain ⟨z, hz, rfl⟩ := hy
        exact mem_star_place.2 (by simpa [starRingEnd_apply] using hz)
      · intro hx
        have hst : star x ∈ a.asIdeal := mem_star_place.1 hx
        have hmem : starRingEnd (𝓞 F) (star x) ∈ a.asIdeal.map (starRingEnd (𝓞 F)) :=
          Ideal.mem_map_of_mem _ hst
        simpa [starRingEnd_apply] using hmem
  rw [h_map_prod S, ← Finset.prod_union hS_disj, hS_union]
  -- Now `∏ w ∈ finPlacesAbove F p, w.asIdeal = Ideal.span {(p : 𝓞 F)}` via `normalizedFactors`.
  let I₀ : Ideal (𝓞 F) := Ideal.span {(p : 𝓞 F)}
  have hI₀_ne : I₀ ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.2 hp.ne_zero
  have h_count (q : Ideal (𝓞 F)) (hq : q ∈ UniqueFactorizationMonoid.normalizedFactors I₀) :
      Multiset.count q (UniqueFactorizationMonoid.normalizedFactors I₀) = 1 := by
    have hq_prime : q.IsPrime := Ideal.isPrime_of_prime
      (UniqueFactorizationMonoid.prime_of_normalized_factor q hq)
    have hq_ne_bot : q ≠ ⊥ := (UniqueFactorizationMonoid.prime_of_normalized_factor q hq).ne_zero
    let w : FinPlace F := ⟨q, hq_prime, hq_ne_bot⟩
    have hp_mem : (p : 𝓞 F) ∈ w.asIdeal :=
      (Ideal.span_singleton_le_iff_mem w.asIdeal).1 <|
        Ideal.dvd_iff_le.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq)
    have h_ge_one : 1 ≤ Multiset.count q (UniqueFactorizationMonoid.normalizedFactors I₀) :=
      Multiset.one_le_count_iff_mem.2 hq
    have h_not_two : ¬2 ≤ Multiset.count q (UniqueFactorizationMonoid.normalizedFactors I₀) := by
      intro h2
      have h_pow_dvd : q ^ 2 ∣ I₀ := by
        have h_rep : Multiset.replicate 2 q ≤ UniqueFactorizationMonoid.normalizedFactors I₀ :=
          Multiset.le_count_iff_replicate_le.1 h2
        have h_prod_dvd := Multiset.prod_dvd_prod_of_le h_rep
        rw [Multiset.prod_replicate] at h_prod_dvd
        exact h_prod_dvd.trans (UniqueFactorizationMonoid.prod_normalizedFactors hI₀_ne).dvd
      exact hsplit.notMem_sq hp_mem
        ((Ideal.span_singleton_le_iff_mem (w.asIdeal ^ 2)).1 (Ideal.dvd_iff_le.1 h_pow_dvd))
    omega
  have h_map : (finPlacesAbove F p).val.map IsDedekindDomain.HeightOneSpectrum.asIdeal =
      UniqueFactorizationMonoid.normalizedFactors I₀ := by
    refine Multiset.ext.2 fun q ↦ ?_
    have h_lhs_nodup :
        ((finPlacesAbove F p).val.map IsDedekindDomain.HeightOneSpectrum.asIdeal).Nodup :=
      (finPlacesAbove F p).nodup.map (fun _ _ h ↦ IsDedekindDomain.HeightOneSpectrum.ext h)
    by_cases hq : q ∈ UniqueFactorizationMonoid.normalizedFactors I₀
    · have hq_prime : q.IsPrime := Ideal.isPrime_of_prime
        (UniqueFactorizationMonoid.prime_of_normalized_factor q hq)
      have hq_ne_bot : q ≠ ⊥ := (UniqueFactorizationMonoid.prime_of_normalized_factor q hq).ne_zero
      let w : FinPlace F := ⟨q, hq_prime, hq_ne_bot⟩
      have hw_mem : w ∈ finPlacesAbove F p := (mem_finPlacesAbove_iff hp).2 <|
        (Ideal.span_singleton_le_iff_mem w.asIdeal).1 <|
          Ideal.dvd_iff_le.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq)
      have hq_in : q ∈ (finPlacesAbove F p).val.map IsDedekindDomain.HeightOneSpectrum.asIdeal :=
        Multiset.mem_map.2 ⟨w, hw_mem, rfl⟩
      rw [h_count q hq, Multiset.count_eq_one_of_mem h_lhs_nodup hq_in]
    · have hq_not_in :
          q ∉ (finPlacesAbove F p).val.map IsDedekindDomain.HeightOneSpectrum.asIdeal := by
        intro hq_in
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hq_in
        have hp_mem : (p : 𝓞 F) ∈ w.asIdeal := (mem_finPlacesAbove_iff hp).1 hw
        have hdvd : w.asIdeal ∣ I₀ :=
          Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hp_mem)
        obtain ⟨q', hq'_mem, hq'_assoc⟩ :=
          UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hI₀_ne w.irreducible hdvd
        exact hq ((associated_iff_eq.1 hq'_assoc) ▸ hq'_mem)
      rw [Multiset.count_eq_zero.2 hq_not_in, Multiset.count_eq_zero.2 hq]
  rw [Finset.prod_eq_multiset_prod, h_map]
  exact associated_iff_eq.1 (UniqueFactorizationMonoid.prod_normalizedFactors hI₀_ne)

/-- General exact-norm prime-pair pigeonhole over **any** CM number field `F` (such as
`F = k(√−δ)`) with an arbitrary modulus `q` and extra predicate `Pred : ℕ → Prop`
(`erh-32` C3 / `ExactNormPigeonhole`). -/
lemma exists_prime_pair_norm_of_cmField (F : Type) [Field F] [NumberField F] [IsCMField F]
    (q : ℕ) (Pred : ℕ → Prop) {W L : ℝ} (hW : 0 < W)
    (h_count_le : (2 * cmPairCount F + 2) * W ≤ L)
    (h_window : ∀ U ∈ Set.Icc (10 * L) (11 * L), ∃ p : ℕ,
      p.Prime ∧ p ≡ 1 [MOD q] ∧ SplitsCompletely F p ∧ Pred p ∧ log p ∈ Set.Icc U (U + W)) :
    ∃ (p₀ p₁ : ℕ) (α : 𝓞 F),
      p₀ ≠ p₁ ∧
      (p₀.Prime ∧ p₀ ≡ 1 [MOD q] ∧ SplitsCompletely F p₀ ∧ Pred p₀ ∧
        (p₀ : ℝ) ∈ Set.Icc (exp L ^ 10) (exp L ^ 11)) ∧
      (p₁.Prime ∧ p₁ ≡ 1 [MOD q] ∧ SplitsCompletely F p₁ ∧ Pred p₁ ∧
        (p₁ : ℝ) ∈ Set.Icc (exp L ^ 10) (exp L ^ 11)) ∧
      α * star α = p₀ * p₁ := by
  have h_shift (i : Fin (cmPairCount F + 1)) : 0 ≤ i * W ∧ 2 * i * W + W ≤ L :=
    ⟨by positivity, by nlinarith [(mod_cast i.is_le : (i : ℝ) ≤ cmPairCount F)]⟩
  have h_exists (i : Fin (cmPairCount F + 1)) :
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ SplitsCompletely F p ∧ Pred p ∧
        log p ∈ Set.Icc (10 * L + 2 * i * W) (10 * L + 2 * i * W + W) :=
    h_window (10 * L + 2 * i * W) ⟨by linarith [h_shift i], by linarith [h_shift i]⟩
  choose p hp h_mod h_split h_pred h_log using h_exists
  have h_level (i : Fin (cmPairCount F + 1)) :
      (p i).Prime ∧ p i ≡ 1 [MOD q] ∧ SplitsCompletely F (p i) ∧ Pred (p i) ∧
        (p i : ℝ) ∈ Set.Icc (exp L ^ 10) (exp L ^ 11) := by
    have hp_pos : (0 : ℝ) < p i := mod_cast (hp i).pos
    refine ⟨hp i, h_mod i, h_split i, h_pred i, ?_⟩
    simp only [Set.mem_Icc, ← exp_nat_mul, ← le_log_iff_exp_le hp_pos, ← log_le_iff_le_exp hp_pos,
      Nat.cast_ofNat]
    exact ⟨by linarith [h_shift i, (h_log i).1], by linarith [h_shift i, (h_log i).2]⟩
  have h_inj : p.Injective := .of_lt_imp_ne fun i j (hij : i.val + 1 ≤ j) h_eq ↦ by
    rify at hij
    have h_lower : 10 * L + 2 * j * W ≤ log (p i) := by simpa only [h_eq] using (h_log j).1
    nlinarith only [hW, (h_log i).2, h_lower, hij]
  choose I hI using fun i : Fin (cmPairCount F + 1) ↦
    exists_ideal_mul_conj_eq_span_of_splitsCompletely F (hp i) (h_split i)
  obtain ⟨i, j, hij, α, -, hα⟩ :=
    exists_mul_star_eq_of_card_lt F I p (fun i ↦ (hp i).ne_zero) hI (by simp)
  exact ⟨p i, p j, α, h_inj.ne hij, h_level i, h_level j, hα⟩

/-- The primes `p₀`, `p₁`. Let `0 < W` and `(2 * cmPairCount P.F + 2) * W ≤ L`.
If each window `[U, U + W]` with `10 L ≤ U ≤ 11 L` holds the logarithm of a prime `≡ 1` modulo
`q₂² = P.q₂ s ^ 2` splitting completely in `P.E s`, there are two distinct such primes `p₀`, `p₁`
in `[b ^ 10, b ^ 11]`, `b = exp L`, whose product is the norm `α ᾱ` of an integer `α` of `P.F`
(via the general CM-field exact-norm pigeonhole `exists_prime_pair_norm_of_cmField`, ready for
the intrinsic CM host `F = k(√−δ)`). -/
lemma Parameters.exists_prime_pair_norm {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {W L : ℝ} (hW : 0 < W)
    (h_count_le : (2 * cmPairCount P.F + 2) * W ≤ L)
    (h_window : ∀ U ∈ Set.Icc (10 * L) (11 * L), ∃ p : ℕ,
      p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧ SplitsCompletely (P.E s) p ∧ log p ∈ Set.Icc U (U + W)) :
    ∃ (p₀ p₁ : ℕ) (α : 𝓞 P.F),
      p₀ ≠ p₁ ∧
      P.IsPrincipalLevelPrime s L p₀ ∧
      P.IsPrincipalLevelPrime s L p₁ ∧
      α * star α = p₀ * p₁ := by
  obtain ⟨p₀, p₁, α, h_ne, ⟨hp₀, hm₀, -, hs₀, hI₀⟩, ⟨hp₁, hm₁, -, hs₁, hI₁⟩, hα⟩ :=
    exists_prime_pair_norm_of_cmField P.F (P.q₂ s ^ 2) (SplitsCompletely (P.E s)) hW h_count_le
      fun U hU ↦
        let ⟨p, hp, hm, hs, hlog⟩ := h_window U hU
        ⟨p, hp, hm, hs.of_algHom hp (IsScalarTower.toAlgHom ℚ P.F (P.E s)), hs, hlog⟩
  exact ⟨p₀, p₁, α, h_ne, ⟨hp₀, hm₀, hs₀, hI₀⟩, ⟨hp₁, hm₁, hs₁, hI₁⟩, hα⟩

/-- A prime `N ≡ 1` modulo `4` is a sum `a ^ 2 + b ^ 2` of two squares (Fermat), hence the norm
`y ȳ` of `y = a + b i` in any CM field `E` containing a primitive `5040`-th root of unity. -/
lemma exists_mul_star_eq_prime_of_hasPrimitiveRoot5040 (E : Type*) [Field E] [NumberField E]
    [IsCMField E] [HasPrimitiveRoot5040 E] {N : ℕ} (hN : N.Prime) (h_mod : N ≡ 1 [MOD 4]) :
    ∃ y : 𝓞 E, y * star y = N := by
  have : Fact N.Prime := ⟨hN⟩
  obtain ⟨a, b, hab : a ^ 2 + b ^ 2 = N⟩ := Nat.Prime.sq_add_sq (h_mod.trans_ne (by norm_num))
  obtain ⟨i, hi_sq, hi_star⟩ : ∃ i : 𝓞 E, i * i = -1 ∧ star i = -i :=
    HasPrimitiveRoot5040.exists_mul_self_eq_neg_one
  refine ⟨a + b * i, ?_⟩
  simp only [← hab, star_add, star_mul, hi_star, star_natCast, Nat.cast_add, Nat.cast_pow]
  linear_combination -(b : 𝓞 E) ^ 2 * hi_sq

/-- A prime `N ≡ 1` modulo `4` is a sum `a ^ 2 + b ^ 2` of two squares (Fermat), hence the norm
`y ȳ` of `y = a + b i` in the CM field `E_k = P.E s`, which contains `i`. -/
lemma Parameters.exists_mul_star_eq_prime {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {N : ℕ} (hN : N.Prime)
    (h_mod : N ≡ 1 [MOD 4]) : ∃ y : 𝓞 (P.E s), y * star y = N :=
  exists_mul_star_eq_prime_of_hasPrimitiveRoot5040 (P.E s) hN h_mod

/-- For `1 < q` and `1 < z`, the least power of `q` that is at least `z` is some `q ^ (e + 1)` with
`q ^ e < z`. -/
lemma exists_isLeast_pow {q : ℕ} {z : ℝ} (hq : 1 < q) (hz : 1 < z) :
    ∃ e : ℕ, IsLeast {n : ℕ | (∃ j : ℕ, n = q ^ j) ∧ z ≤ n} (q ^ (e + 1)) ∧ (q : ℝ) ^ e < z := by
  have h_exists : ∃ j : ℕ, z ≤ (q : ℝ) ^ j :=
    (pow_unbounded_of_one_lt z (mod_cast hq)).imp fun _ ↦ le_of_lt
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find h_exists) (by simpa using hz)
  have h_le : z ≤ (q : ℝ) ^ (e + 1) := by simpa [he] using Nat.find_spec h_exists
  refine ⟨e, ⟨⟨⟨_, rfl⟩, mod_cast h_le⟩, ?_⟩, not_le.1 (Nat.find_min h_exists (by omega))⟩
  rintro _ ⟨⟨j, rfl⟩, hj⟩
  exact Nat.pow_le_pow_right hq.le (he.ge.trans (Nat.find_min' h_exists (mod_cast hj)))

/-- The ranks at `x = exp y`, `y ≥ 2`. The least power `m` of `2` with `m ≥ √x` is at most `2 √x`,
and the least power `r` of `3` with `r ≥ x⁵` is at most `3 x⁵`. Both have a positive exponent, and
for `m = 2 ^ (e + 1)` the exponent `s = 22 (e + 1)` is at most `32 log x`. -/
lemma exists_isLeast_two_pow_three_pow {y : ℝ} (hy : 2 ≤ y) :
    ∃ m r s : ℕ,
      IsLeast {n : ℕ | (∃ j : ℕ, n = 2 ^ j) ∧ exp (y / 2) ≤ n} m ∧
      IsLeast {n : ℕ | (∃ j : ℕ, n = 3 ^ j) ∧ exp (5 * y) ≤ n} r ∧
      m ≤ 2 * exp (y / 2) ∧
      r ≤ 3 * exp (5 * y) ∧
      (∃ e : ℕ, m = 2 ^ (e + 1) ∧ s = (e + 1) * 22) ∧
      (∃ e : ℕ, r = 3 ^ (e + 1)) ∧
      s ≤ 32 * y := by
  obtain ⟨a, hm, hm_pred_lt : ((2 : ℕ) : ℝ) ^ a < exp (y / 2)⟩ :=
    exists_isLeast_pow (z := exp (y / 2)) one_lt_two (by bound)
  obtain ⟨c, hr, hr_pred_lt : ((3 : ℕ) : ℝ) ^ c < exp (5 * y)⟩ :=
    exists_isLeast_pow (q := 3) (z := exp (5 * y)) (by simp) (by bound)
  refine ⟨2 ^ (a + 1), 3 ^ (c + 1), (a + 1) * 22, hm, hr, by simpa [pow_succ'] using hm_pred_lt.le,
    by simpa [pow_succ'] using hr_pred_lt.le, ⟨a, rfl, rfl⟩, ⟨c, rfl⟩, ?_⟩
  -- `a log 2 < y / 2` and `2 ≤ y`
  rw [← log_lt_iff_lt_exp (by positivity), log_pow, Nat.cast_ofNat] at hm_pred_lt
  push_cast
  nlinarith [log_two_gt_d9]

/-- The inequality `2 l₀ (k t + 1) < 2 ^ s` for `k = r + 1 - m`, `t = 5 r` and
`l₀ = 3 ^ (⌊log₃ s⌋ + 4)`, the bound on the exponents in `Parameters.IsSparse`. It holds when
`0 < y`, `10⁶ y ≤ exp y`, `exp (y / 2) ≤ m`, `r ≤ 3 exp (5 y)`, `2 ^ s = m ^ 22` and
`l₀ ≤ 2592 y`. -/
lemma mul_rank_lt_two_pow {y : ℝ} {m r s : ℕ} (hy : 0 < y) (h_large : 1e6 * y ≤ exp y)
    (hm : exp (y / 2) ≤ m) (hr : r ≤ 3 * exp (5 * y)) (h_pow : 2 ^ s = m ^ 22)
    (hl : l₀ s ≤ 2592 * y) : 2 * l₀ s * ((r + 1 - m) * (5 * r) + 1) < 2 ^ s := by
  have h_rank : (((r + 1 - m) * (5 * r) + 1 : ℕ) : ℝ) ≤ 46 * exp (5 * y) ^ 2 := by
    have hm_pos : 0 < m := mod_cast (exp_pos _).trans_le hm
    grw [show r + 1 - m ≤ r by omega]
    push_cast
    grw [hr, hr]
    linarith [one_le_pow₀ (n := 2) (one_le_exp (x := 5 * y) (by positivity))]
  rw [h_pow, ← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  calc _ ≤ 2 * (2592 * y) * (46 * exp (5 * y) ^ 2) := by grw [h_rank, hl, Nat.cast_ofNat]
    _ < 1e6 * y * exp (5 * y) ^ 2 := by nlinarith [mul_pos hy (pow_pos (exp_pos (5 * y)) 2)]
    _ ≤ exp y * exp (5 * y) ^ 2 := by gcongr
    _ = exp (y / 2) ^ 22 := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      ring_nf
    _ ≤ m ^ 22 := by gcongr

/-- The modulus `q₂³ = P.q₂ s ^ 3` is at most `W ^ n` if `6 ≤ y`, `0 < W`, `s ≤ 32 y` and
`99 q₀ d y ≤ n log W` (covering both `q = q₂²` and `q = q₂³` of `t14-window-proof-audit.md` under
the exact same `Parameters.IsLargeScale` hypothesis). -/
lemma Parameters.q₂_cube_le {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) {s n : ℕ} {y W : ℝ} (hy : 6 ≤ y) (hW : 0 < W)
    (hs : s ≤ 32 * y) (hn : 99 * P.q₀ * P.d * y ≤ n * log W) : (P.q₂ s ^ 3 : ℕ) ≤ W ^ n := by
  have h_prod : (0 : ℝ) ≤ P.q₀ * P.d := by positivity
  rw [Parameters.q₂, ← pow_mul, Nat.cast_pow, Nat.cast_mul]
  refine pow_le_of_le_log hW ?_
  grw [log_pow, ← hn, log_le_self h_prod]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right hs h_prod, mul_le_mul_of_nonneg_right hy h_prod]

/-- The modulus `q₂² = P.q₂ s ^ 2` is at most `W ^ n` if `2 ≤ y`, `0 < W`, `s ≤ 32 y` and
`99 q₀ d y ≤ n log W`. -/
lemma Parameters.q₂_sq_le {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) {s n : ℕ} {y W : ℝ} (hy : 2 ≤ y) (hW : 0 < W)
    (hs : s ≤ 32 * y) (hn : 99 * P.q₀ * P.d * y ≤ n * log W) : (P.q₂ s ^ 2 : ℕ) ≤ W ^ n := by
  have h_prod : (0 : ℝ) ≤ P.q₀ * P.d := by positivity
  rw [Parameters.q₂, ← pow_mul, Nat.cast_pow, Nat.cast_mul]
  refine pow_le_of_le_log hW ?_
  grw [log_pow, ← hn, log_le_self h_prod]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right hs h_prod, mul_le_mul_of_nonneg_right hy h_prod]

/-- For `0 ≤ W`, the logarithm of the integer `⌊exp W⌋` lies in `[W - 1, W]`. -/
lemma log_floor_exp_mem_Icc {W : ℝ} (hW : 0 ≤ W) : log ⌊exp W⌋₊ ∈ Set.Icc (W - 1) W := by
  have h_one : (1 : ℝ) ≤ ⌊exp W⌋₊ := mod_cast Nat.floor_pos.2 (one_le_exp hW)
  rw [Set.mem_Icc, le_log_iff_exp_le (by linarith), log_le_iff_le_exp (by linarith), exp_sub,
    div_le_iff₀ (exp_pos 1)]
  -- `exp W ≤ ⌊exp W⌋ e`, since `exp W < ⌊exp W⌋ + 1 ≤ 2 ⌊exp W⌋` and `2 ≤ e`
  exact ⟨by nlinarith [Nat.lt_floor_add_one (exp W), add_one_le_exp 1], Nat.floor_le (exp_pos W).le⟩

/-- The least multiple of `q` that exceeds `exp U` has logarithm in `[U, U + 1]` if `q ≤ exp U`. -/
lemma exists_isLeast_dvd_and_exp_lt {q : ℕ} {U : ℝ} (hq : 0 < q) (h_le : q ≤ exp U) :
    ∃ b : ℕ, IsLeast {b : ℕ | q ∣ b ∧ exp U < b} b ∧ log b ∈ Set.Icc U (U + 1) := by
  have hq' : (0 : ℝ) < q := mod_cast hq
  have h_lt_iff (c : ℕ) : exp U < (q * c : ℕ) ↔ ⌊exp U / q⌋₊ < c := by
    rw [Nat.floor_lt (by positivity), div_lt_iff₀' hq', Nat.cast_mul]
  have h_lt : exp U < (q * (⌊exp U / q⌋₊ + 1) : ℕ) := (h_lt_iff _).2 (Nat.lt_succ_self _)
  refine ⟨_, ⟨⟨dvd_mul_right .., h_lt⟩, ?_⟩, (le_log_iff_exp_le (by positivity)).2 h_lt.le, ?_⟩
  · rintro _ ⟨⟨c, rfl⟩, hc⟩
    exact Nat.mul_le_mul_left q ((h_lt_iff c).1 hc)
  · have h_floor : q * ⌊exp U / q⌋₊ ≤ exp U := (le_div_iff₀' hq').1 (Nat.floor_le (by positivity))
    rw [log_le_iff_le_exp (by positivity), exp_add, Nat.cast_mul, Nat.cast_succ]
    nlinarith [add_one_le_exp 1, exp_pos U]

/-- `W ^ n exp W ≤ exp (W ^ 6)` if `1 ≤ W` and `n + 1 ≤ W`. -/
lemma pow_mul_exp_le_exp_pow_six {n : ℕ} {W : ℝ} (hW : 1 ≤ W) (hn : n + 1 ≤ W) :
    W ^ n * exp W ≤ exp (W ^ 6) :=
  calc W ^ n * exp W ≤ exp W ^ n * exp W := by
        gcongr
        linarith [add_one_le_exp W]
    _ = exp ((n + 1) * W) := by rw [← exp_nat_mul, ← exp_add, add_one_mul]
    _ ≤ exp (W ^ 6) := by grw [hn, ← sq, pow_le_pow_right₀ hW (by norm_num : 2 ≤ 6)]

/-- The scale `b`, the least multiple of `q x₁` above `exp (W ^ 6)`, where `x₁ = ⌊exp W⌋` and
`q ≤ W ^ n`: `log b` lies in `[W ^ 6, W ^ 6 + 1]`, and `log log b` in `[6 log W, 6 log W + 1]`. -/
lemma exists_isLeast_dvd_log_log_mem_Icc {q n : ℕ} {W : ℝ} (hq : 0 < q) (hW : 1 ≤ W)
    (hn : n + 1 ≤ W) (hq_le : q ≤ W ^ n) :
    ∃ b : ℕ, IsLeast {b : ℕ | q * ⌊exp W⌋₊ ∣ b ∧ exp (W ^ 6) < b} b ∧
      log b ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) ∧
      log (log b) ∈ Set.Icc (6 * log W) (6 * log W + 1) := by
  have hW_pow : 1 ≤ W ^ 6 := one_le_pow₀ hW
  have h_step_le : (q * ⌊exp W⌋₊ : ℕ) ≤ exp (W ^ 6) := by
    grw [← pow_mul_exp_le_exp_pow_six hW hn, Nat.cast_mul, hq_le, Nat.floor_le (exp_pos W).le]
  obtain ⟨b, hb, h_lower, h_upper⟩ := exists_isLeast_dvd_and_exp_lt
    (mul_pos hq (Nat.floor_pos.2 (one_le_exp (by linarith)))) h_step_le
  have h_log_pow : log (W ^ 6) = 6 * log W := by simp
  refine ⟨b, hb, ⟨h_lower, h_upper⟩, h_log_pow.ge.trans (log_le_log (by linarith) h_lower), ?_⟩
  rw [← h_log_pow, log_le_iff_le_exp (by linarith), exp_add, exp_log (by linarith)]
  nlinarith [add_one_le_exp 1]

/-- Let `2 ≤ y`, `0 < n`, `10⁶ y ≤ W ≤ exp (y / 2) ≤ m`, `r ≤ 3 exp (5 y)`,
`2 ^ s = m ^ 22 ≤ W ^ n`, `s ≤ 32 y`, `(5184 y) ^ n ≤ W` and `7776 y n 2 ^ n ≤ W`. At least
`towerDeg s / W ^ 6` places in `row(ς₀)` of class `-1` modulo `q₀` form a set that is sparse for
the primes `ℓ ≤ k t`, where `k = r + 1 - m` and `t = 5 r` (`Parameters.IsSparse`). -/
lemma Parameters.exists_isSparse_of_ranks {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) {m r s n : ℕ} {y W : ℝ} (hy : 2 ≤ y)
    (hn : 0 < n) (hm : exp (y / 2) ≤ m) (hr : r ≤ 3 * exp (5 * y)) (h_pow : 2 ^ s = m ^ 22)
    (hs : s ≤ 32 * y) (hW : W ≤ exp (y / 2)) (h_upper : 2 ^ s ≤ W ^ n) (h_large : 1e6 * y ≤ W)
    (h_room : (5184 * y) ^ n ≤ W) (h_count : 7776 * y * n * 2 ^ n ≤ W) :
    ∃ T : Finset (P.Φ s),
      (∀ σ ∈ T, P.placeRow s σ = P.basePlace) ∧
      (∀ σ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ = -1) ∧
      towerDeg s ≤ #T * W ^ 6 ∧
      P.IsSparse s ((r + 1 - m) * (5 * r)) T := by
  have hW_one : 1 < W := by linarith
  have h_lower : W ≤ 2 ^ s :=
    calc W ≤ m ^ 22 := (hW.trans hm).trans (le_self_pow₀ (by linarith) (by norm_num))
      _ = 2 ^ s := mod_cast h_pow.symm
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h, hW_one.not_ge] at h_lower
  have hl : l₀ s ≤ 2592 * y := by linarith [show (l₀ s : ℝ) ≤ 81 * s from mod_cast l₀_le_mul hs_ne]
  have h_exp : 1e6 * y ≤ exp y := (h_large.trans hW).trans (exp_le_exp.2 (by linarith))
  refine P.exists_isSparse hn hW_one.le h_lower h_upper ?_ ?_
    (mul_rank_lt_two_pow (by linarith) h_exp hm hr h_pow hl)
  · grw [← h_room, hl, ← mul_assoc, show (2 * 2592 : ℝ) = 5184 by norm_num]
  · grw [hl, ← le_self_pow₀ hW_one.le three_ne_zero]
    linarith

/-- The level `N`. Let `E_k = P.E s`, `b = exp L` with `7 ≤ L` and `W ^ 2 ≤ L`, `2 ≤ m`, weights
`κ τ` in `[1, b]`, `M` in `[b ^ 20, b ^ 22]`, and `P.diffBound s ≤ b`. Let each window
`[U, U + W]` with `m L ≤ U ≤ 24 m L` hold the logarithm of a prime `≡ 1` modulo `q₂²` splitting
completely in `P.E s`. There is such a prime `N` with `log N₋ ≤ log N ≤ log N₋ + √L` and `N = y ȳ`
for an integer `y` of `E_k`. -/
lemma Parameters.exists_prime_log_mem_Icc_mul_star_eq {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : Parameters k) {s m M : ℕ} {κ : P.Φ s → ℕ}
    {W L : ℝ} (hm_two : 2 ≤ m) (hL_seven : 7 ≤ L) (hW_sq : W ^ 2 ≤ L)
    (hκ_mem : ∀ τ : P.Φ s, (κ τ : ℝ) ∈ Set.Icc 1 (exp L))
    (hM_mem : (M : ℝ) ∈ Set.Icc (exp L ^ 20) (exp L ^ 22))
    (h_cond : (P.diffBound s : ℕ) ≤ exp L)
    (h_window : ∀ U ∈ Set.Icc (m * L) (24 * m * L), ∃ p : ℕ,
      p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧ SplitsCompletely (P.E s) p ∧ log p ∈ Set.Icc U (U + W)) :
    ∃ (N : ℕ) (y : 𝓞 (P.E s)), N.Prime ∧ N ≡ 1 [MOD P.q₂ s ^ 2] ∧
      SplitsCompletely (P.E s) N ∧
      log N ∈ Set.Icc (P.logLevelMin s m κ M L) (P.logLevelMin s m κ M L + √L) ∧
      y * star y = N := by
  obtain ⟨N, hN, h_mod, h_split, h_lower, h_upper⟩ :=
    h_window _ (P.logLevelMin_mem_Icc hm_two hL_seven hκ_mem hM_mem h_cond)
  have h_four : 4 ∣ P.q₂ s ^ 2 :=
    calc 4 ∣ P.q₀ := .trans (by norm_num) P.dvd_18480
      _ ∣ P.q₁ s * P.d := (dvd_mul_right P.q₀ (towerDeg s)).mul_right P.d
      _ ∣ P.q₂ s ^ 2 := P.q₁_mul_d_dvd_q₂.pow two_ne_zero
  obtain ⟨y, hy⟩ := P.exists_mul_star_eq_prime s hN (h_mod.of_dvd h_four)
  exact ⟨N, y, hN, h_mod, h_split, ⟨h_lower, by grw [h_upper, le_sqrt_of_sq_le hW_sq]⟩, hy⟩

/-- For any proposition `p`, the value `if p then b else x * b / x₁` (natural-number division) lies
in `[1, b]` if `1 ≤ x ≤ x₁ ≤ b`. -/
lemma ite_mul_div_mem_Icc {x x₁ b : ℕ} (hx : 1 ≤ x) (hx₁ : x ≤ x₁) (hb : x₁ ≤ b) (p : Prop)
    [Decidable p] : (if p then b else x * b / x₁) ∈ Set.Icc 1 b := by
  split_ifs
  exacts [⟨by omega, le_rfl⟩, ⟨Nat.div_pos (hb.trans (Nat.le_mul_of_pos_left b hx)) (by omega),
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right b hx₁)⟩]

lemma exp_five_mul_log {x : ℝ} (hx : 0 < x) : exp (5 * log x) = x ^ 5 := by
  simpa [exp_log hx] using exp_nat_mul (log x) 5

lemma rpow_div_six_pow_six (x : ℕ) (ε : ℝ) : ((x : ℝ) ^ (ε / 6)) ^ 6 = (x : ℝ) ^ ε := by
  simp [← rpow_mul_natCast x.cast_nonneg]

/-! ### Admissible data -/

/-- The admissible data at the integer `x` and the real `W`. The ranks `m`, `r`, the exponent `s`
and the scales `x₁ = ⌊exp W⌋` and `b` are determined by `x` and `W`; the set `T` of `b`-places (in
`row(ς₀)`), the completely split primes `p₀ = g 0`, `p₁ = g 1`, `N`, and the elements `α`, `β` with
`α ᾱ = p₀ p₁` and `β β̄ = N` are any with the listed properties. -/
structure Parameters.IsAdmissibleData {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (x : ℕ) (W : ℝ) (m r s b : ℕ)
    (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (α : 𝓞 P.F) (N : ℕ) (β : 𝓞 (P.E s)) : Prop where
  /-- `m` is the least power of `2` with `m ≥ √x`. -/
  isLeast_m : IsLeast {n : ℕ | (∃ j : ℕ, n = 2 ^ j) ∧ √x ≤ n} m
  /-- `r` is the least power of `3` with `r ≥ x⁵`. -/
  isLeast_r : IsLeast {n : ℕ | (∃ j : ℕ, n = 3 ^ j) ∧ (x : ℝ) ^ 5 ≤ n} r
  /-- `s = 22 log₂ m`. -/
  two_pow_eq : 2 ^ s = m ^ 22
  /-- `b` is the least multiple of `q₁ x₁` that exceeds `exp (W ^ 6)`. -/
  isLeast_b : IsLeast {c : ℕ | P.q₁ s * ⌊exp W⌋₊ ∣ c ∧ exp (W ^ 6) < c} b
  /-- The `b`-places lie in the row of `ς₀ = P.basePlace`. -/
  placeRow_eq_basePlace : ∀ σ ∈ T, P.placeRow s σ = P.basePlace
  /-- The `b`-places are `≡ -1` modulo `q₀`. -/
  placeClass_eq_neg_one : ∀ σ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ = -1
  /-- There are at least `towerDeg s / log b` of them. -/
  towerDeg_le : towerDeg s ≤ #T * log b
  /-- The `b`-places are sparse for the primes up to `k t`, where `k = r + 1 - m` and `t = 5 r`. -/
  sparse : P.IsSparse s ((r + 1 - m) * (5 * r)) T
  /-- `p₀` and `p₁` are prime. -/
  levelPrime_prime (i : Fin 2) : (g i).Prime
  /-- `p₀, p₁ ≡ 1` modulo `q₂²`. -/
  levelPrime_modEq_one (i : Fin 2) : g i ≡ 1 [MOD P.q₂ s ^ 2]
  /-- `p₀` and `p₁` split completely in `P.E s`. -/
  levelPrime_splitsCompletely (i : Fin 2) : SplitsCompletely (P.E s) (g i)
  /-- `p₀ ≠ p₁`. -/
  levelPrime_injective : g.Injective
  /-- `p₀` and `p₁` lie in `[b¹⁰, b¹¹]`. -/
  levelPrime_mem (i : Fin 2) : (g i : ℝ) ∈ Set.Icc ((b : ℝ) ^ 10) ((b : ℝ) ^ 11)
  /-- The norm of `α` is `p₀ p₁`. -/
  α_mul_star : α * star α = g 0 * g 1
  /-- The level `N` is prime. -/
  N_prime : N.Prime
  /-- `N ≡ 1` modulo `q₂²`. -/
  N_modEq_one : N ≡ 1 [MOD P.q₂ s ^ 2]
  /-- `N` splits completely in `P.E s`. -/
  N_splitsCompletely : SplitsCompletely (P.E s) N
  /-- `log N₋ ≤ log N ≤ log N₋ + √(log b)`, for the weights `b` on `T` and `x b / x₁` elsewhere. -/
  log_N_mem :
    let κ (τ : P.Φ s) : ℕ := if τ ∈ T then b else x * b / ⌊exp W⌋₊
    log N ∈ Set.Icc (P.logLevelMin s m κ (g 0 * g 1) (log b))
      (P.logLevelMin s m κ (g 0 * g 1) (log b) + √(log b))
  /-- `β` times its complex conjugate is `N`. -/
  β_mul_star : β * star β = N

/-- The fields of the admissible data `D` are the given values, with `x₁ = ⌊exp W⌋`. The arguments
are those of `Parameters.IsAdmissibleData`. The heterogeneous equality `≍` is used where the type of
a field depends on `D.towerExp`. -/
structure Data.HasFields {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
    (D : Data P) (S : P.SourceProfile) (x : ℕ) (W : ℝ) (m r s b : ℕ)
    (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (α : 𝓞 P.F) (N : ℕ) (β : 𝓞 (P.E s)) : Prop where
  /-- The length of the prime sum is `x`. -/
  natX_eq : D.natX = x
  /-- The scale `x₁` is `⌊exp W⌋`. -/
  natX₁_eq : D.natX₁ = ⌊exp W⌋₊
  /-- The scale `D.natB` is `b`. -/
  natB_eq : D.natB = b
  /-- The rank `D.m` is `m`. -/
  m_eq : D.m = m
  /-- The rank `D.r` is `r`. -/
  r_eq : D.r = r
  /-- The exponent of the tower is `s`. -/
  towerExp_eq : D.towerExp = s
  /-- The set of `b`-places is `T`. -/
  bPlaces_heq : D.bPlaces ≍ T
  /-- The primes `p₀`, `p₁` are `g 0`, `g 1`. -/
  levelPrime_eq : D.levelPrime = g
  /-- The integer of `K` of norm `p₀ p₁` is `α`. -/
  piMBar_eq : D.piMBar = α
  /-- The per-place marked source profile is `S`. -/
  src_eq : D.src = S
  /-- The level is `N`. -/
  N_eq : D.N = N
  /-- The integer of `E_k` whose product with its conjugate is the level is `β`. -/
  piN_heq : D.piN ≍ β

/-- `W` is a large scale for `y` with exponent `n`: `W` is small against `x = exp y` and large
against the parameters, `|discr k|`, `n`, and the multiples of `y` and `y ^ n` listed below; `n` is
so large that `q₂² ≤ W ^ n` for `s ≤ 32 y` (`Parameters.q₂_sq_le`). -/
structure Parameters.IsLargeScale {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (n : ℕ) (y W : ℝ) : Prop where
  /-- `(e W ^ 6) ^ 100 ≤ x`. -/
  log_W_le : 100 * (6 * log W + 1) ≤ y
  /-- `log W` is large against `P.constantBound`. -/
  const_le : 1e12 * P.constantBound ≤ log W
  /-- `W` is large against `y`. -/
  mul_y_le_W : 2e6 * y ≤ W
  /-- `W` is large against the CM exact-norm pigeonhole count `cmPairCount P.F`. -/
  classNumber_le : 2 * cmPairCount P.F + 2 ≤ W
  /-- `W` is large against `|discr k|`. -/
  discr_le : ((NumberField.discr k).natAbs : ℝ) ≤ W
  /-- `n` is positive. -/
  n_pos : 0 < n
  /-- `n` is small against `W`. -/
  add_one_le : n + 1 ≤ W
  /-- `n log W` is large against `log q₂²`. -/
  le_mul_log_W : 99 * P.q₀ * P.d * y ≤ n * log W
  /-- Room for a set of Behrend's type. -/
  pow_le : (5184 * y) ^ n ≤ W
  /-- The loss in the size of that set. -/
  mul_two_pow_le : 7776 * y * n * 2 ^ n ≤ W

/-- For `0 < ε < 1 / 100` there is an `n` such that `W = x ^ (ε / 6)` is a large scale for
`y = log x` with exponent `n` at every large integer `x`. -/
lemma Parameters.exists_eventually_isLargeScale {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : Parameters k) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 100) :
    ∃ n : ℕ, ∀ᶠ x : ℕ in atTop, P.IsLargeScale n (log x) ((x : ℝ) ^ (ε / 6)) := by
  have hε_six : 0 < ε / 6 := by positivity
  obtain ⟨n, hn, hn_pos⟩ : ∃ n : ℕ, 99 * P.q₀ * P.d < n * (ε / 6) ∧ 0 < n := by
    simpa [div_lt_iff₀ hε_six] using exists_nat_gt (99 * P.q₀ * P.d / (ε / 6) ⊔ 0)
  have hW : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ (ε / 6)) atTop atTop :=
    (tendsto_rpow_atTop hε_six).comp tendsto_natCast_atTop_atTop
  have h_pow_le (c : ℝ) (j : ℕ) : ∀ᶠ x : ℕ in atTop, c * log x ^ j ≤ (x : ℝ) ^ (ε / 6) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_rpow_atTop j hε_six).const_mul_left c).eventuallyLE] with x hx
    simpa [abs_of_nonneg (rpow_nonneg x.cast_nonneg _)] using (le_norm_self _).trans hx
  use n
  filter_upwards [eventually_gt_atTop 0, h_pow_le 2e6 1, h_pow_le (5184 ^ n) n,
    h_pow_le (7776 * n * 2 ^ n) 1, hW.eventually_ge_atTop (exp (1e12 * P.constantBound)),
    hW.eventually_ge_atTop (2 * cmPairCount P.F + 2),
    hW.eventually_ge_atTop ((NumberField.discr k).natAbs : ℝ), hW.eventually_ge_atTop (n + 1),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (100 / (1 - 100 * ε))]
    with x hx h_large h_room h_count h_const h_classNumber h_discr hn_le
      (h_small : 100 / (1 - 100 * ε) ≤ log x)
  have h_log : log ((x : ℝ) ^ (ε / 6)) = ε / 6 * log x := log_rpow (mod_cast hx) _
  exact
    { log_W_le := by linarith only [h_log, (div_le_iff₀ (by linarith)).1 h_small]
      const_le := (le_log_iff_exp_le (by positivity)).2 h_const
      mul_y_le_W := by simpa only [pow_one] using h_large
      classNumber_le := h_classNumber, discr_le := h_discr, n_pos := hn_pos, add_one_le := hn_le
      le_mul_log_W := by grw [h_log, hn, mul_assoc]
      pow_le := by rwa [mul_pow]
      mul_two_pow_le := by linarith only [h_count] }

/-- **Subpower-log large scale (`W(x) = exp (C √(log x log log x))`, `C = √(100 q₀ d + 2)`):**
for every totally real `k` and `P : Parameters k`, there is an explicit growing Behrend dimension
`n : ℕ → ℕ` such that the `ε`-independent subpower-log scale
`W x = exp (C √(log x log log x))` (satisfying `W x / log x → ∞` and `W x ^ 6 = x ^ o(1)`) is
eventually a `Parameters.IsLargeScale` for `log x`. -/
lemma Parameters.exists_eventually_isLargeScale_subpower {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : Parameters k) :
    let C : ℝ := Real.sqrt (100 * P.q₀ * P.d + 2)
    let W : ℕ → ℝ := fun x ↦ exp (C * Real.sqrt (log x * log (log x)))
    ∃ n : ℕ → ℕ, ∀ᶠ x : ℕ in atTop, P.IsLargeScale (n x) (log x) (W x) := by
  intro C W
  set M : ℝ := 99 * (P.q₀ : ℝ) * (P.d : ℝ) with hM_def
  have hM_nn : 0 ≤ M := by positivity
  have hC_sq : C ^ 2 = 100 * (P.q₀ : ℝ) * (P.d : ℝ) + 2 :=
    Real.sq_sqrt (by positivity)
  have hC_ge1 : 1 ≤ C := by
    have : (1 : ℝ) ≤ 100 * (P.q₀ : ℝ) * (P.d : ℝ) + 2 := by
      linarith [show (0 : ℝ) ≤ 100 * (P.q₀ : ℝ) * (P.d : ℝ) by positivity]
    simpa [C] using Real.sqrt_le_sqrt this
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge1
  have hM_le_Csq : M + 1 ≤ C ^ 2 := by rw [hC_sq, hM_def]; linarith
  let n : ℕ → ℕ := fun x ↦ ⌈M * log x / (C * Real.sqrt (log x * log (log x)))⌉₊ + 1
  refine ⟨n, ?_⟩
  have h_log : Tendsto (fun x : ℕ ↦ log (x : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_loglog : Tendsto (fun x : ℕ ↦ log (log (x : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp h_log
  set K₀ : ℝ := (601 * C) ^ 2 + 1
  have hK₀_pos : 0 < K₀ := by positivity
  have h_lo : ∀ᶠ x : ℕ in atTop, K₀ * log (log (x : ℝ)) ≤ log (x : ℝ) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) zero_lt_one).const_mul_left K₀
    filter_upwards [h_log.eventually ho.eventuallyLE, h_log.eventually_ge_atTop 1,
      h_loglog.eventually_ge_atTop 0] with x hx hy1 hL0
    have h1 : ‖K₀ * (log (log (x : ℝ))) ^ (1 : ℝ)‖ ≤ ‖(log (x : ℝ)) ^ (1 : ℝ)‖ := hx
    rw [rpow_one, rpow_one, Real.norm_of_nonneg (mul_nonneg hK₀_pos.le hL0),
      Real.norm_of_nonneg (zero_le_one.trans hy1)] at h1
    exact h1
  set L₀ : ℝ := max 100 (max (8 * M * (log 5184 + 1) + log 5184 + 1)
    (max (1e12 * P.constantBound + 1)
      (max (2 * (cmPairCount P.F : ℝ) + 2)
        (max ((NumberField.discr k).natAbs : ℝ) (log 2e6 + log 7776 + 100)))))
  filter_upwards [h_loglog.eventually_ge_atTop L₀, h_lo] with x hL_ge h_K0
  set y : ℝ := log (x : ℝ)
  set L : ℝ := log y
  set s : ℝ := Real.sqrt (y * L)
  have hL_100 : 100 ≤ L := (le_max_left _ _).trans hL_ge
  have hL_pos : 0 < L := by linarith only [hL_100]
  have hy_ge : K₀ * L ≤ y := h_K0
  have hK₀_ge1 : 1 ≤ K₀ := by dsimp only [K₀]; nlinarith only [hC_ge1]
  have hy_pos : 0 < y := by nlinarith only [hy_ge, hK₀_ge1, hL_pos]
  have hs_pos : 0 < s := Real.sqrt_pos.2 (mul_pos hy_pos hL_pos)
  have hs_sq : s ^ 2 = y * L := Real.sq_sqrt (mul_pos hy_pos hL_pos).le
  have h601_s_le_y : 601 * C * s ≤ y := by
    have hsq : (601 * C * s) ^ 2 ≤ y ^ 2 := by
      have h1 : (601 * C) ^ 2 ≤ K₀ := by dsimp only [K₀]; linarith only []
      calc (601 * C * s) ^ 2 = (601 * C) ^ 2 * s ^ 2 := by ring
        _ = (601 * C) ^ 2 * (y * L) := by rw [hs_sq]
        _ ≤ K₀ * (y * L) := by gcongr
        _ = y * (K₀ * L) := by ring
        _ ≤ y * y := by gcongr
        _ = y ^ 2 := by ring
    exact le_of_sq_le_sq hsq hy_pos.le
  have h601_L_le_s : 601 * C * L ≤ s := by
    have hsq : (601 * C * L) ^ 2 ≤ s ^ 2 := by
      have h1 : (601 * C) ^ 2 ≤ K₀ := by dsimp only [K₀]; linarith only []
      calc (601 * C * L) ^ 2 = (601 * C) ^ 2 * L ^ 2 := by ring
        _ ≤ K₀ * L ^ 2 := by gcongr
        _ = (K₀ * L) * L := by ring
        _ ≤ y * L := by gcongr
        _ = s ^ 2 := hs_sq.symm
    exact le_of_sq_le_sq hsq hs_pos.le
  have hL_le_s : L ≤ s := by nlinarith only [h601_L_le_s, hC_ge1, hL_pos]
  have hs_100 : 100 ≤ s := hL_100.trans hL_le_s
  have hCs_ge_s : s ≤ C * s := by nlinarith only [hC_ge1, hs_pos]
  have hCs_ge_100 : 100 ≤ C * s := hs_100.trans hCs_ge_s
  have hCs_ge_L : L ≤ C * s := hL_le_s.trans hCs_ge_s
  have hCs_pos : 0 < C * s := mul_pos hC_pos hs_pos
  have hW_eq : W x = exp (C * s) := rfl
  have hlogW : log (W x) = C * s := by rw [hW_eq, Real.log_exp]
  have hn_pos : 0 < n x := Nat.succ_pos _
  have hn_cast : (n x : ℝ) = (⌈M * y / (C * s)⌉₊ : ℝ) + 1 := by simp [n, y, L, s]
  have hn_ge : M * y / (C * s) ≤ (n x : ℝ) := by
    rw [hn_cast]
    linarith only [Nat.le_ceil (M * y / (C * s))]
  have hn_le : (n x : ℝ) ≤ M * y / (C * s) + 2 := by
    rw [hn_cast]
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ M * y / (C * s) by positivity)
    linarith only [hlt]
  have hy_div_s : y / s = s / L := by
    rw [div_eq_div_iff hs_pos.ne' hL_pos.ne', ← sq, hs_sq]
  have hMy_div_Cs : M * y / (C * s) = (M / C) * (s / L) := by
    calc M * y / (C * s) = (M / C) * (y / s) := by ring
      _ = (M / C) * (s / L) := by rw [hy_div_s]
  have h_rest1 : 8 * M * (log 5184 + 1) + log 5184 + 1 ≤ L :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
  have h_rest2 : 1e12 * P.constantBound + 1 ≤ L :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge
  have h_rest3 : 2 * (cmPairCount P.F : ℝ) + 2 ≤ L :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans hL_ge
  have h_rest4 : ((NumberField.discr k).natAbs : ℝ) ≤ L :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans hL_ge
  have h_rest5 : log 2e6 + log 7776 + 100 ≤ L :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans hL_ge
  have hlog5184_nn : 0 ≤ log 5184 := Real.log_nonneg (by norm_num)
  have hlog2e6_nn : 0 ≤ log 2e6 := Real.log_nonneg (by norm_num)
  have hlog7776_nn : 0 ≤ log 7776 := Real.log_nonneg (by norm_num)
  have hM_div_L : M / L ≤ 1 / 8 := by
    rw [div_le_iff₀ hL_pos]
    nlinarith only [h_rest1, hM_nn, hlog5184_nn]
  have h_n_le_Cs : (n x : ℝ) + 1 ≤ C * s := by
    have h1 : (M / C) * (s / L) ≤ s / (8 * C) := by
      calc (M / C) * (s / L) = (M / L) * (s / C) := by ring
        _ ≤ (1 / 8) * (s / C) := mul_le_mul_of_nonneg_right hM_div_L (by positivity)
        _ = s / (8 * C) := by ring
    have h2 : s / (8 * C) ≤ C * s / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hCsq1 : 1 ≤ C * C := by nlinarith only [hC_ge1]
      nlinarith only [hCsq1, hs_pos]
    rw [hMy_div_Cs] at hn_le
    linarith only [hn_le, h1, h2, hCs_ge_100]
  exact {
    log_W_le := by rw [hlogW]; linarith only [h601_s_le_y, hCs_ge_100]
    const_le := by rw [hlogW]; linarith only [h_rest2, hCs_ge_L]
    mul_y_le_W := by
      rw [hW_eq, ← Real.log_le_iff_le_exp (mul_pos (by norm_num) hy_pos),
        Real.log_mul (by norm_num) hy_pos.ne']
      change log 2e6 + L ≤ C * s
      nlinarith only [h_rest5, hlog7776_nn, h601_L_le_s, hC_ge1, hL_pos, hCs_ge_s]
    classNumber_le := by
      rw [hW_eq]
      exact (show 2 * (cmPairCount P.F : ℝ) + 2 ≤ C * s + 1 by linarith only [h_rest3, hCs_ge_L]).trans
        (add_one_le_exp _)
    discr_le := by
      rw [hW_eq]
      exact (show ((NumberField.discr k).natAbs : ℝ) ≤ C * s + 1 by linarith only [h_rest4, hCs_ge_L]).trans
        (add_one_le_exp _)
    n_pos := hn_pos
    add_one_le := by
      rw [hW_eq]
      exact h_n_le_Cs.trans (by linarith only [add_one_le_exp (C * s)])
    le_mul_log_W := by
      rw [hlogW, ← hM_def]
      exact (div_le_iff₀ hCs_pos).1 hn_ge
    pow_le := by
      rw [hW_eq, ← Real.log_le_iff_le_exp (pow_pos (mul_pos (by norm_num) hy_pos) _),
        Real.log_pow, Real.log_mul (by norm_num) hy_pos.ne']
      change (n x : ℝ) * (log 5184 + L) ≤ C * s
      have hterm1 : (M / C) * (s / L) * L = (M / C) * s := by field_simp [hL_pos.ne']
      have hterm2 : (M / C) * (s / L) * log 5184 ≤ s / (8 * C) := by
        have h1 : M * log 5184 / L ≤ 1 / 8 := by
          rw [div_le_iff₀ hL_pos]; nlinarith only [h_rest1, hM_nn, hlog5184_nn]
        calc (M / C) * (s / L) * log 5184 = (M * log 5184 / L) * (s / C) := by ring
          _ ≤ (1 / 8) * (s / C) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = s / (8 * C) := by ring
      have hterm3 : 2 * (log 5184 + L) ≤ s / (8 * C) := by
        have h1 : log 5184 + L ≤ 2 * L := by nlinarith only [h_rest1, hM_nn, hlog5184_nn]
        have h2 : 4 * L * (8 * C) ≤ s := by nlinarith only [h601_L_le_s, hC_pos, hL_pos]
        exact (by linarith only [h1] : 2 * (log 5184 + L) ≤ 4 * L).trans ((le_div_iff₀ (by positivity)).2 h2)
      have hsum : (M / C) * s + s / (8 * C) + s / (8 * C) ≤ C * s := by
        have h1 : (M + 1 / 4) / C ≤ C := (div_le_iff₀ hC_pos).2 (by linarith only [hM_le_Csq])
        calc (M / C) * s + s / (8 * C) + s / (8 * C) = ((M + 1 / 4) / C) * s := by ring
          _ ≤ C * s := mul_le_mul_of_nonneg_right h1 hs_pos.le
      rw [hMy_div_Cs] at hn_le
      calc (n x : ℝ) * (log 5184 + L)
          ≤ ((M / C) * (s / L) + 2) * (log 5184 + L) :=
            mul_le_mul_of_nonneg_right hn_le (by linarith only [hlog5184_nn, hL_pos])
        _ = (M / C) * (s / L) * L + (M / C) * (s / L) * log 5184 + 2 * (log 5184 + L) := by ring
        _ ≤ (M / C) * s + s / (8 * C) + s / (8 * C) := by
            rw [hterm1]; linarith only [hterm2, hterm3]
        _ ≤ C * s := hsum
    mul_two_pow_le := by
      have hn_posR : (0 : ℝ) < n x := Nat.cast_pos.2 hn_pos
      have h_lhs_pos : 0 < 7776 * y * (n x : ℝ) * 2 ^ n x := by positivity
      rw [hW_eq, ← Real.log_le_iff_le_exp h_lhs_pos,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) hn_posR.ne',
        Real.log_mul (by norm_num) hy_pos.ne', Real.log_pow]
      change log 7776 + L + log (n x : ℝ) + (n x : ℝ) * log 2 ≤ C * s
      have hlogn : log (n x : ℝ) ≤ (n x : ℝ) := by
        linarith only [Real.log_le_sub_one_of_pos hn_posR]
      have hlog2 : log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
      have h_n2 : log (n x : ℝ) + (n x : ℝ) * log 2 ≤ 2 * (n x : ℝ) := by
        nlinarith only [hlogn, hlog2, hn_posR]
      have h_2n : 2 * (n x : ℝ) ≤ C * s / 2 := by
        rw [hMy_div_Cs] at hn_le
        have h1 : (M / C) * (s / L) ≤ C * s / 8 := by
          have h1a : (M / C) * (s / L) = (M / L) * (s / C) := by ring
          rw [h1a]
          have h1b : (M / L) * (s / C) ≤ (1 / 8) * (s / C) :=
            mul_le_mul_of_nonneg_right hM_div_L (by positivity)
          have h1c : s / C ≤ C * s := by
            rw [div_le_iff₀ hC_pos]
            have hCsq1 : 1 ≤ C * C := by nlinarith only [hC_ge1]
            nlinarith only [hCsq1, hs_pos]
          linarith only [h1b, h1c]
        linarith only [hn_le, h1, hCs_ge_100]
      nlinarith only [h_rest5, hlog2e6_nn, h_n2, h_2n, h601_L_le_s, hC_ge1, hL_pos, hCs_ge_s] }

namespace Parameters.IsLargeScale

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
  {P : Parameters k} {n s : ℕ} {y W : ℝ}

/-- A large scale `W` (`Parameters.IsLargeScale`) is at least `1`. -/
lemma one_le (h_scale : P.IsLargeScale n y W) : 1 ≤ W := by
  linarith [h_scale.add_one_le, n.cast_nonneg (α := ℝ)]

/-- If `W` is a large scale for `y` (`Parameters.IsLargeScale`), then `100 ≤ y`. -/
lemma hundred_le (h_scale : P.IsLargeScale n y W) : 100 ≤ y := by
  linarith [h_scale.log_W_le, log_nonneg h_scale.one_le]

/-- At a large scale `W`, the modulus `q₂³ = P.q₂ s ^ 3` is at most `W ^ n` for `s ≤ 32 y`. -/
lemma q₂_cube_le (h_scale : P.IsLargeScale n y W) (hs : s ≤ 32 * y) : (P.q₂ s ^ 3 : ℕ) ≤ W ^ n :=
  P.q₂_cube_le (by linarith [h_scale.hundred_le]) (one_pos.trans_le h_scale.one_le) hs
    h_scale.le_mul_log_W

/-- At a large scale `W`, the modulus `q₂² = P.q₂ s ^ 2` is at most `W ^ n` for `s ≤ 32 y`. -/
lemma q₂_sq_le (h_scale : P.IsLargeScale n y W) (hs : s ≤ 32 * y) : (P.q₂ s ^ 2 : ℕ) ≤ W ^ n :=
  P.q₂_sq_le (by linarith [h_scale.hundred_le]) (one_pos.trans_le h_scale.one_le) hs
    h_scale.le_mul_log_W

/-- At a large scale `W`, `q₁ d ≤ W ^ n` for `s ≤ 32 y`, as `q₁ d` divides `q₂²`. -/
lemma q₁_mul_d_le (h_scale : P.IsLargeScale n y W) (hs : s ≤ 32 * y) :
    (P.q₁ s * P.d : ℕ) ≤ W ^ n := by
  grw [Nat.le_of_dvd (NeZero.pos _) (P.q₁_mul_d_dvd_q₂.pow two_ne_zero), h_scale.q₂_sq_le hs]

/-- At a large scale `W`, `2 ^ s ≤ W ^ n` for `s ≤ 32 y`, as `2 ^ s` divides `q₁ d`. -/
lemma two_pow_le (h_scale : P.IsLargeScale n y W) (hs : s ≤ 32 * y) : 2 ^ s ≤ W ^ n :=
  (h_scale.q₁_mul_d_le hs).trans' <| mod_cast Nat.le_of_dvd (mul_pos (NeZero.pos _) P.d_prime.pos)
    (((pow_dvd_pow 2 s.le_succ).trans P.two_pow_dvd_q₁).mul_right P.d)

/-- At a large scale `W`, if `s ≤ 32 y` and `W ^ 6 ≤ L`, then
`P.diffBound s = |discr k| * (P.q₁ s * P.d) ≤ exp L`. -/
lemma diffBound_le_exp (h_scale : P.IsLargeScale n y W) (hs : s ≤ 32 * y) {L : ℝ} (hL : W ^ 6 ≤ L) :
    (P.diffBound s : ℕ) ≤ exp L := by
  have hW : 0 ≤ W := zero_le_one.trans h_scale.one_le
  have hW_le_exp : W ≤ exp W := by linarith [add_one_le_exp W]
  calc (P.diffBound s : ℝ) = ((NumberField.discr k).natAbs : ℝ) * (P.q₁ s * P.d : ℕ) := by
        simp [Parameters.diffBound]
    _ ≤ W * W ^ n := mul_le_mul h_scale.discr_le (h_scale.q₁_mul_d_le hs) (by positivity) hW
    _ ≤ exp W * W ^ n := mul_le_mul_of_nonneg_right hW_le_exp (by positivity)
    _ = W ^ n * exp W := mul_comm _ _
    _ ≤ exp (W ^ 6) := pow_mul_exp_le_exp_pow_six h_scale.one_le h_scale.add_one_le
    _ ≤ exp L := exp_le_exp.2 hL

/-- Let `W` be a large scale for `y` with exponent `n` under the parameters `P`
(`Parameters.IsLargeScale`). If `s ≤ 32 y` and `W ^ 6 ≤ L`, then `P.q₁ s * P.d ≤ exp L`. -/
lemma q₁_mul_d_le_exp (h_scale : P.IsLargeScale n y W) (hs : s ≤ 32 * y) {L : ℝ} (hL : W ^ 6 ≤ L) :
    (P.q₁ s * P.d : ℕ) ≤ exp L :=
  (Nat.cast_le.2 (show P.q₁ s * P.d ≤ P.diffBound s from
    Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 (discr_ne_zero k)))).trans
    (h_scale.diffBound_le_exp hs hL)

/-- Let the real `W` be a large scale for the real `y`, and let `s` be a natural number with
`s ≤ 32 y`. The least multiple `b` of `P.q₁ s * ⌊exp W⌋` above `exp (W ^ 6)` is positive, in the
form `exp (log b) = b`; it has `log b` in `[W ^ 6, W ^ 6 + 1]` and `log log b` in
`[6 log W, 6 log W + 1]`. -/
lemma exists_isLeast_dvd_log_log_mem_Icc (h_scale : P.IsLargeScale n y W) (hs : s ≤ 32 * y) :
    ∃ b : ℕ, IsLeast {c : ℕ | P.q₁ s * ⌊exp W⌋₊ ∣ c ∧ exp (W ^ 6) < c} b ∧
      exp (log b) = b ∧
      log b ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) ∧
      log (log b) ∈ Set.Icc (6 * log W) (6 * log W + 1) := by
  have hq₁_le : P.q₁ s ≤ W ^ n := by
    grw [Nat.le_mul_of_pos_right (P.q₁ s) P.d_prime.pos, h_scale.q₁_mul_d_le hs]
  obtain ⟨b, ⟨⟨hb_dvd, hb_lt⟩, hb_min⟩, h_log⟩ :=
    New.exists_isLeast_dvd_log_log_mem_Icc (NeZero.pos (P.q₁ s)) h_scale.one_le h_scale.add_one_le
      hq₁_le
  exact ⟨b, ⟨⟨hb_dvd, hb_lt⟩, hb_min⟩, exp_log ((exp_pos (W ^ 6)).trans hb_lt), h_log⟩

end Parameters.IsLargeScale

/-- Let `W` be a large scale for `log x`, and let admissible data at `x` and `W` be given. There is
a `D : Data P` whose fields equal the given objects (`Data.HasFields`), with `W - 1 ≤ D.logX₁` and
`D.logB ∈ [W ^ 6, W ^ 6 + 1]`. -/
lemma Parameters.IsAdmissibleData.exists_hasFields {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] {P : Parameters k} {x n m r s b N : ℕ} {W : ℝ}
    {T : Finset (P.Φ s)} {g : Fin 2 → ℕ} {α : 𝓞 P.F} {β : 𝓞 (P.E s)}
    (S : P.SourceProfile)
    (h_adm : P.IsAdmissibleData x W m r s b T g α N β) (h_scale : P.IsLargeScale n (log x) W) :
    ∃ D : Data P,
      D.HasFields S x W m r s b T g α N β ∧
      W - 1 ≤ D.logX₁ ∧
      D.logB ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) := by
  have hW_one : 1 ≤ W := h_scale.one_le
  have hy : 100 ≤ log x := h_scale.hundred_le
  have hx_pos : (0 : ℝ) < x := by linarith [log_le_self x.cast_nonneg]
  obtain ⟨m', r', s', hm, hr, hm_upper, hr_upper, ⟨e, hm_pow, hs_eq⟩, hr_pow, hs⟩ :=
    exists_isLeast_two_pow_three_pow (y := log x) (by linarith)
  obtain rfl : m = m' := h_adm.isLeast_m.unique (by simpa [exp_half, exp_log hx_pos] using hm)
  obtain rfl : r = r' := h_adm.isLeast_r.unique (by simpa [exp_five_mul_log hx_pos] using hr)
  obtain rfl : s = s' := Nat.pow_right_injective le_rfl <|
    show 2 ^ s = 2 ^ s' by rw [h_adm.two_pow_eq, hs_eq, pow_mul, ← hm_pow]
  obtain ⟨b', hb, hb_eq, h_log_b, h_log_log_lower, h_log_log_upper⟩ :=
    h_scale.exists_isLeast_dvd_log_log_mem_Icc hs
  obtain rfl : b = b' := h_adm.isLeast_b.unique hb
  obtain ⟨⟨-, hm_lower : exp (log x / 2) ≤ m⟩, -⟩ := hm
  obtain ⟨⟨-, hr_lower : exp (5 * log x) ≤ r⟩, -⟩ := hr
  obtain ⟨⟨hb_dvd : P.q₁ s * ⌊exp W⌋₊ ∣ b, -⟩, -⟩ := hb
  obtain ⟨hx₁_lower : W - 1 ≤ log ⌊exp W⌋₊, hx₁_upper : log ⌊exp W⌋₊ ≤ W⟩ :=
    log_floor_exp_mem_Icc (zero_le_one.trans hW_one)
  have hb_large : 2e8 * W ≤ log b := by
    nlinarith only [pow_le_pow_right₀ hW_one (by norm_num : 2 ≤ 6), h_log_b.1, h_scale.mul_y_le_W,
      hy]
  have h_log_log : log (log ⌊exp W⌋₊) ≤ log W :=
    log_le_log (by linarith [h_scale.mul_y_le_W]) hx₁_upper
  let D : Data P :=
    { h_adm with
      m, r, towerExp := s, levelPrime := g, N
      natX := x, natX₁ := ⌊exp W⌋₊, natB := b
      logX := log x, logX₁ := log ⌊exp W⌋₊, logB := log b
      bPlaces := T, piMBar := α, src := S, piN := β
      levelPrime_prime := h_adm.levelPrime_prime
      levelPrime_modEq_one_q₂_sq := h_adm.levelPrime_modEq_one
      levelPrime_splitsCompletely := h_adm.levelPrime_splitsCompletely
      levelPrime_injective := h_adm.levelPrime_injective
      N_modEq_one_q₂_sq := h_adm.N_modEq_one
      N_splitsCompletely := h_adm.N_splitsCompletely
      weight τ := if τ ∈ T then b else x * b / ⌊exp W⌋₊
      exp_logX := exp_log hx_pos
      exp_logX₁ := exp_log (mod_cast Nat.floor_pos.2 (one_le_exp (by linarith)))
      exp_logB := hb_eq
      constantBound_le := by linarith [h_scale.const_le, log_nonneg hW_one]
      mul_log_logB_le_logX := by linarith [h_scale.log_W_le]
      logX_le_logX₁ := by linarith [h_scale.mul_y_le_W]
      logX₁_le_logB := by linarith
      log_logX₁_le_log_logB := by linarith
      m_mem := ⟨hm_lower, hm_upper⟩, r_mem := ⟨hr_lower, hr_upper⟩
      exists_m_eq_two_pow := ⟨e, hm_pow, hs_eq⟩, exists_r_eq_three_pow := hr_pow
      towerExp_le := hs, dvd_natB := hb_dvd, weight_eq _ := rfl
      placeRow_of_mem_bPlaces := h_adm.placeRow_eq_basePlace
      placeClass_of_mem_bPlaces := h_adm.placeClass_eq_neg_one
      towerDeg_le_card_bPlaces_mul := h_adm.towerDeg_le
      levelPrime_mem i := by simpa only [hb_eq] using h_adm.levelPrime_mem i
      piMBar_mul_star := h_adm.α_mul_star, piN_mul_star := h_adm.β_mul_star }
  have h_fields : D.HasFields S x W m r s b T g α N β :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, .rfl, rfl, rfl, rfl, rfl, .rfl⟩
  exact ⟨D, h_fields, hx₁_lower, h_log_b⟩

/-- **Admissible data are fields of the data.** Let `0 < ε < 1 / 100`. For every large enough
integer `x`, any admissible data (`Parameters.IsAdmissibleData`) at `x` and `W = x ^ (ε / 6)` are
the fields of some `D : Data P` (`Data.HasFields`) with prescribed source profile `S`. -/
theorem eventually_exists_data_of_isAdmissibleData {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : Parameters k) (S : P.SourceProfile) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, ∀ (m r s b : ℕ) (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (α : 𝓞 P.F) (N : ℕ)
      (β : 𝓞 (P.E s)), P.IsAdmissibleData x ((x : ℝ) ^ (ε / 6)) m r s b T g α N β →
      ∃ D : Data P,
        D.HasFields S x ((x : ℝ) ^ (ε / 6)) m r s b T g α N β ∧
        (x : ℝ) ^ (ε / 6) - 1 ≤ D.logX₁ ∧
        D.logB ∈ Set.Icc ((x : ℝ) ^ ε) ((x : ℝ) ^ ε + 1) := by
  obtain ⟨n, h_scale⟩ := P.exists_eventually_isLargeScale hε hε_lt
  filter_upwards [h_scale] with x hx m r s b T g α N β h_adm
  simpa only [rpow_div_six_pow_six] using h_adm.exists_hasFields S hx

/-- Build admissible data with a specified principal-level selector. The terminal
window is evaluated after selecting the actual level product, and the predicate `Q`
on the selected pair and its norm factor is retained on the returned datum. -/
lemma Parameters.IsLargeScale.exists_isAdmissibleData_of_level_selector {k : Type} [Field k]
    [NumberField k] [IsTotallyReal k] {P : Parameters k} {x n : ℕ} {W : ℝ}
    (h_scale : P.IsLargeScale n (log x) W)
    (h_window : ∀ e : ℕ, 1 < e → ((P.q₀ * P.d : ℕ) : ℝ) ^ e ≤ W ^ (n + 7) →
      ∀ U ∈ Set.Icc W (W ^ (n + 7)), ∃ p : ℕ,
        p.Prime ∧ p ≡ 1 [MOD (P.q₀ * P.d) ^ e] ∧ SplitsCompletely (galoisClosureC P.F) p ∧
        log p ∈ Set.Icc U (U + W))
    (Q : ℕ → ℝ → ℕ → ℕ → 𝓞 P.F → Prop)
    (select : ∀ (s : ℕ), s ≤ 32 * log x → ∀ L ∈ Set.Icc (W ^ 6) (W ^ 6 + 1),
      (∀ U ∈ Set.Icc (10 * L) (11 * L), ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧
        SplitsCompletely (P.E s) p ∧ log p ∈ Set.Icc U (U + W)) →
      ∃ (p r : ℕ) (α : 𝓞 P.F), p ≠ r ∧ P.IsPrincipalLevelPrime s L p ∧
        P.IsPrincipalLevelPrime s L r ∧ α * star α = p * r ∧ Q s L p r α) :
    ∃ (m r s b : ℕ) (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (α : 𝓞 P.F) (N : ℕ) (β : 𝓞 (P.E s)),
      P.IsAdmissibleData x W m r s b T g α N β ∧ Q s (log b) (g 0) (g 1) α := by
  have hW_one : 1 ≤ W := h_scale.one_le
  have hW_pos : 0 < W := by linarith
  have hy : 100 ≤ log x := h_scale.hundred_le
  have h_large : 2e6 * log x ≤ W := h_scale.mul_y_le_W
  have hx_pos : (0 : ℝ) < x := by linarith [log_le_self x.cast_nonneg]
  have hW_le : W ≤ exp (log x / 2) :=
    (log_le_iff_le_exp hW_pos).1 (by linarith [log_nonneg hW_one, h_scale.log_W_le])
  obtain ⟨m, r, s, hm, hr, -, hr_upper, ⟨e, hm_pow, hs_eq⟩, -, hs⟩ :=
    exists_isLeast_two_pow_three_pow (y := log x) (by linarith)
  have h_pow : 2 ^ s = m ^ 22 := by rw [hm_pow, hs_eq, pow_mul]
  have h_two_pow : 2 ^ s ≤ W ^ n := h_scale.two_pow_le hs
  have hm_le : m ≤ W ^ n :=
    h_two_pow.trans' (mod_cast (Nat.le_self_pow (by norm_num) m).trans h_pow.ge)
  have hm_lower : exp (log x / 2) ≤ m := hm.1.2
  obtain ⟨T, h_row_T, h_class_T, h_card, h_sparse⟩ :=
    P.exists_isSparse_of_ranks (by linarith) h_scale.n_pos hm_lower hr_upper h_pow hs hW_le
      h_two_pow (by linarith) h_scale.pow_le h_scale.mul_two_pow_le
  obtain ⟨b, hb, hb_eq, hL, -⟩ := h_scale.exists_isLeast_dvd_log_log_mem_Icc hs
  set L : ℝ := log b
  have hL_sq : W ^ 2 ≤ L := (pow_le_pow_right₀ hW_one (by norm_num)).trans hL.1
  have hL_large : 2e8 * W ≤ L := by nlinarith only [hL_sq, h_large, hy]
  have hm_mul : L ≤ m * L := le_mul_of_one_le_left (by linarith) (by linarith)
  have hx_le : x ≤ ⌊exp W⌋₊ := Nat.le_floor ((log_le_iff_le_exp hx_pos).1 (by linarith))
  have hb_ge : ⌊exp W⌋₊ ≤ b :=
    Nat.le_of_dvd (mod_cast (exp_pos L).trans_eq hb_eq) (dvd_of_mul_left_dvd hb.1.1)
  let κ (τ : P.Φ s) : ℕ := if τ ∈ T then b else x * b / ⌊exp W⌋₊
  have hκ (τ : P.Φ s) : (κ τ : ℝ) ∈ Set.Icc 1 (exp L) := by
    simpa [hb_eq] using ite_mul_div_mem_Icc (mod_cast hx_pos) hx_le hb_ge (τ ∈ T)
  replace h_window (U : ℝ) (h_lower : L ≤ U) (h_upper : U ≤ 24 * m * L) :
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧ SplitsCompletely (P.E s) p ∧
        log p ∈ Set.Icc U (U + W) := by
    have h_top : 24 * L ≤ W ^ 7 := by
      nlinarith only [hL.2, one_le_pow₀ (n := 6) hW_one, h_large, hy]
    have h_modulus : (P.q₂ s ^ 2 : ℕ) ≤ W ^ (n + 7) :=
      (h_scale.q₂_sq_le hs).trans (pow_le_pow_right₀ hW_one (n.le_add_right 7))
    have h_U : U ∈ Set.Icc W (W ^ (n + 7)) := ⟨by linarith, by
      calc U ≤ m * (24 * L) := by linarith
        _ ≤ W ^ (n + 7) := by grw [hm_le, h_top, pow_add]⟩
    have h_modulus' : ((P.q₀ * P.d : ℕ) : ℝ) ^ ((s + 6) * 2) ≤ W ^ (n + 7) := by
      simpa [Parameters.q₂, ← pow_mul] using h_modulus
    obtain ⟨p, hp, h_mod', h_gal, h_log⟩ := h_window ((s + 6) * 2) (by omega) h_modulus' U h_U
    have h_mod : p ≡ 1 [MOD P.q₂ s ^ 2] := by simpa [Parameters.q₂, ← pow_mul] using h_mod'
    exact ⟨p, hp, h_mod, P.splitsCompletely_E_of_modEq_one hp h_mod h_gal, h_log⟩
  obtain ⟨p₀, p₁, α, h_ne, hp₀, hp₁, h_norm, hQ⟩ := select s hs L hL
    fun U hU ↦ h_window U (by linarith [hU.1]) (by linarith [hU.2])
  have hg : ∀ i : Fin 2, P.IsPrincipalLevelPrime s L (![p₀, p₁] i) :=
    Fin.forall_fin_two.2 ⟨hp₀, hp₁⟩
  have hm_two : 2 ≤ m := mod_cast (by linarith : (2 : ℝ) ≤ m)
  obtain ⟨N, β, hN, hN_mod, hN_split, hN_log, hβ⟩ := P.exists_prime_log_mem_Icc_mul_star_eq hm_two
    (by linarith) hL_sq hκ (hp₀.mul_mem_Icc hp₁) (h_scale.diffBound_le_exp hs hL.1)
    fun U hU ↦ h_window U (hm_mul.trans hU.1) hU.2
  exact ⟨m, r, s, b, T, ![p₀, p₁], α, N, β,
    { isLeast_m := by simpa [exp_half, exp_log hx_pos] using hm
      isLeast_r := by simpa [exp_five_mul_log hx_pos] using hr
      two_pow_eq := h_pow, isLeast_b := hb
      placeRow_eq_basePlace := h_row_T
      placeClass_eq_neg_one := h_class_T, towerDeg_le := by grw [h_card, hL.1]
      sparse := h_sparse
      levelPrime_prime i := (hg i).prime, levelPrime_modEq_one i := (hg i).modEq_one
      levelPrime_splitsCompletely i := (hg i).splitsCompletely
      levelPrime_injective := Matrix.injective_pair_iff_ne.2 h_ne
      levelPrime_mem i := by simpa only [hb_eq] using (hg i).mem_Icc
      α_mul_star := h_norm
      N_prime := hN, N_modEq_one := hN_mod, N_splitsCompletely := hN_split
      log_N_mem := hN_log, β_mul_star := hβ }, hQ⟩

/-- Let `W` be a large scale for `y = log x` with exponent `n`. Let the windows `[U, U + W]` with
`W ≤ U ≤ W ^ (n + 7)` hold logarithms of primes `≡ 1` modulo `(q₀ d) ^ e ≤ W ^ (n + 7)` (`e > 1`)
that split completely in the fixed Galois closure `galoisClosureC P.F` (`thm:window`). Then
admissible data exist at `x` and `W`, with all three primes splitting completely in `P.E s`. -/
lemma Parameters.IsLargeScale.exists_isAdmissibleData {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] {P : Parameters k} {x n : ℕ} {W : ℝ}
    (h_scale : P.IsLargeScale n (log x) W)
    (h_window : ∀ e : ℕ, 1 < e → ((P.q₀ * P.d : ℕ) : ℝ) ^ e ≤ W ^ (n + 7) →
      ∀ U ∈ Set.Icc W (W ^ (n + 7)), ∃ p : ℕ,
        p.Prime ∧ p ≡ 1 [MOD (P.q₀ * P.d) ^ e] ∧ SplitsCompletely (galoisClosureC P.F) p ∧
        log p ∈ Set.Icc U (U + W)) :
    ∃ (m r s b : ℕ) (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (α : 𝓞 P.F) (N : ℕ) (β : 𝓞 (P.E s)),
      P.IsAdmissibleData x W m r s b T g α N β := by
  obtain ⟨m, r, s, b, T, g, α, N, β, hadm, _⟩ := h_scale.exists_isAdmissibleData_of_level_selector
    h_window (fun _ _ _ _ _ ↦ True) (by
      intro s _ L hL hwin
      have hW := h_scale.one_le
      have hc : (2 * cmPairCount P.F + 2) * W ≤ L := calc
        _ ≤ W * W := mul_le_mul_of_nonneg_right h_scale.classNumber_le (by linarith)
        _ ≤ W ^ 6 := by simpa only [← sq] using pow_le_pow_right₀ hW (by decide : 2 ≤ 6)
        _ ≤ L := hL.1
      obtain ⟨p, r, α, hne, hp, hr, hn⟩ := P.exists_prime_pair_norm s (by linarith) hc hwin
      exact ⟨p, r, α, hne, hp, hr, hn, trivial⟩)
  exact ⟨m, r, s, b, T, g, α, N, β, hadm⟩

/-- **Fixed-Galois-base split-prime window discharge from `IsLargeScale`:**
for ANY fixed Galois base `B / ℚ` (e.g. `galoisClosureC P.F` or any fixed radical base `B` of
`t14-window-proof-audit.md`) and ANY large-scale sequence `(n, W)`, every modulus `q ≥ 1` with
`q ≤ W x ^ (n x + 7)` (covering both `P.q₂ s ^ 2` and `P.q₂ s ^ 3`) and every
`U ∈ [W x, W x ^ (n x + 7)]` admits a prime `p ≡ 1 [MOD q]` splitting completely in `B` with
`log p ∈ [U, U + W x]`, routed directly through `SplitPrimeWindows.exists_split_prime_modEq_one_log_mem_of_window_scale`. -/
lemma eventually_window_of_isLargeScale_of_galois (B : Type) [Field B] [NumberField B]
    [IsGalois ℚ B] {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (n : ℕ → ℕ) (W : ℕ → ℝ)
    (h_scale : ∀ᶠ x : ℕ in atTop, P.IsLargeScale (n x) (log x) (W x)) :
    ∀ᶠ x : ℕ in atTop, ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ W x ^ (n x + 7) →
      ∀ U ∈ Set.Icc (W x) (W x ^ (n x + 7)), ∃ p : ℕ,
        p.Prime ∧ p ≡ 1 [MOD q] ∧ SplitsCompletely B p ∧
        log p ∈ Set.Icc U (U + W x) := by
  obtain ⟨C₀, hC₀_pos, h_exp_win⟩ := exists_split_prime_modEq_one_log_mem_explicit B
  have h_log : Tendsto (fun x : ℕ ↦ 2e6 * log (x : ℝ)) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  have hW_top : Tendsto W atTop atTop :=
    tendsto_atTop_mono' atTop (h_scale.mono fun x hx ↦ hx.mul_y_le_W) h_log
  have h_o_real : ∀ᶠ w : ℝ in atTop, 361 * C₀ * (log w) ^ 4 ≤ w := by
    filter_upwards [((isLittleO_log_rpow_rpow_atTop (4 : ℝ) one_pos).const_mul_left (361 * C₀)).eventuallyLE,
      eventually_ge_atTop (1 : ℝ)] with w hw hw1
    have h1 : ‖361 * C₀ * (log w) ^ (4 : ℝ)‖ ≤ ‖w ^ (1 : ℝ)‖ := hw
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one,
      Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (Real.log_nonneg hw1) 4)),
      Real.norm_of_nonneg (zero_le_one.trans hw1)] at h1
    exact h1
  filter_upwards [h_scale, hW_top.eventually h_o_real, hW_top.eventually_ge_atTop (exp 1)]
    with x hx h_quad hWe q _ hq U hU
  have hlogW_ge1 : 1 ≤ log (W x) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hWe
  have hn_le : (n x : ℝ) ≤ 2 * log (W x) := by
    have h100 : 100 ≤ log x := hx.hundred_le
    have hn1 : (1 : ℝ) ≤ n x := Nat.one_le_cast.2 hx.n_pos
    have h2pow_le : (2 : ℝ) ^ n x ≤ W x := by
      have h_mul : (2 : ℝ) ^ n x ≤ 7776 * log x * (n x : ℝ) * 2 ^ n x := by
        have h_coeff : (1 : ℝ) ≤ 7776 * log x * (n x : ℝ) := by nlinarith only [h100, hn1]
        nlinarith only [h_coeff, pow_pos (two_pos : (0 : ℝ) < 2) (n x)]
      exact h_mul.trans hx.mul_two_pow_le
    have h_log2 : (n x : ℝ) * log 2 ≤ log (W x) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos two_pos _) h2pow_le
    have h_half : (1 / 2 : ℝ) ≤ log 2 := by linarith only [Real.log_two_gt_d9]
    nlinarith only [h_log2, h_half, hn1]
  have h_lin : 2 * ((n x + 7 : ℕ) : ℝ) * log (W x) + 1 ≤ 19 * (log (W x)) ^ 2 := by
    push_cast
    nlinarith only [hn_le, hlogW_ge1]
  have h_thresh : C₀ * (2 * ((n x + 7 : ℕ) : ℝ) * log (W x) + 1) ^ 2 ≤ W x := by
    calc C₀ * (2 * ((n x + 7 : ℕ) : ℝ) * log (W x) + 1) ^ 2
        ≤ C₀ * (19 * (log (W x)) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h_lin 2) hC₀_pos.le
      _ = 361 * C₀ * (log (W x)) ^ 4 := by ring
      _ ≤ W x := h_quad
  exact exists_split_prime_modEq_one_log_mem_of_window_scale B hC₀_pos h_exp_win hWe h_thresh hq hU

/-- Specialization of `eventually_window_of_isLargeScale_of_galois` to `B = galoisClosureC P.F`
and moduli `(P.q₀ * P.d) ^ e ≤ W x ^ (n x + 7)`, discharging `h_window` in `eventually_exists_data_of_scale`. -/
lemma eventually_window_of_isLargeScale {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : Parameters k) (n : ℕ → ℕ) (W : ℕ → ℝ)
    (h_scale : ∀ᶠ x : ℕ in atTop, P.IsLargeScale (n x) (log x) (W x)) :
    ∀ᶠ x : ℕ in atTop, ∀ e : ℕ, 1 < e →
      ((P.q₀ * P.d : ℕ) : ℝ) ^ e ≤ W x ^ (n x + 7) →
      ∀ U ∈ Set.Icc (W x) (W x ^ (n x + 7)), ∃ p : ℕ,
        p.Prime ∧ p ≡ 1 [MOD (P.q₀ * P.d) ^ e] ∧ SplitsCompletely (galoisClosureC P.F) p ∧
        log p ∈ Set.Icc U (U + W x) := by
  filter_upwards [eventually_window_of_isLargeScale_of_galois (galoisClosureC P.F) P n W h_scale]
    with x hx e _ h_mod U hU
  have : NeZero ((P.q₀ * P.d) ^ e) :=
    ⟨pow_ne_zero e (mul_ne_zero (NeZero.ne P.q₀) P.d_prime.ne_zero)⟩
  exact hx ((P.q₀ * P.d) ^ e) (by simpa using h_mod) U hU

/-- **T14 counting-field bounds at BOTH physical windows (`t14-window-proof-audit.md` §§2–7, PR 1504):**
for ANY fixed Galois radical base `B / ℚ` and any `Parameters.IsLargeScale` with `s ≤ 32 * y`,
`W ^ 6 ≤ L`, and `W` exceeding the fixed `(B, P)` threshold: for BOTH moduli `q = P.q₂ s ^ 2` and
`q = P.q₂ s ^ 3` (hence any `q ≤ P.q₂ s ^ 3`), `New.T14WindowBounds s₀ v₀ V` holds at **every**
window height `V ≥ L` — in particular at BOTH the level-prime window `V = (21 / 2) * L` AND the
terminal-prime window `V = P.logLevelMin s m κ M L + 3 / 2`. -/
theorem Parameters.IsLargeScale.t14WindowBounds_of_le_q₂_cube
    (B : Type) [Field B] [NumberField B]
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {n s : ℕ} {y W L V : ℝ}
    (h_scale : P.IsLargeScale n y W) (hs : s ≤ 32 * y) (hL : W ^ 6 ≤ L) (hVL : L ≤ V)
    {q : ℕ} (hq_pos : 0 < q) (hq_le : q ≤ P.q₂ s ^ 3)
    (hW_B :
      let b₀ : ℕ := Module.finrank ℚ B
      let dB : ℕ := (NumberField.discr B).natAbs
      let hB : ℕ := NumberField.classNumber B
      let s₀ : ℕ := (6 * (P.q₀ * P.d) * dB).primeFactors.card
      (1 + s₀ + (s₀ + 1) * (Real.log (2 * (b₀ : ℝ) * hB) + b₀ * (99 * (P.q₀ : ℝ) * P.d)) +
        2 * (Real.log (6 * (dB : ℝ)) + 99 * (P.q₀ : ℝ) * P.d)) ≤ W ^ 5) :
    let b₀ : ℕ := Module.finrank ℚ B
    let dB : ℕ := (NumberField.discr B).natAbs
    let hB : ℕ := NumberField.classNumber B
    let s₀ : ℕ := (6 * (P.q₀ * P.d) * dB).primeFactors.card
    let n₀ : ℝ := (b₀ : ℝ) * hB * (q : ℝ) ^ b₀
    let v₀ : ℝ := 1 + s₀ + (s₀ + 1) * Real.log (2 * n₀) + 2 * Real.log (6 * (q : ℝ) * dB)
    T14WindowBounds s₀ v₀ V := by
  intro b₀ dB hB s₀ n₀ v₀
  have hW1 : 1 ≤ W := h_scale.one_le
  have hy100 : 100 ≤ y := h_scale.hundred_le
  have hW_ge_2e8 : 2e8 ≤ W := by linarith [h_scale.mul_y_le_W]
  have hV_ge_W6 : W ^ 6 ≤ V := hL.trans hVL
  have hV_220 : (2 ^ 20 : ℝ) ≤ V := by
    calc (2 ^ 20 : ℝ) ≤ (2e8 : ℝ) ^ 6 := by norm_num
      _ ≤ W ^ 6 := pow_le_pow_left₀ (by norm_num) hW_ge_2e8 6
      _ ≤ V := hV_ge_W6
  have hb₀_pos : (1 : ℝ) ≤ b₀ := mod_cast Module.finrank_pos (R := ℚ) (M := B)
  have hdB_pos : (1 : ℝ) ≤ dB := mod_cast Int.natAbs_pos.2 (NumberField.discr_ne_zero B)
  have hhB_pos : (1 : ℝ) ≤ hB := mod_cast NumberField.classNumber_pos B
  have hq_ge1 : (1 : ℝ) ≤ q := mod_cast hq_pos
  have h_log_q : Real.log (q : ℝ) ≤ 99 * (P.q₀ : ℝ) * P.d * y := by
    have hq_leR : (q : ℝ) ≤ ((P.q₀ * P.d : ℕ) : ℝ) ^ ((s + 6) * 3) := by
      have : q ≤ (P.q₀ * P.d) ^ ((s + 6) * 3) := by
        simpa only [Parameters.q₂, ← pow_mul] using hq_le
      exact_mod_cast this
    have h_prod : (0 : ℝ) ≤ P.q₀ * P.d := by positivity
    calc Real.log (q : ℝ)
        ≤ Real.log (((P.q₀ * P.d : ℕ) : ℝ) ^ ((s + 6) * 3)) :=
          Real.log_le_log (by positivity) hq_leR
      _ = ((s + 6) * 3 : ℕ) * Real.log ((P.q₀ * P.d : ℕ) : ℝ) := Real.log_pow _ _
      _ ≤ ((s + 6) * 3 : ℕ) * ((P.q₀ : ℝ) * P.d) := by
          gcongr
          simpa [Nat.cast_mul] using Real.log_le_self h_prod
      _ ≤ 99 * (P.q₀ : ℝ) * P.d * y := by
          push_cast
          nlinarith only [mul_le_mul_of_nonneg_right hs h_prod, mul_le_mul_of_nonneg_right hy100 h_prod]
  have h_log_2n0 : Real.log (2 * n₀) = Real.log (2 * (b₀ : ℝ) * hB) + b₀ * Real.log (q : ℝ) := by
    have heq : 2 * n₀ = (2 * (b₀ : ℝ) * hB) * (q : ℝ) ^ b₀ := by dsimp only [n₀]; ring
    rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h_log_6qd : Real.log (6 * (q : ℝ) * dB) = Real.log (6 * (dB : ℝ)) + Real.log (q : ℝ) := by
    have heq : 6 * (q : ℝ) * dB = (6 * (dB : ℝ)) * (q : ℝ) := by ring
    rw [heq, Real.log_mul (by positivity) (by positivity)]
  have h_log_2bh_nn : 0 ≤ Real.log (2 * (b₀ : ℝ) * hB) :=
    Real.log_nonneg (by nlinarith only [hb₀_pos, hhB_pos])
  have h_log_6d_nn : 0 ≤ Real.log (6 * (dB : ℝ)) :=
    Real.log_nonneg (by linarith only [hdB_pos])
  have h_log_q_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq_ge1
  have hs₀_le_v₀ : (s₀ : ℝ) ≤ v₀ := by
    dsimp only [v₀]
    rw [h_log_2n0, h_log_6qd]
    have h1 : 0 ≤ ((s₀ : ℝ) + 1) * (Real.log (2 * (b₀ : ℝ) * hB) + b₀ * Real.log (q : ℝ)) := by positivity
    have h2 : 0 ≤ 2 * (Real.log (6 * (dB : ℝ)) + Real.log (q : ℝ)) := by positivity
    linarith
  have hv₀_le_Cy : v₀ ≤ W ^ 5 * y := by
    have h_v0_le : v₀ ≤ (1 + s₀ + (s₀ + 1) * (Real.log (2 * (b₀ : ℝ) * hB) +
        b₀ * (99 * (P.q₀ : ℝ) * P.d)) + 2 * (Real.log (6 * (dB : ℝ)) + 99 * (P.q₀ : ℝ) * P.d)) * y := by
      dsimp only [v₀]
      rw [h_log_2n0, h_log_6qd]
      have hy1 : (1 : ℝ) ≤ y := by linarith
      have h_b0q : (b₀ : ℝ) * Real.log (q : ℝ) ≤ (b₀ : ℝ) * (99 * (P.q₀ : ℝ) * P.d) * y := by
        calc (b₀ : ℝ) * Real.log (q : ℝ) ≤ (b₀ : ℝ) * (99 * (P.q₀ : ℝ) * P.d * y) :=
              mul_le_mul_of_nonneg_left h_log_q (by positivity)
          _ = (b₀ : ℝ) * (99 * (P.q₀ : ℝ) * P.d) * y := by ring
      have h_s1 : ((s₀ : ℝ) + 1) * (Real.log (2 * (b₀ : ℝ) * hB) + b₀ * Real.log (q : ℝ)) ≤
          ((s₀ : ℝ) + 1) * (Real.log (2 * (b₀ : ℝ) * hB) + b₀ * (99 * (P.q₀ : ℝ) * P.d)) * y := by
        have h_in : Real.log (2 * (b₀ : ℝ) * hB) + b₀ * Real.log (q : ℝ) ≤
            (Real.log (2 * (b₀ : ℝ) * hB) + b₀ * (99 * (P.q₀ : ℝ) * P.d)) * y := by
          nlinarith only [h_log_2bh_nn, hy1, h_b0q]
        calc ((s₀ : ℝ) + 1) * (Real.log (2 * (b₀ : ℝ) * hB) + b₀ * Real.log (q : ℝ))
            ≤ ((s₀ : ℝ) + 1) * ((Real.log (2 * (b₀ : ℝ) * hB) + b₀ * (99 * (P.q₀ : ℝ) * P.d)) * y) :=
              mul_le_mul_of_nonneg_left h_in (by positivity)
          _ = ((s₀ : ℝ) + 1) * (Real.log (2 * (b₀ : ℝ) * hB) + b₀ * (99 * (P.q₀ : ℝ) * P.d)) * y := by ring
      have h_s2 : 2 * (Real.log (6 * (dB : ℝ)) + Real.log (q : ℝ)) ≤
          2 * (Real.log (6 * (dB : ℝ)) + 99 * (P.q₀ : ℝ) * P.d) * y := by
        nlinarith only [h_log_6d_nn, hy1, h_log_q]
      have h_s0 : (1 : ℝ) + s₀ ≤ (1 + s₀) * y := by nlinarith only [hy1, Nat.cast_nonneg (α := ℝ) s₀]
      linarith only [h_s0, h_s1, h_s2]
    exact h_v0_le.trans (mul_le_mul_of_nonneg_right hW_B (by linarith))
  have hv₀_le_V : v₀ ≤ V / 2 ^ 20 := by
    have h_220_le : (2 ^ 20 : ℝ) * y ≤ W := by linarith [h_scale.mul_y_le_W]
    have h_W6 : (2 ^ 20 : ℝ) * (W ^ 5 * y) ≤ W ^ 6 := by
      calc (2 ^ 20 : ℝ) * (W ^ 5 * y) = W ^ 5 * ((2 ^ 20 : ℝ) * y) := by ring
        _ ≤ W ^ 5 * W := mul_le_mul_of_nonneg_left h_220_le (by positivity)
        _ = W ^ 6 := by ring
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 20)]
    linarith [mul_le_mul_of_nonneg_right hv₀_le_Cy (by norm_num : (0 : ℝ) ≤ 2 ^ 20)]
  exact t14WindowBounds_of_le hV_220 hv₀_le_V hs₀_le_v₀

/-- Internal helper constructing admissible data at any large-scale sequence `(n, W)`; the prime
window is discharged unconditionally from `h_scale` via `eventually_window_of_isLargeScale`. -/
private lemma eventually_exists_data_of_scale {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (S : P.SourceProfile) (n : ℕ → ℕ) (W : ℕ → ℝ)
    (h_scale : ∀ᶠ x : ℕ in atTop, P.IsLargeScale (n x) (log x) (W x)) :
    ∀ᶠ x : ℕ in atTop, ∃ D : Data P,
      D.natX = x ∧
      D.natX₁ = ⌊exp (W x)⌋₊ ∧
      IsLeast {b : ℕ | D.q₁ * D.natX₁ ∣ b ∧ exp (W x ^ 6) < b} D.natB ∧
      IsLeast {m : ℕ | (∃ j : ℕ, m = 2 ^ j) ∧ √x ≤ m} D.m ∧
      IsLeast {r : ℕ | (∃ j : ℕ, r = 3 ^ j) ∧ (x : ℝ) ^ 5 ≤ r} D.r ∧
      W x - 1 ≤ D.logX₁ ∧
      D.logB ∈ Set.Icc (W x ^ 6) (W x ^ 6 + 1) ∧
      D.src = S := by
  filter_upwards [h_scale, eventually_window_of_isLargeScale P n W h_scale] with x hx h_win
  obtain ⟨m, r, s, b, T, g, α, N, β, h_adm⟩ := hx.exists_isAdmissibleData h_win
  obtain ⟨D, h_fields, h_logX₁, h_logB⟩ := h_adm.exists_hasFields S hx
  obtain rfl : D.m = m := h_fields.m_eq
  obtain rfl : D.r = r := h_fields.r_eq
  obtain rfl : D.natB = b := h_fields.natB_eq
  obtain rfl : D.towerExp = s := h_fields.towerExp_eq
  have h_natB : IsLeast {b : ℕ | D.q₁ * D.natX₁ ∣ b ∧ exp (W x ^ 6) < b} D.natB := by
    simpa only [h_fields.natX₁_eq] using h_adm.isLeast_b
  exact ⟨D, h_fields.natX_eq, h_fields.natX₁_eq, h_natB, h_adm.isLeast_m, h_adm.isLeast_r, h_logX₁,
    h_logB, h_fields.src_eq⟩

/-- **Unconditional subpower-log admissible data existence (Endpoint Test 5):** for every totally
real number field `k`, fixed `P : Parameters k`, and source profile `S : P.SourceProfile`, there is
a single `ε`-independent family of admissible data `D : Data P` at every large integer `x` at the
subpower-log witness-window scale `W(x) = exp (C √(log x log log x))` (`C = √(100 q₀ d + 2)`), with
**zero `h_scale` and zero `h_window` hypotheses**, satisfying `D.x = x`,
`D.logB ≤ 2 * exp (6 C √(log x log log x))` (`= x ^ o(1)`), `√x ≤ D.m`,
`exp (C √(log x log log x)) - 1 ≤ D.logX₁` (hence `log x₁ / log x → ∞`), and `D.src = S`. -/
theorem eventually_exists_data_subpower {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (S : P.SourceProfile) :
    ∀ᶠ x : ℕ in atTop, ∃ D : Data P, D.x = x ∧
      D.logB ≤ 2 * exp (6 * Real.sqrt (100 * P.q₀ * P.d + 2) *
        Real.sqrt (Real.log x * Real.log (Real.log x))) ∧
      (x : ℝ) ^ (1 / 2 : ℝ) ≤ D.m ∧
      exp (Real.sqrt (100 * P.q₀ * P.d + 2) *
        Real.sqrt (Real.log x * Real.log (Real.log x))) - 1 ≤ D.logX₁ ∧
      D.src = S := by
  let C : ℝ := Real.sqrt (100 * P.q₀ * P.d + 2)
  let W : ℕ → ℝ := fun x ↦ exp (C * Real.sqrt (Real.log x * Real.log (Real.log x)))
  obtain ⟨n, h_sub⟩ := P.exists_eventually_isLargeScale_subpower
  filter_upwards [eventually_exists_data_of_scale P S n W h_sub, h_sub]
    with x ⟨D, hx, _, _, _, _, hx₁_ge, ⟨_, hb_le⟩, hsrc⟩ h_sc
  have hx_eq : D.x = x := by rw [← hx, ← D.exp_logX]
  have hW_pow6 : W x ^ 6 = exp (6 * C * Real.sqrt (Real.log x * Real.log (Real.log x))) := by
    dsimp only [W]
    rw [← exp_nat_mul]
    congr 1
    ring
  have hW_one : 1 ≤ W x ^ 6 := one_le_pow₀ h_sc.one_le
  refine ⟨D, hx_eq, ?_, ?_, hx₁_ge, hsrc⟩
  · rw [hW_pow6] at hb_le hW_one
    linarith
  · rw [← hx_eq, Data.x, ← exp_mul, mul_one_div]
    exact (Set.mem_Icc.1 D.m_mem).1

/-- **Unconditional power-scale existence of admissible data (`thm:data`):** for every totally real
number field `k`, `P : Parameters k`, source profile `S : P.SourceProfile`, and `0 < ε < 1 / 100`
(with **zero `h_scale` and zero `h_window` hypotheses**), admissible data `D : Data P` with source
profile `S` exist at every large integer `x`, with `x₁ = ⌊exp (x ^ (ε / 6))⌋`, `b` the least
multiple of `q₁ x₁` exceeding `exp (x ^ ε)`, `m` the least power of `2` with `m ≥ √x`, and `r` the
least power of `3` with `r ≥ x⁵`. -/
theorem eventually_exists_data {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (S : P.SourceProfile) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, ∃ D : Data P,
      D.natX = x ∧
      D.natX₁ = ⌊exp ((x : ℝ) ^ (ε / 6))⌋₊ ∧
      IsLeast {b : ℕ | D.q₁ * D.natX₁ ∣ b ∧ exp ((x : ℝ) ^ ε) < b} D.natB ∧
      IsLeast {n : ℕ | (∃ j : ℕ, n = 2 ^ j) ∧ √x ≤ n} D.m ∧
      IsLeast {n : ℕ | (∃ j : ℕ, n = 3 ^ j) ∧ (x : ℝ) ^ 5 ≤ n} D.r ∧
      (x : ℝ) ^ (ε / 6) - 1 ≤ D.logX₁ ∧
      D.logB ∈ Set.Icc ((x : ℝ) ^ ε) ((x : ℝ) ^ ε + 1) ∧
      D.src = S := by
  obtain ⟨n, h_scale⟩ := P.exists_eventually_isLargeScale hε hε_lt
  filter_upwards [eventually_exists_data_of_scale P S (fun _ ↦ n) (fun x ↦ (x : ℝ) ^ (ε / 6))
      h_scale] with x hx
  simpa only [rpow_div_six_pow_six] using hx

/-- **Combined subpower admissible data + T14 counting-field window bounds at BOTH physical windows
and BOTH moduli `q₂²` and `q₂³` (`t14-window-proof-audit.md` §§4–7, PR 1504):**
for every totally real `k`, fixed `P : Parameters k`, source profile `S : P.SourceProfile`, and
fixed Galois radical base `B / ℚ`, along the subpower-log scale `W(x) = exp (C √(log x log log x))`,
admissible data `D : Data P` exist at every large `x` such that `New.T14WindowBounds s₀ v₀ V` holds
simultaneously for every `0 < q ≤ P.q₂ D.towerExp ^ 3` (covering both `q = P.q₂ D.towerExp ^ 2`
and `q = P.q₂ D.towerExp ^ 3`) at BOTH physical windows:
1. the level-prime window `V = (21 / 2) * D.logB` (and every `V ≥ D.logB`), and
2. the terminal-prime window `V = P.logLevelMin D.towerExp D.m D.weight D.M D.logB + 3 / 2`. -/
theorem eventually_exists_data_subpower_t14 (B : Type) [Field B] [NumberField B] [IsGalois ℚ B]
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (S : P.SourceProfile) :
    let b₀ : ℕ := Module.finrank ℚ B
    let dB : ℕ := (NumberField.discr B).natAbs
    let hB : ℕ := NumberField.classNumber B
    let s₀ : ℕ := (6 * (P.q₀ * P.d) * dB).primeFactors.card
    ∀ᶠ x : ℕ in atTop, ∃ D : Data P,
      D.x = x ∧ D.src = S ∧
      ∀ {q : ℕ}, 0 < q → q ≤ P.q₂ D.towerExp ^ 3 →
        let n₀ : ℝ := (b₀ : ℝ) * hB * (q : ℝ) ^ b₀
        let v₀ : ℝ := 1 + s₀ + (s₀ + 1) * Real.log (2 * n₀) + 2 * Real.log (6 * (q : ℝ) * dB)
        T14WindowBounds s₀ v₀ ((21 / 2 : ℝ) * D.logB) ∧
        T14WindowBounds s₀ v₀
          (P.logLevelMin D.towerExp D.m D.weight D.M D.logB + 3 / 2) := by
  intro b₀ dB hB s₀
  let C : ℝ := Real.sqrt (100 * P.q₀ * P.d + 2)
  let W : ℕ → ℝ := fun x ↦ exp (C * Real.sqrt (Real.log x * Real.log (Real.log x)))
  let C_B : ℝ := 1 + s₀ + (s₀ + 1) * (Real.log (2 * (b₀ : ℝ) * hB) +
      b₀ * (99 * (P.q₀ : ℝ) * P.d)) + 2 * (Real.log (6 * (dB : ℝ)) + 99 * (P.q₀ : ℝ) * P.d)
  obtain ⟨n, h_sub⟩ := P.exists_eventually_isLargeScale_subpower
  have h_log : Tendsto (fun x : ℕ ↦ 2e6 * log (x : ℝ)) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  have hW_top : Tendsto W atTop atTop :=
    tendsto_atTop_mono' atTop (h_sub.mono fun x hx ↦ hx.mul_y_le_W) h_log
  filter_upwards [eventually_exists_data_of_scale P S n W h_sub, h_sub,
    hW_top.eventually_ge_atTop (max 1 C_B), eventually_ge_atTop 4]
    with x ⟨D, hx, _, _, hm, _, hx₁_ge, ⟨hL_ge, _⟩, hsrc⟩ h_sc hW_CB hx4_nat
  have hx_eq : D.x = x := by rw [← hx, ← D.exp_logX]
  have hlogX_eq : D.logX = log x := by rw [← hx, ← D.exp_logX, Real.log_exp]
  have hW_B : C_B ≤ W x ^ 5 :=
    (le_max_right 1 C_B).trans (hW_CB.trans (le_self_pow₀ h_sc.one_le (by norm_num)))
  have hs_le : (D.towerExp : ℝ) ≤ 32 * log x := by
    simpa only [hlogX_eq] using D.towerExp_le
  have hL_pos : 0 ≤ D.logB := (pow_nonneg (zero_le_one.trans h_sc.one_le) 6).trans hL_ge
  have h_level_ge : D.logB ≤ (21 / 2 : ℝ) * D.logB := by linarith
  have h_term_ge : D.logB ≤ P.logLevelMin D.towerExp D.m D.weight D.M D.logB + 3 / 2 := by
    have hL7 : 7 ≤ D.logB := by
      have hW2 : 2e8 ≤ W x := by linarith [h_sc.mul_y_le_W, h_sc.hundred_le]
      calc (7 : ℝ) ≤ (2e8 : ℝ) ^ 6 := by norm_num
        _ ≤ W x ^ 6 := pow_le_pow_left₀ (by norm_num) hW2 6
        _ ≤ D.logB := hL_ge
    have hm2 : 2 ≤ D.m := by
      have hx4 : (4 : ℝ) ≤ x := mod_cast hx4_nat
      have h2_le : (2 : ℝ) ≤ D.m :=
        (show (2 : ℝ) ≤ √(x : ℝ) from by
          rw [show (2 : ℝ) = √4 by norm_num]; exact Real.sqrt_le_sqrt hx4).trans hm.1.2
      exact_mod_cast h2_le
    have hκ_mem (τ : D.Φ) : (D.weight τ : ℝ) ∈ Set.Icc 1 (exp D.logB) := by
      have h_eq : D.weight τ = if τ ∈ D.bPlaces then D.natB else D.natX * D.natB / D.natX₁ :=
        D.weight_eq τ
      have hx_pos : 1 ≤ D.natX := by omega
      have hx_le_x1 : D.natX ≤ D.natX₁ := by
        have h1 : (D.natX : ℝ) ≤ exp D.logX₁ := by
          rw [← D.exp_logX]
          exact exp_le_exp.2 (by linarith [hlogX_eq, hx₁_ge, h_sc.mul_y_le_W, h_sc.hundred_le])
        exact_mod_cast h1.trans_eq D.exp_logX₁
      have hx1_le_b : D.natX₁ ≤ D.natB :=
        Nat.le_of_dvd (mod_cast (exp_pos D.logB).trans_eq D.exp_logB)
          (dvd_of_mul_left_dvd D.dvd_natB)
      have h_nat := ite_mul_div_mem_Icc hx_pos hx_le_x1 hx1_le_b (τ ∈ D.bPlaces)
      rw [h_eq, D.exp_logB]
      exact ⟨by exact_mod_cast h_nat.1, by exact_mod_cast h_nat.2⟩
    have hM_mem : (D.M : ℝ) ∈ Set.Icc (exp D.logB ^ 20) (exp D.logB ^ 22) := by
      have h0 := D.levelPrime_mem 0
      have h1 := D.levelPrime_mem 1
      rw [Data.M, Nat.cast_mul]
      refine ⟨?_, ?_⟩
      · calc exp D.logB ^ 20 = exp D.logB ^ 10 * exp D.logB ^ 10 := by ring
          _ ≤ (D.levelPrime 0 : ℝ) * D.levelPrime 1 :=
            mul_le_mul h0.1 h1.1 (by positivity) (by positivity)
      · calc (D.levelPrime 0 : ℝ) * D.levelPrime 1
            ≤ exp D.logB ^ 11 * exp D.logB ^ 11 :=
              mul_le_mul h0.2 h1.2 (by positivity) (by positivity)
          _ = exp D.logB ^ 22 := by ring
    have h_diff : (P.diffBound D.towerExp : ℕ) ≤ exp D.logB :=
      h_sc.diffBound_le_exp hs_le hL_ge
    have h_min := (P.logLevelMin_mem_Icc hm2 hL7 hκ_mem hM_mem h_diff).1
    have hm1 : (1 : ℝ) ≤ D.m := by exact_mod_cast (by omega : 1 ≤ D.m)
    nlinarith
  refine ⟨D, hx_eq, hsrc, fun {q} hq_pos hq_le ↦ ?_⟩
  exact ⟨h_sc.t14WindowBounds_of_le_q₂_cube B hs_le hL_ge h_level_ge hq_pos hq_le hW_B,
    h_sc.t14WindowBounds_of_le_q₂_cube B hs_le hL_ge h_term_ge hq_pos hq_le hW_B⟩

/-! ### Principal ray-level pairs integrated on the admissible-data selector (`erh-24` `#1747`) -/

/-- The extra ray-splitting, predecessor-gcd, weight, and `q₂²`-congruence properties of the
selected level-prime pair retained on `Data P`. -/
structure PrincipalRayPairSpec {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (B : Type) [Field B] [NumberField B] [Algebra B Ω]
    (s : ℕ) (L : ℝ) (p r : ℕ) (α : 𝓞 P.F) : Prop where
  first_mem : p ∈ levelRayWindow (localRayFixedField B (P.q₂ s ^ 2)) (21 * L / 2)
  second_mem : r ∈ levelRayWindow (localRayFixedField B (P.q₂ s ^ 2)) (21 * L / 2)
  gcd_eq : Nat.gcd (p - 1) (r - 1) = Units.torsionOrder (localRayFixedField B (P.q₂ s ^ 2))
  first_weight : levelPredecessorWeight p ≤
    16 * (20 + ∑ l ∈ levelRayBad B (P.q₂ s ^ 2), log (l : ℝ) / (l - 1))
  second_weight : levelPredecessorWeight r ≤
    16 * (20 + ∑ l ∈ levelRayBad B (P.q₂ s ^ 2), log (l : ℝ) / (l - 1))
  level_congr : ((P.q₂ s ^ 2 : ℕ) : 𝓞 P.F) ∣ α - 1

/-- One physical tent centre with relative split-prime bounds `LevelRaySplitTentRelEstimates`
supplies both native principal-level records and the exact CM norm in `𝓞 P.F` with the forced
predecessor gcd, both predecessor bounds, and `q₂² ∣ α - 1`. -/
theorem Parameters.exists_prime_pair_norm_of_rel_tents {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : Parameters k) (B : Type) [Field B] [NumberField B]
    [Algebra P.F B] [IsGalois ℚ B] [Algebra B Ω] (s : ℕ) {L : ℝ} (hL : 1 ≤ L)
    (hsize : 2 ^ 20 * (levelRaySize B (P.q₂ s ^ 2)) ^ 2 ≤ 21 * L / 2)
    (counts : LevelRaySplitTentRelEstimates B (P.q₂ s ^ 2) (21 * L / 2)) :
    ∃ (p r : ℕ) (α : 𝓞 P.F), p ≠ r ∧ P.IsPrincipalLevelPrime s L p ∧
      P.IsPrincipalLevelPrime s L r ∧ α * star α = p * r ∧ PrincipalRayPairSpec P B s L p r α := by
  let q := P.q₂ s ^ 2
  let H := localRayFixedField B q
  let V := 21 * L / 2
  obtain ⟨p, hp, r, hr, hne, hgcd, wp, wr⟩ := localRay_exists_pair_of_rel_tents B q hsize counts
  have select (p : ℕ) (h : p ∈ levelRayWindow H V) :
      P.IsPrincipalLevelPrime s L p ∧ ∃ a : 𝓞 P.F, a * star a = p ∧ (q : 𝓞 P.F) ∣ a - 1 := by
    classical
    obtain ⟨_, prime, split, loglo, loghi⟩ := Finset.mem_filter.mp h
    have hpq : ¬ p ∣ q := fun hd ↦ levelRayWindow_notMem_bad B q hsize h
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (prime.mem_primeFactors hd (NeZero.ne q)))))
    obtain ⟨hc, a, ha, hqa⟩ := localRay_exists_mul_star_eq_prime P.F B q prime hpq split
    have hF := (split.of_algHom prime (IsScalarTower.toAlgHom ℚ B H)).of_algHom prime
      (IsScalarTower.toAlgHom ℚ P.F B)
    have h₁ := hc.of_dvd ((dvd_mul_right (P.q₁ s) P.d).trans (P.q₁_mul_d_dvd_q₂.pow two_ne_zero))
    refine ⟨⟨prime, hc, hF.of_isCyclotomicExtension prime h₁, ?_⟩, a, ha, hqa⟩
    have pp : (0 : ℝ) < p := Nat.cast_pos.mpr prime.pos
    simp only [Set.mem_Icc, ← exp_nat_mul, ← le_log_iff_exp_le pp, ← log_le_iff_le_exp pp,
      Nat.cast_ofNat]
    dsimp only [V] at loglo loghi
    constructor <;> linarith
  obtain ⟨hpp, a, ha, u, hu⟩ := select p hp
  obtain ⟨hrr, b, hb, v, hv⟩ := select r hr
  refine ⟨p, r, a * b, hne, hpp, hrr, ?_, ⟨hp, hr, hgcd, wp, wr, ?_⟩⟩
  · rw [star_mul, ← ha, ← hb]
    ring
  · exact ⟨u * b + v, by linear_combination b * hu + hv⟩

/-- Subpower admissible-data constructor with fixed-ray principal level pairs from
`LevelRaySplitTentRelEstimates` (zero `h_scale`, zero `h_window`, carrying `PrincipalRayPairSpec`
including `q₂² ∣ D.piMBar - 1` and exact predecessor gcd). -/
theorem eventually_exists_data_subpower_of_rel_tents {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : Parameters k) (S : P.SourceProfile) (B : Type) [Field B]
    [NumberField B] [Algebra P.F B] [IsGalois ℚ B] [Algebra B Ω] :
    let C : ℝ := Real.sqrt (100 * P.q₀ * P.d + 2)
    let W : ℕ → ℝ := fun x ↦ exp (C * Real.sqrt (log x * log (log x)))
    (∀ᶠ x : ℕ in atTop, ∀ s : ℕ, s ≤ 32 * log x →
      ∀ L ∈ Set.Icc (W x ^ 6) (W x ^ 6 + 1),
        2 ^ 20 * (levelRaySize B (P.q₂ s ^ 2)) ^ 2 ≤ 21 * L / 2 ∧
          LevelRaySplitTentRelEstimates B (P.q₂ s ^ 2) (21 * L / 2)) →
    ∀ᶠ x : ℕ in atTop, ∃ D : Data P, D.x = x ∧ D.src = S ∧
      D.logB ≤ 2 * exp (6 * C * Real.sqrt (log x * log (log x))) ∧ (x : ℝ) ^ (1 / 2 : ℝ) ≤ D.m ∧
      W x - 1 ≤ D.logX₁ ∧
      PrincipalRayPairSpec P B D.towerExp D.logB (D.levelPrime 0) (D.levelPrime 1) D.piMBar := by
  intro C W ray
  obtain ⟨n, scale⟩ := P.exists_eventually_isLargeScale_subpower
  filter_upwards [scale, eventually_window_of_isLargeScale P n W scale, ray]
    with x hx hwin hcounts
  obtain ⟨m, r, s, b, T, g, α, N, β, hadm, hpair⟩ := hx.exists_isAdmissibleData_of_level_selector
    hwin (PrincipalRayPairSpec P B) (by
      intro s hs L hL _
      obtain ⟨hsize, hrel⟩ := hcounts s hs L hL
      exact P.exists_prime_pair_norm_of_rel_tents B s ((one_le_pow₀ hx.one_le).trans hL.1)
        hsize hrel)
  obtain ⟨D, hf, hX₁, hB⟩ := hadm.exists_hasFields S hx
  have hx' : D.x = x := by rw [← hf.natX_eq, ← D.exp_logX]
  refine ⟨D, hx', hf.src_eq, ?_, ?_, hX₁, ?_⟩
  · have he : W x ^ 6 = exp (6 * C * Real.sqrt (log x * log (log x))) := by
      dsimp only [W]
      rw [← exp_nat_mul]
      congr 1
      ring
    rw [← he]
    linarith only [hB.2, one_le_pow₀ (n := 6) hx.one_le]
  · rw [← hx', Data.x, ← exp_mul, mul_one_div]
    exact (Set.mem_Icc.mp D.m_mem).1
  · rwa [hf.towerExp_eq, ← log_exp D.logB, D.exp_logB, hf.natB_eq, hf.levelPrime_eq, hf.piMBar_eq]

end New
