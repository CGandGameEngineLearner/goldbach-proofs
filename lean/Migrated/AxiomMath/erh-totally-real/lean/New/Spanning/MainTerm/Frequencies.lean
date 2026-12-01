import Lib.ClassField.HeckeL.EulerProduct

/-!
# Sums over frequencies

The frequencies are the elements `ν` of a totally complex number field `E`. For any real `s > 1`
and positive weights `x : InfinitePlace E → ℝ` with `∏_v x_v ≤ 1`, the sum over a finite subset of
a coset of `𝓞 E` of `∏_v (max 1 (|ν|_v / x_v)) ^ (-2 s)` is at most `((2 + 2 s / (s - 1)) ^ 2) ^ f`
(where `f` is the number of infinite places of `E`), via a 2D Pythagorean + AM-GM cell packing of
side `x_v / √2`. At `s = 3` and `x_v = 1` this gives `25 ^ f`. Grouping elements of `E` by their
denominator `𝔟`, the numbers with denominator `𝔟` lie in `N 𝔟` cosets of `𝓞 E`, and for any real
`s ≥ 3` the sum of `(∏_v (max 1 (|ν|_v / x_v)) ^ (-2 s)) * (N 𝔟) ^ (-s)` over any finite subset of
`E` is at most `((2 + 2 s / (s - 1)) ^ 2 * exp (4 * 2 ^ (3 - s))) ^ f` (`(25 * e ^ 4) ^ f` at
`s = 3`).

Notions from other files:
* `Φ v`: the chosen complex embedding of `E` that induces the infinite place `v`
  (`PlaceEmbedding E`).
-/

open NumberField Finset

noncomputable section

namespace New

variable {E : Type} [Field E] [NumberField E]

/-- The denominator of `ν`: the ideal of the integers `a` such that `a ν` is integral. -/
def denominator (ν : E) : Ideal (𝓞 E) where
  carrier := {a : 𝓞 E | IsIntegral ℤ (algebraMap (𝓞 E) E a * ν)}
  zero_mem' := by simpa using isIntegral_zero
  add_mem' ha hb := by simpa [add_mul] using IsIntegral.add ha hb
  smul_mem' c a ha := by simpa [mul_assoc] using IsIntegral.mul c.isIntegral_coe ha

omit [NumberField E] in
lemma mem_denominator {ν : E} {a : 𝓞 E} :
    a ∈ denominator ν ↔ IsIntegral ℤ (algebraMap (𝓞 E) E a * ν) :=
  Iff.rfl

lemma denominator_ne_bot (ν : E) : denominator ν ≠ ⊥ := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) ν
  refine (Submodule.ne_bot_iff _).2 ⟨b, ?_, nonZeroDivisors.ne_zero hb⟩
  simpa [mem_denominator, mul_div_cancel₀, nonZeroDivisors.ne_zero hb] using a.isIntegral_coe

/-- Suppose that `(a) = 𝔟 𝔠` with `𝔟 ≠ 0` and that `r ν` is integral for all `r ∈ 𝔟`, that is,
`𝔟 ≤ denominator ν`. Then `a ν` is an integer in `𝔠`. -/
lemma exists_mem_algebraMap_eq_mul {a : 𝓞 E} {𝔟 𝔠 : Ideal (𝓞 E)} (h𝔟 : 𝔟 ≠ ⊥)
    (h𝔠 : Ideal.span {a} = 𝔟 * 𝔠) {ν : E} (hν : 𝔟 ≤ denominator ν) :
    ∃ x : 𝔠, algebraMap (𝓞 E) E (x : 𝓞 E) = algebraMap (𝓞 E) E a * ν := by
  have h_lift (r : 𝓞 E) (hr : r ∈ 𝔟) :
      ∃ y : 𝓞 E, algebraMap (𝓞 E) E y = algebraMap (𝓞 E) E r * ν :=
    ⟨⟨_, mem_denominator.1 (hν hr)⟩, rfl⟩
  have ha : a ∈ 𝔟 := Ideal.dvd_span_singleton.1 ⟨𝔠, h𝔠⟩
  obtain ⟨x, hx⟩ := h_lift a ha
  have h_le : 𝔟 * Ideal.span {x} ≤ 𝔟 * 𝔠 := by
    rw [← h𝔠, mul_comm, Ideal.span_singleton_mul_le_iff]
    intro r hr
    obtain ⟨y, hy⟩ := h_lift r hr
    have h_eq : y * a = x * r := RingOfIntegers.coe_injective <| by
      simp only [map_mul, hx, hy]
      ring
    exact Ideal.mem_span_singleton'.2 ⟨y, h_eq⟩
  have h_dvd : 𝔠 ∣ Ideal.span {x} := (mul_dvd_mul_iff_left h𝔟).1 (Ideal.dvd_iff_le.2 h_le)
  exact ⟨⟨x, Ideal.dvd_span_singleton.1 h_dvd⟩, hx⟩

/-- For a nonzero ideal `𝔟`, the numbers `ν` whose denominator (the ideal of the integers `a`
with `a ν` integral) contains `𝔟` can be given `N 𝔟` labels so that two numbers with the same
label differ by an algebraic integer. -/
lemma exists_coset_label {𝔟 : Ideal (𝓞 E)} (h𝔟 : 𝔟 ≠ ⊥) :
    ∃ label : E → Fin (Ideal.absNorm 𝔟), ∀ ν ν' : E,
      𝔟 ≤ denominator ν → 𝔟 ≤ denominator ν' → label ν = label ν' → IsIntegral ℤ (ν - ν') := by
  -- Write `(a) = 𝔟 𝔠` with `a ≠ 0`. Multiplication by `a` maps these numbers into `𝔠` and the
  -- integers onto `(a)`, and `𝔠 / (a)` has `N 𝔟` elements.
  obtain ⟨a, ha, ha_ne⟩ := (Submodule.ne_bot_iff 𝔟).1 h𝔟
  obtain ⟨𝔠, h𝔠⟩ : 𝔟 ∣ Ideal.span {a} := Ideal.dvd_span_singleton.2 ha
  have h_mul (ν : E) (hν : 𝔟 ≤ denominator ν) :
      ∃ x : 𝔠, algebraMap (𝓞 E) E (x : 𝓞 E) = algebraMap (𝓞 E) E a * ν :=
    exists_mem_algebraMap_eq_mul h𝔟 h𝔠 hν
  choose! x hx using h_mul
  let A : AddSubgroup 𝔠 := (Ideal.span {a}).toAddSubgroup.addSubgroupOf 𝔠.toAddSubgroup
  have h_index : A.index = Ideal.absNorm 𝔟 := by
    -- the norm of an ideal is the index of its additive group
    have h_tower : A.index * Ideal.absNorm 𝔠 = Ideal.absNorm (Ideal.span {a}) := by
      rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
      exact AddSubgroup.relIndex_mul_index (h𝔠.trans_le Ideal.mul_le_right)
    have h𝔠_ne : 𝔠 ≠ ⊥ := fun h_bot ↦ ha_ne (by simpa [h_bot] using h𝔠)
    simpa [h𝔠, Ideal.absNorm_eq_zero_iff, h𝔠_ne] using h_tower
  have : Finite (𝔠 ⧸ A) := AddSubgroup.index_ne_zero_iff_finite.1 <| by
    rwa [h_index, Ne, Ideal.absNorm_eq_zero_iff]
  let e : 𝔠 ⧸ A ≃ Fin (Ideal.absNorm 𝔟) := Finite.equivFinOfCardEq h_index
  refine ⟨fun ν : E ↦ e (QuotientAddGroup.mk (x ν)), fun ν ν' hν hν' h_label ↦ ?_⟩
  have h_mem : x ν - x ν' ∈ A := QuotientAddGroup.eq_iff_sub_mem.1 (e.injective h_label)
  obtain ⟨t, ht⟩ : ∃ t : 𝓞 E, t * a = x ν - x ν' :=
    Ideal.mem_span_singleton'.1 (AddSubgroup.mem_addSubgroupOf.1 h_mem)
  have h_eq : algebraMap (𝓞 E) E a * algebraMap (𝓞 E) E t = algebraMap (𝓞 E) E a * (ν - ν') := by
    rw [mul_comm, ← map_mul, ht, map_sub, hx ν hν, hx ν' hν', mul_sub]
  rw [← mul_left_cancel₀ (by simpa using ha_ne) h_eq]
  exact t.isIntegral_coe

/-- For any real `σ ≥ 2`, the sum of `Ideal.absNorm 𝔟 ^ (-σ)` over a finite set `s` of ideals of
the ring of integers of `E` is at most `exp (2 [E : ℚ] * 2 ^ (2 - σ))`: it is at most the value at
`σ` of the Euler product with all coefficients equal to `1`, that is `ζ_E(σ)`. -/
lemma sum_absNorm_inv_rpow_le {σ : ℝ} (hσ : 2 ≤ σ) (s : Finset (Ideal (𝓞 E))) :
    ∑ 𝔟 ∈ s, (Ideal.absNorm 𝔟 : ℝ)⁻¹ ^ σ ≤
      Real.exp (2 * Module.finrank ℚ E * (2 : ℝ) ^ (2 - σ)) := by
  have hσ_pos : 0 < σ := by linarith
  let ζ : ℂ := eulerProd (fun _ : FinPlace E ↦ 1) σ
  have h_sum : HasSum (fun 𝔟 : Ideal (𝓞 E) ↦ (Ideal.absNorm 𝔟 : ℝ)⁻¹ ^ σ) ζ.re := by
    have h_euler : HasSum (fun 𝔟 : Ideal (𝓞 E) ↦ (Ideal.absNorm 𝔟 : ℂ) ^ (-(σ : ℂ))) ζ := by
      simpa using hasSum_eulerProd (K := E) (s := σ) 1 (by simp) (by linarith)
    refine (Complex.hasSum_re h_euler).congr_fun fun 𝔟 ↦ ?_
    rcases Nat.eq_zero_or_pos (Ideal.absNorm 𝔟) with h0 | hpos
    · have hne : (-(σ : ℂ)) ≠ 0 := neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hσ_pos.ne')
      simp [h0, Complex.zero_cpow hne, Real.zero_rpow hσ_pos.ne']
    · have hr : (0 : ℝ) < Ideal.absNorm 𝔟 := Nat.cast_pos.2 hpos
      rw [← Complex.ofReal_natCast, Complex.cpow_neg, ← Complex.ofReal_cpow hr.le,
        ← Complex.ofReal_inv, Complex.ofReal_re, Real.inv_rpow hr.le]
  have h_log : Real.log ‖ζ‖ ≤ 2 * Module.finrank ℚ E * (2 : ℝ) ^ (2 - σ) := by
    obtain ⟨-, h_abs⟩ :
        ζ ≠ 0 ∧ |Real.log ‖ζ‖| ≤ 2 * Module.finrank ℚ E * (2 : ℝ) ^ (2 - σ) :=
      eulerProd_ne_zero_and_abs_log_norm_le (s := σ) (by simp) hσ le_rfl
    exact le_of_abs_le h_abs
  calc _ ≤ ζ.re := sum_le_hasSum s (fun _ _ ↦ by positivity) h_sum
    _ ≤ ‖ζ‖ := Complex.re_le_norm ζ
    _ ≤ _ := Real.le_exp_of_log_le h_log

private def cellDist (a : ℤ) : ℕ :=
  if a = 0 ∨ a = -1 then 0 else if 0 < a then a.toNat else (-a - 1).toNat

private def cellWeight (s : ℝ) (a : ℤ) : ℝ :=
  if cellDist a = 0 then 1 else ((cellDist a : ℝ) ^ s)⁻¹

private lemma cellWeight_nonneg (s : ℝ) (a : ℤ) : 0 ≤ cellWeight s a := by
  unfold cellWeight
  split_ifs <;> positivity

private lemma cellDist_le {x r : ℝ} (hx : 0 < x) :
    (cellDist ⌊Real.sqrt 2 * r / x⌋ : ℝ) ≤ Real.sqrt 2 * |r| / x := by
  set a : ℤ := ⌊Real.sqrt 2 * r / x⌋
  unfold cellDist
  split_ifs with h1 h2
  · simp only [Nat.cast_zero]; positivity
  · have ha_cast : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h2.le]
    rw [ha_cast]
    exact (Int.floor_le _).trans <|
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self r) (Real.sqrt_nonneg _))
        hx.le
  · have hle : a ≤ -2 := by omega
    have ha_cast : (((-a - 1).toNat : ℕ) : ℝ) = -(a : ℝ) - 1 := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
    rw [ha_cast]
    have hlt : Real.sqrt 2 * r / x < (a : ℝ) + 1 := Int.lt_floor_add_one _
    have hneg : -(Real.sqrt 2 * r / x) ≤ Real.sqrt 2 * |r| / x := by
      rw [show -(Real.sqrt 2 * r / x) = Real.sqrt 2 * (-r) / x by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (neg_le_abs r) (Real.sqrt_nonneg _)) hx.le
    linarith

private lemma rpow_inv_le_sub {s : ℝ} (hs : 1 < s) {m : ℕ} (hm : 1 ≤ m) :
    ((m + 1 : ℝ) ^ s)⁻¹ ≤ ((m : ℝ) ^ (1 - s) - (m + 1 : ℝ) ^ (1 - s)) / (s - 1) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hlog1 : Real.log ((m : ℝ) / (m + 1)) ≤ (m : ℝ) / (m + 1) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hm0 hm1)
  have hlog2 : 1 / ((m : ℝ) + 1) ≤ Real.log (((m : ℝ) + 1) / m) := by
    rw [Real.log_div hm1.ne' hm0.ne']
    rw [Real.log_div hm0.ne' hm1.ne'] at hlog1
    have e : (m : ℝ) / (m + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by field_simp [hm1.ne']; ring
    linarith
  have hexp : 1 + (s - 1) / ((m : ℝ) + 1) ≤ (((m : ℝ) + 1) / m) ^ (s - 1) := by
    rw [Real.rpow_def_of_pos (div_pos hm1 hm0)]
    calc 1 + (s - 1) / ((m : ℝ) + 1)
        ≤ 1 + (s - 1) * Real.log (((m : ℝ) + 1) / m) := by
          have := mul_le_mul_of_nonneg_left hlog2 hs1.le
          rw [mul_one_div] at this; linarith
      _ = (s - 1) * Real.log (((m : ℝ) + 1) / m) + 1 := add_comm _ _
      _ ≤ Real.exp ((s - 1) * Real.log (((m : ℝ) + 1) / m)) := Real.add_one_le_exp _
      _ = Real.exp (Real.log (((m : ℝ) + 1) / m) * (s - 1)) := by rw [mul_comm]
  have hmul := mul_le_mul_of_nonneg_right hexp (Real.rpow_pos_of_pos hm1 (1 - s)).le
  have hcancel :
      (((m : ℝ) + 1) / m) ^ (s - 1) * ((m : ℝ) + 1) ^ (1 - s) = (m : ℝ) ^ (1 - s) := by
    rw [Real.div_rpow hm1.le hm0.le, div_mul_eq_mul_div, ← Real.rpow_add hm1,
      show (s - 1) + (1 - s) = 0 by ring, Real.rpow_zero, one_div, ← Real.rpow_neg hm0.le,
      show -(s - 1) = 1 - s by ring]
  have hterm :
      (s - 1) / ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (1 - s) = (s - 1) * (((m : ℝ) + 1) ^ s)⁻¹ := by
    rw [div_mul_eq_mul_div, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hm1,
      show (1 - s) + (-1) = -s by ring, Real.rpow_neg hm1.le]
  rw [add_mul, one_mul, hcancel, hterm] at hmul
  rw [le_div_iff₀ hs1]; linarith

private lemma sum_inv_rpow_le {s : ℝ} (hs : 1 < s) (N : ℕ) :
    ∑ m ∈ range N, ((m + 1 : ℝ) ^ s)⁻¹ ≤ s / (s - 1) := by
  have hs1 : 0 < s - 1 := by linarith
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp; positivity
  · have haux : ∑ m ∈ range N, ((m + 1 : ℝ) ^ s)⁻¹ ≤ 1 + (1 - (N : ℝ) ^ (1 - s)) / (s - 1) := by
      induction N, hN using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [Finset.sum_range_succ]
        calc _ ≤ (1 + (1 - (n : ℝ) ^ (1 - s)) / (s - 1)) +
              ((n : ℝ) ^ (1 - s) - (n + 1 : ℝ) ^ (1 - s)) / (s - 1) :=
            add_le_add ih (rpow_inv_le_sub hs hn)
          _ = 1 + (1 - ((n + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by push_cast; ring
    have hpow : 0 ≤ (N : ℝ) ^ (1 - s) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hdiv : (1 - (N : ℝ) ^ (1 - s)) / (s - 1) ≤ 1 / (s - 1) :=
      div_le_div_of_nonneg_right (by linarith) hs1.le
    have h4 : 1 + 1 / (s - 1) = s / (s - 1) := by field_simp [hs1.ne']; ring
    linarith

private lemma sum_cellWeight_le {s : ℝ} (hs : 1 < s) (T : Finset ℤ) :
    ∑ a ∈ T, cellWeight s a ≤ 2 + 2 * (s / (s - 1)) := by
  classical
  set N := T.sup Int.natAbs + 1
  let S0 : Finset ℤ := {0, -1}
  let Sp : Finset ℤ := (range N).image fun m : ℕ ↦ (m : ℤ) + 1
  let Sn : Finset ℤ := (range N).image fun m : ℕ ↦ -((m : ℤ) + 2)
  have hsub : T ⊆ S0 ∪ (Sp ∪ Sn) := by
    intro a ha
    have hlt : a.natAbs < N := Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) ha)
    by_cases h0 : a = 0 ∨ a = -1
    · rcases h0 with rfl | rfl <;> simp [S0]
    · apply mem_union_right
      rcases lt_or_gt_of_ne (fun h ↦ h0 (Or.inl h)) with hneg | hpos
      · apply mem_union_right
        refine mem_image.2 ⟨(-a - 2).toNat, mem_range.2 ?_, ?_⟩ <;> omega
      · apply mem_union_left
        refine mem_image.2 ⟨(a - 1).toNat, mem_range.2 ?_, ?_⟩ <;> omega
  have hS0 : ∑ a ∈ S0, cellWeight s a = 2 := by
    simp [S0, Finset.sum_pair (by decide : (0 : ℤ) ≠ -1), cellWeight, cellDist]; norm_num
  have hSp : ∑ a ∈ Sp, cellWeight s a = ∑ m ∈ range N, ((m + 1 : ℝ) ^ s)⁻¹ := by
    rw [Finset.sum_image (fun x _ y _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hd : cellDist ((m : ℤ) + 1) = m + 1 := by
      unfold cellDist
      split_ifs <;> omega
    simp only [cellWeight, hd, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.cast_add, Nat.cast_one]
  have hSn : ∑ a ∈ Sn, cellWeight s a = ∑ m ∈ range N, ((m + 1 : ℝ) ^ s)⁻¹ := by
    rw [Finset.sum_image (fun x _ y _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hd : cellDist (-((m : ℤ) + 2)) = m + 1 := by
      unfold cellDist
      split_ifs <;> omega
    simp only [cellWeight, hd, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.cast_add, Nat.cast_one]
  have h_union (A B : Finset ℤ) :
      ∑ a ∈ A ∪ B, cellWeight s a ≤ ∑ a ∈ A, cellWeight s a + ∑ a ∈ B, cellWeight s a := by
    linarith [Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := cellWeight s),
      Finset.sum_nonneg (s := A ∩ B) fun a _ ↦ cellWeight_nonneg s a]
  calc ∑ a ∈ T, cellWeight s a
      ≤ ∑ a ∈ S0 ∪ (Sp ∪ Sn), cellWeight s a :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ cellWeight_nonneg s _
    _ ≤ ∑ a ∈ S0, cellWeight s a + (∑ a ∈ Sp, cellWeight s a + ∑ a ∈ Sn, cellWeight s a) :=
        (h_union S0 (Sp ∪ Sn)).trans (add_le_add_right (h_union Sp Sn) _)
    _ = 2 + 2 * ∑ m ∈ range N, ((m + 1 : ℝ) ^ s)⁻¹ := by rw [hS0, hSp, hSn]; ring
    _ ≤ 2 + 2 * (s / (s - 1)) := by gcongr; exact sum_inv_rpow_le hs N

/-- **2D Pythagorean + AM-GM cell bound**: for any `s > 1`, `x > 0`, and `z : ℂ` (including
`z = 0`), `(max 1 (‖z‖ / x))⁻¹ ^ (2 * s)` is bounded by the product of the 1D cell weights at
`(⌊√2 * z.re / x⌋, ⌊√2 * z.im / x⌋)`. -/
lemma inv_max_one_div_rpow_le_cellWeight_mul {s x : ℝ} {z : ℂ} (hs : 1 < s) (hx : 0 < x) :
    (max 1 (‖z‖ / x))⁻¹ ^ (2 * s) ≤
      cellWeight s ⌊Real.sqrt 2 * z.re / x⌋ * cellWeight s ⌊Real.sqrt 2 * z.im / x⌋ := by
  set a : ℤ := ⌊Real.sqrt 2 * z.re / x⌋
  set b : ℤ := ⌊Real.sqrt 2 * z.im / x⌋
  set da : ℕ := cellDist a
  set db : ℕ := cellDist b
  have hmax1 : 1 ≤ max 1 (‖z‖ / x) := le_max_left _ _
  have hinv_le : (max 1 (‖z‖ / x))⁻¹ ^ (2 * s) ≤ 1 :=
    Real.rpow_le_one (by positivity) (inv_le_one_of_one_le₀ hmax1) (by linarith)
  have hpyth : (da : ℝ) ^ 2 + (db : ℝ) ^ 2 ≤ 2 * (‖z‖ / x) ^ 2 := by
    have hsq (r : ℝ) : (cellDist ⌊Real.sqrt 2 * r / x⌋ : ℝ) ^ 2 ≤ 2 * r ^ 2 / x ^ 2 := by
      calc _ ≤ (Real.sqrt 2 * |r| / x) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (cellDist_le hx) 2
        _ = 2 * r ^ 2 / x ^ 2 := by
            rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
    have hnorm : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    calc (da : ℝ) ^ 2 + (db : ℝ) ^ 2
        ≤ 2 * z.re ^ 2 / x ^ 2 + 2 * z.im ^ 2 / x ^ 2 := add_le_add (hsq z.re) (hsq z.im)
      _ = 2 * (z.re ^ 2 + z.im ^ 2) / x ^ 2 := by ring
      _ = 2 * (‖z‖ / x) ^ 2 := by rw [hnorm, div_pow]; ring
  have hstep : ∀ D : ℝ, 0 < D → D ≤ (‖z‖ / x) ^ 2 →
      (max 1 (‖z‖ / x))⁻¹ ^ (2 * s) ≤ (D ^ s)⁻¹ := by
    intro D hD hDle
    have hz_pos : 0 < ‖z‖ / x := by
      by_contra! hle
      have h0 : ‖z‖ / x = 0 := le_antisymm hle (by positivity)
      rw [h0, zero_pow two_ne_zero] at hDle
      linarith
    have hinv : (‖z‖ / x)⁻¹ ^ 2 ≤ D⁻¹ := by
      rw [inv_pow, inv_le_inv₀ (pow_pos hz_pos 2) hD]
      exact hDle
    calc (max 1 (‖z‖ / x))⁻¹ ^ (2 * s)
        ≤ (‖z‖ / x)⁻¹ ^ (2 * s) :=
          Real.rpow_le_rpow (by positivity) (inv_anti₀ hz_pos (le_max_right _ _)) (by linarith)
      _ = ((‖z‖ / x)⁻¹ ^ 2) ^ s := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; push_cast; rfl
      _ ≤ (D⁻¹) ^ s := Real.rpow_le_rpow (by positivity) hinv (by linarith)
      _ = (D ^ s)⁻¹ := Real.inv_rpow hD.le s
  unfold cellWeight
  change (max 1 (‖z‖ / x))⁻¹ ^ (2 * s) ≤
    (if da = 0 then 1 else ((da : ℝ) ^ s)⁻¹) * (if db = 0 then 1 else ((db : ℝ) ^ s)⁻¹)
  by_cases hda : da = 0
  · by_cases hdb : db = 0
    · simp [hda, hdb, hinv_le]
    · simp only [hda, ↓reduceIte, hdb, one_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hdb)) with h1 | h2
      · rw [← h1]; simp [hinv_le]
      · have hdb2 : (2 : ℝ) ≤ db := Nat.cast_le.2 h2
        exact hstep (db : ℝ) (by linarith) (by nlinarith [sq_nonneg (da : ℝ)])
  · by_cases hdb : db = 0
    · simp only [hda, ↓reduceIte, hdb, mul_one]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hda)) with h1 | h2
      · rw [← h1]; simp [hinv_le]
      · have hda2 : (2 : ℝ) ≤ da := Nat.cast_le.2 h2
        exact hstep (da : ℝ) (by linarith) (by nlinarith [sq_nonneg (db : ℝ)])
    · simp only [hda, hdb, ↓reduceIte]
      have hda_pos : (0 : ℝ) < da := Nat.cast_pos.2 (Nat.pos_of_ne_zero hda)
      have hdb_pos : (0 : ℝ) < db := Nat.cast_pos.2 (Nat.pos_of_ne_zero hdb)
      have hDle : (da : ℝ) * (db : ℝ) ≤ (‖z‖ / x) ^ 2 := by
        nlinarith [sq_nonneg ((da : ℝ) - (db : ℝ))]
      calc (max 1 (‖z‖ / x))⁻¹ ^ (2 * s)
          ≤ (((da : ℝ) * (db : ℝ)) ^ s)⁻¹ := hstep _ (mul_pos hda_pos hdb_pos) hDle
        _ = ((da : ℝ) ^ s)⁻¹ * ((db : ℝ) ^ s)⁻¹ := by
            rw [Real.mul_rpow hda_pos.le hdb_pos.le, mul_inv]

variable [PlaceEmbedding E]

/-- Let `X` be a finite subset of a totally complex field `E` any two elements of which differ by
an algebraic integer, let `s > 1`, and let `x : InfinitePlace E → ℝ` satisfy `0 < x v` and
`∏_v x v ≤ 1`. Then the sum over `ν ∈ X` of `∏_v (max 1 (‖Φ v ν‖ / x v))⁻¹ ^ (2 * s)` is at most
`((2 + 2 * (s / (s - 1))) ^ 2) ^ f`, where `f` is the number of infinite places. -/
lemma sum_coset_weight_le [IsTotallyComplex E] {s : ℝ} (hs : 1 < s)
    {x : InfinitePlace E → ℝ} (hx : ∀ v, 0 < x v) (hprod : ∏ v, x v ≤ 1)
    {X : Finset E} (hX : ∀ ν ∈ X, ∀ ν' ∈ X, IsIntegral ℤ (ν - ν')) :
    ∑ ν ∈ X, ∏ v : InfinitePlace E, (max 1 (‖Φ v ν‖ / x v))⁻¹ ^ (2 * s) ≤
      ((2 + 2 * (s / (s - 1))) ^ 2) ^ Core.numInfPlaces E := by
  classical
  -- A product of squares of side `x v / √2` holds at most one point of `X`, since the product of
  -- the absolute values of a nonzero algebraic integer is at least one and `∏ x v ≤ 1`.
  let cell (ν : E) (v : InfinitePlace E) : ℤ × ℤ :=
    (⌊Real.sqrt 2 * (Φ v ν).re / x v⌋, ⌊Real.sqrt 2 * (Φ v ν).im / x v⌋)
  have h_inj : Set.InjOn cell X := by
    intro ν hν ν' hν' h_cell
    by_contra h_ne
    have h_norm_lt (v : InfinitePlace E) : ‖Φ v (ν - ν')‖ < x v := by
      have hv_eq := congrFun h_cell v
      have h_re : ⌊Real.sqrt 2 * (Φ v ν).re / x v⌋ = ⌊Real.sqrt 2 * (Φ v ν').re / x v⌋ :=
        congrArg Prod.fst hv_eq
      have h_im : ⌊Real.sqrt 2 * (Φ v ν).im / x v⌋ = ⌊Real.sqrt 2 * (Φ v ν').im / x v⌋ :=
        congrArg Prod.snd hv_eq
      have h_sq_lt {r r' : ℝ} (hfl : ⌊Real.sqrt 2 * r / x v⌋ = ⌊Real.sqrt 2 * r' / x v⌋) :
          (r - r') ^ 2 < (x v) ^ 2 / 2 := by
        have habs : |Real.sqrt 2 * r / x v - Real.sqrt 2 * r' / x v| < 1 :=
          Int.abs_sub_lt_one_of_floor_eq_floor hfl
        have hfact : Real.sqrt 2 * r / x v - Real.sqrt 2 * r' / x v =
            Real.sqrt 2 * (r - r') / x v := by ring
        rw [hfact, abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.2 two_pos),
          abs_of_pos (hx v), div_lt_one (hx v)] at habs
        have hsq : (Real.sqrt 2 * |r - r'|) ^ 2 < (x v) ^ 2 :=
          pow_lt_pow_left₀ habs (by positivity) two_ne_zero
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs] at hsq
        linarith
      have h1 := h_sq_lt h_re
      have h2 := h_sq_lt h_im
      have hnorm_sq : ‖Φ v (ν - ν')‖ ^ 2 < (x v) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, map_sub, Complex.sub_re,
          Complex.sub_im]
        linarith
      nlinarith [norm_nonneg (Φ v (ν - ν')), hx v]
    have h_lt : ∏ v : InfinitePlace E, ‖Φ v (ν - ν')‖ < ∏ v : InfinitePlace E, x v :=
      prod_lt_prod_of_nonempty₀ (fun v _ ↦ by simpa [sub_ne_zero] using (Φ v).injective.ne h_ne)
        (fun v _ ↦ h_norm_lt v) univ_nonempty
    exact (one_le_prod_norm_Φ (hX ν hν ν' hν') (sub_ne_zero.2 h_ne)).not_gt (h_lt.trans_le hprod)
  let T₁ (v : InfinitePlace E) : Finset ℤ := X.image fun ν ↦ (cell ν v).1
  let T₂ (v : InfinitePlace E) : Finset ℤ := X.image fun ν ↦ (cell ν v).2
  let w (m : ℤ × ℤ) : ℝ := cellWeight s m.1 * cellWeight s m.2
  calc
    _ ≤ ∑ ν ∈ X, ∏ v : InfinitePlace E, w (cell ν v) := by
      gcongr with ν _ v _
      exact inv_max_one_div_rpow_le_cellWeight_mul hs (hx v)
    _ = ∑ c ∈ X.image cell, ∏ v : InfinitePlace E, w (c v) := by rw [sum_image h_inj]
    _ ≤ ∑ c ∈ Fintype.piFinset (fun v ↦ T₁ v ×ˢ T₂ v), ∏ v : InfinitePlace E, w (c v) := by
      refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun ν hν ↦
        Fintype.mem_piFinset.2 fun v ↦ mem_product.2
          ⟨mem_image_of_mem _ hν, mem_image_of_mem _ hν⟩)
        fun _ _ _ ↦ prod_nonneg fun _ _ ↦ mul_nonneg (cellWeight_nonneg s _) (cellWeight_nonneg s _)
    _ = ∏ v : InfinitePlace E, ∑ m ∈ T₁ v ×ˢ T₂ v, w m :=
      (prod_univ_sum (fun v ↦ T₁ v ×ˢ T₂ v) fun _ ↦ w).symm
    _ = ∏ v : InfinitePlace E, (∑ a ∈ T₁ v, cellWeight s a) * (∑ b ∈ T₂ v, cellWeight s b) := by
      refine prod_congr rfl fun v _ ↦ ?_
      rw [sum_product, sum_mul_sum]
    _ ≤ ∏ _ : InfinitePlace E, (2 + 2 * (s / (s - 1))) ^ 2 := by
      simp_rw [sq]
      exact Finset.prod_le_prod₀ (fun v _ ↦ mul_nonneg (sum_nonneg fun _ _ ↦ cellWeight_nonneg s _)
        (sum_nonneg fun _ _ ↦ cellWeight_nonneg s _)) fun v _ ↦
        mul_le_mul (sum_cellWeight_le hs _) (sum_cellWeight_le hs _)
          (sum_nonneg fun _ _ ↦ cellWeight_nonneg s _)
          (by have : 0 < s - 1 := sub_pos.2 hs; positivity)
    _ = _ := by simp

/-- Let `X` be a finite subset of a totally complex field `E`, `s > 1`, and `x : InfinitePlace E → ℝ`
positive with `∏_v x v ≤ 1`. The archimedean weights `∏_v (max 1 (‖Φ v ν‖ / x v))⁻¹ ^ (2 * s)` of
those `ν ∈ X` with a given nonzero denominator `𝔟` add up to at most
`Ideal.absNorm 𝔟 * ((2 + 2 * (s / (s - 1))) ^ 2) ^ Core.numInfPlaces E`. -/
lemma sum_weight_filter_denominator_eq_le [IsTotallyComplex E] [DecidableEq (Ideal (𝓞 E))]
    {s : ℝ} (hs : 1 < s) {x : InfinitePlace E → ℝ} (hx : ∀ v, 0 < x v) (hprod : ∏ v, x v ≤ 1)
    (X : Finset E) {𝔟 : Ideal (𝓞 E)} (h𝔟 : 𝔟 ≠ ⊥) :
    ∑ ν ∈ X with denominator ν = 𝔟,
        ∏ v : InfinitePlace E, (max 1 (‖Φ v ν‖ / x v))⁻¹ ^ (2 * s) ≤
      Ideal.absNorm 𝔟 * ((2 + 2 * (s / (s - 1))) ^ 2) ^ Core.numInfPlaces E := by
  obtain ⟨label, h_label⟩ : ∃ label : E → Fin (Ideal.absNorm 𝔟), ∀ ν ν' : E,
      𝔟 ≤ denominator ν → 𝔟 ≤ denominator ν' → label ν = label ν' → IsIntegral ℤ (ν - ν') :=
    exists_coset_label h𝔟
  calc
    _ = ∑ k : Fin (Ideal.absNorm 𝔟), ∑ ν ∈ {ν ∈ X | denominator ν = 𝔟} with label ν = k,
          ∏ v : InfinitePlace E, (max 1 (‖Φ v ν‖ / x v))⁻¹ ^ (2 * s) := by rw [sum_fiberwise]
    _ ≤ ∑ _ : Fin (Ideal.absNorm 𝔟), ((2 + 2 * (s / (s - 1))) ^ 2) ^ Core.numInfPlaces E := by
      -- numbers with denominator `𝔟` and the same label differ by an integer
      refine sum_le_sum fun k _ ↦ sum_coset_weight_le hs hx hprod fun ν hν ν' hν' ↦ ?_
      simp only [mem_filter] at hν hν'
      obtain ⟨⟨-, h_den⟩, h_class⟩ := hν
      obtain ⟨⟨-, h_den'⟩, h_class'⟩ := hν'
      exact h_label ν ν' h_den.ge h_den'.ge (h_class.trans h_class'.symm)
    _ = _ := by simp

/-- Let `E` be a totally complex number field with `f = Core.numInfPlaces E` infinite places, let
`s ≥ 3`, and let `x : InfinitePlace E → ℝ` satisfy `0 < x v` and `∏_v x v ≤ 1`. For a finite set
`X ⊂ E`, the sum of `(∏_v (max 1 (‖Φ v ν‖ / x v))⁻¹ ^ (2 * s)) * (Ideal.absNorm (denominator ν))⁻¹ ^ s`
over `ν ∈ X` is at most `((2 + 2 * (s / (s - 1))) ^ 2 * exp (4 * 2 ^ (3 - s))) ^ f`. At `s = 3`
and `x = 1`, this gives `(25 * exp 4) ^ f`. -/
theorem sum_height_inv_rpow_le [IsTotallyComplex E] {s : ℝ} (hs : 3 ≤ s)
    {x : InfinitePlace E → ℝ} (hx : ∀ v, 0 < x v) (hprod : ∏ v, x v ≤ 1) (X : Finset E) :
    ∑ ν ∈ X, (∏ v : InfinitePlace E, (max 1 (‖Φ v ν‖ / x v))⁻¹ ^ (2 * s)) *
      (Ideal.absNorm (denominator ν) : ℝ)⁻¹ ^ s ≤
      ((2 + 2 * (s / (s - 1))) ^ 2 * Real.exp (4 * (2 : ℝ) ^ (3 - s))) ^ Core.numInfPlaces E := by
  classical
  have hs1 : 1 < s := by linarith
  have hs2 : 2 ≤ s - 1 := by linarith
  -- Group the numbers by denominator. Those with denominator `𝔟` give at most `N 𝔟` sums over
  -- cosets, and what remains is the sum of `N 𝔟 ^ (-(s - 1))`.
  calc
    _ = ∑ 𝔟 ∈ X.image denominator, (∑ ν ∈ X with denominator ν = 𝔟,
          ∏ v : InfinitePlace E, (max 1 (‖Φ v ν‖ / x v))⁻¹ ^ (2 * s)) *
          (Ideal.absNorm 𝔟 : ℝ)⁻¹ ^ s := by
      rw [← sum_fiberwise_of_maps_to fun ν hν ↦ mem_image_of_mem denominator hν]
      simp_rw [sum_mul]
      exact sum_congr rfl fun 𝔟 _ ↦ sum_congr rfl fun ν hν ↦ by rw [(mem_filter.1 hν).2]
    _ ≤ ∑ 𝔟 ∈ X.image denominator,
          ((2 + 2 * (s / (s - 1))) ^ 2) ^ Core.numInfPlaces E *
            (Ideal.absNorm 𝔟 : ℝ)⁻¹ ^ (s - 1) := by
      refine sum_le_sum (forall_mem_image.2 fun ν _ ↦ ?_)
      have hne : denominator ν ≠ ⊥ := denominator_ne_bot ν
      have hpos : (0 : ℝ) < Ideal.absNorm (denominator ν) :=
        Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hne))
      have hmul : (Ideal.absNorm (denominator ν) : ℝ) * (Ideal.absNorm (denominator ν) : ℝ)⁻¹ ^ s =
          (Ideal.absNorm (denominator ν) : ℝ)⁻¹ ^ (s - 1) := by
        rw [Real.rpow_sub (inv_pos.2 hpos), Real.rpow_one, div_inv_eq_mul, mul_comm]
      calc _ ≤ (Ideal.absNorm (denominator ν) *
              ((2 + 2 * (s / (s - 1))) ^ 2) ^ Core.numInfPlaces E) *
              (Ideal.absNorm (denominator ν) : ℝ)⁻¹ ^ s :=
            mul_le_mul_of_nonneg_right (sum_weight_filter_denominator_eq_le hs1 hx hprod X hne)
              (by positivity)
        _ = ((2 + 2 * (s / (s - 1))) ^ 2) ^ Core.numInfPlaces E *
              ((Ideal.absNorm (denominator ν) : ℝ) * (Ideal.absNorm (denominator ν) : ℝ)⁻¹ ^ s) := by
            ring
        _ = _ := by rw [hmul]
    _ ≤ ((2 + 2 * (s / (s - 1))) ^ 2) ^ Core.numInfPlaces E *
          Real.exp (2 * Module.finrank ℚ E * (2 : ℝ) ^ (2 - (s - 1))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_absNorm_inv_rpow_le hs2 _) (by positivity)
    _ = _ := by
      have h_rank : (2 * Module.finrank ℚ E * (2 : ℝ) ^ (2 - (s - 1))) =
          Core.numInfPlaces E * (4 * (2 : ℝ) ^ (3 - s)) := by
        rw [finrank_eq_two_mul_card_infinitePlace, show (2 : ℝ) - (s - 1) = 3 - s by ring]
        push_cast
        ring
      rw [h_rank, Real.exp_nat_mul, ← mul_pow]

end New

end
