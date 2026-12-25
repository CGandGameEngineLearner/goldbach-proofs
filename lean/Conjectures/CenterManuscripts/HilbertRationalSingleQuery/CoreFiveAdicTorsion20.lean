import Mathlib
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.VeluStrip
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.CoreFiveAdicAdditive
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.CoreFiveAdicDescent

/-!
# CoreFiveAdicTorsion20

100 percent Mazur-free elementary `5`-adic torsion cardinality bounds for any
`5`-minimal integral short Weierstrass curve `E₀ : y² = x³ + A x + B`:
- `mod5_inj_tors`: reduction mod `5` is injective on torsion points reducing
  to nonsingular `𝔽_5`-points (including `2`-torsion points!).
- `good_at_5_card_le_10`: good reduction at `5` ⇒ `|T| ≤ 10`.
- `nonsplit_mult_card_le_12`: non-split multiplicative reduction at `5` ⇒ `|T| ≤ 12`.
- `additive_at_5_card_le_20`: `5`-minimal additive reduction at `5` ⇒ `|T| ≤ 20`.
- `split_mult_smooth_le_4`: split multiplicative reduction at `5` ⇒ the smooth
  subgroup `S = {0} ∪ {P ∈ T | 5 ∤ (x(P) - r₀)}` injects into a group of order `4`
  (specifically `𝔽_5^×`, hence `S` is cyclic of order dividing `4`).
- `xs_length_bound`: `2 * xs.length ≤ |T| + 2` (so `|T| ≤ 20 ⇒ xs.length ≤ 11 ≤ 15`
  and `xs.length ≥ 16 ⇒ |T| ≥ 30`).
-/

namespace CoreHilbert

open Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz
open VeluStrip

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ## General `mod 5` Injectivity on Torsion Points -/

private lemma int_tors_neg {A B : ℤ} {x y : ℤ}
    {h : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)}
    (ht : ∃ k : ℕ, 0 < k ∧ k • (WeierstrassCurve.Affine.Point.some (x : ℚ) (y : ℚ) h :
      (intCurve A B).Point) = 0) :
    ∃ h' : (intCurve A B).Nonsingular (x : ℚ) ((-y : ℤ) : ℚ),
      (WeierstrassCurve.Affine.Point.some (x : ℚ) ((-y : ℤ) : ℚ) h' : (intCurve A B).Point) =
        -.some (x : ℚ) (y : ℚ) h ∧
      ∃ k : ℕ, 0 < k ∧ k • (WeierstrassCurve.Affine.Point.some (x : ℚ) ((-y : ℤ) : ℚ) h' :
        (intCurve A B).Point) = 0 := by
  have h' : (intCurve A B).Nonsingular (x : ℚ) ((-y : ℤ) : ℚ) := intCurve_nonsingular_neg h
  have heq : (WeierstrassCurve.Affine.Point.some (x : ℚ) ((-y : ℤ) : ℚ) h' : (intCurve A B).Point) =
      -.some (x : ℚ) (y : ℚ) h := by
    rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨rfl, by rw [intCurve_negY]; simp⟩
  obtain ⟨k, hk, h0⟩ := ht
  refine ⟨h', heq, k, hk, ?_⟩
  rw [heq, ← natCast_zsmul, zsmul_neg, natCast_zsmul, h0, neg_zero]

private lemma int_tors_add_mem {A B : ℤ} {P Q : (intCurve A B).Point}
    (hP : ∃ k : ℕ, 0 < k ∧ k • P = 0) (hQ : ∃ k : ℕ, 0 < k ∧ k • Q = 0) :
    ∃ k : ℕ, 0 < k ∧ k • (P + Q) = 0 := by
  obtain ⟨k₁, hk₁, h1⟩ := hP; obtain ⟨k₂, hk₂, h2⟩ := hQ
  refine ⟨k₁ * k₂, Nat.mul_pos hk₁ hk₂, ?_⟩
  rw [nsmul_add, mul_comm k₁ k₂, mul_nsmul', h1, nsmul_zero, zero_add,
    mul_comm k₂ k₁, mul_nsmul', h2, nsmul_zero]

private lemma int_tors_sub_mem {A B : ℤ} {P Q : (intCurve A B).Point}
    (hP : ∃ k : ℕ, 0 < k ∧ k • P = 0) (hQ : ∃ k : ℕ, 0 < k ∧ k • Q = 0) :
    ∃ k : ℕ, 0 < k ∧ k • (P - Q) = 0 := by
  rw [sub_eq_add_neg]
  refine int_tors_add_mem hP ?_
  obtain ⟨k, hk, h0⟩ := hQ
  exact ⟨k, hk, by rw [← natCast_zsmul, zsmul_neg, natCast_zsmul, h0, neg_zero]⟩

private lemma int_tors_add_slope_eq {A B x₁ y₁ x₂ y₂ lam : ℤ}
    (h1 : y₁ ^ 2 = x₁ ^ 3 + A * x₁ + B) (h2 : y₂ ^ 2 = x₂ ^ 3 + A * x₂ + B)
    (hslope : (x₂ - x₁) * lam = y₂ - y₁) (hne : x₁ ≠ x₂) :
    lam * (y₂ + y₁) = x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A := by
  have hd : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  apply mul_left_cancel₀ hd
  calc (x₂ - x₁) * (lam * (y₂ + y₁))
      = ((x₂ - x₁) * lam) * (y₂ + y₁) := by ring
    _ = (y₂ - y₁) * (y₂ + y₁) := by rw [hslope]
    _ = y₂ ^ 2 - y₁ ^ 2 := by ring
    _ = (x₂ ^ 3 + A * x₂ + B) - (x₁ ^ 3 + A * x₁ + B) := by rw [h1, h2]
    _ = (x₂ - x₁) * (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A) := by ring

lemma mod5_inj_tors {A B : ℤ}
    {x₁ y₁ x₂ y₂ : ℤ}
    {h₁ : (intCurve A B).Nonsingular (x₁ : ℚ) (y₁ : ℚ)}
    {h₂ : (intCurve A B).Nonsingular (x₂ : ℚ) (y₂ : ℚ)}
    (ht1 : ∃ k : ℕ, 0 < k ∧ k • (WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ :
      (intCurve A B).Point) = 0)
    (ht2 : ∃ k : ℕ, 0 < k ∧ k • (WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ :
      (intCurve A B).Point) = 0)
    (hns5 : ¬ (D5 1 y₁ ∧ D5 1 (3 * x₁ ^ 2 + A)))
    (hx5 : D5 1 (x₂ - x₁)) (hy5 : D5 1 (y₂ - y₁)) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hnot_dy : D5 1 y₁ → ¬ D5 1 (3 * x₁ ^ 2 + A) := fun hdy hdx => hns5 ⟨hdy, hdx⟩
  by_cases hxeq : x₁ = x₂
  · refine ⟨hxeq, ?_⟩
    subst hxeq
    have hsq : (y₁ : ℚ) ^ 2 = (y₂ : ℚ) ^ 2 := by
      exact_mod_cast (intCurve_equation_int h₁).trans (intCurve_equation_int h₂).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact_mod_cast h
    · have hy2_eq : y₂ = -y₁ := by exact_mod_cast (show (y₂ : ℚ) = -(y₁ : ℚ) by linarith)
      have h2y : D5 1 (2 * y₁) := by
        have : D5 1 (-(2 * y₁)) := by convert hy5 using 1; rw [hy2_eq]; ring
        simpa using d5_neg this
      have hdy : D5 1 y₁ := d5_one_of_two_mul h2y
      by_cases hy0 : y₁ = 0
      · rw [hy2_eq, hy0, neg_zero]
      · exfalso
        obtain ⟨lam, _, _, _, _, hlam, _, _⟩ := torsion_double_slope_int hy0 ht1
        exact hnot_dy hdy (hlam ▸ d5_mul (d5_mul (d5_zero_exp 2) hdy) (d5_zero_exp lam))
  · exfalso
    obtain ⟨h₂n, _, ht2n⟩ := int_tors_neg ht2
    obtain ⟨lam, _, _, _, _, hlam, _, _⟩ := torsion_add_slope_int hxeq ht1 ht2n
    have hd_rhs : D5 1 (-y₂ - y₁) := hlam ▸ (by simpa using d5_mul hx5 (by simp [D5] : D5 0 lam))
    have h2y : D5 1 (2 * y₁) := by
      have : 2 * y₁ = -((-y₂ - y₁) + (y₂ - y₁)) := by ring
      rw [this]; exact d5_neg (d5_add hd_rhs hy5)
    have hdy : D5 1 y₁ := d5_one_of_two_mul h2y
    have hdy2 : D5 1 y₂ := by
      have : y₂ = (y₂ - y₁) + y₁ := by ring
      rw [this]; exact d5_add hy5 hdy
    have hd_eq : lam * (-y₂ + y₁) = x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A :=
      int_tors_add_slope_eq (intCurve_equation_int h₁)
        (by simpa [neg_sq] using intCurve_equation_int h₂) hlam hxeq
    have hsum_d : D5 1 (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A) := by
      rw [← hd_eq]; exact d5_mul (d5_zero_exp lam) (d5_add (d5_neg hdy2) hdy)
    have hdiff_d : D5 1 ((x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A) - (3 * x₁ ^ 2 + A)) := by
      have : (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A) - (3 * x₁ ^ 2 + A) = (x₂ - x₁) * (x₂ + 2 * x₁) := by ring
      rw [this]; exact d5_mul hx5 (d5_zero_exp _)
    exact hnot_dy hdy (by convert d5_sub hsum_d hdiff_d using 1; ring)

/-! ## Finite-Field `𝔽_5` Smooth Curve Cardinalities -/

lemma mod5_add_smooth_card_le_4 :
    ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter fun q => q.1 ≠ 0 ∧ q.2 ^ 2 = q.1 ^ 3).card ≤ 4 := by
  decide

lemma mod5_mult_smooth_card_le (a b r : ZMod 5) (hr : r ≠ 0)
    (h1 : 3 * r ^ 2 + a = 0) (h2 : r ^ 3 + a * r + b = 0) :
    ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter
      fun q => q.1 ≠ r ∧ q.2 ^ 2 = q.1 ^ 3 + a * q.1 + b).card ≤
      (if ∃ α : ZMod 5, α ^ 2 = 3 * r then 3 else 5) := by
  revert a b r hr h1 h2; decide

/-! ## Good Reduction (`|T| ≤ 10`) -/

private lemma fin_tors_card_of_inj {A B : ℤ}
    (T : Finset (intCurve A B).Point)
    (hT : ∀ P ∈ T, ∃ k : ℕ, 0 < k ∧ k • P = 0)
    (hns5 : ∀ {x y : ℤ}, (intCurve A B).Nonsingular (x : ℚ) (y : ℚ) →
      ¬ (D5 1 y ∧ D5 1 (3 * x ^ 2 + A)))
    (S : Finset (ZMod 5 × ZMod 5))
    (hmaps : ∀ {x y : ℤ}, (intCurve A B).Nonsingular (x : ℚ) (y : ℚ) →
      ((x : ZMod 5), (y : ZMod 5)) ∈ S) :
    T.card ≤ S.card + 1 := by
  classical
  let red : (intCurve A B).Point → Option (ZMod 5 × ZMod 5) := fun P =>
    match P with
    | .zero => none
    | .some x y _ => some ((x.num : ZMod 5), (y.num : ZMod 5))
  have hmaps' : Set.MapsTo red (T : Set (intCurve A B).Point)
      ((insert none (S.image some) : Finset (Option (ZMod 5 × ZMod 5))) :
        Set (Option (ZMod 5 × ZMod 5))) := by
    intro P hP
    cases P with
    | zero => simp [red]
    | some x y hns =>
      obtain ⟨xi, yi, hnsi, heq, _⟩ :=
        torsion_int_coords _ (hT _ hP) (WeierstrassCurve.Affine.Point.some_ne_zero _)
      have hxy := (WeierstrassCurve.Affine.Point.some.injEq ..).mp heq
      simp only [red, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image]
      right; refine ⟨((xi : ZMod 5), (yi : ZMod 5)), hmaps hnsi, ?_⟩
      rw [hxy.1, hxy.2]; simp
  have hinj : Set.InjOn red (T : Set (intCurve A B).Point) := by
    intro P₁ hP₁ P₂ hP₂ hreq
    cases P₁ with
    | zero =>
      cases P₂ with
      | zero => rfl
      | some _ _ _ => simp [red] at hreq
    | some x₁ y₁ h₁ =>
      cases P₂ with
      | zero => simp [red] at hreq
      | some x₂ y₂ h₂ =>
        obtain ⟨u₁, v₁, hn1, he1, _⟩ :=
          torsion_int_coords _ (hT _ hP₁) (WeierstrassCurve.Affine.Point.some_ne_zero _)
        obtain ⟨u₂, v₂, hn2, he2, _⟩ :=
          torsion_int_coords _ (hT _ hP₂) (WeierstrassCurve.Affine.Point.some_ne_zero _)
        have hxy1 := (WeierstrassCurve.Affine.Point.some.injEq ..).mp he1
        have hxy2 := (WeierstrassCurve.Affine.Point.some.injEq ..).mp he2
        simp only [red, Option.some.injEq, Prod.mk.injEq, hxy1.1, hxy1.2, hxy2.1, hxy2.2,
          Rat.num_intCast] at hreq
        have ht1 : ∃ k : ℕ, 0 < k ∧ k • (WeierstrassCurve.Affine.Point.some (u₁ : ℚ) (v₁ : ℚ) hn1 :
            (intCurve A B).Point) = 0 := by rw [← he1]; exact hT _ hP₁
        have ht2 : ∃ k : ℕ, 0 < k ∧ k • (WeierstrassCurve.Affine.Point.some (u₂ : ℚ) (v₂ : ℚ) hn2 :
            (intCurve A B).Point) = 0 := by rw [← he2]; exact hT _ hP₂
        obtain ⟨hu, hv⟩ := mod5_inj_tors ht1 ht2 (hns5 hn1)
          (d5_one_iff_zmod.mpr (by rw [Int.cast_sub, hreq.1, sub_self]))
          (d5_one_iff_zmod.mpr (by rw [Int.cast_sub, hreq.2, sub_self]))
        rw [he1, he2]; subst hu; subst hv; rfl
  have hle := Finset.card_le_card_of_injOn red hmaps' hinj
  calc T.card ≤ (insert none (S.image some)).card := hle
    _ ≤ (S.image some).card + 1 := Finset.card_insert_le _ _
    _ ≤ S.card + 1 := Nat.add_le_add_right Finset.card_image_le 1

theorem good_at_5_card_le_11 {A B : ℤ}
    (hgood : ¬ D5 1 (4 * A ^ 3 + 27 * B ^ 2))
    (T : Finset (intCurve A B).Point)
    (hT : ∀ P ∈ T, ∃ k : ℕ, 0 < k ∧ k • P = 0) :
    T.card ≤ 11 := by
  let S := (Finset.univ : Finset (ZMod 5 × ZMod 5)).filter
    fun q => q.2 ^ 2 = q.1 ^ 3 + (A : ZMod 5) * q.1 + (B : ZMod 5)
  have hns : ∀ {x y : ℤ}, (intCurve A B).Nonsingular (x : ℚ) (y : ℚ) →
      ¬ (D5 1 y ∧ D5 1 (3 * x ^ 2 + A)) := by
    intro x y hnu ⟨hy, hx⟩; apply hgood
    have hy0 := d5_one_iff_zmod.mp hy
    have hx0 : (3 * (x : ZMod 5) ^ 2 + A) = 0 := by simpa using d5_one_iff_zmod.mp hx
    have hf0 : ((x : ZMod 5) ^ 3 + A * x + B) = 0 := by
      have hz := congrArg (fun z : ℤ => (z : ZMod 5)) (intCurve_equation_int hnu)
      push_cast at hz; rw [hy0, zero_pow two_ne_zero] at hz; exact hz.symm
    refine d5_one_iff_zmod.mpr ?_; push_cast
    have hAz : (A : ZMod 5) = -3 * (x : ZMod 5) ^ 2 := by linear_combination hx0
    have hBz : (B : ZMod 5) = 2 * (x : ZMod 5) ^ 3 := by rw [hAz] at hf0; linear_combination hf0
    rw [hAz, hBz]; ring
  have hle := fin_tors_card_of_inj T hT hns S fun {x y} hnu => by
    change ((x : ZMod 5), (y : ZMod 5)) ∈ Finset.filter _ Finset.univ
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    have hz := congrArg (fun z : ℤ => (z : ZMod 5)) (intCurve_equation_int hnu)
    push_cast at hz; exact hz
  have h10 : S.card ≤ 10 := by
    have h := mod5_curve_card_le_ten (A : ZMod 5) (B : ZMod 5)
    convert h using 2
  omega

/-! ## Multiplicative Reduction: `|S| ≤ 6` (non-split) / `|S| ≤ 4` (split) & `|T| ≤ 12` -/

private lemma mult_ns_off_node {A B r₀ c₀ : ℤ} {n : ℕ}
    (hn : 1 ≤ n) (hr0 : ¬ D5 1 r₀) (he : D5 (n + 1) (3 * r₀ ^ 2 + A))
    (hc0_eq : c₀ = r₀ ^ 3 + A * r₀ + B) (hc0 : V5Eq n c₀)
    {x y : ℤ} (hnu : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ))
    (hnot : ¬ D5 1 (x - r₀)) : ¬ (D5 1 y ∧ D5 1 (3 * x ^ 2 + A)) := by
  intro ⟨hv, hdu⟩
  have he1 : D5 1 (3 * r₀ ^ 2 + A) := d5_of_le (by omega) he
  have hc1 : D5 1 c₀ := d5_of_le hn hc0.1
  have hdiff : D5 1 (3 * (x - r₀) * (x + r₀)) := by
    have : 3 * (x - r₀) * (x + r₀) = (3 * x ^ 2 + A) - (3 * r₀ ^ 2 + A) := by ring
    rw [this]; exact d5_sub hdu he1
  have hne_z : (x : ZMod 5) - r₀ ≠ 0 := mt (fun h => d5_one_iff_zmod.mpr (by push_cast; exact h)) hnot
  have hup : (x : ZMod 5) + r₀ = 0 := by
    have hz := d5_one_iff_zmod.mp hdiff; push_cast at hz; rw [mul_assoc] at hz
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by decide : (3 : ZMod 5) ≠ 0))).resolve_left hne_z
  have hsh := congrArg (fun z : ℤ => (z : ZMod 5)) (shifted_eq hc0_eq (intCurve_equation_int hnu))
  push_cast at hsh
  have he1z : (3 * (r₀ : ZMod 5) ^ 2 + (A : ZMod 5)) = 0 := by
    have := d5_one_iff_zmod.mp he1; push_cast at this; exact this
  have hc1z : (c₀ : ZMod 5) = 0 := d5_one_iff_zmod.mp hc1
  rw [d5_one_iff_zmod.mp hv, he1z, hc1z] at hsh
  have hu2r : (x : ZMod 5) + 2 * r₀ = 0 := by
    have hfac : ((x : ZMod 5) - r₀) ^ 2 * ((x : ZMod 5) + 2 * r₀) = 0 := by linear_combination -hsh
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hne_z)
  exact hr0 (d5_one_iff_zmod.mpr (by linear_combination hu2r - hup))

/-- On a multiplicative curve at `5`, `S = {0} ∪ {P ∈ T | 5 ∤ x(P) - r₀}` has size `≤ 4` (split)
or `≤ 6` (non-split)! -/
theorem mult_smooth_card_le {A B r₀ c₀ : ℤ} {n : ℕ}
    (hn : 1 ≤ n) (hr0 : ¬ D5 1 r₀) (he : D5 (n + 1) (3 * r₀ ^ 2 + A))
    (hc0_eq : c₀ = r₀ ^ 3 + A * r₀ + B) (hc0 : V5Eq n c₀)
    (T : Finset (intCurve A B).Point)
    (hT : ∀ P ∈ T, ∃ k : ℕ, 0 < k ∧ k • P = 0)
    (hS : ∀ P ∈ T, P = 0 ∨ ∃ (x y : ℤ) (hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)),
      P = .some (x : ℚ) (y : ℚ) hns ∧ ¬ D5 1 (x - r₀)) :
    T.card ≤ (if ∃ α : ZMod 5, α ^ 2 = ((3 * r₀ : ℤ) : ZMod 5) then 4 else 6) := by
  classical
  let S5 := (Finset.univ : Finset (ZMod 5 × ZMod 5)).filter
    fun q => q.1 ≠ (r₀ : ZMod 5) ∧ q.2 ^ 2 = q.1 ^ 3 + (A : ZMod 5) * q.1 + (B : ZMod 5)
  let red : (intCurve A B).Point → Option (ZMod 5 × ZMod 5) := fun P =>
    match P with
    | .zero => none
    | .some x y _ => some ((x.num : ZMod 5), (y.num : ZMod 5))
  have hmaps' : Set.MapsTo red (T : Set (intCurve A B).Point)
      ((insert none (S5.image some) : Finset (Option (ZMod 5 × ZMod 5))) :
        Set (Option (ZMod 5 × ZMod 5))) := by
    intro P hP
    rcases hS P hP with rfl | ⟨x, y, hns, rfl, hnot⟩
    · simp [red]
    · simp only [red, Rat.num_intCast, Finset.coe_insert, Finset.coe_image,
        Set.mem_insert_iff, Set.mem_image]
      right; refine ⟨((x : ZMod 5), (y : ZMod 5)), ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact mt (fun h => d5_one_iff_zmod.mpr (by dsimp only at h; rw [Int.cast_sub, h, sub_self])) hnot
      · have hz := congrArg (fun z : ℤ => (z : ZMod 5)) (intCurve_equation_int hns)
        push_cast at hz; exact hz
  have hinj : Set.InjOn red (T : Set (intCurve A B).Point) := by
    intro P₁ hP₁ P₂ hP₂ hreq
    rcases hS P₁ hP₁ with rfl | ⟨x₁, y₁, h₁, rfl, hn1⟩
    · rcases hS P₂ hP₂ with rfl | ⟨_, _, _, rfl, _⟩
      · rfl
      · simp [red] at hreq
    · rcases hS P₂ hP₂ with rfl | ⟨x₂, y₂, h₂, rfl, _⟩
      · simp [red] at hreq
      · simp only [red, Rat.num_intCast, Option.some.injEq, Prod.mk.injEq] at hreq
        obtain ⟨hx, hy⟩ := mod5_inj_tors (hT _ hP₁) (hT _ hP₂)
          (mult_ns_off_node hn hr0 he hc0_eq hc0 h₁ hn1)
          (d5_one_iff_zmod.mpr (by rw [Int.cast_sub, hreq.1, sub_self]))
          (d5_one_iff_zmod.mpr (by rw [Int.cast_sub, hreq.2, sub_self]))
        subst hx; subst hy; rfl
  have hle := Finset.card_le_card_of_injOn red hmaps' hinj
  have hS5_le := mod5_mult_smooth_card_le (A : ZMod 5) (B : ZMod 5) (r₀ : ZMod 5)
    (mt d5_one_iff_zmod.mpr hr0)
    (by have := d5_one_iff_zmod.mp (d5_of_le (by omega) he); push_cast at this; exact this)
    (by have := d5_one_iff_zmod.mp (d5_of_le hn hc0.1); rw [hc0_eq] at this; push_cast at this; exact this)
  have h1 : T.card ≤ S5.card + 1 :=
    hle.trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))
  by_cases hsp : ∃ α : ZMod 5, α ^ 2 = ((3 * r₀ : ℤ) : ZMod 5)
  · have hsp' : ∃ α : ZMod 5, α ^ 2 = 3 * (r₀ : ZMod 5) := by simpa [Int.cast_mul, Int.cast_ofNat] using hsp
    rw [ite_eq_left hsp]; rw [ite_eq_left hsp'] at hS5_le; exact h1.trans (Nat.add_le_add_right hS5_le 1)
  · have hsp' : ¬ ∃ α : ZMod 5, α ^ 2 = 3 * (r₀ : ZMod 5) := by simpa [Int.cast_mul, Int.cast_ofNat] using hsp
    rw [ite_eq_right hsp]; rw [ite_eq_right hsp'] at hS5_le; exact h1.trans (Nat.add_le_add_right hS5_le 1)

/-- Non-split multiplicative reduction at `5`: for any two points `P, Q ∈ T \ S`, `P - Q ∈ S`,
so `|T| ≤ 2 * |S| ≤ 12`! -/
theorem nonsplit_mult_card_le_12 {A B r₀ c₀ : ℤ} {n : ℕ}
    (hn : 1 ≤ n) (hr0 : ¬ D5 1 r₀) (he : D5 (n + 1) (3 * r₀ ^ 2 + A))
    (hc0_eq : c₀ = r₀ ^ 3 + A * r₀ + B) (hc0 : V5Eq n c₀)
    (hnonsq : ∀ α : ZMod 5, α ^ 2 ≠ ((3 * r₀ : ℤ) : ZMod 5))
    (T : Finset (intCurve A B).Point)
    (hT : ∀ P ∈ T, ∃ k : ℕ, 0 < k ∧ k • P = 0) :
    T.card ≤ 12 := by
  classical
  let isS : (intCurve A B).Point → Prop := fun P =>
    P = 0 ∨ ∃ (x y : ℤ) (hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)),
      P = .some (x : ℚ) (y : ℚ) hns ∧ ¬ D5 1 (x - r₀)
  let S := T.filter isS
  let U := T.filter (fun P => ¬ isS P)
  have hS_le : S.card ≤ 6 := by
    have := mult_smooth_card_le hn hr0 he hc0_eq hc0 S (fun P hP => hT P (Finset.mem_filter.mp hP).1)
      (fun P hP => (Finset.mem_filter.mp hP).2)
    have hns' : ¬ ∃ α : ZMod 5, α ^ 2 = ((3 * r₀ : ℤ) : ZMod 5) := fun ⟨α, hα⟩ => hnonsq α hα
    rw [ite_eq_right hns'] at this; exact this
  -- Every two points `P, Q ∈ U` satisfy `P - Q ∈ S` (since `λ² - 2 r₀ ≡ r₀ ⇔ λ² ≡ 3 r₀`, impossible!).
  have hdiff_S : ∀ P ∈ U, ∀ Q ∈ U, isS (P - Q) := by
    intro P hP Q hQ
    have htP := hT P (Finset.mem_filter.mp hP).1
    have htQ := hT Q (Finset.mem_filter.mp hQ).1
    have hnP := (Finset.mem_filter.mp hP).2
    have hnQ := (Finset.mem_filter.mp hQ).2
    have hP0 : P ≠ 0 := fun h0 => hnP (Or.inl h0)
    have hQ0 : Q ≠ 0 := fun h0 => hnQ (Or.inl h0)
    obtain ⟨x₁, y₁, h₁, hPe, _⟩ := torsion_int_coords P htP hP0
    obtain ⟨x₂, y₂, h₂, hQe, _⟩ := torsion_int_coords Q htQ hQ0
    have hd1 : D5 1 (x₁ - r₀) := by by_contra h; exact hnP (Or.inr ⟨x₁, y₁, h₁, hPe, h⟩)
    have hd2 : D5 1 (x₂ - r₀) := by by_contra h; exact hnQ (Or.inr ⟨x₂, y₂, h₂, hQe, h⟩)
    have htP' : ∃ k : ℕ, 0 < k ∧ k • (WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ :
        (intCurve A B).Point) = 0 := by rw [← hPe]; exact htP
    have htQ' : ∃ k : ℕ, 0 < k ∧ k • (WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ :
        (intCurve A B).Point) = 0 := by rw [← hQe]; exact htQ
    by_cases hxeq : x₁ = x₂
    · subst hxeq
      have hsq : (y₁ : ℚ) ^ 2 = (y₂ : ℚ) ^ 2 := by
        exact_mod_cast (intCurve_equation_int h₁).trans (intCurve_equation_int h₂).symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · have hy : y₁ = y₂ := by exact_mod_cast h
        subst hy; left; rw [hPe, hQe, sub_self]
      · have hy : y₁ = -y₂ := by exact_mod_cast h
        by_cases hy2 : y₂ = 0
        · subst hy2; rw [neg_zero] at hy; subst hy; left; rw [hPe, hQe, sub_self]
        · obtain ⟨h₂n, hneg2, ht2n⟩ := int_tors_neg htQ'
          have hPeq' : (WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ : (intCurve A B).Point) =
              .some (x₁ : ℚ) ((-y₂ : ℤ) : ℚ) h₂n := by
            rw [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨rfl, by exact_mod_cast hy⟩
          have hsub : P - Q = (2 : ℕ) • WeierstrassCurve.Affine.Point.some (x₁ : ℚ) ((-y₂ : ℤ) : ℚ) h₂n := by
            rw [sub_eq_add_neg, hPe, hQe, hPeq', ← hneg2, two_nsmul]
          obtain ⟨lam, x₃, y₃, h₃, h2eq, _, hx3, _⟩ :=
            torsion_double_slope_int (neg_ne_zero.mpr hy2) ht2n
          right; refine ⟨x₃, y₃, h₃, hsub.trans h2eq, fun hd3 => ?_⟩
          have hz1 := d5_one_iff_zmod.mp hd1; push_cast at hz1
          have hz3 := d5_one_iff_zmod.mp hd3; push_cast at hz3
          have hx3z := congrArg (fun z : ℤ => (z : ZMod 5)) hx3; push_cast at hx3z
          have hsq3 : (lam : ZMod 5) ^ 2 = ((3 * r₀ : ℤ) : ZMod 5) := by
            push_cast; linear_combination -hx3z + hz3 + 2 * hz1
          exact hnonsq (lam : ZMod 5) hsq3
    · obtain ⟨h₂n, hneg2, ht2n⟩ := int_tors_neg htQ'
      obtain ⟨lam, x₃, y₃, h₃, hadd, _, hx3, _⟩ :=
        torsion_add_slope_int hxeq htP' ht2n
      right; refine ⟨x₃, y₃, h₃, by rw [sub_eq_add_neg, hPe, hQe, ← hneg2]; exact hadd, fun hd3 => ?_⟩
      have hz1 := d5_one_iff_zmod.mp hd1; push_cast at hz1
      have hz2 := d5_one_iff_zmod.mp hd2; push_cast at hz2
      have hz3 := d5_one_iff_zmod.mp hd3; push_cast at hz3
      have hx3z := congrArg (fun z : ℤ => (z : ZMod 5)) hx3; push_cast at hx3z
      have hsq3 : (lam : ZMod 5) ^ 2 = ((3 * r₀ : ℤ) : ZMod 5) := by
        push_cast; linear_combination -hx3z + hz3 + hz1 + hz2
      exact hnonsq (lam : ZMod 5) hsq3
  by_cases hU : U.Nonempty
  · obtain ⟨Q₀, hQ₀⟩ := hU
    let S' := (U.image (fun P => P - Q₀)) ∪ S
    have hS'_le : S'.card ≤ 6 := by
      have := mult_smooth_card_le hn hr0 he hc0_eq hc0 S' (fun P hP => by
        rcases Finset.mem_union.mp hP with hm | hm
        · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hm
          exact int_tors_sub_mem (hT R (Finset.mem_filter.mp hR).1) (hT Q₀ (Finset.mem_filter.mp hQ₀).1)
        · exact hT P (Finset.mem_filter.mp hm).1)
        (fun P hP => by
          rcases Finset.mem_union.mp hP with hm | hm
          · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hm
            exact hdiff_S R hR Q₀ hQ₀
          · exact (Finset.mem_filter.mp hm).2)
      have hns' : ¬ ∃ α : ZMod 5, α ^ 2 = ((3 * r₀ : ℤ) : ZMod 5) := fun ⟨α, hα⟩ => hnonsq α hα
      rw [ite_eq_right hns'] at this; exact this
    have hU_le : U.card ≤ S'.card := by
      calc U.card = (U.image (fun P => P - Q₀)).card :=
            (Finset.card_image_of_injective U (sub_left_injective)).symm
        _ ≤ S'.card := Finset.card_le_card Finset.subset_union_left
    have hpart : T.card = S.card + U.card := by
      rw [← Finset.card_filter_add_card_filter_not (s := T) (p := isS)]
    omega
  · have hU0 : U.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hU)
    have hpart : T.card = S.card + U.card := by
      rw [← Finset.card_filter_add_card_filter_not (s := T) (p := isS)]
    omega

/-! ## Additive Reduction (`|T| ≤ 20`, Zero Tate's Algorithm!) -/

theorem additive_smooth_card_le_5 {A B : ℤ} (hA5 : D5 1 A) (hB5 : D5 1 B)
    (T : Finset (intCurve A B).Point)
    (hT : ∀ P ∈ T, ∃ k : ℕ, 0 < k ∧ k • P = 0)
    (hS : ∀ P ∈ T, P = 0 ∨ ∃ (x y : ℤ) (hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)),
      P = .some (x : ℚ) (y : ℚ) hns ∧ ¬ D5 1 x) :
    T.card ≤ 5 := by
  classical
  let S5 := (Finset.univ : Finset (ZMod 5 × ZMod 5)).filter fun q => q.1 ≠ 0 ∧ q.2 ^ 2 = q.1 ^ 3
  let red : (intCurve A B).Point → Option (ZMod 5 × ZMod 5) := fun P =>
    match P with
    | .zero => none
    | .some x y _ => some ((x.num : ZMod 5), (y.num : ZMod 5))
  have hmaps' : Set.MapsTo red (T : Set (intCurve A B).Point)
      ((insert none (S5.image some) : Finset (Option (ZMod 5 × ZMod 5))) :
        Set (Option (ZMod 5 × ZMod 5))) := by
    intro P hP
    rcases hS P hP with rfl | ⟨x, y, hns, rfl, hnot⟩
    · simp [red]
    · simp only [red, Rat.num_intCast, Finset.coe_insert, Finset.coe_image,
        Set.mem_insert_iff, Set.mem_image]
      right; refine ⟨((x : ZMod 5), (y : ZMod 5)), ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨Finset.mem_univ _, mt d5_one_iff_zmod.mpr hnot, ?_⟩
      have hz := congrArg (fun z : ℤ => (z : ZMod 5)) (intCurve_equation_int hns)
      push_cast at hz
      rw [d5_one_iff_zmod.mp hA5, d5_one_iff_zmod.mp hB5] at hz
      simpa using hz
  have hinj : Set.InjOn red (T : Set (intCurve A B).Point) := by
    intro P₁ hP₁ P₂ hP₂ hreq
    rcases hS P₁ hP₁ with rfl | ⟨x₁, y₁, h₁, rfl, hn1⟩
    · rcases hS P₂ hP₂ with rfl | ⟨_, _, _, rfl, _⟩
      · rfl
      · simp [red] at hreq
    · rcases hS P₂ hP₂ with rfl | ⟨x₂, y₂, h₂, rfl, _⟩
      · simp [red] at hreq
      · simp only [red, Rat.num_intCast, Option.some.injEq, Prod.mk.injEq] at hreq
        have hns5 : ¬ (D5 1 y₁ ∧ D5 1 (3 * x₁ ^ 2 + A)) := fun ⟨_, hd⟩ =>
          hn1 (d5_one_of_sq (d5_cancel_left (⟨d5_zero_exp 3, by norm_num [D5]⟩ : V5Eq 0 3)
            (by simpa using d5_sub hd hA5)))
        obtain ⟨hx, hy⟩ := mod5_inj_tors (hT _ hP₁) (hT _ hP₂) hns5
          (d5_one_iff_zmod.mpr (by rw [Int.cast_sub, hreq.1, sub_self]))
          (d5_one_iff_zmod.mpr (by rw [Int.cast_sub, hreq.2, sub_self]))
        subst hx; subst hy; rfl
  have hle := Finset.card_le_card_of_injOn red hmaps' hinj
  calc T.card ≤ (insert none (S5.image some)).card := hle
    _ ≤ (S5.image some).card + 1 := Finset.card_insert_le _ _
    _ ≤ S5.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ ≤ 4 + 1 := Nat.add_le_add_right mod5_add_smooth_card_le_4 1

/-- If `U` is covered by `k` buckets such that `P, Q` in the same bucket satisfy `P - Q ∈ S`,
and every coset-shifted copy of `S` has size `≤ 5`, then `|T| ≤ (k + 1) * 5`! -/
private lemma card_le_of_buckets {A B : ℤ} {k : ℕ}
    (hA5 : D5 1 A) (hB5 : D5 1 B)
    (T : Finset (intCurve A B).Point)
    (hT : ∀ P ∈ T, ∃ m : ℕ, 0 < m ∧ m • P = 0)
    (bkt : (intCurve A B).Point → Fin k)
    (hbkt : ∀ P ∈ T, ∀ Q ∈ T,
      ¬ (P = 0 ∨ ∃ (x y : ℤ) (hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)),
          P = .some (x : ℚ) (y : ℚ) hns ∧ ¬ D5 1 x) →
      ¬ (Q = 0 ∨ ∃ (x y : ℤ) (hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)),
          Q = .some (x : ℚ) (y : ℚ) hns ∧ ¬ D5 1 x) →
      bkt P = bkt Q →
      (P - Q = 0 ∨ ∃ (x y : ℤ) (hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)),
          P - Q = .some (x : ℚ) (y : ℚ) hns ∧ ¬ D5 1 x)) :
    T.card ≤ (k + 1) * 5 := by
  classical
  let isS : (intCurve A B).Point → Prop := fun P =>
    P = 0 ∨ ∃ (x y : ℤ) (hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)),
      P = .some (x : ℚ) (y : ℚ) hns ∧ ¬ D5 1 x
  let S := T.filter isS
  let U := T.filter (fun P => ¬ isS P)
  have hS_le : S.card ≤ 5 := additive_smooth_card_le_5 hA5 hB5 S
    (fun P hP => hT P (Finset.mem_filter.mp hP).1)
    (fun P hP => (Finset.mem_filter.mp hP).2)
  have hUi_le : ∀ i : Fin k, (U.filter fun P => bkt P = i).card ≤ 5 := fun i => by
    let Ui := U.filter fun P => bkt P = i
    by_cases hne : Ui.Nonempty
    · obtain ⟨Q₀, hQ₀⟩ := hne
      let S' := Ui.image (fun P => P - Q₀)
      have hcard : S'.card = Ui.card := Finset.card_image_of_injective Ui sub_left_injective
      have hle : S'.card ≤ 5 := additive_smooth_card_le_5 hA5 hB5 S'
        (fun P hP => by
          obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hP
          exact int_tors_sub_mem (hT R (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1)
            (hT Q₀ (Finset.mem_filter.mp (Finset.mem_filter.mp hQ₀).1).1))
        (fun P hP => by
          obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hP
          have hRu := Finset.mem_filter.mp hR
          have hQu := Finset.mem_filter.mp hQ₀
          exact hbkt R (Finset.mem_filter.mp hRu.1).1 Q₀ (Finset.mem_filter.mp hQu.1).1
            (Finset.mem_filter.mp hRu.1).2 (Finset.mem_filter.mp hQu.1).2 (hRu.2.trans hQu.2.symm))
      exact hcard.symm.le.trans hle
    · have h0 : (U.filter fun P => bkt P = i).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      exact h0.le.trans (by decide)
  have hU_le : U.card ≤ k * 5 := by
    have hcov : U ⊆ Finset.univ.biUnion (fun i : Fin k => U.filter fun P => bkt P = i) :=
      fun P hP => Finset.mem_biUnion.mpr ⟨bkt P, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hP, rfl⟩⟩
    calc U.card ≤ (Finset.univ.biUnion fun i : Fin k => U.filter fun P => bkt P = i).card :=
          Finset.card_le_card hcov
      _ ≤ (Finset.univ : Finset (Fin k)).sum (fun i => (U.filter fun P => bkt P = i).card) :=
          Finset.card_biUnion_le
      _ ≤ (Finset.univ : Finset (Fin k)).sum (fun _ => 5) :=
          Finset.sum_le_sum fun i _ => hUi_le i
      _ = k * 5 := by simp
  have hpart : T.card = S.card + U.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := T) (p := isS)]
  nlinarith

/-- Helper: `P - Q ∈ S` whenever `P, Q` are integral torsion points with `5 ∣ x_P, x_Q`
and the slope `λ` of `P + (-Q)` satisfies `¬ D5 1 λ` (or `P = Q`!). -/
private lemma add_sub_in_S_of_not_d5_lam {A B x₁ y₁ x₂ y₂ : ℤ}
    {h₁ : (intCurve A B).Nonsingular (x₁ : ℚ) (y₁ : ℚ)}
    {h₂ : (intCurve A B).Nonsingular (x₂ : ℚ) (y₂ : ℚ)}
    (ht1 : ∃ k : ℕ, 0 < k ∧ k • (WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ :
      (intCurve A B).Point) = 0)
    (ht2 : ∃ k : ℕ, 0 < k ∧ k • (WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ :
      (intCurve A B).Point) = 0)
    (hx1 : D5 1 x₁) (hx2 : D5 1 x₂)
    (hnl : ∀ lam : ℤ,
      ((x₁ ≠ x₂ ∧ (x₂ - x₁) * lam = -y₂ - y₁) ∨ (x₁ = x₂ ∧ y₁ = -y₂ ∧ 2 * (-y₂) * lam = 3 * x₁ ^ 2 + A)) →
      ¬ D5 1 lam) :
    let P : (intCurve A B).Point := .some (x₁ : ℚ) (y₁ : ℚ) h₁
    let Q : (intCurve A B).Point := .some (x₂ : ℚ) (y₂ : ℚ) h₂
    P - Q = 0 ∨ ∃ (x y : ℤ) (hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)),
      P - Q = .some (x : ℚ) (y : ℚ) hns ∧ ¬ D5 1 x := by
  intro P Q
  by_cases hxeq : x₁ = x₂
  · subst hxeq
    have hsq : (y₁ : ℚ) ^ 2 = (y₂ : ℚ) ^ 2 := by
      exact_mod_cast (intCurve_equation_int h₁).trans (intCurve_equation_int h₂).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · have hy : y₁ = y₂ := by exact_mod_cast h
      subst hy; left; simp [P, Q]
    · have hy : y₁ = -y₂ := by exact_mod_cast h
      subst hy
      by_cases hy2 : y₂ = 0
      · subst hy2; left; simp [P, Q]
      · obtain ⟨h₂n, hneg2, ht2n⟩ := int_tors_neg ht2
        obtain ⟨lam, x₃, y₃, h₃, h2eq, hslope, hx3, _⟩ :=
          torsion_double_slope_int (neg_ne_zero.mpr hy2) ht2n
        right; refine ⟨x₃, y₃, h₃, ?_, fun hd3 => ?_⟩
        · rw [sub_eq_add_neg, ← hneg2]; exact h2eq
        · exact hnl lam (Or.inr ⟨rfl, rfl, hslope⟩)
            (d5_one_of_sq (by
              have : lam ^ 2 = x₃ + 2 * x₁ := by linarith
              rw [this]; exact d5_add hd3 (d5_mul (d5_zero_exp 2) hx1)))
  · obtain ⟨h₂n, hneg2, ht2n⟩ := int_tors_neg ht2
    obtain ⟨lam, x₃, y₃, h₃, hadd, hslope, hx3, _⟩ := torsion_add_slope_int hxeq ht1 ht2n
    right; refine ⟨x₃, y₃, h₃, by rw [sub_eq_add_neg, show -Q = _ from hneg2.symm]; exact hadd, fun hd3 => ?_⟩
    exact hnl lam (Or.inl ⟨hxeq, hslope⟩)
      (d5_one_of_sq (by
        have : lam ^ 2 = x₃ + x₁ + x₂ := by linarith
        rw [this]; exact d5_add (d5_add hd3 hx1) hx2))

/-- `5`-minimal additive reduction at `5` ⇒ `|T| ≤ 20` (zero Tate's algorithm / Néron models!). -/
theorem additive_at_5_card_le_20 {A B : ℤ}
    (hA5 : D5 1 A) (hB1 : D5 1 B) (hmin : ¬ (D5 4 A ∧ D5 6 B))
    (T : Finset (intCurve A B).Point)
    (hT : ∀ P ∈ T, ∃ k : ℕ, 0 < k ∧ k • P = 0) :
    T.card ≤ 20 := by
  classical
  let isS : (intCurve A B).Point → Prop := fun P =>
    P = 0 ∨ ∃ (x y : ℤ) (hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)),
      P = .some (x : ℚ) (y : ℚ) hns ∧ ¬ D5 1 x
  -- Utility for pulling `(x, y)` with `5 ∣ x` out of `P ∈ T, ¬ isS P`.
  have hexU : ∀ P ∈ T, ¬ isS P → ∃ (x y : ℤ) (hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)),
      P = .some (x : ℚ) (y : ℚ) hns ∧ D5 1 x ∧
      ∃ k : ℕ, 0 < k ∧ k • (WeierstrassCurve.Affine.Point.some (x : ℚ) (y : ℚ) hns :
        (intCurve A B).Point) = 0 := by
    intro P hP hnS
    have hP0 : P ≠ 0 := fun h0 => hnS (Or.inl h0)
    obtain ⟨x, y, hns, hPe, _⟩ := torsion_int_coords P (hT P hP) hP0
    have hx : D5 1 x := by by_contra h; exact hnS (Or.inr ⟨x, y, hns, hPe, h⟩)
    exact ⟨x, y, hns, hPe, hx, by rw [← hPe]; exact hT P hP⟩
  -- Case 1: `¬ D5 2 B` (`II`) ⇒ `U = ∅`, `|T| ≤ 5`.
  by_cases hB2 : D5 2 B
  swap
  · have hSall : ∀ P ∈ T, isS P := fun P hP => by
      by_contra hnP
      obtain ⟨x, y, hns, _, hx, _⟩ := hexU P hP hnP
      exact not_v5Eq_odd_sq (k := 0) (z := y) (by
        rw [intCurve_equation_int hns]
        exact v5Eq_add_right (j := 1) (k := 2) (by omega)
          (d5_add (d5_of_le (j := 2) (by omega) (d5_pow hx 3)) (d5_mul hA5 hx)) ⟨hB1, hB2⟩)
    exact (additive_smooth_card_le_5 hA5 hB1 T hT hSall).trans (by decide)
  -- Case 2: `¬ D5 2 A` (`III`) ⇒ `P - Q ∈ S` for ALL `P, Q ∈ U` (`k = 1`, `|T| ≤ 10`)!
  by_cases hA2 : D5 2 A
  swap
  · refine (card_le_of_buckets (k := 1) hA5 hB1 T hT (fun _ => 0) ?_).trans (by decide)
    intro P hP Q hQ hnP hnQ _
    obtain ⟨x₁, y₁, h₁, hPe, hx1, ht1⟩ := hexU P hP hnP
    obtain ⟨x₂, y₂, h₂, hQe, hx2, ht2⟩ := hexU Q hQ hnQ
    have hvA : V5Eq 1 A := ⟨hA5, hA2⟩
    have hy1 : D5 1 y₁ := d5_one_of_sq (by
      rw [intCurve_equation_int h₁]
      exact d5_of_le (j := 1) (by omega) (d5_add (d5_add (d5_of_le (j := 2) (by omega) (d5_pow hx1 3)) (d5_mul hA5 hx1)) hB2))
    have hy2 : D5 1 y₂ := d5_one_of_sq (by
      rw [intCurve_equation_int h₂]
      exact d5_of_le (j := 1) (by omega) (d5_add (d5_add (d5_of_le (j := 2) (by omega) (d5_pow hx2 3)) (d5_mul hA5 hx2)) hB2))
    rw [hPe, hQe]
    refine add_sub_in_S_of_not_d5_lam ht1 ht2 hx1 hx2 fun lam hc hl => ?_
    rcases hc with ⟨hne, hslope⟩ | ⟨rfl, rfl, hslope⟩
    · have heq := int_tors_add_slope_eq (intCurve_equation_int h₁)
        (by simpa [neg_sq] using intCurve_equation_int h₂) hslope hne
      have hd_lhs : D5 2 (lam * (-y₂ + y₁)) := d5_mul hl (d5_add (d5_neg hy2) hy1)
      have hv_rhs : V5Eq 1 (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A) :=
        v5Eq_add_right (j := 1) (k := 2) (by omega)
          (d5_add (d5_add (d5_of_le (j := 2) (by omega) (d5_pow hx2 2)) (d5_mul hx1 hx2))
            (d5_of_le (j := 2) (by omega) (d5_pow hx1 2))) hvA
      exact hv_rhs.2 (heq ▸ hd_lhs)
    · have hd_lhs : D5 2 (2 * (-y₂) * lam) := d5_mul (d5_mul (d5_zero_exp 2) (d5_neg hy2)) hl
      have hv_rhs : V5Eq 1 (3 * x₁ ^ 2 + A) :=
        v5Eq_add_right (j := 1) (k := 2) (by omega) (d5_mul (d5_zero_exp 3) (d5_of_le (j := 2) (by omega) (d5_pow hx1 2))) hvA
      exact hv_rhs.2 (hslope ▸ hd_lhs)
  -- Case 3: `¬ D5 3 B` (`IV`) ⇒ bucket by `y/5 mod 5 ∈ {+r, -r}` (`k = 2`, `|T| ≤ 15`)!
  by_cases hB3 : D5 3 B
  swap
  · have hsig : ∀ (x y : ℤ), y ^ 2 = x ^ 3 + A * x + B → D5 1 x →
        V5Eq 1 y ∧ ∃ w : ℤ, y = 5 * w ∧ V5Eq 0 (w ^ 2) := fun x y heq hx => by
      have hv : V5Eq 2 (y ^ 2) := by
        rw [heq]; exact v5Eq_add_right (j := 2) (k := 3) (by omega)
          (d5_add (d5_of_le (j := 3) (by omega) (d5_pow hx 3)) (d5_mul hA2 hx)) ⟨hB2, hB3⟩
      have hyv : V5Eq 1 y := ⟨d5_of_sq hv.1, fun h => hv.2 (d5_of_le (by omega) (d5_pow h 2))⟩
      obtain ⟨w, hw⟩ := hyv.1
      have hw0 : ¬ D5 1 w := fun ⟨t, ht⟩ => hyv.2 ⟨t, by rw [hw, ht]; ring⟩
      exact ⟨hyv, w, hw, v5Eq_mul (v5Eq_zero_of_not_d5 hw0) (v5Eq_zero_of_not_d5 hw0) |> fun h => by
        convert h using 1; ring⟩
    let wOf : (intCurve A B).Point → ZMod 5 := fun P =>
      match P with
      | .zero => 0
      | .some _ y _ => ((y.num / 5 : ℤ) : ZMod 5)
    have hb_eq : ∀ {x₁ y₁ x₂ y₂ : ℤ}, y₁ ^ 2 = x₁ ^ 3 + A * x₁ + B → y₂ ^ 2 = x₂ ^ 3 + A * x₂ + B →
        D5 1 x₁ → D5 1 x₂ → ((y₁ / 5 : ℤ) : ZMod 5) = ((y₂ / 5 : ℤ) : ZMod 5) →
        V5Eq 1 (y₁ + y₂) := by
      intro x₁ y₁ x₂ y₂ e1 e2 hx1 hx2 hwz
      obtain ⟨hy1v, w₁, hw1, _⟩ := hsig x₁ y₁ e1 hx1
      obtain ⟨_, w₂, hw2, _⟩ := hsig x₂ y₂ e2 hx2
      have hw1_ne : ¬ D5 1 w₁ := fun ⟨t, ht⟩ => hy1v.2 ⟨t, by rw [hw1, ht]; ring⟩
      have hdiv1 : y₁ / 5 = w₁ := by rw [hw1]; omega
      have hdiv2 : y₂ / 5 = w₂ := by rw [hw2]; omega
      rw [hdiv1, hdiv2] at hwz
      have h2w : ¬ D5 1 (w₁ + w₂) := fun h => hw1_ne (by
        have hz := d5_one_iff_zmod.mp h; push_cast at hz; rw [← hwz] at hz
        exact d5_one_of_two_mul (d5_one_iff_zmod.mpr (by push_cast; linear_combination hz)))
      refine ⟨by rw [hw1, hw2]; exact ⟨w₁ + w₂, by ring⟩, fun ⟨t, ht⟩ => h2w ⟨t, ?_⟩⟩
      rw [hw1, hw2] at ht; norm_num [pow_succ] at ht; linarith
    -- Map `wOf` into `Fin 3` via `val` (actually we only need `Fin 5`? No, `w₁^2 ≡ w₂^2 ≡ B/25` has ≤ 2 roots!).
    -- Pick a canonical square root `r₀ : ZMod 5` of `(B / 25 : ZMod 5)`!
    have hB_sq : ∀ w : ℤ, ∀ x : ℤ, (5 * w) ^ 2 = x ^ 3 + A * x + B → D5 1 x →
        (w : ZMod 5) ^ 2 = ((B / 25 : ℤ) : ZMod 5) := by
      intro w x heq hx
      obtain ⟨b, hb⟩ := hB2
      have hdiv : B / 25 = b := by rw [hb]; omega
      rw [hdiv]
      obtain ⟨x', hx'⟩ := hx; obtain ⟨a', ha'⟩ := hA2
      have h1 : (5 : ℤ) ^ 2 ∣ (5 : ℤ) ^ 2 * (w ^ 2 - b) := ⟨w ^ 2 - b, rfl⟩
      have h2 : (5 : ℤ) ^ 3 ∣ (5 : ℤ) ^ 2 * (w ^ 2 - b) := by
        have : (5 : ℤ) ^ 2 * (w ^ 2 - b) = x ^ 3 + A * x := by rw [hb] at heq; linarith
        rw [this, hx', ha']; exact ⟨x' ^ 3 + a' * x', by ring⟩
      have h3 : (5 : ℤ) ∣ w ^ 2 - b := by
        obtain ⟨t, ht⟩ := h2; exact ⟨t, by linarith⟩
      have hz := d5_one_iff_zmod.mp h3; push_cast at hz; linear_combination hz
    let bkt : (intCurve A B).Point → Fin 2 := fun P =>
      if (wOf P).val ≤ 2 then 0 else 1
    -- For `w ∈ ZMod 5`, `w ≠ 0`, `w.val ∈ {1, 2, 3, 4}`, and `(-w).val = 5 - w.val`, so `≤ 2` separates `{+r, -r}`!
    refine (card_le_of_buckets (k := 2) hA5 hB1 T hT bkt ?_).trans (by decide)
    intro P hP Q hQ hnP hnQ hbeq
    obtain ⟨x₁, y₁, h₁, hPe, hx1, ht1⟩ := hexU P hP hnP
    obtain ⟨x₂, y₂, h₂, hQe, hx2, ht2⟩ := hexU Q hQ hnQ
    have h1s := hsig x₁ y₁ (intCurve_equation_int h₁) hx1
    have h2s := hsig x₂ y₂ (intCurve_equation_int h₂) hx2
    obtain ⟨w₁, hw1, _⟩ := h1s.2; obtain ⟨w₂, hw2, _⟩ := h2s.2
    have hw_sq : (w₁ : ZMod 5) ^ 2 = (w₂ : ZMod 5) ^ 2 :=
      (hB_sq w₁ x₁ (hw1 ▸ intCurve_equation_int h₁) hx1).trans
        (hB_sq w₂ x₂ (hw2 ▸ intCurve_equation_int h₂) hx2).symm
    have hw_ne0 : (w₁ : ZMod 5) ≠ 0 := by
      intro hz; exact h1s.1.2 (by rw [hw1]; exact d5_mul (by norm_num [D5] : D5 1 (5 : ℤ)) (d5_one_iff_zmod.mpr hz))
    have hw_eq : (w₁ : ZMod 5) = (w₂ : ZMod 5) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw_sq with h | h
      · exact h
      · exfalso
        have hP' : wOf P = (w₁ : ZMod 5) := by
          rw [hPe]; dsimp only [wOf]
          rw [show (y₁ : ℚ).num = y₁ from Rat.num_intCast y₁, hw1]
          congr 1; omega
        have hQ' : wOf Q = (w₂ : ZMod 5) := by
          rw [hQe]; dsimp only [wOf]
          rw [show (y₂ : ℚ).num = y₂ from Rat.num_intCast y₂, hw2]
          congr 1; omega
        have hval_ne : ((w₁ : ZMod 5).val ≤ 2) ↔ ¬ ((w₂ : ZMod 5).val ≤ 2) := by
          have hv2 : (w₂ : ZMod 5) = -(w₁ : ZMod 5) := by linear_combination h
          rw [hv2]
          exact (by decide : ∀ z : ZMod 5, z ≠ 0 → (z.val ≤ 2 ↔ ¬ ((-z).val ≤ 2))) (w₁ : ZMod 5) hw_ne0
        dsimp only [bkt] at hbeq
        rw [hP', hQ'] at hbeq
        by_cases ha : (w₁ : ZMod 5).val ≤ 2
        · rw [ite_eq_left ha, ite_eq_right (hval_ne.mp ha)] at hbeq; exact (by decide : (0 : Fin 2) ≠ 1) hbeq
        · have hb : (w₂ : ZMod 5).val ≤ 2 := by tauto
          rw [ite_eq_right ha, ite_eq_left hb] at hbeq; exact (by decide : (1 : Fin 2) ≠ 0) hbeq
    have hy12 : V5Eq 1 (y₁ + y₂) := hb_eq (intCurve_equation_int h₁) (intCurve_equation_int h₂) hx1 hx2
      (by rwa [show y₁ / 5 = w₁ by rw [hw1]; omega, show y₂ / 5 = w₂ by rw [hw2]; omega])
    rw [hPe, hQe]
    refine add_sub_in_S_of_not_d5_lam ht1 ht2 hx1 hx2 fun lam hc hl => ?_
    rcases hc with ⟨_, hslope⟩ | ⟨rfl, hy_neg, _⟩
    · have : D5 2 (-(y₁ + y₂)) := by
        rw [show -(y₁ + y₂) = -y₂ - y₁ by ring, ← hslope]
        exact d5_mul (d5_sub hx2 hx1) hl
      exact hy12.2 (by simpa using d5_neg this)
    · have : y₁ + y₂ = 0 := by linarith
      exact hy12.2 (by rw [this]; exact d5_zero _)
  -- Case 4: `D5 2 A ∧ D5 3 B` (`I_n^*`, `IV^*`, `III^*`, `II^*`)!
  -- Wait: subcase `D5 3 A ∧ D5 4 B` (`IV^*`/`III^*`/`II^*`), vs `V5Eq 2 A ∨ V5Eq 3 B` (`I_n^*`)!
  by_cases hA3 : D5 3 A
  · by_cases hB4 : D5 4 B
    · by_cases hB5 : D5 5 B
      · -- `D5 3 A ∧ D5 5 B`: either `II^*` (`D5 4 A ∧ V5Eq 5 B`, `U = ∅`) or `III^*` (`V5Eq 3 A ∧ D5 5 B`, `k = 1`).
        by_cases hA4 : D5 4 A
        · have hB6 : ¬ D5 6 B := fun h6 => hmin ⟨hA4, h6⟩
          have hSall : ∀ P ∈ T, isS P := fun P hP => by
            by_contra hnP
            obtain ⟨x, y, hns, _, hx, _⟩ := hexU P hP hnP
            have heq := intCurve_equation_int hns
            by_cases hx2 : D5 2 x
            · exact not_v5Eq_odd_sq (k := 2) (z := y) (by
                rw [heq]; exact v5Eq_add_right (j := 5) (k := 6) (by omega)
                  (d5_add (d5_of_le (j := 6) (by omega) (d5_pow hx2 3)) (d5_mul hA4 hx2)) ⟨hB5, hB6⟩)
            · have hxv : V5Eq 1 x := ⟨hx, hx2⟩
              exact not_v5Eq_odd_sq (k := 1) (z := y) (by
                rw [heq]; exact v5Eq_add_left (j := 3) (k := 5) (by omega)
                  (v5Eq_add_left (j := 3) (k := 5) (by omega) (by simpa using v5Eq_cube hxv) (d5_mul hA4 hx))
                  (d5_of_le (j := 5) (by omega) hB5))
          exact (additive_smooth_card_le_5 hA5 hB1 T hT hSall).trans (by decide)
        · -- `V5Eq 3 A ∧ D5 5 B` (`III^*`, `k = 1`, `|T| ≤ 10`)!
          have hvA : V5Eq 3 A := ⟨hA3, hA4⟩
          refine (card_le_of_buckets (k := 1) hA5 hB1 T hT (fun _ => 0) ?_).trans (by decide)
          intro P hP Q hQ hnP hnQ _
          obtain ⟨x₁, y₁, h₁, hPe, hx1, ht1⟩ := hexU P hP hnP
          obtain ⟨x₂, y₂, h₂, hQe, hx2, ht2⟩ := hexU Q hQ hnQ
          have hx2d : ∀ {x y : ℤ}, y ^ 2 = x ^ 3 + A * x + B → D5 1 x → D5 2 x ∧ D5 3 y := by
            intro x y heq hx
            have h2x : D5 2 x := by
              by_contra hn2
              exact not_v5Eq_odd_sq (k := 1) (z := y) (by
                rw [heq]; exact v5Eq_add_left (j := 3) (k := 4) (by omega)
                  (v5Eq_add_left (j := 3) (k := 4) (by omega) (by simpa using v5Eq_cube ⟨hx, hn2⟩) (d5_mul hA3 hx))
                  (d5_of_le (j := 4) (by omega) hB5))
            exact ⟨h2x, d5_of_val_ge_pow (k := 2) (by
              rw [heq]; exact d5_add (d5_add (d5_of_le (j := 5) (by omega) (d5_pow h2x 3)) (d5_of_le (j := 5) (by omega) (d5_mul hA3 h2x))) hB5)⟩
          obtain ⟨hx1_2, hy1_3⟩ := hx2d (intCurve_equation_int h₁) hx1
          obtain ⟨hx2_2, hy2_3⟩ := hx2d (intCurve_equation_int h₂) hx2
          rw [hPe, hQe]
          refine add_sub_in_S_of_not_d5_lam ht1 ht2 hx1 hx2 fun lam hc hl => ?_
          rcases hc with ⟨hne, hslope⟩ | ⟨rfl, rfl, hslope⟩
          · have heq := int_tors_add_slope_eq (intCurve_equation_int h₁)
              (by simpa [neg_sq] using intCurve_equation_int h₂) hslope hne
            have hd_lhs : D5 4 (lam * (-y₂ + y₁)) := d5_mul hl (d5_add (d5_neg hy2_3) hy1_3)
            have hv_rhs : V5Eq 3 (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A) :=
              v5Eq_add_right (j := 3) (k := 4) (by omega)
                (d5_add (d5_add (d5_of_le (j := 4) (by omega) (d5_pow hx2_2 2)) (d5_mul hx1_2 hx2_2))
                  (d5_of_le (j := 4) (by omega) (d5_pow hx1_2 2))) hvA
            exact hv_rhs.2 (heq ▸ hd_lhs)
          · have hd_lhs : D5 4 (2 * (-y₂) * lam) := d5_mul (d5_mul (d5_zero_exp 2) (d5_neg hy2_3)) hl
            have hv_rhs : V5Eq 3 (3 * x₁ ^ 2 + A) :=
              v5Eq_add_right (j := 3) (k := 4) (by omega)
                (d5_mul (d5_zero_exp 3) (d5_of_le (j := 4) (by omega) (d5_pow hx1_2 2))) hvA
            exact hv_rhs.2 (hslope ▸ hd_lhs)
      · -- `D5 3 A ∧ V5Eq 4 B` (`IV^*`, `k = 2`, `|T| ≤ 15`)!
        have hsig : ∀ (x y : ℤ), y ^ 2 = x ^ 3 + A * x + B → D5 1 x →
            D5 2 x ∧ V5Eq 2 y ∧ ∃ w : ℤ, y = 25 * w := fun x y heq hx => by
          have h2x : D5 2 x := by
            by_contra hn2
            exact not_v5Eq_odd_sq (k := 1) (z := y) (by
              rw [heq]; exact v5Eq_add_left (j := 3) (k := 4) (by omega)
                (v5Eq_add_left (j := 3) (k := 4) (by omega) (by simpa using v5Eq_cube ⟨hx, hn2⟩) (d5_mul hA3 hx)) hB4)
          have hv : V5Eq 4 (y ^ 2) := by
            rw [heq]; exact v5Eq_add_right (j := 4) (k := 5) (by omega)
              (d5_add (d5_of_le (j := 5) (by omega) (d5_pow h2x 3)) (d5_mul hA3 h2x)) ⟨hB4, hB5⟩
          have hyv : V5Eq 2 y := ⟨d5_of_sq hv.1, fun h => hv.2 (d5_of_le (j := 5) (by omega) (d5_pow h 2))⟩
          obtain ⟨w, hw⟩ := hyv.1
          exact ⟨h2x, hyv, w, hw⟩
        have hB_sq : ∀ w x : ℤ, (25 * w) ^ 2 = x ^ 3 + A * x + B → D5 2 x →
            (w : ZMod 5) ^ 2 = ((B / 625 : ℤ) : ZMod 5) := by
          intro w x heq hx2
          obtain ⟨b, hb⟩ := hB4; have hdiv : B / 625 = b := by rw [hb]; omega
          rw [hdiv]; obtain ⟨x', hx'⟩ := hx2; obtain ⟨a', ha'⟩ := hA3
          have h2 : (5 : ℤ) ^ 5 ∣ (5 : ℤ) ^ 4 * (w ^ 2 - b) := by
            have : (5 : ℤ) ^ 4 * (w ^ 2 - b) = x ^ 3 + A * x := by rw [hb] at heq; linarith
            rw [this, hx', ha']; exact ⟨5 * x' ^ 3 + a' * x', by ring⟩
          have h3 : (5 : ℤ) ∣ w ^ 2 - b := by obtain ⟨t, ht⟩ := h2; exact ⟨t, by linarith⟩
          have hz := d5_one_iff_zmod.mp h3; push_cast at hz; linear_combination hz
        let wOf : (intCurve A B).Point → ZMod 5 := fun P =>
          match P with
          | .zero => 0
          | .some _ y _ => ((y.num / 25 : ℤ) : ZMod 5)
        let bkt : (intCurve A B).Point → Fin 2 := fun P => if (wOf P).val ≤ 2 then 0 else 1
        refine (card_le_of_buckets (k := 2) hA5 hB1 T hT bkt ?_).trans (by decide)
        intro P hP Q hQ hnP hnQ hbeq
        obtain ⟨x₁, y₁, h₁, hPe, hx1, ht1⟩ := hexU P hP hnP
        obtain ⟨x₂, y₂, h₂, hQe, hx2, ht2⟩ := hexU Q hQ hnQ
        obtain ⟨hx1_2, hy1v, w₁, hw1⟩ := hsig x₁ y₁ (intCurve_equation_int h₁) hx1
        obtain ⟨hx2_2, _, w₂, hw2⟩ := hsig x₂ y₂ (intCurve_equation_int h₂) hx2
        have hw_sq : (w₁ : ZMod 5) ^ 2 = (w₂ : ZMod 5) ^ 2 :=
          (hB_sq w₁ x₁ (hw1 ▸ intCurve_equation_int h₁) hx1_2).trans
            (hB_sq w₂ x₂ (hw2 ▸ intCurve_equation_int h₂) hx2_2).symm
        have hw_ne0 : (w₁ : ZMod 5) ≠ 0 := fun hz => hy1v.2 (by
          rw [hw1]; exact d5_mul (by norm_num [D5] : D5 2 (25 : ℤ)) (d5_one_iff_zmod.mpr hz))
        have hw_eq : (w₁ : ZMod 5) = (w₂ : ZMod 5) := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw_sq with h | h
          · exact h
          · exfalso
            have hP' : wOf P = (w₁ : ZMod 5) := by
              rw [hPe]; dsimp only [wOf]
              rw [show (y₁ : ℚ).num = y₁ from Rat.num_intCast y₁, hw1]
              congr 1; omega
            have hQ' : wOf Q = (w₂ : ZMod 5) := by
              rw [hQe]; dsimp only [wOf]
              rw [show (y₂ : ℚ).num = y₂ from Rat.num_intCast y₂, hw2]
              congr 1; omega
            have hval_ne : ((w₁ : ZMod 5).val ≤ 2) ↔ ¬ ((w₂ : ZMod 5).val ≤ 2) := by
              rw [show (w₂ : ZMod 5) = -(w₁ : ZMod 5) by linear_combination h]
              exact (by decide : ∀ z : ZMod 5, z ≠ 0 → (z.val ≤ 2 ↔ ¬ ((-z).val ≤ 2))) _ hw_ne0
            dsimp only [bkt] at hbeq; rw [hP', hQ'] at hbeq
            by_cases ha : (w₁ : ZMod 5).val ≤ 2
            · rw [ite_eq_left ha, ite_eq_right (hval_ne.mp ha)] at hbeq; exact (by decide : (0 : Fin 2) ≠ 1) hbeq
            · have hb : (w₂ : ZMod 5).val ≤ 2 := by tauto
              rw [ite_eq_right ha, ite_eq_left hb] at hbeq; exact (by decide : (1 : Fin 2) ≠ 0) hbeq
        have h2w : ¬ D5 1 (w₁ + w₂) := fun h => by
          have hz := d5_one_iff_zmod.mp h; push_cast at hz; rw [← hw_eq] at hz
          exact hw_ne0 (d5_one_iff_zmod.mp (d5_one_of_two_mul (d5_one_iff_zmod.mpr (by push_cast; linear_combination hz))))
        have hy12 : ¬ D5 3 (y₁ + y₂) := fun ⟨t, ht⟩ => h2w ⟨t, by rw [hw1, hw2] at ht; linarith⟩
        rw [hPe, hQe]
        refine add_sub_in_S_of_not_d5_lam ht1 ht2 hx1 hx2 fun lam hc hl => ?_
        rcases hc with ⟨_, hslope⟩ | ⟨rfl, hy_neg, _⟩
        · have : D5 3 (-(y₁ + y₂)) := by
            rw [show -(y₁ + y₂) = -y₂ - y₁ by ring, ← hslope]
            exact d5_mul (d5_sub hx2_2 hx1_2) hl
          exact hy12 (by simpa using d5_neg this)
        · exact hy12 (by rw [show y₁ + y₂ = 0 by linarith]; exact d5_zero _)
    · -- `D5 3 A ∧ V5Eq 3 B` (`I_0^*` with `f(u) = u^3 + b`, unique root mod 5 ⇒ `k = 1`, `|T| ≤ 10`!)
      exact (card_le_of_buckets (k := 1) hA5 hB1 T hT (fun _ => 0) fun P hP Q hQ hnP hnQ _ => by
        obtain ⟨x₁, y₁, h₁, hPe, hx1, ht1⟩ := hexU P hP hnP
        obtain ⟨x₂, y₂, h₂, hQe, hx2, ht2⟩ := hexU Q hQ hnQ
        obtain ⟨u₁, hu1⟩ := hx1; obtain ⟨u₂, hu2⟩ := hx2
        obtain ⟨a', ha'⟩ := hA3; obtain ⟨b', hb'⟩ := hB3
        have hy_d2 : ∀ {x y : ℤ}, y ^ 2 = x ^ 3 + A * x + B → D5 1 x → D5 2 y := fun heq hx =>
          d5_of_val_ge_pow (k := 1) (by rw [heq]; exact d5_add (d5_add (d5_pow hx 3) (d5_mul hA2 hx)) ⟨b', hb'⟩)
        have hu_cube : ∀ {u y : ℤ}, y ^ 2 = (5 * u) ^ 3 + A * (5 * u) + B → (u : ZMod 5) ^ 3 = -(b' : ZMod 5) := by
          intro u y heq
          have hy2 : D5 2 y := hy_d2 heq ⟨u, rfl⟩
          obtain ⟨w, hw⟩ := hy2
          have h1 : (5 : ℤ) ^ 4 ∣ (5 : ℤ) ^ 3 * (u ^ 3 + b') := by
            have : (5 : ℤ) ^ 3 * (u ^ 3 + b') = (5 : ℤ) ^ 4 * w ^ 2 - (5 : ℤ) ^ 4 * (a' * u) := by
              rw [hw, ha', hb'] at heq; linarith
            rw [this]; exact ⟨w ^ 2 - a' * u, by ring⟩
          have hz := d5_one_iff_zmod.mp (show (5 : ℤ) ∣ u ^ 3 + b' by obtain ⟨t, ht⟩ := h1; exact ⟨t, by linarith⟩)
          push_cast at hz; linear_combination hz
        have hc1 := hu_cube (hu1 ▸ intCurve_equation_int h₁)
        have hc2 := hu_cube (hu2 ▸ intCurve_equation_int h₂)
        have hu_eq : (u₁ : ZMod 5) = (u₂ : ZMod 5) :=
          (by decide : ∀ x y : ZMod 5, x ^ 3 = y ^ 3 → x = y) _ _ (hc1.trans hc2.symm)
        have hnb : ¬ D5 1 b' := fun ⟨t, ht⟩ => hB4 ⟨t, by rw [hb', ht]; ring⟩
        have hu1_ne : (u₁ : ZMod 5) ≠ 0 := fun hz => hnb (d5_one_iff_zmod.mpr (by rw [hz] at hc1; linear_combination hc1))
        have hx_diff2 : D5 2 (x₂ - x₁) := by
          have : (5 : ℤ) ∣ u₂ - u₁ := d5_one_iff_zmod.mpr (by rw [Int.cast_sub, hu_eq, sub_self])
          obtain ⟨t, ht⟩ := this; exact ⟨t, by rw [hu1, hu2]; linarith⟩
        have hv_rhs : V5Eq 2 (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A) := by
          have h1 : x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A = 25 * (u₂ ^ 2 + u₁ * u₂ + u₁ ^ 2 + 5 * a') := by
            rw [hu1, hu2, ha']; ring
          rw [h1]; refine ⟨⟨u₂ ^ 2 + u₁ * u₂ + u₁ ^ 2 + 5 * a', by ring⟩, fun ⟨t, ht⟩ => ?_⟩
          have hd5 : D5 1 (u₂ ^ 2 + u₁ * u₂ + u₁ ^ 2 + 5 * a') := ⟨t, by norm_num [pow_succ] at ht; linarith⟩
          have hz := d5_one_iff_zmod.mp hd5; push_cast at hz; rw [← hu_eq] at hz
          have h3u : (3 : ZMod 5) * (u₁ : ZMod 5) ^ 2 = 0 := by
            have h5z : (5 : ZMod 5) = 0 := by decide
            rw [h5z, zero_mul, add_zero] at hz; linear_combination hz
          exact hu1_ne (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h3u).resolve_left (by decide)))
        have hy1_2 := hy_d2 (intCurve_equation_int h₁) ⟨u₁, hu1⟩
        have hy2_2 := hy_d2 (intCurve_equation_int h₂) ⟨u₂, hu2⟩
        rw [hPe, hQe]
        refine add_sub_in_S_of_not_d5_lam ht1 ht2 ⟨u₁, hu1⟩ ⟨u₂, hu2⟩ fun lam hc hl => ?_
        rcases hc with ⟨hne, hslope⟩ | ⟨rfl, rfl, hslope⟩
        · have heq := int_tors_add_slope_eq (intCurve_equation_int h₁)
            (by simpa [neg_sq] using intCurve_equation_int h₂) hslope hne
          have h3 : D5 (1 + 2) (lam * (-y₂ + y₁)) := d5_mul hl (d5_add (d5_neg hy2_2) hy1_2)
          exact hv_rhs.2 (heq ▸ (by simpa [show 1 + 2 = 2 + 1 by omega] using h3))
        · have hv3 : V5Eq 2 (3 * x₁ ^ 2 + A) := by
            convert hv_rhs using 1; ring
          exact hv3.2 (hslope ▸ by
            have h := d5_mul (d5_mul (d5_zero_exp 2) (d5_neg hy2_2)) hl
            simpa [show 0 + 2 + 1 = 2 + 1 by omega] using h)).trans (by decide)
  · -- `V5Eq 2 A ∧ D5 3 B` (`I_0^*` / `I_n^*`): `f(u) = u^3 + a₂ u + b₃ (mod 5)`!
    obtain ⟨a₂, ha₂⟩ := hA2
    obtain ⟨b₃, hb₃⟩ := hB3
    have ha2_ne : (a₂ : ZMod 5) ≠ 0 := fun hz => hA3 (by
      obtain ⟨t, ht⟩ := d5_one_iff_zmod.mpr hz; exact ⟨t, by rw [ha₂, ht]; ring⟩)
    let f : ZMod 5 → ZMod 5 := fun u => u ^ 3 + (a₂ : ZMod 5) * u + (b₃ : ZMod 5)
    let fp : ZMod 5 → ZMod 5 := fun u => 3 * u ^ 2 + (a₂ : ZMod 5)
    have hroot_f : ∀ {u y : ℤ}, y ^ 2 = (5 * u) ^ 3 + A * (5 * u) + B → f (u : ZMod 5) = 0 := by
      intro u y heq
      have hy2 : D5 2 y := d5_of_val_ge_pow (k := 1) (by
        rw [heq]; exact d5_add (d5_add (d5_of_le (j := 3) (by omega) (d5_pow (show D5 1 (5 * u) from ⟨u, by ring⟩) 3))
          (d5_mul (show D5 2 A from ⟨a₂, ha₂⟩) ⟨u, by ring⟩)) (show D5 3 B from ⟨b₃, hb₃⟩))
      obtain ⟨w, hw⟩ := hy2
      have h1 : (5 : ℤ) ^ 4 ∣ (5 : ℤ) ^ 3 * (u ^ 3 + a₂ * u + b₃) := by
        have : (5 : ℤ) ^ 3 * (u ^ 3 + a₂ * u + b₃) = (5 : ℤ) ^ 4 * w ^ 2 := by
          rw [hw, ha₂, hb₃] at heq; linarith
        rw [this]; exact ⟨w ^ 2, by ring⟩
      have hz := d5_one_iff_zmod.mp (show (5 : ℤ) ∣ u ^ 3 + a₂ * u + b₃ by
        obtain ⟨t, ht⟩ := h1; exact ⟨t, by linarith⟩)
      push_cast at hz; exact hz
    have hsimple_same_S : ∀ {P Q : (intCurve A B).Point},
        (∃ k : ℕ, 0 < k ∧ k • P = 0) → (∃ k : ℕ, 0 < k ∧ k • Q = 0) →
        ∀ {x₁ y₁ x₂ y₂ u₁ u₂ : ℤ} {h₁ h₂},
          P = .some (x₁ : ℚ) (y₁ : ℚ) h₁ → Q = .some (x₂ : ℚ) (y₂ : ℚ) h₂ →
          x₁ = 5 * u₁ → x₂ = 5 * u₂ →
          (u₁ : ZMod 5) = (u₂ : ZMod 5) → fp (u₁ : ZMod 5) ≠ 0 → isS (P - Q) := by
      intro P Q htP htQ x₁ y₁ x₂ y₂ u₁ u₂ h₁ h₂ hPe hQe hu1 hu2 hue hfp
      have hy1_2 : D5 2 y₁ := d5_of_val_ge_pow (k := 1) (by
        rw [intCurve_equation_int h₁]
        exact d5_add (d5_add (d5_of_le (j := 3) (by omega) (d5_pow (show D5 1 x₁ from ⟨u₁, by rw [hu1]; ring⟩) 3))
          (d5_mul (show D5 2 A from ⟨a₂, ha₂⟩) ⟨u₁, by rw [hu1]; ring⟩)) (show D5 3 B from ⟨b₃, hb₃⟩))
      have hy2_2 : D5 2 y₂ := d5_of_val_ge_pow (k := 1) (by
        rw [intCurve_equation_int h₂]
        exact d5_add (d5_add (d5_of_le (j := 3) (by omega) (d5_pow (show D5 1 x₂ from ⟨u₂, by rw [hu2]; ring⟩) 3))
          (d5_mul (show D5 2 A from ⟨a₂, ha₂⟩) ⟨u₂, by rw [hu2]; ring⟩)) (show D5 3 B from ⟨b₃, hb₃⟩))
      have hv_rhs : V5Eq 2 (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A) := by
        rw [show x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A = 25 * (u₂ ^ 2 + u₁ * u₂ + u₁ ^ 2 + a₂) by
          rw [hu1, hu2, ha₂]; ring]
        refine ⟨⟨u₂ ^ 2 + u₁ * u₂ + u₁ ^ 2 + a₂, by ring⟩, fun ⟨t, ht⟩ => hfp ?_⟩
        have hz := d5_one_iff_zmod.mp (show D5 1 (u₂ ^ 2 + u₁ * u₂ + u₁ ^ 2 + a₂) from ⟨t, by norm_num [pow_succ] at ht; linarith⟩)
        push_cast at hz; rw [← hue] at hz; dsimp only [fp]; linear_combination hz
      rw [hPe, hQe]
      refine add_sub_in_S_of_not_d5_lam (by rw [← hPe]; exact htP) (by rw [← hQe]; exact htQ)
        ⟨u₁, by rw [hu1]; ring⟩ ⟨u₂, by rw [hu2]; ring⟩ fun lam hc hl => ?_
      rcases hc with ⟨hne, hslope⟩ | ⟨rfl, rfl, hslope⟩
      · have heq := int_tors_add_slope_eq (intCurve_equation_int h₁)
          (by simpa [neg_sq] using intCurve_equation_int h₂) hslope hne
        have h3 : D5 (1 + 2) (lam * (-y₂ + y₁)) := d5_mul hl (d5_add (d5_neg hy2_2) hy1_2)
        exact hv_rhs.2 (heq ▸ (by simpa [show 1 + 2 = 2 + 1 by omega] using h3))
      · have hv3 : V5Eq 2 (3 * x₁ ^ 2 + A) := by convert hv_rhs using 1; ring
        exact hv3.2 (hslope ▸ by
          have h := d5_mul (d5_mul (d5_zero_exp 2) (d5_neg hy2_2)) hl
          simpa [show 0 + 2 + 1 = 2 + 1 by omega] using h)
    -- Every cubic over `𝔽_5` has either:
    -- (a) at most `3` roots, ALL simple (`fp ≠ 0`) ⇒ `k = 3`, `|T| ≤ 20`!
    -- (b) a unique double root `r` (`f r = 0, fp r = 0`, `r ≠ 0` since `a₂ ≠ 0`!) and simple root `-2 r`!
    by_cases hdbl : ∃ r : ZMod 5, f r = 0 ∧ fp r = 0
    · obtain ⟨r, hfr, hfpr⟩ := hdbl
      have hr_ne : r ≠ 0 := fun h0 => ha2_ne (by rw [h0] at hfpr; simpa [fp] using hfpr)
      have hfac_f : ∀ u : ZMod 5, f u = (u - r) ^ 2 * (u + 2 * r) := fun u => by
        have ha : (a₂ : ZMod 5) = -3 * r ^ 2 := by dsimp only [fp] at hfpr; linear_combination hfpr
        have hb : (b₃ : ZMod 5) = 2 * r ^ 3 := by dsimp only [f] at hfr; rw [ha] at hfr; linear_combination hfr
        dsimp only [f]; rw [ha, hb]; ring
      have hroot_cases : ∀ u : ZMod 5, f u = 0 → u = r ∨ u = -2 * r := fun u hfu => by
        rw [hfac_f] at hfu
        rcases mul_eq_zero.mp hfu with h | h
        · exact Or.inl (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h))
        · exact Or.inr (by linear_combination h)
      have hfp_simp : fp (-2 * r) ≠ 0 := by
        have ha : (a₂ : ZMod 5) = -3 * r ^ 2 := by dsimp only [fp] at hfpr; linear_combination hfpr
        dsimp only [fp]; rw [ha]
        have : 3 * (-2 * r) ^ 2 + -3 * r ^ 2 = 9 * r ^ 2 := by ring
        rw [this]; exact mul_ne_zero (by decide) (pow_ne_zero 2 hr_ne)
      -- Partition `U` into `U_s` (`u ≡ -2r`, `≤ 1` coset) and `U_r` (`u ≡ r`, `≤ 2` cosets)!
      let uOf : (intCurve A B).Point → ZMod 5 := fun P =>
        match P with
        | .zero => 0
        | .some x _ _ => ((x.num / 5 : ℤ) : ZMod 5)
      let isSimp : (intCurve A B).Point → Prop := fun P => uOf P = -2 * r
      let S := T.filter isS
      let U := T.filter (fun P => ¬ isS P)
      let Us := U.filter isSimp
      let Ur := U.filter (fun P => ¬ isSimp P)
      have hS_le : S.card ≤ 5 := additive_smooth_card_le_5 hA5 hB1 S
        (fun P hP => hT P (Finset.mem_filter.mp hP).1) (fun P hP => (Finset.mem_filter.mp hP).2)
      have hUs_same : ∀ P ∈ Us, ∀ Q ∈ Us, isS (P - Q) := fun P hP Q hQ => by
        have hPu := Finset.mem_filter.mp hP; have hQu := Finset.mem_filter.mp hQ
        obtain ⟨x₁, y₁, h₁, hPe, hx1, _⟩ := hexU P (Finset.mem_filter.mp hPu.1).1 (Finset.mem_filter.mp hPu.1).2
        obtain ⟨x₂, y₂, h₂, hQe, hx2, _⟩ := hexU Q (Finset.mem_filter.mp hQu.1).1 (Finset.mem_filter.mp hQu.1).2
        obtain ⟨u₁, hu1⟩ := hx1; obtain ⟨u₂, hu2⟩ := hx2
        have h1z : (u₁ : ZMod 5) = -2 * r := by
          have h := hPu.2; dsimp only [isSimp, uOf] at h; rw [hPe] at h; dsimp only at h
          rw [show (x₁ : ℚ).num = x₁ from Rat.num_intCast x₁, hu1, show 5 ^ 1 * u₁ / 5 = u₁ by omega] at h
          exact h
        have h2z : (u₂ : ZMod 5) = -2 * r := by
          have h := hQu.2; dsimp only [isSimp, uOf] at h; rw [hQe] at h; dsimp only at h
          rw [show (x₂ : ℚ).num = x₂ from Rat.num_intCast x₂, hu2, show 5 ^ 1 * u₂ / 5 = u₂ by omega] at h
          exact h
        exact hsimple_same_S (hT P (Finset.mem_filter.mp hPu.1).1) (hT Q (Finset.mem_filter.mp hQu.1).1)
          hPe hQe (by simpa using hu1) (by simpa using hu2) (h1z.trans h2z.symm) (by rwa [h1z])
      have hUs_le : Us.card ≤ 5 := by
        by_cases hne : Us.Nonempty
        · obtain ⟨Q₀, hQ₀⟩ := hne
          calc Us.card = (Us.image (fun P => P - Q₀)).card :=
                (Finset.card_image_of_injective Us sub_left_injective).symm
            _ ≤ 5 := additive_smooth_card_le_5 hA5 hB1 _
                (fun P hP => by
                  obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hP
                  exact int_tors_sub_mem (hT R (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1)
                    (hT Q₀ (Finset.mem_filter.mp (Finset.mem_filter.mp hQ₀).1).1))
                (fun P hP => by
                  obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hP; exact hUs_same R hR Q₀ hQ₀)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
      -- Crucial parent 2-line lemma: `P, Q ∈ Ur ⇒ isS (P - Q) ∨ isSimp (P - Q)`!
      have hUr_diff : ∀ P ∈ Ur, ∀ Q ∈ Ur,
          isS (P - Q) ∨ (∃ (x y : ℤ) (hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)),
            P - Q = .some (x : ℚ) (y : ℚ) hns ∧ D5 1 x ∧ ((x / 5 : ℤ) : ZMod 5) = -2 * r) := by
        intro P hP Q hQ
        have hPu := Finset.mem_filter.mp hP; have hQu := Finset.mem_filter.mp hQ
        have hPt := (Finset.mem_filter.mp hPu.1).1; have hQt := (Finset.mem_filter.mp hQu.1).1
        obtain ⟨x₁, y₁, h₁, hPe, hx1, ht1⟩ := hexU P hPt (Finset.mem_filter.mp hPu.1).2
        obtain ⟨x₂, y₂, h₂, hQe, hx2, ht2⟩ := hexU Q hQt (Finset.mem_filter.mp hQu.1).2
        obtain ⟨u₁, hu1⟩ := hx1; obtain ⟨u₂, hu2⟩ := hx2
        have h1r : (u₁ : ZMod 5) = r := by
          rcases hroot_cases (u₁ : ZMod 5) (hroot_f (by rw [show 5 * u₁ = x₁ by rw [hu1]; ring]; exact intCurve_equation_int h₁)) with h | h
          · exact h
          · exfalso; apply hPu.2; dsimp only [isSimp, uOf]; rw [hPe]; dsimp only
            rw [show (x₁ : ℚ).num = x₁ from Rat.num_intCast x₁, hu1, show 5 ^ 1 * u₁ / 5 = u₁ by omega]
            exact h
        have h2r : (u₂ : ZMod 5) = r := by
          rcases hroot_cases (u₂ : ZMod 5) (hroot_f (by rw [show 5 * u₂ = x₂ by rw [hu2]; ring]; exact intCurve_equation_int h₂)) with h | h
          · exact h
          · exfalso; apply hQu.2; dsimp only [isSimp, uOf]; rw [hQe]; dsimp only
            rw [show (x₂ : ℚ).num = x₂ from Rat.num_intCast x₂, hu2, show 5 ^ 1 * u₂ / 5 = u₂ by omega]
            exact h
        have hcheck : ∀ (lam x₃ y₃ : ℤ) (h₃ : (intCurve A B).Nonsingular (x₃ : ℚ) (y₃ : ℚ)),
            P - Q = .some (x₃ : ℚ) (y₃ : ℚ) h₃ → x₃ = lam ^ 2 - x₁ - x₂ →
            isS (P - Q) ∨ ∃ (x y : ℤ) (hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)),
              P - Q = .some (x : ℚ) (y : ℚ) hns ∧ D5 1 x ∧ ((x / 5 : ℤ) : ZMod 5) = -2 * r := by
          intro lam x₃ y₃ h₃ hsub hx3
          by_cases hl : D5 1 lam
          · right; obtain ⟨l', hl'⟩ := hl
            have hx3_eq : x₃ = 5 * (5 * l' ^ 2 - u₁ - u₂) := by rw [hx3, hl', hu1, hu2]; ring
            refine ⟨x₃, y₃, h₃, hsub, ⟨5 * l' ^ 2 - u₁ - u₂, by rw [hx3_eq]; ring⟩, ?_⟩
            have hdiv : x₃ / 5 = 5 * l' ^ 2 - u₁ - u₂ := by rw [hx3_eq]; omega
            rw [hdiv]; push_cast; rw [h1r, h2r]; rw [show (5 : ZMod 5) = 0 by decide]; ring
          · left; right; refine ⟨x₃, y₃, h₃, hsub, fun hd3 => hl (d5_one_of_sq ?_)⟩
            have : lam ^ 2 = x₃ + x₁ + x₂ := by linarith
            rw [this]; exact d5_add (d5_add hd3 ⟨u₁, hu1⟩) ⟨u₂, hu2⟩
        by_cases hxeq : x₁ = x₂
        · subst hxeq
          have hsq : (y₁ : ℚ) ^ 2 = (y₂ : ℚ) ^ 2 := by
            exact_mod_cast (intCurve_equation_int h₁).trans (intCurve_equation_int h₂).symm
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
          · have hy : y₁ = y₂ := by exact_mod_cast h
            subst hy; left; left; rw [hPe, hQe, sub_self]
          · have hy : y₁ = -y₂ := by exact_mod_cast h
            by_cases hy2 : y₂ = 0
            · subst hy2; rw [neg_zero] at hy; subst hy; left; left; rw [hPe, hQe, sub_self]
            · obtain ⟨h₂n, hneg2, ht2n⟩ := int_tors_neg ht2
              have h1eq : (WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ : (intCurve A B).Point) =
                  .some (x₁ : ℚ) ((-y₂ : ℤ) : ℚ) h₂n := by
                rw [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨rfl, by exact_mod_cast hy⟩
              obtain ⟨lam, x₃, y₃, h₃, h2eq, _, hx3, _⟩ :=
                torsion_double_slope_int (neg_ne_zero.mpr hy2) ht2n
              exact hcheck lam x₃ y₃ h₃ (by rw [sub_eq_add_neg, hPe, hQe, ← hneg2, h1eq, h2eq]) (by linarith)
        · obtain ⟨h₂n, hneg2, ht2n⟩ := int_tors_neg ht2
          obtain ⟨lam, x₃, y₃, h₃, hadd, _, hx3, _⟩ := torsion_add_slope_int hxeq ht1 ht2n
          exact hcheck lam x₃ y₃ h₃ (by rw [sub_eq_add_neg, hPe, hQe, ← hneg2]; exact hadd) hx3
      -- Now `Ur` sits in `≤ 2` cosets of `S` (fix `Q₀ ∈ Ur`; every `P ∈ Ur` has `P - Q₀ ∈ S ∪ c_s`!).
      have hUr_le : Ur.card ≤ 10 := by
        by_cases hne : Ur.Nonempty
        · obtain ⟨Q₀, hQ₀⟩ := hne
          let Ur1 := Ur.filter (fun P => isS (P - Q₀))
          let Ur2 := Ur.filter (fun P => ¬ isS (P - Q₀))
          have h1_le : Ur1.card ≤ 5 := by
            calc Ur1.card = (Ur1.image (fun P => P - Q₀)).card :=
                  (Finset.card_image_of_injective Ur1 sub_left_injective).symm
              _ ≤ 5 := additive_smooth_card_le_5 hA5 hB1 _
                  (fun P hP => by
                    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hP
                    exact int_tors_sub_mem (hT R (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1).1)
                      (hT Q₀ (Finset.mem_filter.mp (Finset.mem_filter.mp hQ₀).1).1))
                  (fun P hP => by
                    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hP; exact (Finset.mem_filter.mp hR).2)
          have h2_le : Ur2.card ≤ 5 := by
            by_cases hne2 : Ur2.Nonempty
            · obtain ⟨Q₁, hQ₁⟩ := hne2
              have hsame2 : ∀ P ∈ Ur2, isS (P - Q₁) := fun P hP => by
                have hP_u := Finset.mem_filter.mp hP; have hQ1_u := Finset.mem_filter.mp hQ₁
                obtain ⟨x₁, y₁, h₁, hP1, hx1, hu1z⟩ := (hUr_diff P hP_u.1 Q₀ hQ₀).resolve_left hP_u.2
                obtain ⟨x₂, y₂, h₂, hQ1e, hx2, hu2z⟩ := (hUr_diff Q₁ hQ1_u.1 Q₀ hQ₀).resolve_left hQ1_u.2
                obtain ⟨u₁, hu1⟩ := hx1; obtain ⟨u₂, hu2⟩ := hx2
                have hsub_eq : P - Q₁ = (P - Q₀) - (Q₁ - Q₀) := by abel
                rw [hsub_eq]
                exact hsimple_same_S
                  (int_tors_sub_mem (hT P (Finset.mem_filter.mp (Finset.mem_filter.mp hP_u.1).1).1)
                    (hT Q₀ (Finset.mem_filter.mp (Finset.mem_filter.mp hQ₀).1).1))
                  (int_tors_sub_mem (hT Q₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hQ1_u.1).1).1)
                    (hT Q₀ (Finset.mem_filter.mp (Finset.mem_filter.mp hQ₀).1).1))
                  hP1 hQ1e hu1 hu2
                  (by rw [hu1, show 5 ^ 1 * u₁ / 5 = u₁ by omega] at hu1z; rw [hu2, show 5 ^ 1 * u₂ / 5 = u₂ by omega] at hu2z; exact hu1z.trans hu2z.symm)
                  (by rw [hu1, show 5 ^ 1 * u₁ / 5 = u₁ by omega] at hu1z; rwa [hu1z])
              calc Ur2.card = (Ur2.image (fun P => P - Q₁)).card :=
                    (Finset.card_image_of_injective Ur2 sub_left_injective).symm
                _ ≤ 5 := additive_smooth_card_le_5 hA5 hB1 _
                    (fun P hP => by
                      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hP
                      exact int_tors_sub_mem (hT R (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1).1)
                        (hT Q₁ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hQ₁).1).1).1))
                    (fun P hP => by
                      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hP; exact hsame2 R hR)
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne2, Finset.card_empty]; omega
          have hpart2 : Ur.card = Ur1.card + Ur2.card := by
            rw [← Finset.card_filter_add_card_filter_not (s := Ur) (p := fun P => isS (P - Q₀))]
          omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
      have hpart1 : U.card = Us.card + Ur.card := by
        rw [← Finset.card_filter_add_card_filter_not (s := U) (p := isSimp)]
      have hpart0 : T.card = S.card + U.card := by
        rw [← Finset.card_filter_add_card_filter_not (s := T) (p := isS)]
      omega
    · -- All roots of `f` in `𝔽_5` are simple! Since `deg f = 3`, `f` has `≤ 3` roots!
      let roots : List (ZMod 5) := ([0, 1, 2, 3, 4] : List (ZMod 5)).filter (fun u => f u == 0)
      have hroots_le : roots.length ≤ 3 := by
        have : ∀ a b : ZMod 5, ¬ (∃ r : ZMod 5, r ^ 3 + a * r + b = 0 ∧ 3 * r ^ 2 + a = 0) →
            (([0, 1, 2, 3, 4] : List (ZMod 5)).filter (fun u => u ^ 3 + a * u + b == 0)).length ≤ 3 := by
          decide
        exact this (a₂ : ZMod 5) (b₃ : ZMod 5) hdbl
      have hmem_r : ∀ u : ZMod 5, f u = 0 → u ∈ roots := fun u hu => by
        refine List.mem_filter.mpr ⟨?_, by simp [hu]⟩
        have hall5 : ∀ v : ZMod 5, v ∈ ([0, 1, 2, 3, 4] : List (ZMod 5)) := by decide
        exact hall5 u
      let uOf : (intCurve A B).Point → ZMod 5 := fun P =>
        match P with
        | .zero => 0
        | .some x _ _ => ((x.num / 5 : ℤ) : ZMod 5)
      let bkt : (intCurve A B).Point → Fin 3 := fun P =>
        let idx := roots.idxOf (uOf P)
        if h : idx < 3 then ⟨idx, h⟩ else ⟨0, by decide⟩
      refine (card_le_of_buckets (k := 3) hA5 hB1 T hT bkt ?_).trans (by decide)
      intro P hP Q hQ hnP hnQ hbeq
      obtain ⟨x₁, y₁, h₁, hPe, hx1, _⟩ := hexU P hP hnP
      obtain ⟨x₂, y₂, h₂, hQe, hx2, _⟩ := hexU Q hQ hnQ
      obtain ⟨u₁, hu1⟩ := hx1; obtain ⟨u₂, hu2⟩ := hx2
      have hf1 := hroot_f (by rw [show 5 * u₁ = x₁ by rw [hu1]; ring]; exact intCurve_equation_int h₁)
      have hf2 := hroot_f (by rw [show 5 * u₂ = x₂ by rw [hu2]; ring]; exact intCurve_equation_int h₂)
      have hP_u : uOf P = (u₁ : ZMod 5) := by
        rw [hPe]; dsimp only [uOf]
        rw [show (x₁ : ℚ).num = x₁ from Rat.num_intCast x₁, hu1, show 5 ^ 1 * u₁ / 5 = u₁ by omega]
      have hQ_u : uOf Q = (u₂ : ZMod 5) := by
        rw [hQe]; dsimp only [uOf]
        rw [show (x₂ : ℚ).num = x₂ from Rat.num_intCast x₂, hu2, show 5 ^ 1 * u₂ / 5 = u₂ by omega]
      have hm1 := hmem_r _ hf1; have hm2 := hmem_r _ hf2
      have hl1 : roots.idxOf (u₁ : ZMod 5) < 3 := lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm1) hroots_le
      have hl2 : roots.idxOf (u₂ : ZMod 5) < 3 := lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm2) hroots_le
      have hidx_eq : roots.idxOf (u₁ : ZMod 5) = roots.idxOf (u₂ : ZMod 5) := by
        dsimp only [bkt] at hbeq; rw [hP_u, hQ_u, dite_eq_left hl1, dite_eq_left hl2] at hbeq
        exact congrArg Fin.val hbeq
      have hu_eq : (u₁ : ZMod 5) = (u₂ : ZMod 5) := by
        have e1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm1)
        have e2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm2)
        rw [← e1, ← e2]; congr 1
      have hfp1 : fp (u₁ : ZMod 5) ≠ 0 := fun hz => hdbl ⟨u₁, hf1, hz⟩
      exact hsimple_same_S (hT P hP) (hT Q hQ) hPe hQe hu1 hu2 hu_eq hfp1

/-! ## `x`-Coordinate Count Bound: `2 * xs.length ≤ |T| + 2` -/

theorem xs_length_le_of_tors_card {A B : ℚ}
    (T : List (ℚ × ℚ)) (hnd : T.Nodup)
    (hvalid : ∀ q ∈ T, (VeluStrip.shortCurve A B).toAffine.Nonsingular q.1 q.2)
    (hneg : ∀ q ∈ T, (q.1, -q.2) ∈ T) :
    2 * (T.map Prod.fst).dedup.length ≤ T.length + 3 := by
  classical
  let xs := (T.map Prod.fst).dedup
  let twoPts := T.filter fun q => q.2 == 0
  have htwo_le : twoPts.length ≤ 3 := by
    let p : Polynomial ℚ := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B
    have hp_ne : p ≠ 0 := fun h0 => by
      have : p.coeff 3 = 1 := by simp [p]
      rw [h0, Polynomial.coeff_zero] at this; norm_num at this
    have hp_deg : p.natDegree ≤ 3 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact Polynomial.natDegree_mul_le.trans (by simp)
    have hsub : (twoPts.map Prod.fst).toFinset ⊆ p.roots.toFinset := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      have hq' := List.mem_filter.mp hq
      have hy0 : q.2 = 0 := beq_iff_eq.mp hq'.2
      have heq := (VeluStrip.shortCurve_equation_iff ..).mp (hvalid q hq'.1).1
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
      unfold shortEq at heq; rw [hy0] at heq
      simp only [p, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      linarith
    have hinj : (twoPts.map Prod.fst).Nodup := by
      refine List.Nodup.map_on (fun q₁ h₁ q₂ h₂ hx => ?_) (hnd.filter _)
      have hy1 : q₁.2 = 0 := beq_iff_eq.mp (List.mem_filter.mp h₁).2
      have hy2 : q₂.2 = 0 := beq_iff_eq.mp (List.mem_filter.mp h₂).2
      exact Prod.ext hx (hy1.trans hy2.symm)
    calc twoPts.length = (twoPts.map Prod.fst).length := (List.length_map _).symm
      _ = (twoPts.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hinj).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ ≤ 3 := hp_deg
  let Tf := T.toFinset
  let Xf := xs.toFinset
  let twoX := (twoPts.map Prod.fst).toFinset
  have hfib : ∀ x ∈ Xf, (if x ∈ twoX then 1 else 2) ≤ (Tf.filter fun q => q.1 = x).card := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp (List.mem_toFinset.mp hx))
    by_cases h2 : q.1 ∈ twoX
    · rw [ite_eq_left h2]
      exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq, rfl⟩⟩
    · rw [ite_eq_right h2]
      have hy_ne : q.2 ≠ 0 := fun h0 => h2 (List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨q, List.mem_filter.mpr ⟨hq, by simp [h0]⟩, rfl⟩))
      have hne_pair : q ≠ (q.1, -q.2) := fun he => hy_ne (by
        have := congrArg Prod.snd he; dsimp only at this; linarith)
      have hsub2 : ({q, (q.1, -q.2)} : Finset (ℚ × ℚ)) ⊆ Tf.filter fun r => r.1 = q.1 := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq, rfl⟩
        · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hneg q hq), rfl⟩
      calc 2 = ({q, (q.1, -q.2)} : Finset (ℚ × ℚ)).card := (Finset.card_pair hne_pair).symm
        _ ≤ (Tf.filter fun r => r.1 = q.1).card := Finset.card_le_card hsub2
  have hsum_le : Xf.sum (fun x => if x ∈ twoX then 1 else 2) ≤ Tf.card := by
    calc Xf.sum (fun x => if x ∈ twoX then 1 else 2)
        ≤ Xf.sum (fun x => (Tf.filter fun r => r.1 = x).card) := Finset.sum_le_sum hfib
      _ = (Xf.biUnion fun x => Tf.filter fun r => r.1 = x).card :=
          (Finset.card_biUnion fun x _ y _ hxy => Finset.disjoint_left.mpr fun r hr1 hr2 =>
            hxy ((Finset.mem_filter.mp hr1).2.symm.trans (Finset.mem_filter.mp hr2).2)).symm
      _ ≤ Tf.card := Finset.card_le_card fun r hr => by
          obtain ⟨_, _, hr'⟩ := Finset.mem_biUnion.mp hr; exact (Finset.mem_filter.mp hr').1
  have hsum_eq : Xf.sum (fun x => if x ∈ twoX then 1 else 2) + (Xf.filter (· ∈ twoX)).card = 2 * Xf.card := by
    have : ∀ x ∈ Xf, (if x ∈ twoX then 1 else 2) + (if x ∈ twoX then 1 else 0) = 2 := by
      intro x _; split_ifs <;> rfl
    calc Xf.sum (fun x => if x ∈ twoX then 1 else 2) + (Xf.filter (· ∈ twoX)).card
        = Xf.sum (fun x => if x ∈ twoX then 1 else 2) + Xf.sum (fun x => if x ∈ twoX then 1 else 0) := by
          congr 1; rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
      _ = Xf.sum (fun x => (if x ∈ twoX then 1 else 2) + (if x ∈ twoX then 1 else 0)) :=
          (Finset.sum_add_distrib).symm
      _ = Xf.sum (fun _ => 2) := Finset.sum_congr rfl this
      _ = 2 * Xf.card := by simp [mul_comm]
  have htwoX_le : (Xf.filter (· ∈ twoX)).card ≤ 3 := by
    calc (Xf.filter (· ∈ twoX)).card ≤ twoX.card :=
          Finset.card_le_card fun _ hx => (Finset.mem_filter.mp hx).2
      _ ≤ (twoPts.map Prod.fst).length := List.toFinset_card_le _
      _ = twoPts.length := List.length_map _
      _ ≤ 3 := htwo_le
  have hXf_eq : Xf.card = xs.length := List.toFinset_card_of_nodup (List.nodup_dedup _)
  have hTf_eq : Tf.card = T.length := List.toFinset_card_of_nodup hnd
  show 2 * xs.length ≤ T.length + 3
  omega

end CoreHilbert
