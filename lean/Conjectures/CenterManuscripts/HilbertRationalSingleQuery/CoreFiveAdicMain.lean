import Mathlib
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.VeluStrip
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.CoreFiveAdicAdditive
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.CoreFiveAdicDescent

/-!
# CoreFiveAdicMain

Finishes the elementary `5`-adic Vélu descent:
- `split_add_opp_law`: `s₁ = +1, s₂ = -1, d₁ < d₂` ⇒ `V5Eq (d₂ - d₁) δ₃ ∧ s₃ = -1`.
- `split_add_same_law`: `s₁ = s₂ = +1, d₁ < d₂` ⇒
  `(4*(d₁+d₂) < 2*n ...)` i.e. `V5Eq (d₁+d₂) δ₃ ∧ s₃ = +1` (if `2(d₁+d₂) < n`) or
  `V5Eq (n - (d₁+d₂)) δ₃ ∧ s₃ = -1` (if `2(d₁+d₂) > n`).
- `split_mult_velu_step`: `n = p * m`, `V5Eq (k*m) (δ (k • P₀))` for `1 ≤ k ≤ (p-1)/2`,
  and `veluA, veluB` mod `5^(m+1)` give `¬ D5 1 A'`, `¬ D5 1 B'`, `V5Eq m (4*A'^3 + 27*B'^2)`.
- `velu_v5_j_step`: exact exported contract from `INTERFACE.md`.
-/

namespace CoreHilbert

open Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz
open VeluStrip

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma d5_mul_l {k : ℕ} (a : ℤ) {b : ℤ} (hb : D5 k b) : D5 k (a * b) :=
  dvd_mul_of_dvd_right hb a

private lemma d5_mul_r {k : ℕ} {a : ℤ} (ha : D5 k a) (b : ℤ) : D5 k (a * b) :=
  dvd_mul_of_dvd_left ha b

private lemma int_pt_x_eq {A B : ℤ} {x₁ y₁ x₂ y₂ : ℚ}
    {h₁ : (intCurve A B).Nonsingular x₁ y₁}
    {h₂ : (VeluStrip.shortCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular x₂ y₂}
    (h : (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ : (intCurve A B).Point) =
      .some x₂ y₂ h₂) : x₁ = x₂ := by
  exact ((WeierstrassCurve.Affine.Point.some.injEq ..).mp h).1

private lemma int_pt_x_eq_neg {A B : ℤ} {x₁ y₁ x₂ y₂ : ℚ}
    {h₁ : (intCurve A B).Nonsingular x₁ y₁}
    {h₂ : (VeluStrip.shortCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular x₂ y₂}
    (h : (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ : (intCurve A B).Point) =
      -.some x₂ y₂ h₂) : x₁ = x₂ := by
  have hns' : (VeluStrip.shortCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular x₂
      ((VeluStrip.shortCurve (A : ℚ) (B : ℚ)).toAffine.negY x₂ y₂) :=
    ((VeluStrip.shortCurve (A : ℚ) (B : ℚ)).toAffine.nonsingular_neg x₂ y₂).mpr h₂
  have h' : (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ :
      (VeluStrip.shortCurve (A : ℚ) (B : ℚ)).toAffine.Point) =
      .some x₂ ((VeluStrip.shortCurve (A : ℚ) (B : ℚ)).toAffine.negY x₂ y₂) hns' := by
    rw [← WeierstrassCurve.Affine.Point.neg_some]; exact h
  exact ((WeierstrassCurve.Affine.Point.some.injEq ..).mp h').1

private lemma int_neg_pt {A B : ℤ} {x y : ℤ}
    (h : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)) :
    ∃ h' : (intCurve A B).Nonsingular (x : ℚ) ((-y : ℤ) : ℚ),
      (WeierstrassCurve.Affine.Point.some (x : ℚ) ((-y : ℤ) : ℚ) h' : (intCurve A B).Point) =
      -.some (x : ℚ) (y : ℚ) h := by
  refine ⟨intCurve_nonsingular_neg h, ?_⟩
  rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨rfl, by rw [intCurve_negY]; simp⟩

private lemma curve_eq_int {A B x y : ℤ}
    (h : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)) :
    y ^ 2 = x ^ 3 + A * x + B := intCurve_equation_int h

private lemma hy_v5_of_node {a e c₀ α₀ δ y : ℤ} {n d : ℕ}
    (hα0 : ¬ D5 1 α₀) (hsq : D5 n (α₀ ^ 2 - a)) (he : D5 (n + 1) e) (hc0 : V5Eq n c₀)
    (hd1 : 1 ≤ d) (hd2 : 2 * d < n) (hd : V5Eq d δ)
    (hcur : y ^ 2 = δ ^ 3 + a * δ ^ 2 + e * δ + c₀) : V5Eq d y := by
  have ha0 : V5Eq 0 a := v5Eq_zero_of_not_d5 (fun h => hα0 (d5_one_of_sq (by
    simpa using d5_add (d5_of_le (j := 1) (by omega) hsq) h)))
  have hysq : V5Eq (2 * d) (y ^ 2) := by
    rw [hcur]
    have had2 : V5Eq (2 * d) (a * δ ^ 2) := by
      simpa [sq, two_mul] using v5Eq_mul ha0 (v5Eq_mul hd hd)
    have hrest : D5 (2 * d + 1) (δ ^ 3 + e * δ + c₀) :=
      d5_add (d5_add (d5_of_le (j := 2 * d + 1) (by omega) (d5_pow hd.1 3))
        (d5_of_le (j := 2 * d + 1) (by omega) (d5_mul he hd.1)))
        (d5_of_le (j := 2 * d + 1) (by omega) hc0.1)
    convert v5Eq_add_left (j := 2 * d) (k := 2 * d + 1) (by omega) had2 hrest using 1; ring
  exact ⟨d5_of_sq hysq.1, fun h => hysq.2 (d5_of_le (j := 2 * d + 1) (by omega) (d5_pow h 2))⟩

private lemma split_add_opp_sign {r₀ α₀ : ℤ} {d₁ d₂ : ℕ}
    {x₁ y₁ x₂ y₂ lam x₃ y₃ : ℤ}
    (hd1_pos : 1 ≤ d₁) (hlt : d₁ < d₂)
    (hd1 : V5Eq d₁ (x₁ - r₀)) (hd2 : V5Eq d₂ (x₂ - r₀))
    (hs1 : D5 (d₁ + 1) (y₁ - α₀ * (x₁ - r₀)))
    (hs2 : D5 (d₂ + 1) (y₂ + α₀ * (x₂ - r₀)))
    (hslope : (x₂ - x₁) * lam = y₂ - y₁)
    (hy3 : y₃ = -lam * (x₃ - x₁) - y₁)
    (hδ3_v : V5Eq (d₂ - d₁) (x₃ - r₀)) :
    D5 (d₂ - d₁ + 1) (y₃ + α₀ * (x₃ - r₀)) := by
  set δ₁ := x₁ - r₀; set δ₂ := x₂ - r₀; set δ₃ := x₃ - r₀
  have hdiff_v : V5Eq d₁ (δ₂ - δ₁) := by
    convert v5Eq_add_right (j := d₁) (k := d₂) hlt hd2.1 (v5Eq_neg hd1) using 1; ring
  have hlam_α : D5 1 (lam - α₀) := by
    have h1 : (δ₂ - δ₁) * (lam - α₀) = (y₂ + α₀ * δ₂) - (y₁ - α₀ * δ₁) - 2 * α₀ * δ₂ := by
      have : (δ₂ - δ₁) * lam = y₂ - y₁ := by dsimp only [δ₁, δ₂]; linarith
      linarith
    have hrhs : D5 (d₁ + 1) ((y₂ + α₀ * δ₂) - (y₁ - α₀ * δ₁) - 2 * α₀ * δ₂) :=
      d5_sub (d5_sub (d5_of_le (j := d₁ + 1) (by omega) hs2) hs1)
        (d5_mul_l (2 * α₀) (d5_of_le (j := d₁ + 1) (by omega) hd2.1))
    exact d5_cancel_left hdiff_v (h1 ▸ hrhs)
  have heq : y₃ + α₀ * δ₃ = -(lam - α₀) * δ₃ + (lam - α₀) * δ₂ + 2 * α₀ * δ₂ - (y₂ + α₀ * δ₂) := by
    have h1 : (δ₂ - δ₁) * lam = y₂ - y₁ := by dsimp only [δ₁, δ₂]; linarith
    have h2 : y₃ = -lam * (δ₃ - δ₂) - y₂ := by
      have : y₃ = -lam * (δ₃ - δ₁) - y₁ := by rw [hy3]; dsimp only [δ₃, δ₁]; ring
      linarith
    rw [h2]; ring
  rw [heq]
  have ht1 : D5 (d₂ - d₁ + 1) (-(lam - α₀) * δ₃) := by
    rw [show -(lam - α₀) * δ₃ = -((lam - α₀) * δ₃) by ring]
    exact d5_neg (by simpa [show 1 + (d₂ - d₁) = d₂ - d₁ + 1 by omega] using d5_mul hlam_α hδ3_v.1)
  have ht2 : D5 (d₂ - d₁ + 1) ((lam - α₀) * δ₂) :=
    d5_of_le (j := d₂ - d₁ + 1) (by omega) (d5_mul hlam_α hd2.1)
  have ht3 : D5 (d₂ - d₁ + 1) (2 * α₀ * δ₂) :=
    d5_mul_l (2 * α₀) (d5_of_le (j := d₂ - d₁ + 1) (by omega) hd2.1)
  have ht4 : D5 (d₂ - d₁ + 1) (y₂ + α₀ * δ₂) :=
    d5_of_le (j := d₂ - d₁ + 1) (by omega) hs2
  exact d5_sub (d5_add (d5_add ht1 ht2) ht3) ht4

private lemma split_add_opp_law {A B r₀ c₀ α₀ : ℤ} {p n d₁ d₂ : ℕ} (hp : p.Prime)
    (_hn : 1 ≤ n) (he : D5 (n + 1) (3 * r₀ ^ 2 + A))
    (hc0_eq : c₀ = r₀ ^ 3 + A * r₀ + B) (hc0 : V5Eq n c₀)
    (hα0 : ¬ D5 1 α₀) (hsq : D5 n (α₀ ^ 2 - 3 * r₀))
    {P : (intCurve A B).Point} (hord : addOrderOf P = p)
    {x₁ y₁ x₂ y₂ : ℤ}
    {h₁ : (intCurve A B).Nonsingular (x₁ : ℚ) (y₁ : ℚ)}
    {h₂ : (intCurve A B).Nonsingular (x₂ : ℚ) (y₂ : ℚ)}
    (hm1 : WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ ∈ AddSubgroup.zmultiples P)
    (hm2 : WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ ∈ AddSubgroup.zmultiples P)
    (hd1_pos : 1 ≤ d₁) (hlt : d₁ < d₂) (hd2_lt : 2 * d₂ < n)
    (hd1 : V5Eq d₁ (x₁ - r₀)) (hd2 : V5Eq d₂ (x₂ - r₀))
    (hs1 : D5 (d₁ + 1) (y₁ - α₀ * (x₁ - r₀)))
    (hs2 : D5 (d₂ + 1) (y₂ + α₀ * (x₂ - r₀))) :
    ∃ (x₃ y₃ : ℤ) (h₃ : (intCurve A B).Nonsingular (x₃ : ℚ) (y₃ : ℚ)),
      WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ +
        WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ =
          .some (x₃ : ℚ) (y₃ : ℚ) h₃ ∧
      V5Eq (d₂ - d₁) (x₃ - r₀) ∧
      D5 (d₂ - d₁ + 1) (y₃ + α₀ * (x₃ - r₀)) := by
  set δ₁ := x₁ - r₀; set δ₂ := x₂ - r₀; set a := 3 * r₀; set e := 3 * r₀ ^ 2 + A
  have hcur1 := shifted_eq hc0_eq (curve_eq_int h₁)
  have hcur2 := shifted_eq hc0_eq (curve_eq_int h₂)
  have hsq_n : D5 n (a - α₀ ^ 2) := by simpa using d5_neg hsq
  have hxne : x₁ ≠ x₂ := fun h => hd1.2 (by dsimp only [δ₁]; rw [h]; exact d5_of_le (j := d₁ + 1) (by omega) hd2.1)
  obtain ⟨lam, x₃, y₃, h₃, hadd, hslope, hx3, hy3⟩ :=
    torsion_add_slope_int hxne (tors_of_mem_zmultiples hp hord hm1) (tors_of_mem_zmultiples hp hord hm2)
  set δ₃ := x₃ - r₀
  have hdiff_v : V5Eq d₁ (δ₂ - δ₁) := by
    convert v5Eq_add_right (j := d₁) (k := d₂) hlt hd2.1 (v5Eq_neg hd1) using 1; ring
  have hdiff_sq : V5Eq (2 * d₁) ((δ₂ - δ₁) ^ 2) := by
    simpa [sq, two_mul] using v5Eq_mul hdiff_v hdiff_v
  have hident : (δ₂ - δ₁) ^ 2 * δ₃ =
      δ₁ * δ₂ * (δ₁ + δ₂ + 2 * a) + e * (δ₁ + δ₂) + 2 * c₀ - 2 * y₁ * y₂ := by
    have h1 : (δ₂ - δ₁) * lam = y₂ - y₁ := by dsimp only [δ₁, δ₂] at hslope ⊢; linarith
    have h2 : δ₃ = lam ^ 2 - δ₁ - δ₂ - a := by dsimp only [δ₃]; rw [hx3]; dsimp only [δ₁, δ₂, a]; ring
    linear_combination (δ₂ - δ₁) ^ 2 * h2 + ((δ₂ - δ₁) * lam + (y₂ - y₁)) * h1 + hcur1 + hcur2
  have hmain_v : V5Eq (d₁ + d₂) (4 * α₀ ^ 2 * δ₁ * δ₂) := by
    have h4 : V5Eq 0 (4 : ℤ) := ⟨d5_zero_exp 4, by norm_num [D5]⟩
    have hαv := v5Eq_zero_of_not_d5 hα0
    have h4a : V5Eq 0 (4 * α₀ ^ 2) := by simpa [sq] using v5Eq_mul h4 (v5Eq_mul hαv hαv)
    simpa [mul_assoc, add_assoc] using v5Eq_mul h4a (v5Eq_mul hd1 hd2)
  have hrest : D5 (d₁ + d₂ + 1)
      (δ₁ * δ₂ * (δ₁ + δ₂) + 2 * (a - α₀ ^ 2) * δ₁ * δ₂ + e * (δ₁ + δ₂) + 2 * c₀ -
        2 * (y₁ - α₀ * δ₁) * y₂ - 2 * α₀ * δ₁ * (y₂ + α₀ * δ₂)) := by
    have hy2_d : D5 d₂ y₂ := (hy_v5_of_node hα0 hsq he hc0 (by omega) hd2_lt hd2 hcur2).1
    have ht1 : D5 (d₁ + d₂ + 1) (δ₁ * δ₂ * (δ₁ + δ₂)) := by
      have h := d5_mul (d5_mul hd1.1 hd2.1) (d5_add hd1.1 (d5_of_le (j := d₁) hlt.le hd2.1))
      exact d5_of_le (j := d₁ + d₂ + 1) (by omega) h
    have ht2 : D5 (d₁ + d₂ + 1) (2 * (a - α₀ ^ 2) * δ₁ * δ₂) := by
      have h := d5_mul_l 2 (d5_mul (d5_mul hsq_n hd1.1) hd2.1)
      have h' : D5 (n + d₁ + d₂) (2 * (a - α₀ ^ 2) * δ₁ * δ₂) := by simpa [mul_assoc] using h
      exact d5_of_le (j := d₁ + d₂ + 1) (by omega) h'
    have ht3 : D5 (d₁ + d₂ + 1) (e * (δ₁ + δ₂)) := by
      have h := d5_mul he (d5_add hd1.1 (d5_of_le (j := d₁) hlt.le hd2.1))
      exact d5_of_le (j := d₁ + d₂ + 1) (by omega) h
    have ht4 : D5 (d₁ + d₂ + 1) (2 * c₀) :=
      d5_mul_l 2 (d5_of_le (j := d₁ + d₂ + 1) (by omega) hc0.1)
    have ht5 : D5 (d₁ + d₂ + 1) (2 * (y₁ - α₀ * δ₁) * y₂) := by
      have h := d5_mul_l 2 (d5_mul hs1 hy2_d)
      have h' : D5 (d₁ + 1 + d₂) (2 * (y₁ - α₀ * δ₁) * y₂) := by simpa [mul_assoc] using h
      exact d5_of_le (j := d₁ + d₂ + 1) (by omega) h'
    have ht6 : D5 (d₁ + d₂ + 1) (2 * α₀ * δ₁ * (y₂ + α₀ * δ₂)) := by
      have h := d5_mul_l (2 * α₀) (d5_mul hd1.1 hs2)
      have h' : D5 (d₁ + (d₂ + 1)) (2 * α₀ * δ₁ * (y₂ + α₀ * δ₂)) := by simpa [mul_assoc] using h
      exact d5_of_le (j := d₁ + d₂ + 1) (by omega) h'
    exact d5_sub (d5_sub (d5_add (d5_add (d5_add ht1 ht2) ht3) ht4) ht5) ht6
  have hrhs_v : V5Eq (d₁ + d₂) ((δ₂ - δ₁) ^ 2 * δ₃) := by
    rw [hident]
    convert v5Eq_add_left (j := d₁ + d₂) (k := d₁ + d₂ + 1) (by omega) hmain_v hrest using 1; ring
  have hδ3_v : V5Eq (d₂ - d₁) δ₃ :=
    ⟨d5_cancel_left hdiff_sq (by simpa [show 2 * d₁ + (d₂ - d₁) = d₁ + d₂ by omega] using hrhs_v.1),
     fun h => hrhs_v.2 (by simpa [show 2 * d₁ + (d₂ - d₁ + 1) = d₁ + d₂ + 1 by omega] using d5_mul hdiff_sq.1 h)⟩
  have hsign : D5 (d₂ - d₁ + 1) (y₃ + α₀ * δ₃) :=
    split_add_opp_sign hd1_pos hlt hd1 hd2 hs1 hs2 hslope hy3 hδ3_v
  exact ⟨x₃, y₃, h₃, hadd, hδ3_v, hsign⟩

private lemma split_add_same_law {A B r₀ c₀ α₀ : ℤ} {p n d₁ d₂ : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hn : 1 ≤ n) (hr0 : ¬ D5 1 r₀) (he : D5 (n + 1) (3 * r₀ ^ 2 + A))
    (hc0_eq : c₀ = r₀ ^ 3 + A * r₀ + B) (hc0 : V5Eq n c₀)
    (hα0 : ¬ D5 1 α₀) (hsq : D5 n (α₀ ^ 2 - 3 * r₀))
    {P : (intCurve A B).Point} (hord : addOrderOf P = p)
    {x₁ y₁ x₂ y₂ : ℤ}
    {h₁ : (intCurve A B).Nonsingular (x₁ : ℚ) (y₁ : ℚ)}
    {h₂ : (intCurve A B).Nonsingular (x₂ : ℚ) (y₂ : ℚ)}
    (hm1 : WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ ∈ AddSubgroup.zmultiples P)
    (hm2 : WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ ∈ AddSubgroup.zmultiples P)
    (hd1_pos : 1 ≤ d₁) (hlt : d₁ < d₂) (hd2_lt : 2 * d₂ < n)
    (hd1 : V5Eq d₁ (x₁ - r₀)) (hd2 : V5Eq d₂ (x₂ - r₀))
    (hs1 : D5 (d₁ + 1) (y₁ - α₀ * (x₁ - r₀)))
    (hs2 : D5 (d₂ + 1) (y₂ - α₀ * (x₂ - r₀))) :
    ∃ (x₃ y₃ : ℤ) (h₃ : (intCurve A B).Nonsingular (x₃ : ℚ) (y₃ : ℚ)),
      WeierstrassCurve.Affine.Point.some (x₁ : ℚ) (y₁ : ℚ) h₁ +
        WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ =
          .some (x₃ : ℚ) (y₃ : ℚ) h₃ ∧
      ((2 * (d₁ + d₂) < n ∧ V5Eq (d₁ + d₂) (x₃ - r₀) ∧ D5 (d₁ + d₂ + 1) (y₃ - α₀ * (x₃ - r₀))) ∨
       (n < 2 * (d₁ + d₂) ∧ V5Eq (n - (d₁ + d₂)) (x₃ - r₀) ∧ D5 (n - (d₁ + d₂) + 1) (y₃ + α₀ * (x₃ - r₀)))) := by
  set δ₁ := x₁ - r₀; set δ₂ := x₂ - r₀; set a := 3 * r₀; set e := 3 * r₀ ^ 2 + A
  have hcur1 := shifted_eq hc0_eq (curve_eq_int h₁)
  have hcur2 := shifted_eq hc0_eq (curve_eq_int h₂)
  have hsq_n : D5 n (a - α₀ ^ 2) := by simpa using d5_neg hsq
  obtain ⟨hplus1, _⟩ := (node_sign hα0 hsq he hc0 hd1_pos (by omega) hd1 hcur1).resolve_right (fun h => h.1.2 hs1)
  obtain ⟨hplus2, _⟩ := (node_sign hα0 hsq he hc0 (by omega) hd2_lt hd2 hcur2).resolve_right (fun h => h.1.2 hs2)
  have hxne : x₁ ≠ x₂ := fun h => hd1.2 (by dsimp only [δ₁]; rw [h]; exact d5_of_le (j := d₁ + 1) (by omega) hd2.1)
  obtain ⟨lam, x₃, y₃, h₃, hadd, hslope, hx3, hy3⟩ :=
    torsion_add_slope_int hxne (tors_of_mem_zmultiples hp hord hm1) (tors_of_mem_zmultiples hp hord hm2)
  have ⟨h₂n, hneg2⟩ := int_neg_pt h₂
  have hm2n : WeierstrassCurve.Affine.Point.some (x₂ : ℚ) ((-y₂ : ℤ) : ℚ) h₂n ∈ AddSubgroup.zmultiples P := by
    rw [hneg2]; exact AddSubgroup.neg_mem _ hm2
  have hs2n : D5 (d₂ + 1) ((-y₂) + α₀ * δ₂) := by
    have : -y₂ + α₀ * δ₂ = -(y₂ - α₀ * δ₂) := by ring
    rw [this]; exact d5_neg hs2
  obtain ⟨x₃', y₃', h₃', hadd', hδ3'_v, _⟩ :=
    split_add_opp_law hp hn he hc0_eq hc0 hα0 hsq hord hm1 hm2n hd1_pos hlt hd2_lt hd1 hd2 hs1 hs2n
  obtain ⟨lam', x₃'', y₃'', h₃'', hadd'_t, hslope', hx3', _⟩ :=
    torsion_add_slope_int hxne (tors_of_mem_zmultiples hp hord hm1) (tors_of_mem_zmultiples hp hord hm2n)
  have hx3'_eq : x₃' = lam' ^ 2 - x₁ - x₂ := by
    have h1 := hadd'.symm.trans hadd'_t
    simp only [WeierstrassCurve.Affine.Point.some.injEq] at h1
    rw [← hx3']; exact_mod_cast h1.1
  set δ₃ := x₃ - r₀; set δ₃' := x₃' - r₀
  have hdiff_v : V5Eq d₁ (δ₂ - δ₁) := by
    convert v5Eq_add_right (j := d₁) (k := d₂) hlt hd2.1 (v5Eq_neg hd1) using 1; ring
  have hdiff_sq : V5Eq (2 * d₁) ((δ₂ - δ₁) ^ 2) := by
    simpa [sq, two_mul] using v5Eq_mul hdiff_v hdiff_v
  have hlhs_v : V5Eq (d₁ + d₂) ((δ₂ - δ₁) ^ 2 * δ₃') := by
    simpa [show 2 * d₁ + (d₂ - d₁) = d₁ + d₂ by omega] using v5Eq_mul hdiff_sq hδ3'_v
  have hprod : (δ₂ - δ₁) ^ 2 * δ₃ * δ₃' = (δ₁ * δ₂ - e) ^ 2 - 4 * c₀ * (δ₁ + δ₂ + a) := by
    have hs1' : (δ₂ - δ₁) * lam = y₂ - y₁ := by dsimp only [δ₁, δ₂] at hslope ⊢; linarith
    have hs2' : (δ₂ - δ₁) * lam' = -y₂ - y₁ := by dsimp only [δ₁, δ₂] at hslope' ⊢; linarith
    have hx1' : δ₃ = lam ^ 2 - δ₁ - δ₂ - a := by dsimp only [δ₃]; rw [hx3]; dsimp only [δ₁, δ₂, a]; ring
    have hx2' : δ₃' = lam' ^ 2 - δ₁ - δ₂ - a := by dsimp only [δ₃']; rw [hx3'_eq]; dsimp only [δ₁, δ₂, a]; ring
    set A0 := δ₁ * δ₂ * (δ₁ + δ₂ + 2 * a) + e * (δ₁ + δ₂) + 2 * c₀
    have hsum : (δ₂ - δ₁) ^ 2 * δ₃ = A0 - 2 * y₁ * y₂ := by
      linear_combination (δ₂ - δ₁) ^ 2 * hx1' + ((δ₂ - δ₁) * lam + (y₂ - y₁)) * hs1' + hcur1 + hcur2
    have hdif : (δ₂ - δ₁) ^ 2 * δ₃' = A0 + 2 * y₁ * y₂ := by
      linear_combination (δ₂ - δ₁) ^ 2 * hx2' + ((δ₂ - δ₁) * lam' + (-y₂ - y₁)) * hs2' + hcur1 + hcur2
    have hdiff_sq_ne : (δ₂ - δ₁) ^ 2 ≠ 0 := by
      intro h0; exact hdiff_sq.2 (by rw [h0]; exact d5_zero _)
    have hsq_id : (A0 - 2 * y₁ * y₂) * (A0 + 2 * y₁ * y₂) =
        (δ₂ - δ₁) ^ 2 * ((δ₁ * δ₂ - e) ^ 2 - 4 * c₀ * (δ₁ + δ₂ + a)) := by
      have hy12 : y₁ ^ 2 * y₂ ^ 2 =
          (δ₁ ^ 3 + a * δ₁ ^ 2 + e * δ₁ + c₀) * (δ₂ ^ 3 + a * δ₂ ^ 2 + e * δ₂ + c₀) := by
        rw [hcur1, hcur2]
      calc (A0 - 2 * y₁ * y₂) * (A0 + 2 * y₁ * y₂)
          = A0 ^ 2 - 4 * (y₁ ^ 2 * y₂ ^ 2) := by ring
        _ = A0 ^ 2 - 4 * ((δ₁ ^ 3 + a * δ₁ ^ 2 + e * δ₁ + c₀) *
              (δ₂ ^ 3 + a * δ₂ ^ 2 + e * δ₂ + c₀)) := by rw [hy12]
        _ = (δ₂ - δ₁) ^ 2 * ((δ₁ * δ₂ - e) ^ 2 - 4 * c₀ * (δ₁ + δ₂ + a)) := by
            dsimp only [A0]; ring
    apply mul_left_cancel₀ hdiff_sq_ne
    calc (δ₂ - δ₁) ^ 2 * ((δ₂ - δ₁) ^ 2 * δ₃ * δ₃')
        = ((δ₂ - δ₁) ^ 2 * δ₃) * ((δ₂ - δ₁) ^ 2 * δ₃') := by ring
      _ = (A0 - 2 * y₁ * y₂) * (A0 + 2 * y₁ * y₂) := by rw [hsum, hdif]
      _ = (δ₂ - δ₁) ^ 2 * ((δ₁ * δ₂ - e) ^ 2 - 4 * c₀ * (δ₁ + δ₂ + a)) := hsq_id
  have ha0 : V5Eq 0 a := v5Eq_zero_of_not_d5 (fun h => hα0 (d5_one_of_sq (by
    simpa using d5_add (d5_of_le (j := 1) hn hsq) h)))
  have ht1 : V5Eq (2 * (d₁ + d₂)) ((δ₁ * δ₂ - e) ^ 2) := by
    have hsub : V5Eq (d₁ + d₂) (δ₁ * δ₂ - e) := v5Eq_sub_left (by omega) (v5Eq_mul hd1 hd2) he
    simpa [sq, two_mul] using v5Eq_mul hsub hsub
  have ht2 : V5Eq n (-4 * c₀ * (δ₁ + δ₂ + a)) := by
    have h4 : V5Eq 0 (-4 : ℤ) := ⟨d5_zero_exp (-4), by norm_num [D5]⟩
    have hsum_a : V5Eq 0 (δ₁ + δ₂ + a) :=
      v5Eq_add_right (j := 0) (k := 1) (by omega)
        (d5_add (d5_of_le (j := 1) hd1_pos hd1.1) (d5_of_le (j := 1) (by omega) hd2.1)) ha0
    simpa using v5Eq_mul (v5Eq_mul h4 hc0) hsum_a
  have hne_half : 2 * (d₁ + d₂) ≠ n := by
    intro heq
    have hm3 : WeierstrassCurve.Affine.Point.some (x₃ : ℚ) (y₃ : ℚ) h₃ ∈ AddSubgroup.zmultiples P := by
      rw [← hadd]; exact AddSubgroup.add_mem _ hm1 hm2
    have hδ3_d : D5 (d₁ + d₂) δ₃ := d5_cancel_left hlhs_v (by
      have : (δ₂ - δ₁) ^ 2 * δ₃' * δ₃ = (δ₁ * δ₂ - e) ^ 2 - 4 * c₀ * (δ₁ + δ₂ + a) := by
        linear_combination hprod
      rw [this]
      convert d5_add ht1.1 (by rw [heq]; exact ht2.1) using 1 <;> ring)
    have hsplit_r : ∃ α : ZMod 5, α ^ 2 = ((3 * r₀ : ℤ) : ZMod 5) :=
      ⟨(α₀ : ZMod 5), by
        have := d5_one_iff_zmod.mp (d5_of_le hn hsq); push_cast at this; linear_combination this⟩
    obtain ⟨d3, _, hd3_lt, hd3_v⟩ := node_val_lt_half hp hp3 (Or.inr hsplit_r) hn hr0 he hc0_eq hc0 hord hm3
    have : d3 < d₁ + d₂ := by omega
    exact hd3_v.2 (d5_of_le (by omega) hδ3_d)
  have hu1_d : D5 (min (2 * d₁) (n - d₁)) (y₁ - α₀ * δ₁) := by
    have hpr : (y₁ + α₀ * δ₁) * (y₁ - α₀ * δ₁) = δ₁ ^ 3 + (a - α₀ ^ 2) * δ₁ ^ 2 + e * δ₁ + c₀ := by
      linear_combination hcur1
    have hrhs : D5 (d₁ + min (2 * d₁) (n - d₁)) (δ₁ ^ 3 + (a - α₀ ^ 2) * δ₁ ^ 2 + e * δ₁ + c₀) :=
      d5_add (d5_add (d5_add
        (d5_of_le (j := d₁ + min (2 * d₁) (n - d₁)) (by omega) (d5_pow hd1.1 3))
        (d5_of_le (j := d₁ + min (2 * d₁) (n - d₁)) (by omega) (d5_mul hsq_n (d5_pow hd1.1 2))))
        (d5_of_le (j := d₁ + min (2 * d₁) (n - d₁)) (by omega) (d5_mul he hd1.1)))
        (d5_of_le (j := d₁ + min (2 * d₁) (n - d₁)) (by omega) hc0.1)
    exact d5_cancel_left hplus1 (by rwa [hpr])
  have hu2_d : D5 (min (2 * d₂) (n - d₂)) (y₂ - α₀ * δ₂) := by
    have hpr : (y₂ + α₀ * δ₂) * (y₂ - α₀ * δ₂) = δ₂ ^ 3 + (a - α₀ ^ 2) * δ₂ ^ 2 + e * δ₂ + c₀ := by
      linear_combination hcur2
    have hrhs : D5 (d₂ + min (2 * d₂) (n - d₂)) (δ₂ ^ 3 + (a - α₀ ^ 2) * δ₂ ^ 2 + e * δ₂ + c₀) :=
      d5_add (d5_add (d5_add
        (d5_of_le (j := d₂ + min (2 * d₂) (n - d₂)) (by omega) (d5_pow hd2.1 3))
        (d5_of_le (j := d₂ + min (2 * d₂) (n - d₂)) (by omega) (d5_mul hsq_n (d5_pow hd2.1 2))))
        (d5_of_le (j := d₂ + min (2 * d₂) (n - d₂)) (by omega) (d5_mul he hd2.1)))
        (d5_of_le (j := d₂ + min (2 * d₂) (n - d₂)) (by omega) hc0.1)
    exact d5_cancel_left hplus2 (by rwa [hpr])
  have hdiff_y : (δ₂ - δ₁) * y₃ = -((y₂ - α₀ * δ₂) - (y₁ - α₀ * δ₁)) * δ₃ -
      α₀ * (δ₂ - δ₁) * δ₃ + (δ₁ * (y₂ - α₀ * δ₂) - δ₂ * (y₁ - α₀ * δ₁)) := by
    have hs1' : (δ₂ - δ₁) * lam = y₂ - y₁ := by dsimp only [δ₁, δ₂] at hslope ⊢; linarith
    have hy3' : y₃ = -lam * (δ₃ - δ₁) - y₁ := by dsimp only [δ₃]; rw [hy3]; dsimp only [δ₁]; ring
    linear_combination (δ₂ - δ₁) * hy3' - (δ₃ - δ₁) * hs1'
  refine ⟨x₃, y₃, h₃, hadd, ?_⟩
  rcases lt_or_gt_of_ne hne_half with hlt_n | hgt_n
  · left
    have hrhs_v : V5Eq (2 * (d₁ + d₂)) ((δ₁ * δ₂ - e) ^ 2 - 4 * c₀ * (δ₁ + δ₂ + a)) := by
      have h := v5Eq_add_left (j := 2 * (d₁ + d₂)) (k := n) hlt_n ht1 ht2.1
      convert h using 1; ring
    have hδ3_v : V5Eq (d₁ + d₂) δ₃ :=
      ⟨d5_cancel_left hlhs_v (by
        have : (δ₂ - δ₁) ^ 2 * δ₃' * δ₃ = (δ₁ * δ₂ - e) ^ 2 - 4 * c₀ * (δ₁ + δ₂ + a) := by
          linear_combination hprod
        rw [this]; simpa [two_mul] using hrhs_v.1),
       fun h => hrhs_v.2 (by
        have : (δ₂ - δ₁) ^ 2 * δ₃' * δ₃ = (δ₁ * δ₂ - e) ^ 2 - 4 * c₀ * (δ₁ + δ₂ + a) := by
          linear_combination hprod
        rw [← this]; simpa [show d₁ + d₂ + (d₁ + d₂ + 1) = 2 * (d₁ + d₂) + 1 by omega] using d5_mul hlhs_v.1 h)⟩
    have h4a_d3 : D5 (d₁ + d₂ + 1) (4 * α₀ ^ 2 * δ₃ - δ₁ * δ₂) := by
      have hs2' : (δ₂ - δ₁) * lam' = -y₂ - y₁ := by dsimp only [δ₁, δ₂] at hslope' ⊢; linarith
      have hx2' : δ₃' = lam' ^ 2 - δ₁ - δ₂ - a := by dsimp only [δ₃']; rw [hx3'_eq]; dsimp only [δ₁, δ₂, a]; ring
      have hdif_id : (δ₂ - δ₁) ^ 2 * δ₃' =
          δ₁ * δ₂ * (δ₁ + δ₂ + 2 * a) + e * (δ₁ + δ₂) + 2 * c₀ + 2 * y₁ * y₂ := by
        linear_combination (δ₂ - δ₁) ^ 2 * hx2' + ((δ₂ - δ₁) * lam' + (-y₂ - y₁)) * hs2' + hcur1 + hcur2
      have hdif_mod : D5 (d₁ + d₂ + 1) ((δ₂ - δ₁) ^ 2 * δ₃' - 4 * α₀ ^ 2 * δ₁ * δ₂) := by
        rw [hdif_id]
        have : δ₁ * δ₂ * (δ₁ + δ₂ + 2 * a) + e * (δ₁ + δ₂) + 2 * c₀ + 2 * y₁ * y₂ - 4 * α₀ ^ 2 * δ₁ * δ₂ =
            δ₁ * δ₂ * (δ₁ + δ₂) + 2 * (a - α₀ ^ 2) * δ₁ * δ₂ + e * (δ₁ + δ₂) + 2 * c₀ +
              2 * (y₁ - α₀ * δ₁) * y₂ + 2 * α₀ * δ₁ * (y₂ - α₀ * δ₂) := by ring
        rw [this]
        have hy2_d : D5 d₂ y₂ := (hy_v5_of_node hα0 hsq he hc0 (by omega) hd2_lt hd2 hcur2).1
        have t1 : D5 (d₁ + d₂ + 1) (δ₁ * δ₂ * (δ₁ + δ₂)) := by
          have h := d5_mul (d5_mul hd1.1 hd2.1) (d5_add hd1.1 (d5_of_le (j := d₁) hlt.le hd2.1))
          exact d5_of_le (j := d₁ + d₂ + 1) (by omega) h
        have t2 : D5 (d₁ + d₂ + 1) (2 * (a - α₀ ^ 2) * δ₁ * δ₂) := by
          have h := d5_mul_l 2 (d5_mul (d5_mul hsq_n hd1.1) hd2.1)
          have h' : D5 (n + d₁ + d₂) (2 * (a - α₀ ^ 2) * δ₁ * δ₂) := by simpa [mul_assoc] using h
          exact d5_of_le (j := d₁ + d₂ + 1) (by omega) h'
        have t3 : D5 (d₁ + d₂ + 1) (e * (δ₁ + δ₂)) := by
          have h := d5_mul he (d5_add hd1.1 (d5_of_le (j := d₁) hlt.le hd2.1))
          exact d5_of_le (j := d₁ + d₂ + 1) (by omega) h
        have t4 : D5 (d₁ + d₂ + 1) (2 * c₀) :=
          d5_mul_l 2 (d5_of_le (j := d₁ + d₂ + 1) (by omega) hc0.1)
        have t5 : D5 (d₁ + d₂ + 1) (2 * (y₁ - α₀ * δ₁) * y₂) := by
          have h := d5_mul_l 2 (d5_mul hs1 hy2_d)
          have h' : D5 (d₁ + 1 + d₂) (2 * (y₁ - α₀ * δ₁) * y₂) := by simpa [mul_assoc] using h
          exact d5_of_le (j := d₁ + d₂ + 1) (by omega) h'
        have t6 : D5 (d₁ + d₂ + 1) (2 * α₀ * δ₁ * (y₂ - α₀ * δ₂)) := by
          have h := d5_mul_l (2 * α₀) (d5_mul hd1.1 hs2)
          have h' : D5 (d₁ + (d₂ + 1)) (2 * α₀ * δ₁ * (y₂ - α₀ * δ₂)) := by simpa [mul_assoc] using h
          exact d5_of_le (j := d₁ + d₂ + 1) (by omega) h'
        exact d5_add (d5_add (d5_add (d5_add (d5_add t1 t2) t3) t4) t5) t6
      have hprod_mod : D5 (2 * (d₁ + d₂) + 1) ((δ₂ - δ₁) ^ 2 * δ₃' * δ₃ - δ₁ ^ 2 * δ₂ ^ 2) := by
        rw [show (δ₂ - δ₁) ^ 2 * δ₃' * δ₃ = (δ₂ - δ₁) ^ 2 * δ₃ * δ₃' by ring, hprod]
        have : (δ₁ * δ₂ - e) ^ 2 - 4 * c₀ * (δ₁ + δ₂ + a) - δ₁ ^ 2 * δ₂ ^ 2 =
            e ^ 2 - 2 * e * δ₁ * δ₂ - 4 * c₀ * (δ₁ + δ₂ + a) := by ring
        rw [this]
        have ht2_pos : D5 n (4 * c₀ * (δ₁ + δ₂ + a)) := by simpa using d5_neg ht2.1
        have he2 : D5 (2 * (d₁ + d₂) + 1) (e ^ 2) :=
          d5_of_le (j := 2 * (d₁ + d₂) + 1) (by omega) (d5_pow he 2)
        have h2ed : D5 (2 * (d₁ + d₂) + 1) (2 * e * δ₁ * δ₂) := by
          have h := d5_mul_l 2 (d5_mul (d5_mul he hd1.1) hd2.1)
          have h' : D5 (n + 1 + d₁ + d₂) (2 * e * δ₁ * δ₂) := by simpa [mul_assoc] using h
          exact d5_of_le (j := 2 * (d₁ + d₂) + 1) (by omega) h'
        exact d5_sub (d5_sub he2 h2ed) (d5_of_le (j := 2 * (d₁ + d₂) + 1) (by omega) ht2_pos)
      have hfin : D5 (2 * (d₁ + d₂) + 1) (δ₁ * δ₂ * (4 * α₀ ^ 2 * δ₃ - δ₁ * δ₂)) := by
        have : δ₁ * δ₂ * (4 * α₀ ^ 2 * δ₃ - δ₁ * δ₂) =
            ((δ₂ - δ₁) ^ 2 * δ₃' * δ₃ - δ₁ ^ 2 * δ₂ ^ 2) -
            ((δ₂ - δ₁) ^ 2 * δ₃' - 4 * α₀ ^ 2 * δ₁ * δ₂) * δ₃ := by ring
        rw [this]; exact d5_sub hprod_mod (by
          simpa [show d₁ + d₂ + 1 + (d₁ + d₂) = 2 * (d₁ + d₂) + 1 by omega] using d5_mul hdif_mod hδ3_v.1)
      exact d5_cancel_left (v5Eq_mul hd1 hd2)
        (by simpa [show d₁ + d₂ + (d₁ + d₂ + 1) = 2 * (d₁ + d₂) + 1 by omega] using hfin)
    have h2a_u1 : D5 (2 * d₁ + 1) (2 * α₀ * (y₁ - α₀ * δ₁) - δ₁ ^ 2) := by
      have h1 : D5 (3 * d₁ + 1) (2 * α₀ * δ₁ * (y₁ - α₀ * δ₁) - δ₁ ^ 3) := by
        have : 2 * α₀ * δ₁ * (y₁ - α₀ * δ₁) - δ₁ ^ 3 =
            -(y₁ - α₀ * δ₁) ^ 2 + (a - α₀ ^ 2) * δ₁ ^ 2 + e * δ₁ + c₀ := by linear_combination hcur1
        rw [this]
        have s1 : D5 (3 * d₁ + 1) ((y₁ - α₀ * δ₁) ^ 2) :=
          d5_of_le (j := 3 * d₁ + 1) (by omega) (d5_pow hu1_d 2)
        have s2 : D5 (3 * d₁ + 1) ((a - α₀ ^ 2) * δ₁ ^ 2) :=
          d5_of_le (j := 3 * d₁ + 1) (by omega) (d5_mul hsq_n (d5_pow hd1.1 2))
        have s3 : D5 (3 * d₁ + 1) (e * δ₁) :=
          d5_of_le (j := 3 * d₁ + 1) (by omega) (d5_mul he hd1.1)
        have s4 : D5 (3 * d₁ + 1) c₀ :=
          d5_of_le (j := 3 * d₁ + 1) (by omega) hc0.1
        exact d5_add (d5_add (d5_add (d5_neg s1) s2) s3) s4
      have h2 : D5 (3 * d₁ + 1) (δ₁ * (2 * α₀ * (y₁ - α₀ * δ₁) - δ₁ ^ 2)) := by
        convert h1 using 1; ring
      exact d5_cancel_left hd1 (by simpa [show d₁ + (2 * d₁ + 1) = 3 * d₁ + 1 by omega] using h2)
    have hsign_2a : D5 (2 * d₁ + d₂ + 1) (2 * α₀ * ((δ₂ - δ₁) * (y₃ - α₀ * δ₃))) := by
      have hcomb : 2 * α₀ * ((δ₂ - δ₁) * (y₃ - α₀ * δ₃)) =
          -2 * α₀ * (y₂ - α₀ * δ₂) * δ₃ + 2 * α₀ * (y₁ - α₀ * δ₁) * δ₃ -
            4 * α₀ ^ 2 * δ₂ * δ₃ + 2 * α₀ * δ₁ * (y₂ - α₀ * δ₂) +
            δ₁ * (4 * α₀ ^ 2 * δ₃ - δ₁ * δ₂) - δ₂ * (2 * α₀ * (y₁ - α₀ * δ₁) - δ₁ ^ 2) := by
        rw [mul_sub, hdiff_y]; ring
      rw [hcomb]
      have t1 : D5 (2 * d₁ + d₂ + 1) (-2 * α₀ * (y₂ - α₀ * δ₂) * δ₃) := by
        have h := d5_mul_l (-2 * α₀) (d5_mul hu2_d hδ3_v.1)
        have h' : D5 (min (2 * d₂) (n - d₂) + (d₁ + d₂)) (-2 * α₀ * (y₂ - α₀ * δ₂) * δ₃) := by
          simpa [mul_assoc] using h
        exact d5_of_le (j := 2 * d₁ + d₂ + 1) (by omega) h'
      have t2 : D5 (2 * d₁ + d₂ + 1) (2 * α₀ * (y₁ - α₀ * δ₁) * δ₃) := by
        have h := d5_mul_l (2 * α₀) (d5_mul hu1_d hδ3_v.1)
        have h' : D5 (min (2 * d₁) (n - d₁) + (d₁ + d₂)) (2 * α₀ * (y₁ - α₀ * δ₁) * δ₃) := by
          simpa [mul_assoc] using h
        exact d5_of_le (j := 2 * d₁ + d₂ + 1) (by omega) h'
      have t3 : D5 (2 * d₁ + d₂ + 1) (4 * α₀ ^ 2 * δ₂ * δ₃) := by
        have h := d5_mul_l (4 * α₀ ^ 2) (d5_mul hd2.1 hδ3_v.1)
        have h' : D5 (d₂ + (d₁ + d₂)) (4 * α₀ ^ 2 * δ₂ * δ₃) := by simpa [mul_assoc] using h
        exact d5_of_le (j := 2 * d₁ + d₂ + 1) (by omega) h'
      have t4 : D5 (2 * d₁ + d₂ + 1) (2 * α₀ * δ₁ * (y₂ - α₀ * δ₂)) := by
        have h := d5_mul_l (2 * α₀) (d5_mul hd1.1 hu2_d)
        have h' : D5 (d₁ + min (2 * d₂) (n - d₂)) (2 * α₀ * δ₁ * (y₂ - α₀ * δ₂)) := by
          simpa [mul_assoc] using h
        exact d5_of_le (j := 2 * d₁ + d₂ + 1) (by omega) h'
      have t5 : D5 (2 * d₁ + d₂ + 1) (δ₁ * (4 * α₀ ^ 2 * δ₃ - δ₁ * δ₂)) := by
        simpa [show d₁ + (d₁ + d₂ + 1) = 2 * d₁ + d₂ + 1 by omega] using d5_mul hd1.1 h4a_d3
      have t6 : D5 (2 * d₁ + d₂ + 1) (δ₂ * (2 * α₀ * (y₁ - α₀ * δ₁) - δ₁ ^ 2)) := by
        simpa [show d₂ + (2 * d₁ + 1) = 2 * d₁ + d₂ + 1 by omega] using d5_mul hd2.1 h2a_u1
      exact d5_sub (d5_add (d5_add (d5_sub (d5_add t1 t2) t3) t4) t5) t6
    have h2a_v : V5Eq 0 (2 * α₀) := v5Eq_two_mul (v5Eq_zero_of_not_d5 hα0)
    have hmid : D5 (2 * d₁ + d₂ + 1) ((δ₂ - δ₁) * (y₃ - α₀ * δ₃)) :=
      d5_cancel_left h2a_v (by simpa using hsign_2a)
    exact ⟨hlt_n, hδ3_v, d5_cancel_left hdiff_v
      (by simpa [show d₁ + (d₁ + d₂ + 1) = 2 * d₁ + d₂ + 1 by omega] using hmid)⟩
  · right
    have hrhs_v : V5Eq n ((δ₁ * δ₂ - e) ^ 2 - 4 * c₀ * (δ₁ + δ₂ + a)) := by
      have h := v5Eq_add_right (j := n) (k := 2 * (d₁ + d₂)) hgt_n ht1.1 ht2
      convert h using 1; ring
    have hδ3_v : V5Eq (n - (d₁ + d₂)) δ₃ :=
      ⟨d5_cancel_left hlhs_v (by
        have : (δ₂ - δ₁) ^ 2 * δ₃' * δ₃ = (δ₁ * δ₂ - e) ^ 2 - 4 * c₀ * (δ₁ + δ₂ + a) := by
          linear_combination hprod
        rw [this]; simpa [show d₁ + d₂ + (n - (d₁ + d₂)) = n by omega] using hrhs_v.1),
       fun h => hrhs_v.2 (by
        have : (δ₂ - δ₁) ^ 2 * δ₃' * δ₃ = (δ₁ * δ₂ - e) ^ 2 - 4 * c₀ * (δ₁ + δ₂ + a) := by
          linear_combination hprod
        rw [← this]; simpa [show d₁ + d₂ + (n - (d₁ + d₂) + 1) = n + 1 by omega] using d5_mul hlhs_v.1 h)⟩
    have hmid : D5 (n - d₂ + 1) ((δ₂ - δ₁) * (y₃ + α₀ * δ₃)) := by
      have : (δ₂ - δ₁) * (y₃ + α₀ * δ₃) =
          -((y₂ - α₀ * δ₂) - (y₁ - α₀ * δ₁)) * δ₃ + (δ₁ * (y₂ - α₀ * δ₂) - δ₂ * (y₁ - α₀ * δ₁)) := by
        rw [mul_add, hdiff_y]; ring
      rw [this]
      have hsub_u : D5 (min (2 * d₁) (n - d₂)) ((y₂ - α₀ * δ₂) - (y₁ - α₀ * δ₁)) :=
        d5_sub (d5_of_le (j := min (2 * d₁) (n - d₂)) (by omega) hu2_d)
          (d5_of_le (j := min (2 * d₁) (n - d₂)) (by omega) hu1_d)
      have s1 : D5 (n - d₂ + 1) (-((y₂ - α₀ * δ₂) - (y₁ - α₀ * δ₁)) * δ₃) := by
        rw [show -((y₂ - α₀ * δ₂) - (y₁ - α₀ * δ₁)) * δ₃ =
            -(((y₂ - α₀ * δ₂) - (y₁ - α₀ * δ₁)) * δ₃) by ring]
        exact d5_neg (d5_of_le (j := n - d₂ + 1) (by omega) (d5_mul hsub_u hδ3_v.1))
      have s2 : D5 (n - d₂ + 1) (δ₁ * (y₂ - α₀ * δ₂)) :=
        d5_of_le (j := n - d₂ + 1) (by omega) (d5_mul hd1.1 hu2_d)
      have s3 : D5 (n - d₂ + 1) (δ₂ * (y₁ - α₀ * δ₁)) :=
        d5_of_le (j := n - d₂ + 1) (by omega) (d5_mul hd2.1 hu1_d)
      exact d5_add s1 (d5_sub s2 s3)
    exact ⟨hgt_n, hδ3_v, d5_cancel_left hdiff_v
      (by simpa [show d₁ + (n - (d₁ + d₂) + 1) = n - d₂ + 1 by omega] using hmid)⟩

/-- Core theorem on a `5`-minimal integral multiplicative curve with odd prime `p`-torsion
(`17 ≤ p` OR split multiplicative reduction at `5` with `3 ≤ p`). -/
private theorem mult_velu_int_step {A B : ℤ} {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hA : ¬ D5 1 A) (_hB : ¬ D5 1 B) (hn : 1 ≤ n) (hdisc : V5Eq n (4 * A ^ 3 + 27 * B ^ 2))
    (hcase : 17 ≤ p ∨ ∃ r₀ : ℤ, ¬ D5 1 r₀ ∧ D5 1 (3 * r₀ ^ 2 + A) ∧ D5 1 (r₀ ^ 3 + A * r₀ + B) ∧
      ∃ α : ZMod 5, α ^ 2 = ((3 * r₀ : ℤ) : ZMod 5))
    (P : (intCurve A B).Point) (hord : addOrderOf P = p) :
    let G := VeluKernel.ofCyclic P p (hp.odd_of_ne_two (by omega))
      (by rw [← hord]; exact addOrderOf_nsmul_eq_zero P)
    let A' := veluA (A : ℚ) G.pos
    let B' := veluB (A : ℚ) (B : ℚ) G.pos
    ∃ (m : ℕ) (Ai Bi : ℤ),
      1 ≤ m ∧ n = p * m ∧
      A' = (Ai : ℚ) ∧ B' = (Bi : ℚ) ∧
      ¬ D5 1 Ai ∧ V5Eq m (4 * Ai ^ 3 + 27 * Bi ^ 2) := by
  obtain ⟨r₀, c₀, hr0, he, hc0_eq, hc0⟩ := hensel_deriv_root hA hn hdisc
  set a := 3 * r₀; set e := 3 * r₀ ^ 2 + A
  have ha_ne : ¬ D5 1 a := fun h => hr0 (d5_one_of_three_mul h)
  -- Split vs non-split:
  have hsq_ex : ∃ α : ZMod 5, α ^ 2 = (a : ZMod 5) := by
    rcases hcase with hp17 | ⟨r₁, hr1, hdu1, hfu1, α, hα⟩
    · by_contra hns; push Not at hns
      exact nonsplit_mult_impossible hp hp17 hn hr0 he hc0_eq hc0 hns P hord
    · -- Unique node mod `5`: `r₁ ≡ r₀ (mod 5)`.
      have he1 : D5 1 (3 * r₀ ^ 2 + A) := d5_of_le (by omega) he
      have hc1 : D5 1 c₀ := d5_of_le hn hc0.1
      have h1 : D5 1 (3 * (r₁ - r₀) * (r₁ + r₀)) := by
        have : 3 * (r₁ - r₀) * (r₁ + r₀) = (3 * r₁ ^ 2 + A) - (3 * r₀ ^ 2 + A) := by ring
        rw [this]; exact d5_sub hdu1 he1
      have h2 : D5 1 ((r₁ - r₀) ^ 2 * (r₁ + 2 * r₀)) := by
        have : (r₁ - r₀) ^ 2 * (r₁ + 2 * r₀) =
            (r₁ ^ 3 + A * r₁ + B) - (3 * r₀ ^ 2 + A) * (r₁ - r₀) - c₀ := by
          rw [hc0_eq]; ring
        rw [this]; exact d5_sub (d5_sub hfu1 (d5_mul he1 (d5_zero_exp _))) hc1
      have hdiff : D5 1 (r₁ - r₀) := by
        by_contra hne
        have hnez : (r₁ : ZMod 5) - r₀ ≠ 0 := mt (fun h => d5_one_iff_zmod.mpr (by push_cast; exact h)) hne
        have hup : (r₁ : ZMod 5) + r₀ = 0 := by
          have hz := d5_one_iff_zmod.mp h1; push_cast at hz; rw [mul_assoc] at hz
          exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by decide : (3 : ZMod 5) ≠ 0))).resolve_left hnez
        have hu2r : (r₁ : ZMod 5) + 2 * r₀ = 0 := by
          have hz := d5_one_iff_zmod.mp h2; push_cast at hz
          exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hnez)
        exact hr0 (d5_one_iff_zmod.mpr (by linear_combination hu2r - hup))
      have hreq : (r₁ : ZMod 5) = (r₀ : ZMod 5) := by
        have := d5_one_iff_zmod.mp hdiff; push_cast at this; linear_combination this
      exact ⟨α, by dsimp only [a]; push_cast at hα ⊢; rwa [← hreq]⟩
  obtain ⟨αz, hαz⟩ := hsq_ex
  have hcase_r : 17 ≤ p ∨ ∃ α : ZMod 5, α ^ 2 = ((3 * r₀ : ℤ) : ZMod 5) :=
    Or.inr ⟨αz, by simpa [a] using hαz⟩
  have hα_d1 : D5 1 (((αz.val : ℤ)) ^ 2 - a) := d5_one_iff_zmod.mpr (by
    simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val, hαz, sub_self])
  obtain ⟨α₀, hα0, hsq⟩ := hensel_sqrt_five ha_ne hα_d1 n hn
  -- Choose `P₀ ∈ ⟨P⟩ \ {0}` minimizing `v_5(x - r₀)`, negated so `s(P₀) = +1`.
  have hmem_val : ∀ k : ℕ, 1 ≤ k → k < p →
      ∃ (x y : ℤ) (hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)) (d : ℕ),
        k • P = .some (x : ℚ) (y : ℚ) hns ∧ 1 ≤ d ∧ 2 * d < n ∧ V5Eq d (x - r₀) := by
    intro k hk1 hkp
    have hne0 : k • P ≠ 0 := fun h0 => by
      have hd := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h0)
      rw [hord] at hd; omega
    obtain ⟨x, y, hns, hkeq, _⟩ :=
      torsion_int_coords (k • P) (tors_of_mem_zmultiples hp hord ⟨(k : ℤ), by simp [natCast_zsmul]⟩) hne0
    have hm : WeierstrassCurve.Affine.Point.some (x : ℚ) (y : ℚ) hns ∈ AddSubgroup.zmultiples P :=
      ⟨(k : ℤ), by change (k : ℤ) • P = _; rw [natCast_zsmul]; exact hkeq⟩
    obtain ⟨d, hd1, hd2, hd⟩ := node_val_lt_half hp hp3 hcase_r hn hr0 he hc0_eq hc0 hord hm
    exact ⟨x, y, hns, d, hkeq, hd1, hd2, hd⟩
  have hex_m : ∃ m : ℕ, ∃ k : ℕ, 1 ≤ k ∧ k < p ∧
      ∃ (x y : ℤ) (hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)),
        k • P = .some (x : ℚ) (y : ℚ) hns ∧ 1 ≤ m ∧ 2 * m < n ∧ V5Eq m (x - r₀) := by
    obtain ⟨x, y, hns, d, hkeq, hd1, hd2, hd⟩ := hmem_val 1 le_rfl (by omega)
    exact ⟨d, 1, le_rfl, by omega, x, y, hns, hkeq, hd1, hd2, hd⟩
  classical
  let m := Nat.find hex_m
  obtain ⟨k₀, hk0_1, hk0_p, x₀', y₀', hns0', hk0_eq, hm1, hm2, hδ0'⟩ := Nat.find_spec hex_m
  have hm1' : 1 ≤ m := hm1
  have hm2' : 2 * m < n := hm2
  have hδ0'' : V5Eq m (x₀' - r₀) := hδ0'
  clear hm1 hm2 hδ0'
  have hm_min : ∀ (k : ℕ), 1 ≤ k → k < p →
      ∀ (x y : ℤ) (hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)) (d : ℕ),
        k • P = .some (x : ℚ) (y : ℚ) hns → V5Eq d (x - r₀) → m ≤ d := by
    intro k hk1 hkp x y hns d hkeq hd
    obtain ⟨_, _, _, d', hkeq', hd1', hd2', hd'⟩ := hmem_val k hk1 hkp
    have heq_x : x = x := rfl
    have hx_same : ∀ {u₁ v₁ u₂ v₂ : ℤ} {hn1 hn2},
        (WeierstrassCurve.Affine.Point.some (u₁ : ℚ) (v₁ : ℚ) hn1 : (intCurve A B).Point) =
        .some (u₂ : ℚ) (v₂ : ℚ) hn2 → u₁ = u₂ := by
      intro u₁ v₁ u₂ v₂ _ _ h; simp only [WeierstrassCurve.Affine.Point.some.injEq] at h
      exact_mod_cast h.1
    have hd_eq : d = d' := by
      by_contra hne
      have hxs : _ = _ := hx_same (hkeq.symm.trans hkeq')
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hd.2 (hxs ▸ d5_of_le (by omega) hd'.1)
      · exact hd'.2 (hxs.symm ▸ d5_of_le (by omega) hd.1)
    exact Nat.find_min' hex_m ⟨k, hk1, hkp, x, y, hns, hkeq, hd_eq ▸ hd1', hd_eq ▸ hd2', hd⟩
  clear_value m
  -- Pick sign `y₀` so `D5 (m + 1) (y₀ - α₀ * (x₀ - r₀))`.
  have hP0_ex : ∃ (P₀ : (intCurve A B).Point) (x₀ y₀ : ℤ)
      (hns0 : (intCurve A B).Nonsingular (x₀ : ℚ) (y₀ : ℚ)),
      AddSubgroup.zmultiples P₀ = AddSubgroup.zmultiples P ∧
      addOrderOf P₀ = p ∧
      P₀ = .some (x₀ : ℚ) (y₀ : ℚ) hns0 ∧
      V5Eq m (x₀ - r₀) ∧
      D5 (m + 1) (y₀ - α₀ * (x₀ - r₀)) := by
    have hgen_eq : ∀ Q : (intCurve A B).Point, Q ∈ AddSubgroup.zmultiples P → Q ≠ 0 →
        AddSubgroup.zmultiples Q = AddSubgroup.zmultiples P ∧ addOrderOf Q = p := by
      intro Q hQm hQ0
      have hQp : p • Q = 0 := by
        obtain ⟨t, ht⟩ := hQm; dsimp only at ht; rw [← ht, ← natCast_zsmul, ← mul_zsmul, mul_comm,
          mul_zsmul, natCast_zsmul, ← hord, addOrderOf_nsmul_eq_zero P, smul_zero]
      have hordQ : addOrderOf Q = p := by
        rcases (Nat.dvd_prime hp).mp (addOrderOf_dvd_of_nsmul_eq_zero hQp) with h1 | hp'
        · exact absurd (by simpa [h1] using addOrderOf_nsmul_eq_zero Q) hQ0
        · exact hp'
      refine ⟨le_antisymm (AddSubgroup.zmultiples_le.mpr hQm) ?_, hordQ⟩
      obtain ⟨t, ht⟩ := hQm; dsimp only at ht
      have hnd : ¬ (p : ℤ) ∣ t := fun ⟨s, hs⟩ => hQ0 (by
        rw [← ht, hs, mul_comm, mul_zsmul, natCast_zsmul, ← hord, addOrderOf_nsmul_eq_zero P, smul_zero])
      have hcop : IsCoprime t (p : ℤ) :=
        ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr hnd).symm
      obtain ⟨u, v, huv⟩ := hcop
      refine AddSubgroup.zmultiples_le.mpr ⟨u, ?_⟩
      change u • Q = P
      rw [← ht, ← mul_zsmul, show u * t = 1 - v * (p : ℤ) by linarith,
        sub_zsmul, one_zsmul, mul_zsmul, natCast_zsmul, ← hord, addOrderOf_nsmul_eq_zero P,
        zsmul_zero, neg_zero, add_zero]
    have hQ0_m : WeierstrassCurve.Affine.Point.some (x₀' : ℚ) (y₀' : ℚ) hns0' ∈ AddSubgroup.zmultiples P :=
      ⟨(k₀ : ℤ), by change (k₀ : ℤ) • P = _; rw [natCast_zsmul]; exact hk0_eq⟩
    have hcur0 := shifted_eq hc0_eq (curve_eq_int hns0')
    rcases node_sign hα0 hsq he hc0 hm1' hm2' hδ0'' hcur0 with ⟨_, hpos⟩ | ⟨_, hneg⟩
    · have ⟨hgrp, hord0⟩ := hgen_eq _ hQ0_m (WeierstrassCurve.Affine.Point.some_ne_zero _)
      exact ⟨_, x₀', y₀', hns0', hgrp, hord0, rfl, hδ0'', hpos⟩
    · obtain ⟨hnsn, hn_eq⟩ := int_neg_pt hns0'
      have hQn_m : WeierstrassCurve.Affine.Point.some (x₀' : ℚ) ((-y₀' : ℤ) : ℚ) hnsn ∈ AddSubgroup.zmultiples P := by
        rw [hn_eq]; exact AddSubgroup.neg_mem _ hQ0_m
      have ⟨hgrp, hord0⟩ := hgen_eq _ hQn_m (WeierstrassCurve.Affine.Point.some_ne_zero _)
      exact ⟨_, x₀', -y₀', hnsn, hgrp, hord0, rfl, hδ0'', by
        convert d5_neg hneg using 1; ring⟩
  obtain ⟨P₀, x₀, y₀, hns0, hgrp_eq, hord0, hP0_eq, hδ0, hs0⟩ := hP0_ex
  have hmin0 : ∀ (k : ℕ), 1 ≤ k → k < p →
      ∀ (x y : ℤ) (hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)) (d : ℕ),
        k • P₀ = .some (x : ℚ) (y : ℚ) hns → V5Eq d (x - r₀) → m ≤ d := by
    intro k hk1 hkp x y hns d hkeq hd
    have hkm : k • P₀ ∈ AddSubgroup.zmultiples P := by
      rw [← hgrp_eq]; exact ⟨(k : ℤ), by change (k : ℤ) • P₀ = _; rw [natCast_zsmul]⟩
    obtain ⟨t, ht⟩ := hkm
    have ht_eq : (t % (p : ℤ)).toNat • P = k • P₀ := by
      have hnn : 0 ≤ t % (p : ℤ) := Int.emod_nonneg t (by omega)
      calc (t % (p : ℤ)).toNat • P = (t % (p : ℤ)) • P := by rw [← natCast_zsmul, Int.toNat_of_nonneg hnn]
        _ = (t % (p : ℤ)) • P + (t / (p : ℤ)) • (p • P) := by rw [show p • P = 0 by rw [← hord]; exact addOrderOf_nsmul_eq_zero P, zsmul_zero, add_zero]
        _ = ((p : ℤ) * (t / (p : ℤ)) + t % (p : ℤ)) • P := by
            rw [← natCast_zsmul, ← mul_zsmul, add_comm, add_zsmul, mul_comm]
        _ = t • P := by rw [Int.mul_ediv_add_emod]
        _ = k • P₀ := ht
    have h1 : 1 ≤ (t % (p : ℤ)).toNat := by
      by_contra h0
      have hz : (t % (p : ℤ)).toNat = 0 := by omega
      rw [hz, zero_nsmul] at ht_eq
      have hdvd := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero ht_eq.symm)
      rw [hord0] at hdvd; omega
    have h2 : (t % (p : ℤ)).toNat < p := by
      have := Int.emod_lt_of_pos t (show (0 : ℤ) < p by omega); omega
    exact hm_min _ h1 h2 x y hns d (ht_eq.trans hkeq) hd
  -- Main induction for `1 ≤ j < p`!
  have hind : ∀ j : ℕ, 1 ≤ j → j < p →
      ∃ (x y : ℤ) (hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)),
        j • P₀ = .some (x : ℚ) (y : ℚ) hns ∧
        ((2 * (j * m) < n ∧ V5Eq (j * m) (x - r₀) ∧ D5 (j * m + 1) (y - α₀ * (x - r₀))) ∨
         (n < 2 * (j * m) ∧ j * m < n ∧ V5Eq (n - j * m) (x - r₀) ∧
          D5 (n - j * m + 1) (y + α₀ * (x - r₀)))) := by
    intro j hj1 hjp
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj0 : j = 0
      · subst hj0
        exact ⟨x₀, y₀, hns0, by simpa using hP0_eq,
          Or.inl ⟨by simpa [one_mul] using hm2', by simpa using hδ0, by simpa using hs0⟩⟩
      · obtain ⟨xj, yj, hnj, hjeq, hcase⟩ := ih (by omega) (by omega)
        have hmj : WeierstrassCurve.Affine.Point.some (xj : ℚ) (yj : ℚ) hnj ∈ AddSubgroup.zmultiples P₀ :=
          ⟨(j : ℤ), by change (j : ℤ) • P₀ = _; rw [natCast_zsmul]; exact hjeq⟩
        have hm0 : WeierstrassCurve.Affine.Point.some (x₀ : ℚ) (y₀ : ℚ) hns0 ∈ AddSubgroup.zmultiples P₀ :=
          ⟨1, by change (1 : ℤ) • P₀ = _; rw [one_zsmul]; exact hP0_eq⟩
        rcases hcase with ⟨hjm_lt, hδj, hsj⟩ | ⟨hjm_gt, hjm_n, hδj, hsj⟩
        · by_cases hj1' : j = 1
          · subst hj1'
            have hsame : WeierstrassCurve.Affine.Point.some (xj : ℚ) (yj : ℚ) hnj =
                .some (x₀ : ℚ) (y₀ : ℚ) hns0 := by rw [← hjeq, one_nsmul, hP0_eq]
            simp only [WeierstrassCurve.Affine.Point.some.injEq] at hsame
            have hxe : xj = x₀ := by exact_mod_cast hsame.1
            have hye : yj = y₀ := by exact_mod_cast hsame.2
            subst hxe; subst hye
            obtain ⟨x₂, y₂, h₂, h2P, hc⟩ :=
              split_double_law hp hp3 hn hr0 he hc0_eq hc0 hα0 hsq hord0 hm0 hm1' hm2' hδ0 hs0
            refine ⟨x₂, y₂, h₂, ?_, ?_⟩
            · rw [show (1 + 1) • P₀ = (2 : ℕ) • P₀ from rfl, hP0_eq]; exact h2P
            · rcases hc with ⟨h4, hd2, hs2⟩ | ⟨h4, hd2, hs2⟩
              · exact Or.inl ⟨by omega, by simpa [two_mul, add_mul] using hd2,
                  by simpa [two_mul, add_mul] using hs2⟩
              · exact Or.inr ⟨by omega, by omega, by simpa [two_mul, add_mul] using hd2,
                  by simpa [two_mul, add_mul] using hs2⟩
          · have hlt_m : m < j * m := by
              have : 2 ≤ j := by omega
              nlinarith [hm1']
            obtain ⟨x₃, y₃, h₃, hadd, hc⟩ :=
              split_add_same_law hp hp3 hn hr0 he hc0_eq hc0 hα0 hsq hord0 hm0 hmj hm1' hlt_m hjm_lt hδ0 hδj hs0 hsj
            refine ⟨x₃, y₃, h₃, ?_, ?_⟩
            · rw [add_nsmul, one_nsmul, add_comm, hjeq, hP0_eq]; exact hadd
            · have hm_succ : (j + 1) * m = m + j * m := by ring
              rcases hc with ⟨h2l, hd3, hs3⟩ | ⟨h2g, hd3, hs3⟩
              · exact Or.inl ⟨by omega,
                  by rwa [hm_succ],
                  by rwa [hm_succ]⟩
              · exact Or.inr ⟨by omega,
                  by omega,
                  by rwa [hm_succ],
                  by rwa [hm_succ]⟩
        · have hd2_ge_m : m ≤ n - j * m := hmin0 j (by omega) (by omega) xj yj hnj (n - j * m) hjeq hδj
          have hd2_gt_m : m < n - j * m := by
            by_contra hle
            have heq_m : n - j * m = m := by omega
            have hδj_m : V5Eq m (xj - r₀) := heq_m ▸ hδj
            have hsj_m : D5 (m + 1) (yj + α₀ * (xj - r₀)) := heq_m ▸ hsj
            have hadd_ne : WeierstrassCurve.Affine.Point.some (x₀ : ℚ) (y₀ : ℚ) hns0 +
                WeierstrassCurve.Affine.Point.some (xj : ℚ) (yj : ℚ) hnj ≠ 0 := by
              rw [← hP0_eq, ← hjeq, add_comm, show j • P₀ + P₀ = (j + 1) • P₀ by rw [add_nsmul, one_nsmul]]
              intro h0
              have hdvd := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h0)
              rw [hord0] at hdvd; omega
            have hx_ne : x₀ ≠ xj := by
              intro hxe
              have hsq' : (y₀ : ℚ) ^ 2 = (yj : ℚ) ^ 2 := by
                have e1 := curve_eq_int hns0; have e2 := curve_eq_int hnj
                rw [hxe] at e1; exact_mod_cast e1.trans e2.symm
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hye | hyn
              · have hye' : y₀ = yj := by exact_mod_cast hye
                have h01 : D5 (m + 1) (2 * α₀ * (x₀ - r₀)) := by
                  have : 2 * α₀ * (x₀ - r₀) = (yj + α₀ * (xj - r₀)) - (y₀ - α₀ * (x₀ - r₀)) := by
                    rw [hxe, hye']; ring
                  rw [this]; exact d5_sub hsj_m hs0
                exact (v5Eq_two_mul (v5Eq_mul (v5Eq_zero_of_not_d5 hα0) hδ0)).2 (by simpa [mul_assoc] using h01)
              · apply hadd_ne
                have hPj : WeierstrassCurve.Affine.Point.some (xj : ℚ) (yj : ℚ) hnj =
                    -.some (x₀ : ℚ) (y₀ : ℚ) hns0 := by
                  rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
                  exact ⟨by exact_mod_cast hxe.symm, by rw [intCurve_negY]; linarith⟩
                rw [hPj, add_neg_cancel]
            obtain ⟨lam, x₃, y₃, h₃, hadd3, hslope, hx3, _⟩ :=
              torsion_add_slope_int hx_ne (tors_of_mem_zmultiples hp hord0 hm0) (tors_of_mem_zmultiples hp hord0 hmj)
            have hm3 : WeierstrassCurve.Affine.Point.some (x₃ : ℚ) (y₃ : ℚ) h₃ ∈ AddSubgroup.zmultiples P₀ := by
              rw [← hadd3]; exact AddSubgroup.add_mem _ hm0 hmj
            have ⟨hδ3_1, _⟩ := mult_all_at_node hp hp3 hcase_r hn hr0 he hc0_eq hc0 hord0 hm3
            have hlam2_a : D5 1 (lam ^ 2 - a) := by
              have : lam ^ 2 - a = (x₃ - r₀) + (x₀ - r₀) + (xj - r₀) := by rw [hx3]; dsimp only [a]; ring
              rw [this]; exact d5_add (d5_add hδ3_1 (d5_of_le (j := 1) hm1' hδ0.1)) (d5_of_le (j := 1) hm1' hδj_m.1)
            set δ₁ := x₀ - r₀; set δ₂ := xj - r₀
            obtain ⟨u₁, hu1⟩ := hδ0.1; obtain ⟨u₂, hu2⟩ := hδj_m.1
            have hu1_ne : ¬ D5 1 u₁ := fun ⟨t, ht⟩ => hδ0.2 ⟨t, by rw [hu1, ht, pow_succ]; ring⟩
            have hu2_ne : ¬ D5 1 u₂ := fun ⟨t, ht⟩ => hδj_m.2 ⟨t, by rw [hu2, ht, pow_succ]; ring⟩
            have hsum_rel : D5 (m + 1) ((δ₂ - δ₁) * lam + α₀ * (δ₂ + δ₁)) := by
              have : (δ₂ - δ₁) * lam + α₀ * (δ₂ + δ₁) = (yj + α₀ * δ₂) - (y₀ - α₀ * δ₁) := by
                dsimp only [δ₁, δ₂] at hslope ⊢; linarith
              rw [this]; exact d5_sub hsj_m hs0
            have hmod_z : ((u₂ : ZMod 5) - u₁) * (lam : ZMod 5) + (α₀ : ZMod 5) * (u₂ + u₁) = 0 := by
              have h1 : (5 : ℤ) ^ m * (5 : ℤ) ∣ (5 : ℤ) ^ m * ((u₂ - u₁) * lam + α₀ * (u₂ + u₁)) := by
                have hs' : (5 : ℤ) ^ (m + 1) ∣ (δ₂ - δ₁) * lam + α₀ * (δ₂ + δ₁) := hsum_rel
                rw [← pow_succ]; convert hs' using 1; rw [hu1, hu2]; ring
              have h2 := (mul_dvd_mul_iff_left (by positivity : (5 : ℤ) ^ m ≠ 0)).mp h1
              have hz := d5_one_iff_zmod.mp h2; push_cast at hz; exact hz
            have hla_z : (lam : ZMod 5) ^ 2 = (α₀ : ZMod 5) ^ 2 := by
              have h1 := d5_one_iff_zmod.mp hlam2_a
              have h2 := d5_one_iff_zmod.mp (d5_of_le (j := 1) hn hsq)
              push_cast at h1 h2; linear_combination h1 - h2
            have hprod_z : (4 : ZMod 5) * (α₀ : ZMod 5) ^ 2 * (u₁ : ZMod 5) * (u₂ : ZMod 5) = 0 := by
              have hsq_z : ((u₂ : ZMod 5) - u₁) ^ 2 * (lam : ZMod 5) ^ 2 =
                  ((α₀ : ZMod 5) * (u₂ + u₁)) ^ 2 := by
                have : ((u₂ : ZMod 5) - u₁) * (lam : ZMod 5) = -((α₀ : ZMod 5) * (u₂ + u₁)) := by
                  linear_combination hmod_z
                calc _ = (((u₂ : ZMod 5) - u₁) * (lam : ZMod 5)) ^ 2 := by ring
                  _ = _ := by rw [this]; ring
              rw [hla_z] at hsq_z; linear_combination -hsq_z
            have hne_4a : (4 : ZMod 5) * (α₀ : ZMod 5) ^ 2 ≠ 0 :=
              mul_ne_zero (by decide : (4 : ZMod 5) ≠ 0) (pow_ne_zero 2 (mt d5_one_iff_zmod.mpr hα0))
            rw [mul_assoc] at hprod_z
            rcases mul_eq_zero.mp ((mul_eq_zero.mp hprod_z).resolve_left hne_4a) with h1 | h2
            · exact hu1_ne (d5_one_iff_zmod.mpr h1)
            · exact hu2_ne (d5_one_iff_zmod.mpr h2)
          obtain ⟨x₃, y₃, h₃, hadd, hd3, hs3⟩ :=
            split_add_opp_law hp hn he hc0_eq hc0 hα0 hsq hord0 hm0 hmj hm1' hd2_gt_m (by omega) hδ0 hδj hs0 hsj
          have hm_succ : (j + 1) * m = j * m + m := by ring
          have hn_sub : n - (j + 1) * m = n - j * m - m := by omega
          refine ⟨x₃, y₃, h₃, ?_, Or.inr ⟨by omega, by omega, by rwa [hn_sub], by rwa [hn_sub]⟩⟩
          · rw [add_nsmul, one_nsmul, add_comm, hjeq, hP0_eq]; exact hadd
  -- Apply `hind` at `j = p - 1`, where `(p - 1) • P₀ = -P₀` has `V5Eq m` and `s = -1`!
  obtain ⟨xl, yl, hnl, hleq, hlast⟩ := hind (p - 1) (by omega) (by omega)
  obtain ⟨hn0n, hn0_eq⟩ := int_neg_pt hns0
  have hneg_eq : (p - 1) • P₀ = .some (x₀ : ℚ) ((-y₀ : ℤ) : ℚ) hn0n := by
    rw [hn0_eq, ← hP0_eq]
    exact eq_neg_of_add_eq_zero_left (by
      rw [show (p - 1) • P₀ + P₀ = (p - 1 + 1) • P₀ by rw [add_nsmul, one_nsmul],
        show p - 1 + 1 = p by omega, ← hord0, addOrderOf_nsmul_eq_zero P₀])
  have hxy_last := hleq.symm.trans hneg_eq
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at hxy_last
  have hxl : xl = x₀ := by exact_mod_cast hxy_last.1
  have hyl : yl = -y₀ := by exact_mod_cast hxy_last.2
  have hnpm : n = p * m := by
    rcases hlast with ⟨hlt, hd, hs⟩ | ⟨_, _, hd, _⟩
    · exfalso
      have h01 : D5 (m + 1) (2 * α₀ * (x₀ - r₀)) := by
        have hpm_eq : (p - 1) * m = m := by
          rw [hxl] at hd
          by_contra hne
          rcases lt_or_gt_of_ne hne with h1 | h2
          · exact hd.2 (d5_of_le (by omega) hδ0.1)
          · exact hδ0.2 (d5_of_le (by omega) hd.1)
        rw [hpm_eq, hxl, hyl] at hs
        have : 2 * α₀ * (x₀ - r₀) = -(-y₀ - α₀ * (x₀ - r₀)) - (y₀ - α₀ * (x₀ - r₀)) := by ring
        rw [this]; exact d5_sub (d5_neg hs) hs0
      exact (v5Eq_two_mul (v5Eq_mul (v5Eq_zero_of_not_d5 hα0) hδ0)).2 (by simpa [mul_assoc] using h01)
    · rw [hxl] at hd
      have hdiff_eq : n - (p - 1) * m = m := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h2
        · exact hd.2 (d5_of_le (by omega) hδ0.1)
        · exact hδ0.2 (d5_of_le (by omega) hd.1)
      have : (p - 1) * m + m = p * m := by
        have : p - 1 + 1 = p := by omega
        calc (p - 1) * m + m = (p - 1 + 1) * m := by ring
          _ = p * m := by rw [this]
      omega
  -- Now compute `veluA` and `veluB` for `G₀ := VeluKernel.ofCyclic P₀ p ...`!
  let G := VeluKernel.ofCyclic P p (hp.odd_of_ne_two (by omega)) (by rw [← hord]; exact addOrderOf_nsmul_eq_zero P)
  let G₀ := VeluKernel.ofCyclic P₀ p (hp.odd_of_ne_two (by omega)) (by rw [← hord0]; exact addOrderOf_nsmul_eq_zero P₀)
  have hAB_eq : veluA (A : ℚ) G.pos = veluA (A : ℚ) G₀.pos ∧
      veluB (A : ℚ) (B : ℚ) G.pos = veluB (A : ℚ) (B : ℚ) G₀.pos :=
    ⟨veluA_eq_of_grp_eq G G₀ hgrp_eq.symm, veluB_eq_of_grp_eq G G₀ hgrp_eq.symm⟩
  -- Describe `G₀.pos.image Prod.fst = {x(k • P₀) | 1 ≤ k ≤ (p - 1) / 2}`.
  let h := (p - 1) / 2
  have hp_eq : p = 2 * h + 1 := by rcases hp.odd_of_ne_two (by omega) with ⟨t, ht⟩; omega
  have hxs_data : ∀ k : ℕ, 1 ≤ k → k ≤ h →
      ∃ (xk yk : ℤ) (hkns : (intCurve A B).Nonsingular (xk : ℚ) (yk : ℚ)),
        k • P₀ = .some (xk : ℚ) (yk : ℚ) hkns ∧ V5Eq (k * m) (xk - r₀) := by
    intro k hk1 hkh
    obtain ⟨xk, yk, hkns, hkeq, hc⟩ := hind k hk1 (by omega)
    refine ⟨xk, yk, hkns, hkeq, ?_⟩
    rcases hc with ⟨_, hd, _⟩ | ⟨hgt, _, _, _⟩
    · exact hd
    · exfalso; rw [hnpm, hp_eq] at hgt; nlinarith
  let fx : ℕ → ℚ := fun k =>
    if hk : 1 ≤ k ∧ k ≤ h then ((hxs_data k hk.1 hk.2).choose : ℚ) else 0
  have hxs_eq : G₀.pos.image Prod.fst = (Finset.Icc 1 h).image fx := by
    ext q; constructor
    · intro hq
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hq
      have hQm : WeierstrassCurve.Affine.Point.some Q.1 Q.2 (G₀.pos_ns Q hQ) ∈ AddSubgroup.zmultiples P₀ :=
        G₀.pos_mem_grp Q hQ
      obtain ⟨t, ht⟩ := hQm
      let k := (t % (p : ℤ)).toNat
      have hk_eq : k • P₀ = .some Q.1 Q.2 (G₀.pos_ns Q hQ) := by
        have hnn : 0 ≤ t % (p : ℤ) := Int.emod_nonneg t (by omega)
        have hkp : k • P₀ = (t % (p : ℤ)) • P₀ := by
          dsimp only [k]; rw [← natCast_zsmul, Int.toNat_of_nonneg hnn]
        have hp0 : (p : ℤ) • P₀ = 0 := by
          rw [natCast_zsmul, ← hord0]; exact addOrderOf_nsmul_eq_zero P₀
        have hdiv : ((p : ℤ) * (t / (p : ℤ))) • P₀ = 0 := by
          rw [mul_comm, mul_zsmul, hp0, zsmul_zero]
        rw [hkp]
        calc (t % (p : ℤ)) • P₀
            = ((p : ℤ) * (t / (p : ℤ))) • P₀ + (t % (p : ℤ)) • P₀ := by rw [hdiv, zero_add]
          _ = ((p : ℤ) * (t / (p : ℤ)) + t % (p : ℤ)) • P₀ := (add_zsmul ..).symm
          _ = t • P₀ := by rw [Int.mul_ediv_add_emod]
          _ = .some Q.1 Q.2 (G₀.pos_ns Q hQ) := ht
      have hk_pos : 1 ≤ k := by
        by_contra hz
        have : k = 0 := by omega
        rw [this, zero_nsmul] at hk_eq
        exact WeierstrassCurve.Affine.Point.some_ne_zero _ hk_eq.symm
      have hk_lt : k < p := by have := Int.emod_lt_of_pos t (show (0 : ℤ) < p by omega); omega
      by_cases hle : k ≤ h
      · refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hle⟩, ?_⟩
        have hfxk : fx k = ((hxs_data k hk_pos hle).choose : ℚ) := by
          dsimp only [fx]; exact dite_eq_left ⟨hk_pos, hle⟩
        rw [hfxk]
        have hsame := (hxs_data k hk_pos hle).choose_spec.choose_spec.choose_spec.1.symm.trans hk_eq
        exact int_pt_x_eq hsame
      · let k' := p - k
        have hk'_pos : 1 ≤ k' := by omega
        have hk'_le : k' ≤ h := by omega
        refine Finset.mem_image.mpr ⟨k', Finset.mem_Icc.mpr ⟨hk'_pos, hk'_le⟩, ?_⟩
        have hfxk' : fx k' = ((hxs_data k' hk'_pos hk'_le).choose : ℚ) := by
          dsimp only [fx]; exact dite_eq_left ⟨hk'_pos, hk'_le⟩
        rw [hfxk']
        have hneg : k' • P₀ = -WeierstrassCurve.Affine.Point.some Q.1 Q.2 (G₀.pos_ns Q hQ) := by
          let Qp : (intCurve A B).Point := .some Q.1 Q.2 (G₀.pos_ns Q hQ)
          change k' • P₀ = -Qp
          apply eq_neg_of_add_eq_zero_left
          have hkq : Qp = k • P₀ := hk_eq.symm
          rw [hkq, ← add_nsmul, show k' + k = p by omega, ← hord0, addOrderOf_nsmul_eq_zero P₀]
        have hsame := (hxs_data k' hk'_pos hk'_le).choose_spec.choose_spec.choose_spec.1.symm.trans hneg
        exact int_pt_x_eq_neg hsame
    · intro hq
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
      have hk' := Finset.mem_Icc.mp hk
      have hfxk : fx k = ((hxs_data k hk'.1 hk'.2).choose : ℚ) := by
        dsimp only [fx]; exact dite_eq_left hk'
      rw [hfxk]
      obtain ⟨xk, yk, hkns, hkeq, _⟩ := hxs_data k hk'.1 hk'.2
      have hxk_eq : (hxs_data k hk'.1 hk'.2).choose = xk := by
        have hsame := (hxs_data k hk'.1 hk'.2).choose_spec.choose_spec.choose_spec.1.symm.trans hkeq
        exact_mod_cast (WeierstrassCurve.Affine.Point.some.injEq ..).mp hsame |>.1
      rw [hxk_eq]
      have hmem : WeierstrassCurve.Affine.Point.some (xk : ℚ) (yk : ℚ) hkns ∈ G₀.grp :=
        ⟨(k : ℤ), by change (k : ℤ) • P₀ = _; rw [natCast_zsmul]; exact hkeq⟩
      rcases G₀.grp_cover _ hmem with h0 | ⟨R, hR, _, hpos | hneg⟩
      · exact absurd h0 (WeierstrassCurve.Affine.Point.some_ne_zero _)
      · exact Finset.mem_image.mpr ⟨R, hR, (int_pt_x_eq hpos).symm⟩
      · exact Finset.mem_image.mpr ⟨R, hR, (int_pt_x_eq_neg hneg).symm⟩
  have hfx_inj : Set.InjOn fx (Finset.Icc 1 h : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ hfeq
    have h1 := Finset.mem_Icc.mp hk₁; have h2 := Finset.mem_Icc.mp hk₂
    have hf1 : fx k₁ = ((hxs_data k₁ h1.1 h1.2).choose : ℚ) := by
      dsimp only [fx]; exact dite_eq_left h1
    have hf2 : fx k₂ = ((hxs_data k₂ h2.1 h2.2).choose : ℚ) := by
      dsimp only [fx]; exact dite_eq_left h2
    rw [hf1, hf2] at hfeq
    have hxeq : (hxs_data k₁ h1.1 h1.2).choose = (hxs_data k₂ h2.1 h2.2).choose := by
      exact_mod_cast hfeq
    have hd1 := (hxs_data k₁ h1.1 h1.2).choose_spec.choose_spec.choose_spec.2
    have hd2 := (hxs_data k₂ h2.1 h2.2).choose_spec.choose_spec.choose_spec.2
    rw [hxeq] at hd1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hd1.2 (d5_of_le (j := k₁ * m + 1) (by nlinarith) hd2.1)
    · exact hd2.2 (d5_of_le (j := k₂ * m + 1) (by nlinarith) hd1.1)
  -- Define integer `Ai, Bi`!
  let xi : ℕ → ℤ := fun k => if hk : 1 ≤ k ∧ k ≤ h then (hxs_data k hk.1 hk.2).choose else 0
  let vTerm : ℤ → ℤ := fun x => 2 * (3 * x ^ 2 + A)
  let wTerm : ℤ → ℤ := fun x => 4 * (x ^ 3 + A * x + B) + x * vTerm x
  let dA : ℤ := -5 * (Finset.Icc 1 h).sum (fun k => vTerm (xi k))
  let dB : ℤ := -7 * (Finset.Icc 1 h).sum (fun k => wTerm (xi k))
  let Ai : ℤ := A + dA
  let Bi : ℤ := B + dB
  have hAi_eq : veluA (A : ℚ) G.pos = (Ai : ℚ) := by
    have hsum : (Finset.Icc 1 h).sum (fun k => 2 * veluGx (A : ℚ) (fx k)) =
        (Finset.Icc 1 h).sum (fun k => (vTerm (xi k) : ℚ)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_Icc.mp hk
      have hf : fx k = (xi k : ℚ) := by dsimp only [fx, xi]; rw [dite_eq_left hk', dite_eq_left hk']
      rw [hf]; dsimp only [vTerm, veluGx]; push_cast; ring
    rw [hAB_eq.1, veluA_eq_sum_xs G₀, hxs_eq, Finset.sum_image hfx_inj, hsum]
    dsimp only [Ai, dA]; push_cast; ring
  have hBi_eq : veluB (A : ℚ) (B : ℚ) G.pos = (Bi : ℚ) := by
    have hsum : (Finset.Icc 1 h).sum
          (fun k => 4 * ((fx k) ^ 3 + (A : ℚ) * fx k + (B : ℚ)) + fx k * (2 * veluGx (A : ℚ) (fx k))) =
        (Finset.Icc 1 h).sum (fun k => (wTerm (xi k) : ℚ)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_Icc.mp hk
      have hf : fx k = (xi k : ℚ) := by dsimp only [fx, xi]; rw [dite_eq_left hk', dite_eq_left hk']
      rw [hf]; dsimp only [wTerm, vTerm, veluGx]; push_cast; ring
    rw [hAB_eq.2, veluB_eq_sum_xs G₀, hxs_eq, Finset.sum_image hfx_inj, hsum]
    dsimp only [Bi, dB]; push_cast; ring
  -- Compute `5`-adic congruences mod `5^(m+1)`!
  have hxi_v : ∀ k ∈ Finset.Icc 1 h, V5Eq (k * m) (xi k - r₀) := fun k hk => by
    have hk' := Finset.mem_Icc.mp hk
    simp only [xi, dite_eq_left hk']
    exact (hxs_data k hk'.1 hk'.2).choose_spec.choose_spec.choose_spec.2
  clear_value fx xi
  have hm_succ_le_n : m + 1 ≤ n := by
    rw [hnpm]
    have h2m : 2 * m ≤ p * m := Nat.mul_le_mul_right m (by omega)
    omega
  have h1_mem : 1 ∈ Finset.Icc 1 h := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hv_m : ∀ k ∈ Finset.Icc 1 h, D5 m (vTerm (xi k)) := fun k hk => by
    have hkm : m ≤ k * m := Nat.le_mul_of_pos_left m (by have := (Finset.mem_Icc.mp hk).1; omega)
    have hδ : D5 m (xi k - r₀) := d5_of_le (j := m) hkm (hxi_v k hk).1
    have : vTerm (xi k) = 2 * (3 * (xi k - r₀) ^ 2 + 6 * r₀ * (xi k - r₀) + e) := by
      dsimp only [vTerm, e]; ring
    rw [this]
    exact d5_mul_l 2 (d5_add (d5_add
      (d5_mul_l 3 (d5_of_le (j := m) (by omega) (d5_pow hδ 2)))
      (d5_mul_l (6 * r₀) hδ))
      (d5_of_le (j := m) (by omega) he))
  have hv_rest : ∀ k ∈ (Finset.Icc 1 h).erase 1, D5 (m + 1) (vTerm (xi k)) := fun k hk => by
    have hk_ne := (Finset.mem_erase.mp hk).1
    have hk_mem := Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2
    have h2m : 2 * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
    have hδ : D5 (m + 1) (xi k - r₀) :=
      d5_of_le (j := m + 1) (by omega) (hxi_v k (Finset.mem_Icc.mpr hk_mem)).1
    have : vTerm (xi k) = 2 * (3 * (xi k - r₀) ^ 2 + 6 * r₀ * (xi k - r₀) + e) := by
      dsimp only [vTerm, e]; ring
    rw [this]
    exact d5_mul_l 2 (d5_add (d5_add
      (d5_mul_l 3 (d5_of_le (j := m + 1) (by omega) (d5_pow hδ 2)))
      (d5_mul_l (6 * r₀) hδ))
      (d5_of_le (j := m + 1) (by omega) he))
  have hw_m : ∀ k ∈ Finset.Icc 1 h, D5 m (wTerm (xi k)) := fun k hk => by
    have hkm : m ≤ k * m := Nat.le_mul_of_pos_left m (by have := (Finset.mem_Icc.mp hk).1; omega)
    have hδ : D5 m (xi k - r₀) := d5_of_le (j := m) hkm (hxi_v k hk).1
    have : wTerm (xi k) = 4 * ((xi k - r₀) ^ 3 + 3 * r₀ * (xi k - r₀) ^ 2 + e * (xi k - r₀) + c₀) +
        xi k * vTerm (xi k) := by dsimp only [wTerm, e]; rw [hc0_eq]; ring
    rw [this]
    exact d5_add (d5_mul_l 4 (d5_add (d5_add (d5_add
      (d5_of_le (j := m) (by omega) (d5_pow hδ 3))
      (d5_mul_l (3 * r₀) (d5_of_le (j := m) (by omega) (d5_pow hδ 2))))
      (d5_mul_l e hδ))
      (d5_of_le (j := m) (by omega) hc0.1)))
      (d5_mul_l (xi k) (hv_m k hk))
  have hdA_d : D5 (m + 1) dA := by
    dsimp only [dA]
    have hsum : D5 m ((Finset.Icc 1 h).sum (fun k => vTerm (xi k))) := Finset.dvd_sum hv_m
    unfold D5 at hsum ⊢; rw [pow_succ]; simpa [mul_comm] using mul_dvd_mul_left (-5 : ℤ) hsum
  have hdB_d : D5 m dB := d5_mul_l (-7) (Finset.dvd_sum hw_m)
  have hAi_ne : ¬ D5 1 Ai := fun h => hA (by
    rw [show A = Ai - dA by dsimp only [Ai]; ring]
    exact d5_sub h (d5_of_le (j := 1) (by omega) hdA_d))
  -- Exact leading term of `dB`: `dB ≡ -84 * r₀^2 * (xi 1 - r₀) (mod 5^(m+1))`!
  set δ₁ := xi 1 - r₀
  have hδ1_v : V5Eq m δ₁ := by simpa using hxi_v 1 h1_mem
  have hdB_lead : D5 (m + 1) (dB - (-84 * r₀ ^ 2 * δ₁)) := by
    dsimp only [dB]
    rw [← Finset.add_sum_erase _ _ h1_mem]
    have hrest : D5 (m + 1) (((Finset.Icc 1 h).erase 1).sum (fun k => wTerm (xi k))) := by
      refine Finset.dvd_sum fun k hk => ?_
      have hk_ne := (Finset.mem_erase.mp hk).1
      have hk_mem := Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2
      have h2m : 2 * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
      have hδ : D5 (m + 1) (xi k - r₀) :=
        d5_of_le (j := m + 1) (by omega) (hxi_v k (Finset.mem_Icc.mpr hk_mem)).1
      have : wTerm (xi k) = 4 * ((xi k - r₀) ^ 3 + 3 * r₀ * (xi k - r₀) ^ 2 + e * (xi k - r₀) + c₀) +
          xi k * vTerm (xi k) := by dsimp only [wTerm, e]; rw [hc0_eq]; ring
      rw [this]
      exact d5_add (d5_mul_l 4 (d5_add (d5_add (d5_add
        (d5_of_le (j := m + 1) (by omega) (d5_pow hδ 3))
        (d5_mul_l (3 * r₀) (d5_of_le (j := m + 1) (by omega) (d5_pow hδ 2))))
        (d5_mul_l e hδ))
        (d5_of_le (j := m + 1) (by omega) hc0.1)))
        (d5_mul_l (xi k) (hv_rest k hk))
    have h1_lead : D5 (m + 1) (wTerm (xi 1) - 12 * r₀ ^ 2 * δ₁) := by
      have : wTerm (xi 1) - 12 * r₀ ^ 2 * δ₁ =
          4 * (δ₁ ^ 3 + 3 * r₀ * δ₁ ^ 2 + e * δ₁ + c₀) +
          (6 * δ₁ ^ 3 + 18 * r₀ * δ₁ ^ 2 + 2 * e * (δ₁ + r₀)) := by
        dsimp only [wTerm, vTerm, e, δ₁]; rw [hc0_eq]; ring
      rw [this]
      exact d5_add
        (d5_mul_l 4 (d5_add (d5_add (d5_add
          (d5_of_le (j := m + 1) (by omega) (d5_pow hδ1_v.1 3))
          (d5_mul_l (3 * r₀) (d5_of_le (j := m + 1) (by omega) (d5_pow hδ1_v.1 2))))
          (d5_of_le (j := m + 1) (by omega) (d5_mul he hδ1_v.1)))
          (d5_of_le (j := m + 1) (by omega) hc0.1)))
        (d5_add (d5_add
          (d5_mul_l 6 (d5_of_le (j := m + 1) (by omega) (d5_pow hδ1_v.1 3)))
          (d5_mul_l (18 * r₀) (d5_of_le (j := m + 1) (by omega) (d5_pow hδ1_v.1 2))))
          (d5_mul_r (d5_mul_l 2 (d5_of_le (j := m + 1) (by omega) he)) (δ₁ + r₀)))
    have : -7 * (wTerm (xi 1) + ((Finset.Icc 1 h).erase 1).sum (fun k => wTerm (xi k))) -
        (-84 * r₀ ^ 2 * δ₁) =
        -7 * (wTerm (xi 1) - 12 * r₀ ^ 2 * δ₁) +
        -7 * ((Finset.Icc 1 h).erase 1).sum (fun k => wTerm (xi k)) := by ring
    rw [this]; exact d5_add (d5_mul_l (-7) h1_lead) (d5_mul_l (-7) hrest)
  -- Leading term of `4 * Ai^3 + 27 * Bi^2 ≡ -9072 * r₀^5 * δ₁ (mod 5^(m+1))`!
  have hdisc_lead : D5 (m + 1) ((4 * Ai ^ 3 + 27 * Bi ^ 2) - (-9072 * r₀ ^ 5 * δ₁)) := by
    have hB_r : D5 (m + 1) (B - 2 * r₀ ^ 3) := by
      have : B - 2 * r₀ ^ 3 = c₀ - r₀ * e := by dsimp only [e]; rw [hc0_eq]; ring
      rw [this]; exact d5_sub (d5_of_le (j := m + 1) (by omega) hc0.1)
        (d5_mul_l r₀ (d5_of_le (j := m + 1) (by omega) he))
    have hfac : (4 * Ai ^ 3 + 27 * Bi ^ 2) - (-9072 * r₀ ^ 5 * δ₁) =
        (4 * A ^ 3 + 27 * B ^ 2) +
        (12 * A ^ 2 + 12 * A * dA + 4 * dA ^ 2) * dA +
        27 * dB ^ 2 +
        54 * (B - 2 * r₀ ^ 3) * dB +
        108 * r₀ ^ 3 * (dB - (-84 * r₀ ^ 2 * δ₁)) := by
      dsimp only [Ai, Bi]; ring
    rw [hfac]
    exact d5_add (d5_add (d5_add (d5_add
      (d5_of_le (j := m + 1) (by omega) hdisc.1)
      (d5_mul_l (12 * A ^ 2 + 12 * A * dA + 4 * dA ^ 2) hdA_d))
      (d5_mul_l 27 (d5_of_le (j := m + 1) (by omega) (d5_pow hdB_d 2))))
      (d5_mul_r (d5_mul_l 54 hB_r) dB))
      (d5_mul_l (108 * r₀ ^ 3) hdB_lead)
  have hlead_v : V5Eq m (-9072 * r₀ ^ 5 * δ₁) := by
    have hc : V5Eq 0 (-9072 : ℤ) := ⟨by simp [D5], by norm_num [D5]⟩
    have hr5 : V5Eq 0 (r₀ ^ 5) := by
      have h0 := v5Eq_zero_of_not_d5 hr0
      convert v5Eq_mul (v5Eq_mul (v5Eq_mul (v5Eq_mul h0 h0) h0) h0) h0 using 1; ring
    simpa using v5Eq_mul (v5Eq_mul hc hr5) hδ1_v
  have hdisc'_v : V5Eq m (4 * Ai ^ 3 + 27 * Bi ^ 2) := by
    have : 4 * Ai ^ 3 + 27 * Bi ^ 2 =
        (-9072 * r₀ ^ 5 * δ₁) + ((4 * Ai ^ 3 + 27 * Bi ^ 2) - (-9072 * r₀ ^ 5 * δ₁)) := by ring
    rw [this]; exact v5Eq_add_left (by omega) hlead_v hdisc_lead
  exact ⟨m, Ai, Bi, hm1', hnpm, hAi_eq, hBi_eq, hAi_ne, hdisc'_v⟩

/-- Exported contract for `VeluBridge.velu_strip_to_16`. -/
theorem velu_v5_j_step (A B : ℚ) (hΔ : shortDisc A B ≠ 0)
    (p : ℕ) (hp : p.Prime) (hp17 : 17 ≤ p)
    (P : (VeluStrip.shortCurve A B).toAffine.Point) (hord : addOrderOf P = p) :
    let G := VeluKernel.ofCyclic P p (hp.odd_of_ne_two (by omega))
      (by rw [← hord]; exact addOrderOf_nsmul_eq_zero P)
    let A' := veluA A G.pos
    let B' := veluB A B G.pos
    padicValRat 5 (1728 * (4 * A ^ 3) / (4 * A ^ 3 + 27 * B ^ 2)) < 0 ∧
    padicValRat 5 (1728 * (4 * A' ^ 3) / (4 * A' ^ 3 + 27 * B' ^ 2)) < 0 ∧
    (p : ℤ) * padicValRat 5 (1728 * (4 * A' ^ 3) / (4 * A' ^ 3 + 27 * B' ^ 2)) =
      padicValRat 5 (1728 * (4 * A ^ 3) / (4 * A ^ 3 + 27 * B ^ 2)) := by
  obtain ⟨c, A₀, B₀, hc, hA0, hB0, hmin⟩ := exists_five_minimal_int A B hΔ
  let sc := scalePt (A := A) (B := B) hc
  have hsc_inj := scalePt_injective (A := A) (B := B) hc
  have hEqCurve : VeluStrip.shortCurve (c ^ 4 * A) (c ^ 6 * B) = VeluStrip.shortCurve (A₀ : ℚ) (B₀ : ℚ) := by
    rw [hA0, hB0]
  have hAff : (VeluStrip.shortCurve (c ^ 4 * A) (c ^ 6 * B)).toAffine =
      (VeluStrip.shortCurve (A₀ : ℚ) (B₀ : ℚ)).toAffine := congrArg WeierstrassCurve.toAffine hEqCurve
  let ptEquiv : ∀ {W₁ W₂ : WeierstrassCurve.Affine ℚ}, W₁ = W₂ → (W₁.Point ≃+ W₂.Point) :=
    fun h => by cases h; exact AddEquiv.refl _
  let e := ptEquiv hAff
  let P₀ : (VeluStrip.shortCurve (A₀ : ℚ) (B₀ : ℚ)).toAffine.Point := e (sc P)
  have hord0 : addOrderOf P₀ = p := by
    calc addOrderOf P₀ = addOrderOf (sc P) := addOrderOf_injective e.toAddMonoidHom e.injective (sc P)
      _ = addOrderOf P := addOrderOf_injective sc hsc_inj P
      _ = p := hord
  have hdisc0_ne : 4 * A₀ ^ 3 + 27 * B₀ ^ 2 ≠ 0 := by
    have hΔ0 := (shortDisc_scale hc).mpr hΔ
    rw [hA0, hB0] at hΔ0
    intro h0; apply hΔ0; unfold shortDisc; exact_mod_cast (by simp [h0] : (-16 : ℤ) * (4 * A₀ ^ 3 + 27 * B₀ ^ 2) = 0)
  have hdisc0_d1 : D5 1 (4 * A₀ ^ 3 + 27 * B₀ ^ 2) := by
    by_contra hgood; exact good_at_5_impossible hp hp17 hgood P₀ hord0
  have hA0_ne : ¬ D5 1 A₀ := by
    intro hA5
    have hB5 : D5 1 B₀ := d5_one_of_sq (by
      have h4A3 : D5 1 (4 * A₀ ^ 3) := d5_mul_l 4 (d5_of_le (j := 1) (by omega) (d5_pow hA5 3))
      have h27 : D5 1 (27 * B₀ ^ 2) := by
        simpa using d5_sub hdisc0_d1 h4A3
      exact d5_cancel_left (⟨d5_zero_exp 27, by norm_num [D5]⟩ : V5Eq 0 27) (by simpa using h27))
    exact additive_at_5_impossible hp hp17 hA5 hB5 hmin P₀ hord0
  have hB0_ne : ¬ D5 1 B₀ := by
    intro hB5
    have hA5 : D5 1 A₀ := d5_one_of_sq (by
      have h27B2 : D5 1 (27 * B₀ ^ 2) := d5_mul_l 27 (d5_of_le (j := 1) (by omega) (d5_pow hB5 2))
      have h4A3 : D5 1 (4 * A₀ ^ 3) := by
        simpa using d5_sub hdisc0_d1 h27B2
      have h3 : D5 1 (A₀ ^ 3) := d5_cancel_left (⟨d5_zero_exp 4, by norm_num [D5]⟩ : V5Eq 0 4) (by simpa using h4A3)
      have hA1 : D5 1 A₀ := by
        simpa [D5] using (show Prime (5 : ℤ) by norm_num).dvd_of_dvd_pow (by simpa [D5] using h3)
      exact d5_of_le (j := 1) (by omega) (d5_pow hA1 2))
    exact hA0_ne hA5
  obtain ⟨n, hn_v⟩ := v5Eq_of_ne_zero hdisc0_ne
  have hn1 : 1 ≤ n := by
    by_contra h0; have : n = 0 := by omega
    subst this; exact hn_v.2 hdisc0_d1
  obtain ⟨m, Ai, Bi, hm1, hnpm, hAi_eq, hBi_eq, hAi_ne, hdisc'_v⟩ :=
    mult_velu_int_step hp (by omega) hA0_ne hB0_ne hn1 hn_v (Or.inl hp17) P₀ hord0
  -- Match scaled `VeluKernel` with `G₀` via `velu_scale_eq`!
  let G := VeluKernel.ofCyclic P p (hp.odd_of_ne_two (by omega)) (by rw [← hord]; exact addOrderOf_nsmul_eq_zero P)
  let G₀ := VeluKernel.ofCyclic P₀ p (hp.odd_of_ne_two (by omega)) (by rw [← hord0]; exact addOrderOf_nsmul_eq_zero P₀)
  have hscale_AB : (Ai : ℚ) = c ^ 4 * veluA A G.pos ∧ (Bi : ℚ) = c ^ 6 * veluB A B G.pos := by
    rw [← hAi_eq, ← hBi_eq]
    have hxs : ∀ (G' : VeluKernel (c ^ 4 * A) (c ^ 6 * B)),
        G'.pos.image Prod.fst = G₀.pos.image Prod.fst →
        G'.pos.image Prod.fst = (G.pos.image Prod.fst).image (fun x => c ^ 2 * x) →
        veluA (A₀ : ℚ) G₀.pos = c ^ 4 * veluA A G.pos ∧
        veluB (A₀ : ℚ) (B₀ : ℚ) G₀.pos = c ^ 6 * veluB A B G.pos := by
      intro G' h1 h2
      have := velu_scale_eq hc G G' h2
      rw [veluA_eq_sum_xs G₀, veluB_eq_sum_xs G₀, ← h1, ← hA0, ← hB0,
        ← veluA_eq_sum_xs G', ← veluB_eq_sum_xs G']
      exact this
    let G' := VeluKernel.ofCyclic (sc P) p (hp.odd_of_ne_two (by omega))
      (by rw [← map_nsmul, ← hord, addOrderOf_nsmul_eq_zero P, map_zero])
    have hmem_xs : ∀ {a b : ℚ} (K : VeluKernel a b) (x y : ℚ)
        (hr : (VeluStrip.shortCurve a b).toAffine.Nonsingular x y),
        WeierstrassCurve.Affine.Point.some x y hr ∈ K.grp →
        x ∈ K.pos.image Prod.fst := by
      intro a b K x y hr hm
      rcases K.grp_cover _ hm with h0 | ⟨R, hR, _, hpos | hneg⟩
      · exact absurd h0 (WeierstrassCurve.Affine.Point.some_ne_zero _)
      · rw [WeierstrassCurve.Affine.Point.some.injEq] at hpos
        exact Finset.mem_image.mpr ⟨R, hR, hpos.1.symm⟩
      · have hneg' : (WeierstrassCurve.Affine.Point.some x y hr :
            (VeluStrip.shortCurve a b).toAffine.Point) =
            .some R.1 ((VeluStrip.shortCurve a b).toAffine.negY R.1 R.2)
              (((VeluStrip.shortCurve a b).toAffine.nonsingular_neg R.1 R.2).mpr
                (K.pos_ns R hR)) := by
          rw [← WeierstrassCurve.Affine.Point.neg_some]; exact hneg
        exact Finset.mem_image.mpr ⟨R, hR, ((WeierstrassCurve.Affine.Point.some.injEq ..).mp hneg').1.symm⟩
    have heq_some : ∀ {W₁ W₂ : WeierstrassCurve.Affine ℚ} (h : W₁ = W₂)
        (x y : ℚ) (hr : W₁.Nonsingular x y),
        ptEquiv h (.some x y hr) = .some x y (h ▸ hr) := by
      intro W₁ W₂ h x y hr; cases h; rfl
    refine hxs G' ?_ ?_
    · -- `G'.pos.image Prod.fst = G₀.pos.image Prod.fst`
      ext q; constructor
      · intro hq
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨t, ht⟩ := G'.pos_mem_grp Q hQ
        have hm : e (.some Q.1 Q.2 (G'.pos_ns Q hQ)) ∈ G₀.grp :=
          ⟨t, by change t • e (sc P) = _; rw [← map_zsmul]; exact congrArg e ht⟩
        rw [heq_some hAff Q.1 Q.2 (G'.pos_ns Q hQ)] at hm
        exact hmem_xs G₀ Q.1 Q.2 _ hm
      · intro hq
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨t, ht⟩ := G₀.pos_mem_grp Q hQ
        have hm : e.symm (.some Q.1 Q.2 (G₀.pos_ns Q hQ)) ∈ G'.grp :=
          ⟨t, by
            change t • sc P = _
            have h1 : t • P₀ = .some Q.1 Q.2 (G₀.pos_ns Q hQ) := ht
            rw [← e.symm_apply_apply (sc P), ← map_zsmul]
            exact congrArg e.symm h1⟩
        have hsymm : e.symm (.some Q.1 Q.2 (G₀.pos_ns Q hQ)) =
            .some Q.1 Q.2 (hAff.symm ▸ G₀.pos_ns Q hQ) :=
          e.symm_apply_eq.mpr (by rw [heq_some hAff Q.1 Q.2 (hAff.symm ▸ G₀.pos_ns Q hQ)])
        rw [hsymm] at hm
        exact hmem_xs G' Q.1 Q.2 _ hm
    · -- `G'.pos.image Prod.fst = (G.pos.image Prod.fst).image (fun x => c^2 * x)`
      ext q; constructor
      · intro hq
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨t, ht⟩ := G'.pos_mem_grp Q hQ
        have hm : sc (t • P) = .some Q.1 Q.2 (G'.pos_ns Q hQ) := by rw [map_zsmul]; exact ht
        cases hR : t • P with
        | zero =>
          have h0 : sc .zero = 0 := map_zero sc
          rw [hR, h0] at hm
          exact absurd hm.symm (WeierstrassCurve.Affine.Point.some_ne_zero _)
        | some rx ry hr =>
          rw [hR] at hm
          simp only [sc, scalePt, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            WeierstrassCurve.Affine.Point.some.injEq] at hm
          exact Finset.mem_image.mpr ⟨rx, hmem_xs G rx ry hr ⟨t, hR⟩, hm.1⟩
      · intro hq
        obtain ⟨rx, hrx, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hrx
        obtain ⟨t, ht⟩ := G.pos_mem_grp R hR
        have hm : sc (.some R.1 R.2 (G.pos_ns R hR)) ∈ G'.grp :=
          ⟨t, by change t • sc P = _; rw [← map_zsmul]; exact congrArg sc ht⟩
        exact hmem_xs G' (c ^ 2 * R.1) (c ^ 3 * R.2) _ hm
  -- Compute `padicValRat 5` of `shortJ(E)` and `shortJ(E')`!
  have hΔ0_ne : shortDisc (A₀ : ℚ) (B₀ : ℚ) ≠ 0 := by
    rw [← hA0, ← hB0]; exact (shortDisc_scale hc).mpr hΔ
  have hΔ'_ne : shortDisc (veluA A G.pos) (veluB A B G.pos) ≠ 0 := by
    have hΔi_ne : shortDisc (Ai : ℚ) (Bi : ℚ) ≠ 0 := by
      intro h0; apply hdisc'_v.2
      have : (4 * Ai ^ 3 + 27 * Bi ^ 2 : ℤ) = 0 := by
        have hq : (-16 : ℚ) * ((4 * Ai ^ 3 + 27 * Bi ^ 2 : ℤ) : ℚ) = 0 := by
          push_cast; simpa [shortDisc] using h0
        exact_mod_cast (mul_eq_zero.mp hq).resolve_left (by norm_num)
      rw [this]; exact d5_zero _
    exact (shortDisc_scale hc).mp (by rwa [← hscale_AB.1, ← hscale_AB.2])
  have hΔi_ne : shortDisc (Ai : ℚ) (Bi : ℚ) ≠ 0 := by
    rw [hscale_AB.1, hscale_AB.2]; exact (shortDisc_scale hc).mpr hΔ'_ne
  have hj_eq : 1728 * (4 * A ^ 3) / (4 * A ^ 3 + 27 * B ^ 2) =
      1728 * (4 * (A₀ : ℚ) ^ 3) / (4 * (A₀ : ℚ) ^ 3 + 27 * (B₀ : ℚ) ^ 2) := by
    have hd_ne : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := fun h0 => hΔ (by unfold shortDisc; simp [h0])
    have hd0_ne : 4 * (A₀ : ℚ) ^ 3 + 27 * (B₀ : ℚ) ^ 2 ≠ 0 := fun h0 => hΔ0_ne (by unfold shortDisc; simp [h0])
    rw [← hA0, ← hB0]
    field_simp [hc, hd_ne, hd0_ne]
  have hj'_eq : 1728 * (4 * veluA A G.pos ^ 3) / (4 * veluA A G.pos ^ 3 + 27 * veluB A B G.pos ^ 2) =
      1728 * (4 * (Ai : ℚ) ^ 3) / (4 * (Ai : ℚ) ^ 3 + 27 * (Bi : ℚ) ^ 2) := by
    have hd'_ne : 4 * veluA A G.pos ^ 3 + 27 * veluB A B G.pos ^ 2 ≠ 0 :=
      fun h0 => hΔ'_ne (by unfold shortDisc; simp [h0])
    have hdi_ne : 4 * (Ai : ℚ) ^ 3 + 27 * (Bi : ℚ) ^ 2 ≠ 0 :=
      fun h0 => hΔi_ne (by unfold shortDisc; simp [h0])
    rw [hscale_AB.1, hscale_AB.2]
    field_simp [hc, hd'_ne, hdi_ne]
  have hv_j_calc : ∀ (X Y : ℤ) (k : ℕ), ¬ D5 1 X → V5Eq k (4 * X ^ 3 + 27 * Y ^ 2) →
      padicValRat 5 (1728 * (4 * (X : ℚ) ^ 3) / (4 * (X : ℚ) ^ 3 + 27 * (Y : ℚ) ^ 2)) = -(k : ℤ) := by
    intro X Y k hX hd
    have hnum_v : V5Eq 0 (1728 * (4 * X ^ 3)) := by
      have hc1 : V5Eq 0 (1728 : ℤ) := ⟨d5_zero_exp 1728, by norm_num [D5]⟩
      have hc4 : V5Eq 0 (4 : ℤ) := ⟨d5_zero_exp 4, by norm_num [D5]⟩
      have hX0 := v5Eq_zero_of_not_d5 hX
      have hX3 : V5Eq 0 (X ^ 3) := by convert v5Eq_mul (v5Eq_mul hX0 hX0) hX0 using 1; ring
      simpa using v5Eq_mul hc1 (v5Eq_mul hc4 hX3)
    have hnum_ne : ((1728 * (4 * X ^ 3) : ℤ) : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (fun h0 => hnum_v.2 (by rw [h0]; exact d5_zero _))
    have hden_ne : ((4 * X ^ 3 + 27 * Y ^ 2 : ℤ) : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (fun h0 => hd.2 (by rw [h0]; exact d5_zero _))
    rw [show 1728 * (4 * (X : ℚ) ^ 3) = ((1728 * (4 * X ^ 3) : ℤ) : ℚ) by push_cast; ring,
      show 4 * (X : ℚ) ^ 3 + 27 * (Y : ℚ) ^ 2 = ((4 * X ^ 3 + 27 * Y ^ 2 : ℤ) : ℚ) by push_cast; ring,
      padicValRat.div hnum_ne hden_ne,
      padicValRat_five_int_eq hnum_v, padicValRat_five_int_eq hd]
    omega
  dsimp only
  rw [hj_eq, hj'_eq, hv_j_calc A₀ B₀ n hA0_ne hn_v, hv_j_calc Ai Bi m hAi_ne hdisc'_v, hnpm]
  push_cast; exact ⟨by omega, by omega, by ring⟩

/-- Odd-prime `p ≥ 3` Vélu `5`-adic descent on a split multiplicative curve at `5`! -/
theorem velu_v5_j_step_split {A₀ B₀ : ℤ} {n : ℕ}
    (hA0_ne : ¬ D5 1 A₀) (hB0_ne : ¬ D5 1 B₀) (hn1 : 1 ≤ n)
    (hn_v : V5Eq n (4 * A₀ ^ 3 + 27 * B₀ ^ 2))
    (hsplit : ∃ r₀ : ℤ, ¬ D5 1 r₀ ∧ D5 1 (3 * r₀ ^ 2 + A₀) ∧ D5 1 (r₀ ^ 3 + A₀ * r₀ + B₀) ∧
      ∃ α : ZMod 5, α ^ 2 = ((3 * r₀ : ℤ) : ZMod 5))
    {A B c : ℚ} (hc : c ≠ 0) (hΔ : shortDisc A B ≠ 0)
    (hA0 : c ^ 4 * A = (A₀ : ℚ)) (hB0 : c ^ 6 * B = (B₀ : ℚ))
    (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (P : (VeluStrip.shortCurve A B).toAffine.Point) (hord : addOrderOf P = p) :
    let G := VeluKernel.ofCyclic P p (hp.odd_of_ne_two (by omega))
      (by rw [← hord]; exact addOrderOf_nsmul_eq_zero P)
    let A' := veluA A G.pos
    let B' := veluB A B G.pos
    padicValRat 5 (1728 * (4 * A ^ 3) / (4 * A ^ 3 + 27 * B ^ 2)) < 0 ∧
    padicValRat 5 (1728 * (4 * A' ^ 3) / (4 * A' ^ 3 + 27 * B' ^ 2)) < 0 ∧
    (p : ℤ) * padicValRat 5 (1728 * (4 * A' ^ 3) / (4 * A' ^ 3 + 27 * B' ^ 2)) =
      padicValRat 5 (1728 * (4 * A ^ 3) / (4 * A ^ 3 + 27 * B ^ 2)) := by
  let sc := scalePt (A := A) (B := B) hc
  have hsc_inj := scalePt_injective (A := A) (B := B) hc
  have hEqCurve : VeluStrip.shortCurve (c ^ 4 * A) (c ^ 6 * B) = VeluStrip.shortCurve (A₀ : ℚ) (B₀ : ℚ) := by
    rw [hA0, hB0]
  have hAff : (VeluStrip.shortCurve (c ^ 4 * A) (c ^ 6 * B)).toAffine =
      (VeluStrip.shortCurve (A₀ : ℚ) (B₀ : ℚ)).toAffine := congrArg WeierstrassCurve.toAffine hEqCurve
  let ptEquiv : ∀ {W₁ W₂ : WeierstrassCurve.Affine ℚ}, W₁ = W₂ → (W₁.Point ≃+ W₂.Point) :=
    fun h => by cases h; exact AddEquiv.refl _
  let e := ptEquiv hAff
  let P₀ : (VeluStrip.shortCurve (A₀ : ℚ) (B₀ : ℚ)).toAffine.Point := e (sc P)
  have hord0 : addOrderOf P₀ = p := by
    calc addOrderOf P₀ = addOrderOf (sc P) := addOrderOf_injective e.toAddMonoidHom e.injective (sc P)
      _ = addOrderOf P := addOrderOf_injective sc hsc_inj P
      _ = p := hord
  obtain ⟨m, Ai, Bi, hm1, hnpm, hAi_eq, hBi_eq, hAi_ne, hdisc'_v⟩ :=
    mult_velu_int_step hp hp3 hA0_ne hB0_ne hn1 hn_v (Or.inr hsplit) P₀ hord0
  let G := VeluKernel.ofCyclic P p (hp.odd_of_ne_two (by omega)) (by rw [← hord]; exact addOrderOf_nsmul_eq_zero P)
  let G₀ := VeluKernel.ofCyclic P₀ p (hp.odd_of_ne_two (by omega)) (by rw [← hord0]; exact addOrderOf_nsmul_eq_zero P₀)
  have hscale_AB : (Ai : ℚ) = c ^ 4 * veluA A G.pos ∧ (Bi : ℚ) = c ^ 6 * veluB A B G.pos := by
    rw [← hAi_eq, ← hBi_eq]
    have hxs : ∀ (G' : VeluKernel (c ^ 4 * A) (c ^ 6 * B)),
        G'.pos.image Prod.fst = G₀.pos.image Prod.fst →
        G'.pos.image Prod.fst = (G.pos.image Prod.fst).image (fun x => c ^ 2 * x) →
        veluA (A₀ : ℚ) G₀.pos = c ^ 4 * veluA A G.pos ∧
        veluB (A₀ : ℚ) (B₀ : ℚ) G₀.pos = c ^ 6 * veluB A B G.pos := by
      intro G' h1 h2
      have := velu_scale_eq hc G G' h2
      rw [veluA_eq_sum_xs G₀, veluB_eq_sum_xs G₀, ← h1, ← hA0, ← hB0,
        ← veluA_eq_sum_xs G', ← veluB_eq_sum_xs G']
      exact this
    let G' := VeluKernel.ofCyclic (sc P) p (hp.odd_of_ne_two (by omega))
      (by rw [← map_nsmul, ← hord, addOrderOf_nsmul_eq_zero P, map_zero])
    have hmem_xs : ∀ {a b : ℚ} (K : VeluKernel a b) (x y : ℚ)
        (hr : (VeluStrip.shortCurve a b).toAffine.Nonsingular x y),
        WeierstrassCurve.Affine.Point.some x y hr ∈ K.grp →
        x ∈ K.pos.image Prod.fst := by
      intro a b K x y hr hm
      rcases K.grp_cover _ hm with h0 | ⟨R, hR, _, hpos | hneg⟩
      · exact absurd h0 (WeierstrassCurve.Affine.Point.some_ne_zero _)
      · rw [WeierstrassCurve.Affine.Point.some.injEq] at hpos
        exact Finset.mem_image.mpr ⟨R, hR, hpos.1.symm⟩
      · have hneg' : (WeierstrassCurve.Affine.Point.some x y hr :
            (VeluStrip.shortCurve a b).toAffine.Point) =
            .some R.1 ((VeluStrip.shortCurve a b).toAffine.negY R.1 R.2)
              (((VeluStrip.shortCurve a b).toAffine.nonsingular_neg R.1 R.2).mpr
                (K.pos_ns R hR)) := by
          rw [← WeierstrassCurve.Affine.Point.neg_some]; exact hneg
        exact Finset.mem_image.mpr ⟨R, hR, ((WeierstrassCurve.Affine.Point.some.injEq ..).mp hneg').1.symm⟩
    have heq_some : ∀ {W₁ W₂ : WeierstrassCurve.Affine ℚ} (h : W₁ = W₂)
        (x y : ℚ) (hr : W₁.Nonsingular x y),
        ptEquiv h (.some x y hr) = .some x y (h ▸ hr) := by
      intro W₁ W₂ h x y hr; cases h; rfl
    refine hxs G' ?_ ?_
    · ext q; constructor
      · intro hq
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨t, ht⟩ := G'.pos_mem_grp Q hQ
        have hm : e (.some Q.1 Q.2 (G'.pos_ns Q hQ)) ∈ G₀.grp :=
          ⟨t, by change t • e (sc P) = _; rw [← map_zsmul]; exact congrArg e ht⟩
        rw [heq_some hAff Q.1 Q.2 (G'.pos_ns Q hQ)] at hm
        exact hmem_xs G₀ Q.1 Q.2 _ hm
      · intro hq
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨t, ht⟩ := G₀.pos_mem_grp Q hQ
        have hm : e.symm (.some Q.1 Q.2 (G₀.pos_ns Q hQ)) ∈ G'.grp :=
          ⟨t, by
            change t • sc P = _
            rw [← e.symm_apply_apply (sc P), ← map_zsmul]
            exact congrArg e.symm ht⟩
        have hsymm : e.symm (.some Q.1 Q.2 (G₀.pos_ns Q hQ)) =
            .some Q.1 Q.2 (hAff.symm ▸ G₀.pos_ns Q hQ) :=
          e.symm_apply_eq.mpr (by rw [heq_some hAff Q.1 Q.2 (hAff.symm ▸ G₀.pos_ns Q hQ)])
        rw [hsymm] at hm
        exact hmem_xs G' Q.1 Q.2 _ hm
    · ext q; constructor
      · intro hq
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨t, ht⟩ := G'.pos_mem_grp Q hQ
        have hm : sc (t • P) = .some Q.1 Q.2 (G'.pos_ns Q hQ) := by rw [map_zsmul]; exact ht
        cases hR : t • P with
        | zero =>
          have h0 : sc .zero = 0 := map_zero sc
          rw [hR, h0] at hm
          exact absurd hm.symm (WeierstrassCurve.Affine.Point.some_ne_zero _)
        | some rx ry hr =>
          rw [hR] at hm
          simp only [sc, scalePt, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            WeierstrassCurve.Affine.Point.some.injEq] at hm
          exact Finset.mem_image.mpr ⟨rx, hmem_xs G rx ry hr ⟨t, hR⟩, hm.1⟩
      · intro hq
        obtain ⟨rx, hrx, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hrx
        obtain ⟨t, ht⟩ := G.pos_mem_grp R hR
        have hm : sc (.some R.1 R.2 (G.pos_ns R hR)) ∈ G'.grp :=
          ⟨t, by change t • sc P = _; rw [← map_zsmul]; exact congrArg sc ht⟩
        exact hmem_xs G' (c ^ 2 * R.1) (c ^ 3 * R.2) _ hm
  have hΔ0_ne : shortDisc (A₀ : ℚ) (B₀ : ℚ) ≠ 0 := by
    rw [← hA0, ← hB0]; exact (shortDisc_scale hc).mpr hΔ
  have hΔ'_ne : shortDisc (veluA A G.pos) (veluB A B G.pos) ≠ 0 := by
    have hΔi_ne : shortDisc (Ai : ℚ) (Bi : ℚ) ≠ 0 := by
      intro h0; apply hdisc'_v.2
      have : (4 * Ai ^ 3 + 27 * Bi ^ 2 : ℤ) = 0 := by
        have hq : (-16 : ℚ) * ((4 * Ai ^ 3 + 27 * Bi ^ 2 : ℤ) : ℚ) = 0 := by
          push_cast; simpa [shortDisc] using h0
        exact_mod_cast (mul_eq_zero.mp hq).resolve_left (by norm_num)
      rw [this]; exact d5_zero _
    exact (shortDisc_scale hc).mp (by rwa [← hscale_AB.1, ← hscale_AB.2])
  have hΔi_ne : shortDisc (Ai : ℚ) (Bi : ℚ) ≠ 0 := by
    rw [hscale_AB.1, hscale_AB.2]; exact (shortDisc_scale hc).mpr hΔ'_ne
  have hj_eq : 1728 * (4 * A ^ 3) / (4 * A ^ 3 + 27 * B ^ 2) =
      1728 * (4 * (A₀ : ℚ) ^ 3) / (4 * (A₀ : ℚ) ^ 3 + 27 * (B₀ : ℚ) ^ 2) := by
    have hd_ne : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := fun h0 => hΔ (by unfold shortDisc; simp [h0])
    have hd0_ne : 4 * (A₀ : ℚ) ^ 3 + 27 * (B₀ : ℚ) ^ 2 ≠ 0 := fun h0 => hΔ0_ne (by unfold shortDisc; simp [h0])
    rw [← hA0, ← hB0]; field_simp [hc, hd_ne, hd0_ne]
  have hj'_eq : 1728 * (4 * veluA A G.pos ^ 3) / (4 * veluA A G.pos ^ 3 + 27 * veluB A B G.pos ^ 2) =
      1728 * (4 * (Ai : ℚ) ^ 3) / (4 * (Ai : ℚ) ^ 3 + 27 * (Bi : ℚ) ^ 2) := by
    have hd'_ne : 4 * veluA A G.pos ^ 3 + 27 * veluB A B G.pos ^ 2 ≠ 0 :=
      fun h0 => hΔ'_ne (by unfold shortDisc; simp [h0])
    have hdi_ne : 4 * (Ai : ℚ) ^ 3 + 27 * (Bi : ℚ) ^ 2 ≠ 0 :=
      fun h0 => hΔi_ne (by unfold shortDisc; simp [h0])
    rw [hscale_AB.1, hscale_AB.2]; field_simp [hc, hd'_ne, hdi_ne]
  have hv_j_calc : ∀ (X Y : ℤ) (k : ℕ), ¬ D5 1 X → V5Eq k (4 * X ^ 3 + 27 * Y ^ 2) →
      padicValRat 5 (1728 * (4 * (X : ℚ) ^ 3) / (4 * (X : ℚ) ^ 3 + 27 * (Y : ℚ) ^ 2)) = -(k : ℤ) := by
    intro X Y k hX hd
    have hnum_v : V5Eq 0 (1728 * (4 * X ^ 3)) := by
      have hc1 : V5Eq 0 (1728 : ℤ) := ⟨d5_zero_exp 1728, by norm_num [D5]⟩
      have hc4 : V5Eq 0 (4 : ℤ) := ⟨d5_zero_exp 4, by norm_num [D5]⟩
      have hX0 := v5Eq_zero_of_not_d5 hX
      have hX3 : V5Eq 0 (X ^ 3) := by convert v5Eq_mul (v5Eq_mul hX0 hX0) hX0 using 1; ring
      simpa using v5Eq_mul hc1 (v5Eq_mul hc4 hX3)
    have hnum_ne : ((1728 * (4 * X ^ 3) : ℤ) : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (fun h0 => hnum_v.2 (by rw [h0]; exact d5_zero _))
    have hden_ne : ((4 * X ^ 3 + 27 * Y ^ 2 : ℤ) : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (fun h0 => hd.2 (by rw [h0]; exact d5_zero _))
    rw [show 1728 * (4 * (X : ℚ) ^ 3) = ((1728 * (4 * X ^ 3) : ℤ) : ℚ) by push_cast; ring,
      show 4 * (X : ℚ) ^ 3 + 27 * (Y : ℚ) ^ 2 = ((4 * X ^ 3 + 27 * Y ^ 2 : ℤ) : ℚ) by push_cast; ring,
      padicValRat.div hnum_ne hden_ne,
      padicValRat_five_int_eq hnum_v, padicValRat_five_int_eq hd]
    omega
  dsimp only
  rw [hj_eq, hj'_eq, hv_j_calc A₀ B₀ n hA0_ne hn_v, hv_j_calc Ai Bi m hAi_ne hdisc'_v, hnpm]
  push_cast; exact ⟨by omega, by omega, by ring⟩

end CoreHilbert
