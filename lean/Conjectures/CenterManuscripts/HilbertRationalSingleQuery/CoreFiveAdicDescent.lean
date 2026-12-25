import Mathlib
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.VeluStrip
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.CoreFiveAdicAdditive

/-!
# CoreFiveAdicDescent

Elementary `5`-adic valuation descent for odd-order Vélu isogenies:
For ANY elliptic curve `E : y^2 = x^3 + A * x + B` over `ℚ` with a rational
point `P` of prime order `p ≥ 17`, letting `E' = E / ⟨P⟩` via `VeluStrip`:
1. `v_5(j(E)) < 0` (good and additive reduction at `5` excluded by `CoreFiveAdicAdditive`),
2. `v_5(j(E')) < 0`,
3. `(p : ℤ) * v_5(j(E')) = v_5(j(E))`.

Pure `ℤ` divisibility (`D5`, `V5Eq`); zero Tate curves, Néron models, Faltings, or Mazur `p ≥ 17`.
-/

namespace CoreHilbert

open Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz
open VeluStrip

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

section KernelExt

lemma veluKernel_pos_fst_eq {A B : ℚ} (G₁ G₂ : VeluKernel A B) (h : G₁.grp = G₂.grp) :
    G₁.pos.image Prod.fst = G₂.pos.image Prod.fst := by
  have sub : ∀ (H₁ H₂ : VeluKernel A B), H₁.grp = H₂.grp →
      H₁.pos.image Prod.fst ⊆ H₂.pos.image Prod.fst := by
    intro H₁ H₂ heq x hx
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hx
    have hm : WeierstrassCurve.Affine.Point.some Q.1 Q.2 (H₁.pos_ns Q hQ) ∈ H₂.grp :=
      heq ▸ H₁.pos_mem_grp Q hQ
    rcases H₂.grp_cover _ hm with h0 | ⟨R, hR, _, hpos | hneg⟩
    · exact absurd h0 (WeierstrassCurve.Affine.Point.some_ne_zero _)
    · simp only [WeierstrassCurve.Affine.Point.some.injEq] at hpos
      exact Finset.mem_image.mpr ⟨R, hR, hpos.1.symm⟩
    · simp only [WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.some.injEq] at hneg
      exact Finset.mem_image.mpr ⟨R, hR, hneg.1.symm⟩
  exact Finset.Subset.antisymm (sub G₁ G₂ h) (sub G₂ G₁ h.symm)

lemma veluA_eq_sum_xs {A B : ℚ} (G : VeluKernel A B) :
    veluA A G.pos = A - 5 * (G.pos.image Prod.fst).sum (fun x => 2 * veluGx A x) := by
  unfold veluA
  rw [Finset.sum_image (fun Q₁ h₁ Q₂ h₂ hx => G.pos_x_inj Q₁ h₁ Q₂ h₂ hx)]
  rfl

lemma veluB_eq_sum_xs {A B : ℚ} (G : VeluKernel A B) :
    veluB A B G.pos = B - 7 * (G.pos.image Prod.fst).sum
      (fun x => 4 * (x ^ 3 + A * x + B) + x * (2 * veluGx A x)) := by
  unfold veluB
  rw [Finset.sum_image (fun Q₁ h₁ Q₂ h₂ hx => G.pos_x_inj Q₁ h₁ Q₂ h₂ hx)]
  congr 2
  refine Finset.sum_congr rfl fun Q hQ => ?_
  rw [veluW, veluU_eq_cubic (G.pos_on hQ), veluV]

lemma veluA_eq_of_grp_eq {A B : ℚ} (G₁ G₂ : VeluKernel A B) (h : G₁.grp = G₂.grp) :
    veluA A G₁.pos = veluA A G₂.pos := by
  rw [veluA_eq_sum_xs G₁, veluA_eq_sum_xs G₂, veluKernel_pos_fst_eq G₁ G₂ h]

lemma veluB_eq_of_grp_eq {A B : ℚ} (G₁ G₂ : VeluKernel A B) (h : G₁.grp = G₂.grp) :
    veluB A B G₁.pos = veluB A B G₂.pos := by
  rw [veluB_eq_sum_xs G₁, veluB_eq_sum_xs G₂, veluKernel_pos_fst_eq G₁ G₂ h]

lemma shortCurve_j_eq (A B : ℚ) (hΔ : shortDisc A B ≠ 0)
    [(VeluStrip.shortCurve A B).IsElliptic] :
    (VeluStrip.shortCurve A B).j = 1728 * (4 * A ^ 3) / (4 * A ^ 3 + 27 * B ^ 2) := by
  have h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := fun h0 => hΔ (by rw [shortDisc, h0, mul_zero])
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
    WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    shortCurve_Δ, shortDisc]
  simp only [VeluStrip.shortCurve]
  field_simp [h]; ring

lemma shortCurve_j_scale {A B c : ℚ} (hc : c ≠ 0) (hΔ : shortDisc A B ≠ 0)
    [(VeluStrip.shortCurve A B).IsElliptic]
    [(VeluStrip.shortCurve (c ^ 4 * A) (c ^ 6 * B)).IsElliptic] :
    (VeluStrip.shortCurve (c ^ 4 * A) (c ^ 6 * B)).j = (VeluStrip.shortCurve A B).j := by
  have hΔ' : shortDisc (c ^ 4 * A) (c ^ 6 * B) ≠ 0 := by
    rw [show shortDisc (c ^ 4 * A) (c ^ 6 * B) = c ^ 12 * shortDisc A B by unfold shortDisc; ring]
    exact mul_ne_zero (pow_ne_zero 12 hc) hΔ
  rw [shortCurve_j_eq _ _ hΔ', shortCurve_j_eq _ _ hΔ]
  have hc12 : c ^ 12 ≠ 0 := pow_ne_zero 12 hc
  have h1 : 4 * (c ^ 4 * A) ^ 3 = c ^ 12 * (4 * A ^ 3) := by ring
  have h2 : 4 * (c ^ 4 * A) ^ 3 + 27 * (c ^ 6 * B) ^ 2 = c ^ 12 * (4 * A ^ 3 + 27 * B ^ 2) := by
    ring
  rw [h2, h1, show 1728 * (c ^ 12 * (4 * A ^ 3)) = c ^ 12 * (1728 * (4 * A ^ 3)) by ring,
    mul_div_mul_left _ _ hc12]

lemma shortDisc_scale {A B c : ℚ} (hc : c ≠ 0) :
    shortDisc (c ^ 4 * A) (c ^ 6 * B) ≠ 0 ↔ shortDisc A B ≠ 0 := by
  have heq : shortDisc (c ^ 4 * A) (c ^ 6 * B) = c ^ 12 * shortDisc A B := by
    unfold shortDisc; ring
  rw [heq]; exact ⟨fun h h0 => h (by simp [h0]), mul_ne_zero (pow_ne_zero 12 hc)⟩

lemma velu_scale_eq {A B c : ℚ} (hc : c ≠ 0) (G : VeluKernel A B)
    (G' : VeluKernel (c ^ 4 * A) (c ^ 6 * B))
    (hxs : G'.pos.image Prod.fst = (G.pos.image Prod.fst).image (fun x => c ^ 2 * x)) :
    veluA (c ^ 4 * A) G'.pos = c ^ 4 * veluA A G.pos ∧
    veluB (c ^ 4 * A) (c ^ 6 * B) G'.pos = c ^ 6 * veluB A B G.pos := by
  have hinj : Function.Injective (fun x : ℚ => c ^ 2 * x) :=
    mul_right_injective₀ (pow_ne_zero 2 hc)
  constructor
  · rw [veluA_eq_sum_xs G', veluA_eq_sum_xs G, hxs, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    have hsum : (G.pos.image Prod.fst).sum (fun x => 2 * veluGx (c ^ 4 * A) (c ^ 2 * x)) =
        c ^ 4 * (G.pos.image Prod.fst).sum (fun x => 2 * veluGx A x) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      simp only [veluGx]; ring
    rw [hsum]; ring
  · rw [veluB_eq_sum_xs G', veluB_eq_sum_xs G, hxs, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    have hsum : (G.pos.image Prod.fst).sum
          (fun x => 4 * ((c ^ 2 * x) ^ 3 + c ^ 4 * A * (c ^ 2 * x) + c ^ 6 * B) +
            c ^ 2 * x * (2 * veluGx (c ^ 4 * A) (c ^ 2 * x))) =
        c ^ 6 * (G.pos.image Prod.fst).sum
          (fun x => 4 * (x ^ 3 + A * x + B) + x * (2 * veluGx A x)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      simp only [veluGx]; ring
    rw [hsum]; ring

def scalePt {A B c : ℚ} (hc : c ≠ 0) :
    (VeluStrip.shortCurve A B).toAffine.Point →+ (VeluStrip.shortCurve (c ^ 4 * A) (c ^ 6 * B)).toAffine.Point := by
  let f : (VeluStrip.shortCurve A B).toAffine.Point → (VeluStrip.shortCurve (c ^ 4 * A) (c ^ 6 * B)).toAffine.Point :=
    fun P => match P with
      | .zero => .zero
      | .some x y h => .some (c ^ 2 * x) (c ^ 3 * y) (by
          rw [WeierstrassCurve.Affine.nonsingular_iff', VeluStrip.shortCurve_equation_iff] at h ⊢
          refine ⟨by unfold shortEq at h ⊢; linear_combination c ^ 6 * h.1, ?_⟩
          rcases h.2 with hx | hy
          · left; simp only [VeluStrip.shortCurve] at hx ⊢
            convert mul_ne_zero (pow_ne_zero 4 hc) hx using 1; ring
          · right; simp only [VeluStrip.shortCurve] at hy ⊢
            convert mul_ne_zero (pow_ne_zero 3 hc) hy using 1; ring)
  exact
    { toFun := f
      map_zero' := rfl
      map_add' := fun P Q => by
        cases P with
        | zero =>
          change f (0 + Q) = 0 + f Q; rw [zero_add, zero_add]
        | some x₁ y₁ h₁ =>
          cases Q with
          | zero =>
            change f (.some x₁ y₁ h₁ + 0) = f (.some x₁ y₁ h₁) + 0; rw [add_zero, add_zero]
          | some x₂ y₂ h₂ =>
            by_cases hx : x₁ = x₂
            · subst hx
              by_cases hy : y₁ = -y₂
              · subst hy
                have h1 : (WeierstrassCurve.Affine.Point.some x₁ (-y₂) h₁ :
                    (VeluStrip.shortCurve A B).toAffine.Point) + .some x₁ y₂ h₂ = 0 := by
                  rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [VeluStrip.shortCurve_negY])]
                have h2 : f (.some x₁ (-y₂) h₁) + f (.some x₁ y₂ h₂) = 0 := by
                  simp only [f]
                  rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [VeluStrip.shortCurve_negY]; ring)]
                rw [h1, h2]; rfl
              · have hy' : y₁ ≠ (VeluStrip.shortCurve A B).toAffine.negY x₁ y₂ := by
                  rwa [VeluStrip.shortCurve_negY]
                have heq_y : y₁ = y₂ := by
                  have e1 := (VeluStrip.shortCurve_equation_iff A B x₁ y₁).mp h₁.left
                  have e2 := (VeluStrip.shortCurve_equation_iff A B x₁ y₂).mp h₂.left
                  unfold shortEq at e1 e2
                  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination e1 - e2)).resolve_right hy
                subst heq_y
                have hy0 : y₁ ≠ 0 := fun h0 => hy (by rw [h0, neg_zero])
                have hcy : c ^ 3 * y₁ ≠ (VeluStrip.shortCurve (c ^ 4 * A) (c ^ 6 * B)).toAffine.negY (c ^ 2 * x₁) (c ^ 3 * y₁) := by
                  rw [VeluStrip.shortCurve_negY]; intro h
                  exact mul_ne_zero (pow_ne_zero 3 hc) hy0 (by linarith)
                rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy']
                simp only [f]
                rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hcy,
                  WeierstrassCurve.Affine.Point.some.injEq]
                have hslope : (VeluStrip.shortCurve (c ^ 4 * A) (c ^ 6 * B)).toAffine.slope
                    (c ^ 2 * x₁) (c ^ 2 * x₁) (c ^ 3 * y₁) (c ^ 3 * y₁) =
                    c * (VeluStrip.shortCurve A B).toAffine.slope x₁ x₁ y₁ y₁ := by
                  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hcy,
                    WeierstrassCurve.Affine.slope_of_Y_ne rfl hy']
                  simp only [WeierstrassCurve.Affine.negY, VeluStrip.shortCurve,
                    mul_zero, zero_mul, add_zero, sub_zero, sub_neg_eq_add]
                  have hd1 : (2 : ℚ) * y₁ ≠ 0 := mul_ne_zero two_ne_zero hy0
                  have hd2 : c ^ 3 * y₁ + c ^ 3 * y₁ ≠ 0 := by
                    intro h; exact mul_ne_zero (pow_ne_zero 3 hc) hy0 (by linarith)
                  have hc3 : (c : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 hc
                  rw [show c ^ 3 * y₁ + c ^ 3 * y₁ = 2 * c ^ 3 * y₁ by ring,
                    show y₁ + y₁ = 2 * y₁ by ring,
                    show 3 * (c ^ 2 * x₁) ^ 2 + c ^ 4 * A = c ^ 4 * (3 * x₁ ^ 2 + A) by ring]
                  field_simp [hc, hc3, hd1, hd2]
                refine ⟨by rw [hslope]; simp only [WeierstrassCurve.Affine.addX, VeluStrip.shortCurve]; ring,
                  by simp only [VeluStrip.shortCurve] at hslope
                     simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
                       WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, VeluStrip.shortCurve, hslope]
                     ring⟩
            · have hcx : c ^ 2 * x₁ ≠ c ^ 2 * x₂ := fun h => hx (mul_left_cancel₀ (pow_ne_zero 2 hc) h)
              rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
              simp only [f]
              rw [WeierstrassCurve.Affine.Point.add_of_X_ne hcx,
                WeierstrassCurve.Affine.Point.some.injEq]
              have hslope : (VeluStrip.shortCurve (c ^ 4 * A) (c ^ 6 * B)).toAffine.slope
                  (c ^ 2 * x₁) (c ^ 2 * x₂) (c ^ 3 * y₁) (c ^ 3 * y₂) =
                  c * (VeluStrip.shortCurve A B).toAffine.slope x₁ x₂ y₁ y₂ := by
                rw [WeierstrassCurve.Affine.slope_of_X_ne hcx,
                  WeierstrassCurve.Affine.slope_of_X_ne hx]
                have hd1 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
                have hd2 : c ^ 2 * x₁ - c ^ 2 * x₂ ≠ 0 := sub_ne_zero.mpr hcx
                field_simp [hc, hd1, hd2]
              refine ⟨by rw [hslope]; simp only [WeierstrassCurve.Affine.addX, VeluStrip.shortCurve]; ring,
                by simp only [VeluStrip.shortCurve] at hslope
                   simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
                     WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, VeluStrip.shortCurve, hslope]
                   ring⟩ }

lemma scalePt_injective {A B c : ℚ} (hc : c ≠ 0) :
    Function.Injective (scalePt (A := A) (B := B) hc) := by
  intro P Q h
  cases P with
  | zero => cases Q with
    | zero => rfl
    | some _ _ _ => simp [scalePt] at h
  | some x₁ y₁ h₁ => cases Q with
    | zero => simp [scalePt] at h
    | some x₂ y₂ h₂ =>
      simp only [scalePt, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        WeierstrassCurve.Affine.Point.some.injEq] at h
      exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr
        ⟨mul_left_cancel₀ (pow_ne_zero 2 hc) h.1, mul_left_cancel₀ (pow_ne_zero 3 hc) h.2⟩

lemma exists_five_minimal_int (A B : ℚ) (hΔ : shortDisc A B ≠ 0) :
    ∃ (c : ℚ) (A₀ B₀ : ℤ), c ≠ 0 ∧
      c ^ 4 * A = (A₀ : ℚ) ∧ c ^ 6 * B = (B₀ : ℚ) ∧
      ¬ (D5 4 A₀ ∧ D5 6 B₀) := by
  have hne : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h; push Not at h; exact hΔ (by simp [shortDisc, h.1, h.2])
  let u : ℚ := (A.den * B.den : ℕ)
  have hu : u ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero A.den_nz B.den_nz)
  let A1 : ℤ := A.num * (A.den : ℤ) ^ 3 * (B.den : ℤ) ^ 4
  let B1 : ℤ := B.num * (A.den : ℤ) ^ 6 * (B.den : ℤ) ^ 5
  have hA1 : u ^ 4 * A = (A1 : ℚ) := by
    have hAd : (A.den : ℚ) ≠ 0 := by exact_mod_cast A.den_nz
    have hA_mul : (A.den : ℚ) * A = (A.num : ℚ) := by
      have := congrArg (fun q : ℚ => (A.den : ℚ) * q) (Rat.num_div_den A).symm
      simp
    dsimp only [u, A1]; push_cast
    calc ((A.den : ℚ) * (B.den : ℚ)) ^ 4 * A
        = ((A.den : ℚ) * A) * (A.den : ℚ) ^ 3 * (B.den : ℚ) ^ 4 := by ring
      _ = (A.num : ℚ) * (A.den : ℚ) ^ 3 * (B.den : ℚ) ^ 4 := by rw [hA_mul]
  have hB1 : u ^ 6 * B = (B1 : ℚ) := by
    have hBd : (B.den : ℚ) ≠ 0 := by exact_mod_cast B.den_nz
    have hB_mul : (B.den : ℚ) * B = (B.num : ℚ) := by
      have := congrArg (fun q : ℚ => (B.den : ℚ) * q) (Rat.num_div_den B).symm
      simp
    dsimp only [u, B1]; push_cast
    calc ((A.den : ℚ) * (B.den : ℚ)) ^ 6 * B
        = ((B.den : ℚ) * B) * (A.den : ℚ) ^ 6 * (B.den : ℚ) ^ 5 := by ring
      _ = (B.num : ℚ) * (A.den : ℚ) ^ 6 * (B.den : ℚ) ^ 5 := by rw [hB_mul]
  have hne1 : A1 ≠ 0 ∨ B1 ≠ 0 := by
    rcases hne with hA | hB
    · left; intro h0; exact mul_ne_zero (pow_ne_zero 4 hu) hA (by rw [hA1, h0]; simp)
    · right; intro h0; exact mul_ne_zero (pow_ne_zero 6 hu) hB (by rw [hB1, h0]; simp)
  have hstrip : ∀ (n : ℕ) (X Y : ℤ), X.natAbs + Y.natAbs ≤ n → (X ≠ 0 ∨ Y ≠ 0) →
      ∃ (k : ℕ) (X₀ Y₀ : ℤ), X = (5 : ℤ) ^ (4 * k) * X₀ ∧ Y = (5 : ℤ) ^ (6 * k) * Y₀ ∧
        ¬ (D5 4 X₀ ∧ D5 6 Y₀) := by
    intro n
    induction n with
    | zero =>
      intro X Y hle hnz; exfalso
      rcases hnz with h | h <;> have := Int.natAbs_pos.mpr h <;> omega
    | succ n ih =>
      intro X Y hle hnz
      by_cases hdiv : D5 4 X ∧ D5 6 Y
      · obtain ⟨X', hX'⟩ := hdiv.1; obtain ⟨Y', hY'⟩ := hdiv.2
        have hnz' : X' ≠ 0 ∨ Y' ≠ 0 := by
          rcases hnz with hX | hY
          · left; intro h0; exact hX (by rw [hX', h0, mul_zero])
          · right; intro h0; exact hY (by rw [hY', h0, mul_zero])
        have hlt : X'.natAbs + Y'.natAbs ≤ n := by
          have h1 : X.natAbs = 625 * X'.natAbs := by rw [hX', Int.natAbs_mul]; norm_num
          have h2 : Y.natAbs = 15625 * Y'.natAbs := by rw [hY', Int.natAbs_mul]; norm_num
          rcases hnz' with h | h <;> have := Int.natAbs_pos.mpr h <;> omega
        obtain ⟨k, X₀, Y₀, hX0, hY0, hmin⟩ := ih X' Y' hlt hnz'
        exact ⟨k + 1, X₀, Y₀,
          by rw [hX', hX0, ← mul_assoc, ← pow_add]; congr 2; omega,
          by rw [hY', hY0, ← mul_assoc, ← pow_add]; congr 2; omega, hmin⟩
      · exact ⟨0, X, Y, by simp, by simp, hdiv⟩
  obtain ⟨k, A₀, B₀, hA0, hB0, hmin⟩ := hstrip (A1.natAbs + B1.natAbs) A1 B1 le_rfl hne1
  let c : ℚ := u / (5 : ℚ) ^ k
  have hc : c ≠ 0 := div_ne_zero hu (pow_ne_zero k (by norm_num))
  refine ⟨c, A₀, B₀, hc, ?_, ?_, hmin⟩
  · dsimp only [c]; rw [div_pow, div_mul_eq_mul_div, hA1, hA0]
    push_cast; rw [← pow_mul, mul_comm k 4, mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))]
  · dsimp only [c]; rw [div_pow, div_mul_eq_mul_div, hB1, hB0]
    push_cast; rw [← pow_mul, mul_comm k 6, mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))]

end KernelExt

section MultiplicativeFiveAdic

private lemma hensel_lift_pow5 (f df : ℤ → ℤ) (r : ℤ)
    (hdf : ¬ D5 1 (df r)) (hf1 : D5 1 (f r))
    (hstep : ∀ x t : ℤ, ∀ k : ℕ, 1 ≤ k →
      D5 (k + 1) (f (x + (5 : ℤ) ^ k * t) - (f x + (5 : ℤ) ^ k * t * df x)))
    (hdf_congr : ∀ x y : ℤ, D5 1 (x - y) → D5 1 (df x - df y)) :
    ∀ n : ℕ, 1 ≤ n → ∃ r₀ : ℤ, D5 1 (r₀ - r) ∧ D5 n (f r₀) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨r, by simp [D5], hf1⟩
    · obtain ⟨rn, hrn, hfn⟩ := ih (by omega)
      have hdf_rn : ¬ D5 1 (df rn) := fun h => hdf (by
        have := d5_sub h (hdf_congr rn r hrn); simpa using this)
      have hnz : ((df rn : ℤ) : ZMod 5) ≠ 0 := mt d5_one_iff_zmod.mpr hdf_rn
      let tz : ZMod 5 := -((f rn / (5 : ℤ) ^ n : ℤ) : ZMod 5) / (df rn : ZMod 5)
      let t : ℤ := (tz.val : ℤ)
      have ht : D5 1 (t * df rn + f rn / (5 : ℤ) ^ n) := d5_one_iff_zmod.mpr (by
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, t, ZMod.natCast_zmod_val, tz]
        field_simp [hnz]; ring)
      refine ⟨rn + (5 : ℤ) ^ n * t, ?_, ?_⟩
      · have : rn + (5 : ℤ) ^ n * t - r = (rn - r) + (5 : ℤ) ^ n * t := by ring
        rw [this]
        exact d5_add hrn (by simpa using d5_mul (d5_of_le (j := 1) (by omega) (dvd_refl _ : D5 n ((5 : ℤ) ^ n))) (d5_zero_exp t))
      · have hfn_eq : f rn = (5 : ℤ) ^ n * (f rn / (5 : ℤ) ^ n) :=
          (Int.mul_ediv_cancel' hfn).symm
        have hlin : D5 (n + 1) (f rn + (5 : ℤ) ^ n * t * df rn) := by
          rw [hfn_eq]
          have : (5 : ℤ) ^ n * (f rn / (5 : ℤ) ^ n) + (5 : ℤ) ^ n * t * df rn =
              (5 : ℤ) ^ n * (t * df rn + f rn / (5 : ℤ) ^ n) := by ring
          rw [this]; unfold D5; rw [pow_succ]; exact mul_dvd_mul_left _ ht
        simpa using d5_add (hstep rn t n (by omega)) hlin

lemma hensel_deriv_root {A B : ℤ} (hA : ¬ D5 1 A)
    {n : ℕ} (hn : 1 ≤ n) (hdisc : V5Eq n (4 * A ^ 3 + 27 * B ^ 2)) :
    ∃ r₀ c₀ : ℤ, ¬ D5 1 r₀ ∧ D5 (n + 1) (3 * r₀ ^ 2 + A) ∧
      c₀ = r₀ ^ 3 + A * r₀ + B ∧ V5Eq n c₀ := by
  have hAz : (A : ZMod 5) ≠ 0 := mt d5_one_iff_zmod.mpr hA
  have h2z : (2 : ZMod 5) ≠ 0 := by decide
  let rz : ZMod 5 := -(3 * (B : ZMod 5)) / (2 * (A : ZMod 5))
  let r : ℤ := (rz.val : ℤ)
  have hrz : (r : ZMod 5) = rz := by simp [r]
  have hdisc_z : (4 * A ^ 3 + 27 * B ^ 2 : ZMod 5) = 0 := by
    exact_mod_cast d5_one_iff_zmod.mp (d5_of_le hn hdisc.1)
  have hf1 : D5 1 (3 * r ^ 2 + A) := d5_one_iff_zmod.mpr (by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hrz, rz]
    field_simp [hAz, h2z]; linear_combination hdisc_z)
  have hr_ne : ¬ D5 1 r := fun hr =>
    hA (by
      have hsub := d5_sub hf1 (by simpa using d5_mul (d5_zero_exp 3) (d5_of_le (j := 1) (by omega) (d5_pow hr 2)))
      rwa [show 3 * r ^ 2 + A - 3 * r ^ 2 = A by ring] at hsub)
  have h6r_ne : ¬ D5 1 (6 * r) := fun h =>
    hr_ne (by
      have hsub := d5_sub h (by simpa using d5_mul (show D5 1 5 by simp [D5]) (d5_zero_exp r))
      rwa [show 6 * r - 5 * r = r by ring] at hsub)
  obtain ⟨r₀, hr0_r, hfr0⟩ := hensel_lift_pow5 (fun x => 3 * x ^ 2 + A) (fun x => 6 * x) r
    h6r_ne hf1
    (fun x t k hk => by
      have : 3 * (x + (5 : ℤ) ^ k * t) ^ 2 + A - (3 * x ^ 2 + A + (5 : ℤ) ^ k * t * (6 * x)) =
          3 * t ^ 2 * (5 : ℤ) ^ (2 * k) := by ring
      rw [this]; exact dvd_mul_of_dvd_right (pow_dvd_pow (5 : ℤ) (by omega : k + 1 ≤ 2 * k)) _)
    (fun x y hxy => by
      have : 6 * x - 6 * y = 6 * (x - y) := by ring
      rw [this]; exact dvd_mul_of_dvd_right hxy _)
    (n + 1) (by omega)
  have hr0_ne : ¬ D5 1 r₀ := fun h => hr_ne (by simpa using d5_sub h hr0_r)
  let c₀ : ℤ := r₀ ^ 3 + A * r₀ + B
  set e : ℤ := 3 * r₀ ^ 2 + A
  have hident : D5 (n + 1) (4 * A ^ 3 + 27 * B ^ 2 - 27 * c₀ * (c₀ + 4 * r₀ ^ 3)) := by
    have hA_eq : A = e - 3 * r₀ ^ 2 := by dsimp only [e]; ring
    have hB_eq : B = c₀ - r₀ * e + 2 * r₀ ^ 3 := by dsimp only [c₀, e]; ring
    have hfac : 4 * A ^ 3 + 27 * B ^ 2 - 27 * c₀ * (c₀ + 4 * r₀ ^ 3) =
        e * (4 * e ^ 2 - 9 * r₀ ^ 2 * e - 54 * r₀ * c₀) := by rw [hA_eq, hB_eq]; ring
    rw [hfac]; exact dvd_mul_of_dvd_left hfr0 _
  have hc0_d1 : D5 1 c₀ := by
    have hz := d5_one_iff_zmod.mp (d5_of_le (by omega : 1 ≤ n + 1) hident)
    have hd1 : ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ZMod 5) = 0 := d5_one_iff_zmod.mp (d5_of_le hn hdisc.1)
    have hz' : (27 : ZMod 5) * (c₀ : ZMod 5) * ((c₀ : ZMod 5) + 4 * (r₀ : ZMod 5) ^ 3) = 0 := by
      push_cast at hz hd1; linear_combination hd1 - hz
    rcases mul_eq_zero.mp hz' with h1 | h2
    · exact d5_one_iff_zmod.mpr ((mul_eq_zero.mp h1).resolve_left (by decide : (27 : ZMod 5) ≠ 0))
    · have hcz : (c₀ : ZMod 5) = -4 * (r₀ : ZMod 5) ^ 3 := by linear_combination h2
      have hez : (A : ZMod 5) = -3 * (r₀ : ZMod 5) ^ 2 := by
        have := d5_one_iff_zmod.mp (d5_of_le (by omega : 1 ≤ n + 1) hfr0)
        dsimp only [e] at this; push_cast at this; linear_combination this
      have hB_z : (B : ZMod 5) = -2 * (r₀ : ZMod 5) ^ 3 := by
        have hcz' : (c₀ : ZMod 5) = (r₀ : ZMod 5) ^ 3 + (A : ZMod 5) * r₀ + B := by simp [c₀]
        linear_combination hcz - hcz' - (r₀ : ZMod 5) * hez
      have hr0z : (r₀ : ZMod 5) = rz := by
        have := d5_one_iff_zmod.mp hr0_r; push_cast at this; linear_combination this + hrz
      have hBpos : (B : ZMod 5) = 2 * (r₀ : ZMod 5) ^ 3 := by
        have h3 : (3 : ZMod 5) ≠ 0 := by decide
        have hn3 : (-3 : ZMod 5) ≠ 0 := by decide
        have hr0_z_ne : (r₀ : ZMod 5) ≠ 0 := mt d5_one_iff_zmod.mpr hr0_ne
        have h1 : (r₀ : ZMod 5) = -(3 * (B : ZMod 5)) / (2 * (A : ZMod 5)) := hr0z
        rw [hez] at h1
        field_simp [h2z, hn3, hr0_z_ne] at h1
        linear_combination -h1
      have h4r : (4 : ZMod 5) * (r₀ : ZMod 5) ^ 3 = 0 := by linear_combination hB_z - hBpos
      exact absurd (d5_one_iff_zmod.mpr (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h4r).resolve_left (by decide : (4 : ZMod 5) ≠ 0)))) hr0_ne
  have hunit : V5Eq 0 (27 * (c₀ + 4 * r₀ ^ 3)) := v5Eq_zero_of_not_d5 (fun h => by
    have hz := d5_one_iff_zmod.mp h
    push_cast at hz; rw [d5_one_iff_zmod.mp hc0_d1, zero_add] at hz
    have hr3 : (r₀ : ZMod 5) ^ 3 = 0 :=
      (mul_eq_zero.mp (show (27 * 4 : ZMod 5) * (r₀ : ZMod 5) ^ 3 = 0 by linear_combination hz)).resolve_left (by decide : (27 * 4 : ZMod 5) ≠ 0)
    exact hr0_ne (d5_one_iff_zmod.mpr (eq_zero_of_pow_eq_zero hr3)))
  have hv_prod : V5Eq n (27 * (c₀ + 4 * r₀ ^ 3) * c₀) := by
    have hswap : 27 * (c₀ + 4 * r₀ ^ 3) * c₀ = 27 * c₀ * (c₀ + 4 * r₀ ^ 3) := by ring
    rw [hswap]
    exact ⟨by simpa using d5_sub hdisc.1 (d5_of_le (by omega) hident),
      fun h => hdisc.2 (by simpa using d5_add h hident)⟩
  exact ⟨r₀, c₀, hr0_ne, hfr0, rfl,
    ⟨d5_cancel_left hunit (by simpa using hv_prod.1),
     fun h => hv_prod.2 (by simpa using d5_mul hunit.1 h)⟩⟩

lemma hensel_sqrt_five {a : ℤ} {α : ℤ} (ha : ¬ D5 1 a) (hα : D5 1 (α ^ 2 - a)) (n : ℕ) (hn : 1 ≤ n) :
    ∃ α₀ : ℤ, ¬ D5 1 α₀ ∧ D5 n (α₀ ^ 2 - a) := by
  have hα_ne : ¬ D5 1 α := fun h => ha (by
    simpa using d5_sub (d5_of_le (by omega) (d5_pow h 2)) hα)
  have h2α_ne : ¬ D5 1 (2 * α) := fun h => hα_ne (d5_one_of_two_mul h)
  obtain ⟨α₀, hdiff, hsq⟩ := hensel_lift_pow5 (fun x => x ^ 2 - a) (fun x => 2 * x) α
    h2α_ne hα
    (fun x t k hk => by
      have : (x + (5 : ℤ) ^ k * t) ^ 2 - a - (x ^ 2 - a + (5 : ℤ) ^ k * t * (2 * x)) =
          t ^ 2 * (5 : ℤ) ^ (2 * k) := by ring
      rw [this]; exact dvd_mul_of_dvd_right (pow_dvd_pow (5 : ℤ) (by omega : k + 1 ≤ 2 * k)) _)
    (fun x y hxy => by
      have : 2 * x - 2 * y = 2 * (x - y) := by ring
      rw [this]; exact dvd_mul_of_dvd_right hxy _)
    n hn
  exact ⟨α₀, fun h => hα_ne (by simpa using d5_sub h hdiff), hsq⟩

lemma shifted_eq {A B r₀ c₀ x y : ℤ} (hc0 : c₀ = r₀ ^ 3 + A * r₀ + B)
    (heq : y ^ 2 = x ^ 3 + A * x + B) :
    y ^ 2 = (x - r₀) ^ 3 + (3 * r₀) * (x - r₀) ^ 2 + (3 * r₀ ^ 2 + A) * (x - r₀) + c₀ := by
  rw [hc0]; linear_combination heq

private lemma not_two_torsion_of_odd {A B : ℤ} {p : ℕ} (hp : Odd p)
    {P : (intCurve A B).Point} (hord : addOrderOf P = p)
    {x y : ℤ} {hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)}
    (hm : WeierstrassCurve.Affine.Point.some (x : ℚ) (y : ℚ) hns ∈ AddSubgroup.zmultiples P) :
    y ≠ 0 := by
  intro hy0; subst hy0
  let Q : (intCurve A B).Point := .some (x : ℚ) 0 hns
  have hQ0 : Q ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
  have h2Q : (2 : ℕ) • Q = 0 := by
    rw [two_nsmul]; exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [intCurve_negY]; ring)
  have hpQ : p • Q = 0 := by
    obtain ⟨t, ht⟩ := hm; dsimp only at ht
    change p • Q = 0; rw [show Q = t • P from ht.symm, ← natCast_zsmul, ← mul_zsmul, mul_comm,
      mul_zsmul, natCast_zsmul, ← hord, addOrderOf_nsmul_eq_zero P, smul_zero]
  have hd : addOrderOf Q ∣ Nat.gcd 2 p :=
    Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h2Q) (addOrderOf_dvd_of_nsmul_eq_zero hpQ)
  have hcop : Nat.gcd 2 p = 1 := by
    rcases hp with ⟨k, rfl⟩
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).gcd_eq_one
  rw [hcop] at hd
  exact hQ0 (by simpa [Nat.dvd_one.mp hd] using addOrderOf_nsmul_eq_zero Q)

private lemma mod5_inj_tors_desc {A B : ℤ} {x₁ y₁ x₂ y₂ : ℤ}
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
  have hneg : ∀ {u v : ℤ} {h : (intCurve A B).Nonsingular (u : ℚ) (v : ℚ)},
      (∃ k : ℕ, 0 < k ∧ k • (WeierstrassCurve.Affine.Point.some (u : ℚ) (v : ℚ) h :
        (intCurve A B).Point) = 0) →
      ∃ (hn : (intCurve A B).Nonsingular (u : ℚ) ((-v : ℤ) : ℚ)),
        ∃ k : ℕ, 0 < k ∧ k • (WeierstrassCurve.Affine.Point.some (u : ℚ) ((-v : ℤ) : ℚ) hn :
          (intCurve A B).Point) = 0 := fun {u v h} ⟨k, hk, h0⟩ => by
    refine ⟨intCurve_nonsingular_neg h, k, hk, ?_⟩
    have heq : (WeierstrassCurve.Affine.Point.some (u : ℚ) ((-v : ℤ) : ℚ) (intCurve_nonsingular_neg h) :
        (intCurve A B).Point) = -.some (u : ℚ) (v : ℚ) h := by
      rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨rfl, by rw [intCurve_negY]; simp⟩
    rw [heq, ← natCast_zsmul, zsmul_neg, natCast_zsmul, h0, neg_zero]
  by_cases hxeq : x₁ = x₂
  · refine ⟨hxeq, ?_⟩; subst hxeq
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
    obtain ⟨_, ht2n⟩ := hneg ht2
    obtain ⟨lam, _, _, _, _, hlam, _, _⟩ := torsion_add_slope_int hxeq ht1 ht2n
    have hd_rhs : D5 1 (-y₂ - y₁) := hlam ▸ (by simpa using d5_mul hx5 (d5_zero_exp lam))
    have h2y : D5 1 (2 * y₁) := by
      have : 2 * y₁ = -((-y₂ - y₁) + (y₂ - y₁)) := by ring
      rw [this]; exact d5_neg (d5_add hd_rhs hy5)
    have hdy : D5 1 y₁ := d5_one_of_two_mul h2y
    have hdy2 : D5 1 y₂ := by
      have : y₂ = (y₂ - y₁) + y₁ := by ring
      rw [this]; exact d5_add hy5 hdy
    have hd_eq : lam * (-y₂ + y₁) = x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hxeq))
      calc (x₂ - x₁) * (lam * (-y₂ + y₁)) = ((x₂ - x₁) * lam) * (-y₂ + y₁) := by ring
        _ = (-y₂ - y₁) * (-y₂ + y₁) := by rw [hlam]
        _ = y₂ ^ 2 - y₁ ^ 2 := by ring
        _ = (x₂ ^ 3 + A * x₂ + B) - (x₁ ^ 3 + A * x₁ + B) := by
            rw [intCurve_equation_int h₁, intCurve_equation_int h₂]
        _ = (x₂ - x₁) * (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A) := by ring
    have hsum_d : D5 1 (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A) := by
      rw [← hd_eq]; exact d5_mul (d5_zero_exp lam) (d5_add (d5_neg hdy2) hdy)
    have hdiff_d : D5 1 ((x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A) - (3 * x₁ ^ 2 + A)) := by
      have : (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A) - (3 * x₁ ^ 2 + A) = (x₂ - x₁) * (x₂ + 2 * x₁) := by ring
      rw [this]; exact d5_mul hx5 (d5_zero_exp _)
    exact hnot_dy hdy (by convert d5_sub hsum_d hdiff_d using 1; ring)

private lemma split_mult_p3_impossible :
    ∀ (r₀ x y : ZMod 5), r₀ ≠ 0 → (∃ α : ZMod 5, α ^ 2 = 3 * r₀) →
      x ≠ r₀ → y ^ 2 = (x - r₀) ^ 2 * (x + 2 * r₀) →
      (3 * (x - r₀) * (x + r₀)) ^ 2 ≠ 12 * x * y ^ 2 := by
  decide

private lemma mod5_split_smooth_card_le :
    ∀ (a b r : ZMod 5), r ≠ 0 → 3 * r ^ 2 + a = 0 → r ^ 3 + a * r + b = 0 →
      (∃ α : ZMod 5, α ^ 2 = 3 * r) →
      ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter
        fun q => q.1 ≠ r ∧ q.2 ^ 2 = q.1 ^ 3 + a * q.1 + b).card ≤ 3 := by
  decide

lemma mult_all_at_node {A B r₀ c₀ : ℤ} {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hcase : 17 ≤ p ∨ ∃ α : ZMod 5, α ^ 2 = ((3 * r₀ : ℤ) : ZMod 5))
    (hn : 1 ≤ n) (hr0 : ¬ D5 1 r₀) (he : D5 (n + 1) (3 * r₀ ^ 2 + A))
    (hc0_eq : c₀ = r₀ ^ 3 + A * r₀ + B) (hc0 : V5Eq n c₀)
    {P : (intCurve A B).Point} (hord : addOrderOf P = p)
    {x y : ℤ} {hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)}
    (hm : WeierstrassCurve.Affine.Point.some (x : ℚ) (y : ℚ) hns ∈ AddSubgroup.zmultiples P) :
    D5 1 (x - r₀) ∧ D5 1 y := by
  have he1 : D5 1 (3 * r₀ ^ 2 + A) := d5_of_le (by omega) he
  have hc1 : D5 1 c₀ := d5_of_le hn hc0.1
  have hcurve : ∀ {u v : ℤ}, (intCurve A B).Nonsingular (u : ℚ) (v : ℚ) →
      v ^ 2 = u ^ 3 + A * u + B := fun h => intCurve_equation_int h
  have hns_off_node : ∀ {u v : ℤ}, (intCurve A B).Nonsingular (u : ℚ) (v : ℚ) →
      ¬ D5 1 (u - r₀) → ¬ (D5 1 v ∧ D5 1 (3 * u ^ 2 + A)) := by
    intro u v hnu hne ⟨hv, hdu⟩
    have hdiff : D5 1 (3 * (u - r₀) * (u + r₀)) := by
      have : 3 * (u - r₀) * (u + r₀) = (3 * u ^ 2 + A) - (3 * r₀ ^ 2 + A) := by ring
      rw [this]; exact d5_sub hdu he1
    have hu_neg : D5 1 (u + r₀) := by
      have hz := d5_one_iff_zmod.mp hdiff
      push_cast at hz
      have hne_z : (u : ZMod 5) - (r₀ : ZMod 5) ≠ 0 := by
        intro h; exact hne (d5_one_iff_zmod.mpr (by push_cast; exact h))
      exact d5_one_iff_zmod.mpr (by
        push_cast
        rw [mul_assoc] at hz
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by decide : (3 : ZMod 5) ≠ 0))).resolve_left hne_z)
    have hsh := shifted_eq hc0_eq (hcurve hnu)
    have h0 : ((u : ZMod 5) - (r₀ : ZMod 5)) ^ 2 * ((u : ZMod 5) + 2 * (r₀ : ZMod 5)) = 0 := by
      have hz := congrArg (fun z : ℤ => (z : ZMod 5)) hsh
      simp only [Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat,
        d5_one_iff_zmod.mp hv, d5_one_iff_zmod.mp he1, d5_one_iff_zmod.mp hc1,
        zero_pow two_ne_zero, zero_mul, add_zero] at hz
      linear_combination -hz
    have hne_z : (u : ZMod 5) - (r₀ : ZMod 5) ≠ 0 := fun h =>
      hne (d5_one_iff_zmod.mpr (by push_cast; exact h))
    have h2 : (u : ZMod 5) + 2 * (r₀ : ZMod 5) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hne_z)
    have hu_n : (u : ZMod 5) + (r₀ : ZMod 5) = 0 := by
      have := d5_one_iff_zmod.mp hu_neg; push_cast at this; exact this
    exact hr0 (d5_one_iff_zmod.mpr (by linear_combination h2 - hu_n))
  have hd_x : D5 1 (x - r₀) := by
    by_contra hne
    -- Show `Q := (x, y)` generates a smooth subgroup `E₀` of `⟨P⟩` with `|E₀| ≤ 11 < p`!
    let Q : (intCurve A B).Point := .some (x : ℚ) (y : ℚ) hns
    have hQ0 : Q ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
    have hordQ : addOrderOf Q = p := by
      have hd := addOrderOf_dvd_of_nsmul_eq_zero (by
        obtain ⟨m, hm'⟩ := hm; dsimp only at hm'
        change p • WeierstrassCurve.Affine.Point.some (x : ℚ) (y : ℚ) hns = 0
        rw [← hm', ← natCast_zsmul, ← mul_zsmul, mul_comm,
          mul_zsmul, natCast_zsmul, ← hord, addOrderOf_nsmul_eq_zero P, smul_zero] : p • Q = 0)
      rcases (Nat.dvd_prime hp).mp hd with h1 | hp'
      · exact absurd (by simpa [h1] using addOrderOf_nsmul_eq_zero Q) hQ0
      · exact hp'
    -- `k • Q ∉ node` for all `k ∈ {1, ..., p - 1}`!
    have hclosed : ∀ {u₁ v₁ u₂ v₂ : ℤ}
        {h₁ : (intCurve A B).Nonsingular (u₁ : ℚ) (v₁ : ℚ)}
        {h₂ : (intCurve A B).Nonsingular (u₂ : ℚ) (v₂ : ℚ)},
        WeierstrassCurve.Affine.Point.some (u₁ : ℚ) (v₁ : ℚ) h₁ ∈ AddSubgroup.zmultiples P →
        WeierstrassCurve.Affine.Point.some (u₂ : ℚ) (v₂ : ℚ) h₂ ∈ AddSubgroup.zmultiples P →
        ¬ D5 1 (u₁ - r₀) → ¬ D5 1 (u₂ - r₀) →
        WeierstrassCurve.Affine.Point.some (u₁ : ℚ) (v₁ : ℚ) h₁ +
          WeierstrassCurve.Affine.Point.some (u₂ : ℚ) (v₂ : ℚ) h₂ ≠ 0 →
        ∃ (u₃ v₃ : ℤ) (h₃ : (intCurve A B).Nonsingular (u₃ : ℚ) (v₃ : ℚ)),
          WeierstrassCurve.Affine.Point.some (u₁ : ℚ) (v₁ : ℚ) h₁ +
            WeierstrassCurve.Affine.Point.some (u₂ : ℚ) (v₂ : ℚ) h₂ =
              .some (u₃ : ℚ) (v₃ : ℚ) h₃ ∧ ¬ D5 1 (u₃ - r₀) := by
      intro u₁ v₁ u₂ v₂ h₁ h₂ hm1 hm2 hu1 hu2 hne0
      have ht1 := tors_of_mem_zmultiples hp hord hm1
      have ht2 := tors_of_mem_zmultiples hp hord hm2
      have hcheck : ∀ (lam u₃ v₃ : ℤ) (h₃ : (intCurve A B).Nonsingular (u₃ : ℚ) (v₃ : ℚ)),
          WeierstrassCurve.Affine.Point.some (u₁ : ℚ) (v₁ : ℚ) h₁ +
            WeierstrassCurve.Affine.Point.some (u₂ : ℚ) (v₂ : ℚ) h₂ =
              .some (u₃ : ℚ) (v₃ : ℚ) h₃ →
          u₃ = lam ^ 2 - u₁ - u₂ → v₃ = -lam * (u₃ - u₁) - v₁ → ¬ D5 1 (u₃ - r₀) := by
        intro lam u₃ v₃ h₃ _ hu3 hv3 hd3
        have hv3d : D5 1 v₃ := d5_one_of_sq (by
          have hsh := shifted_eq hc0_eq (hcurve h₃)
          rw [hsh]; exact d5_add (d5_add (d5_add (d5_of_le (j := 1) (by omega) (d5_pow hd3 3))
            (by simpa using d5_mul (d5_zero_exp (3 * r₀)) (d5_of_le (j := 1) (by omega) (d5_pow hd3 2))))
            (d5_of_le (j := 1) (by omega) (d5_mul he1 hd3))) hc1)
        have hlam_z : (v₁ : ZMod 5) = (lam : ZMod 5) * ((u₁ : ZMod 5) - (r₀ : ZMod 5)) := by
          have hz := congrArg (fun z : ℤ => (z : ZMod 5)) hv3
          have hu3z : (u₃ : ZMod 5) = (r₀ : ZMod 5) := by
            have := d5_one_iff_zmod.mp hd3; push_cast at this; linear_combination this
          simp only [Int.cast_sub, Int.cast_mul, Int.cast_neg, d5_one_iff_zmod.mp hv3d, hu3z] at hz
          linear_combination hz
        have hsh1 := congrArg (fun z : ℤ => (z : ZMod 5)) (shifted_eq hc0_eq (hcurve h₁))
        simp only [Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat,
          d5_one_iff_zmod.mp he1, d5_one_iff_zmod.mp hc1, zero_mul, add_zero] at hsh1
        rw [hlam_z] at hsh1
        have hfac : ((u₁ : ZMod 5) - (r₀ : ZMod 5)) ^ 2 *
            ((lam : ZMod 5) ^ 2 - ((u₁ : ZMod 5) + 2 * (r₀ : ZMod 5))) = 0 := by
          linear_combination hsh1
        have hne_z : (u₁ : ZMod 5) - (r₀ : ZMod 5) ≠ 0 := fun h =>
          hu1 (d5_one_iff_zmod.mpr (by push_cast; exact h))
        have hl2 : (lam : ZMod 5) ^ 2 = (u₁ : ZMod 5) + 2 * (r₀ : ZMod 5) := by
          linear_combination (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hne_z)
        have hu3_z := congrArg (fun z : ℤ => (z : ZMod 5)) hu3
        have hd3_z : (u₃ : ZMod 5) = (r₀ : ZMod 5) := by
          have := d5_one_iff_zmod.mp hd3; push_cast at this; linear_combination this
        simp only [Int.cast_sub, Int.cast_pow, hl2, hd3_z] at hu3_z
        exact hu2 (d5_one_iff_zmod.mpr (by push_cast; linear_combination hu3_z))
      by_cases hxeq : u₁ = u₂
      · subst hxeq
        have hyeq : v₁ = v₂ := by
          have hsq : (v₁ : ℚ) ^ 2 = (v₂ : ℚ) ^ 2 := by exact_mod_cast (hcurve h₁).trans (hcurve h₂).symm
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
          · exact_mod_cast h
          · exfalso; apply hne0
            have hP2 : WeierstrassCurve.Affine.Point.some (u₁ : ℚ) (v₂ : ℚ) h₂ = -.some (u₁ : ℚ) (v₁ : ℚ) h₁ := by
              rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
              exact ⟨rfl, by rw [intCurve_negY]; linarith⟩
            rw [hP2, add_neg_cancel]
        subst hyeq
        obtain ⟨lam, u₃, v₃, h₃, hadd, _, hu3, hv3⟩ :=
          torsion_double_slope_int (not_two_torsion_of_odd (hp.odd_of_ne_two (by omega)) hord hm1) ht1
        exact ⟨u₃, v₃, h₃, hadd, hcheck lam u₃ v₃ h₃ hadd (by linarith) hv3⟩
      · obtain ⟨lam, u₃, v₃, h₃, hadd, _, hu3, hv3⟩ := torsion_add_slope_int hxeq ht1 ht2
        exact ⟨u₃, v₃, h₃, hadd, hcheck lam u₃ v₃ h₃ hadd hu3 hv3⟩
    have hex : ∀ k : ℕ, 1 ≤ k → k < p →
        ∃ (u v : ℤ) (hnu : (intCurve A B).Nonsingular (u : ℚ) (v : ℚ)),
          k • Q = .some (u : ℚ) (v : ℚ) hnu ∧ ¬ D5 1 (u - r₀) := by
      intro k hk1 hkp
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; exact ⟨x, y, hns, by simp [Q], hne⟩
        · obtain ⟨uk, vk, hkns, hkeq, huk⟩ := ih (by omega) (by omega)
          have hmk : WeierstrassCurve.Affine.Point.some (uk : ℚ) (vk : ℚ) hkns ∈ AddSubgroup.zmultiples P := by
            rw [← hkeq]; exact AddSubgroup.nsmul_mem _ hm k
          have hne0 : WeierstrassCurve.Affine.Point.some (uk : ℚ) (vk : ℚ) hkns + Q ≠ 0 := by
            rw [← hkeq, show k • Q + Q = (k + 1) • Q by rw [add_nsmul, one_nsmul]]
            intro h0
            have hd := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h0)
            rw [hordQ] at hd; omega
          obtain ⟨u₃, v₃, h₃, hadd, hu3⟩ := hclosed hmk hm huk hne hne0
          exact ⟨u₃, v₃, h₃, by rw [add_nsmul, one_nsmul, hkeq]; exact hadd, hu3⟩
    let red : ℕ → ZMod 5 × ZMod 5 := fun k =>
      if hk : 1 ≤ k ∧ k < p then
        ((hex k hk.1 hk.2).choose, (hex k hk.1 hk.2).choose_spec.choose) else (0, 0)
    let target := (Finset.univ : Finset (ZMod 5 × ZMod 5)).filter
      fun q => q.2 ^ 2 = q.1 ^ 3 + (A : ZMod 5) * q.1 + (B : ZMod 5)
    have hmaps : Set.MapsTo red (Finset.Ico 1 p : Set ℕ) (target : Set (ZMod 5 × ZMod 5)) := by
      intro k hk
      have hk' := Finset.mem_Ico.mp hk
      simp only [red, dite_eq_left hk', target, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have hnu := (hex k hk'.1 hk'.2).choose_spec.choose_spec.choose
      have hz := congrArg (fun z : ℤ => (z : ZMod 5)) (hcurve hnu)
      simpa only [Int.cast_pow, Int.cast_add, Int.cast_mul] using hz
    have hinj : Set.InjOn red (Finset.Ico 1 p : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ hreq
      have h1 := Finset.mem_Ico.mp hk₁; have h2 := Finset.mem_Ico.mp hk₂
      simp only [red, dite_eq_left h1, dite_eq_left h2, Prod.mk.injEq] at hreq
      set u₁ := (hex k₁ h1.1 h1.2).choose; set v₁ := (hex k₁ h1.1 h1.2).choose_spec.choose
      set hn1 := (hex k₁ h1.1 h1.2).choose_spec.choose_spec.choose
      set p1 := (hex k₁ h1.1 h1.2).choose_spec.choose_spec.choose_spec
      set u₂ := (hex k₂ h2.1 h2.2).choose; set v₂ := (hex k₂ h2.1 h2.2).choose_spec.choose
      set hn2 := (hex k₂ h2.1 h2.2).choose_spec.choose_spec.choose
      set p2 := (hex k₂ h2.1 h2.2).choose_spec.choose_spec.choose_spec
      have hm1 : WeierstrassCurve.Affine.Point.some (u₁ : ℚ) (v₁ : ℚ) hn1 ∈ AddSubgroup.zmultiples P := by
        rw [← p1.1]; exact AddSubgroup.nsmul_mem _ hm k₁
      have hm2 : WeierstrassCurve.Affine.Point.some (u₂ : ℚ) (v₂ : ℚ) hn2 ∈ AddSubgroup.zmultiples P := by
        rw [← p2.1]; exact AddSubgroup.nsmul_mem _ hm k₂
      have ⟨hu_e, hv_e⟩ := mod5_inj_tors_desc
        (tors_of_mem_zmultiples hp hord hm1) (tors_of_mem_zmultiples hp hord hm2) (hns_off_node hn1 p1.2)
        (d5_one_iff_zmod.mpr (by rw [Int.cast_sub, hreq.1, sub_self]))
        (d5_one_iff_zmod.mpr (by rw [Int.cast_sub, hreq.2, sub_self]))
      have hkq : k₁ • Q = k₂ • Q := by
        rw [p1.1, p2.1]; simp only [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨by exact_mod_cast hu_e, by exact_mod_cast hv_e⟩
      by_contra hne_k
      rcases lt_or_gt_of_ne hne_k with hlt | hgt
      · have h0 : (k₂ - k₁) • Q = 0 := by
          rw [show k₂ = (k₂ - k₁) + k₁ by omega, add_nsmul] at hkq
          exact add_right_cancel (by rw [zero_add]; exact hkq.symm)
        have hd := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h0)
        rw [hordQ] at hd; omega
      · have h0 : (k₁ - k₂) • Q = 0 := by
          rw [show k₁ = (k₁ - k₂) + k₂ by omega, add_nsmul] at hkq
          exact add_right_cancel (by rw [zero_add]; exact hkq)
        have hd := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h0)
        rw [hordQ] at hd; omega
    rcases hcase with hp17 | hsplit
    · have hcard := Finset.card_le_card_of_injOn red hmaps hinj
      have h10 : target.card ≤ 10 := mod5_curve_card_le_ten (A : ZMod 5) (B : ZMod 5)
      simp only [Nat.card_Ico] at hcard; omega
    · by_cases hp5 : 5 ≤ p
      · let targetS := (Finset.univ : Finset (ZMod 5 × ZMod 5)).filter
          fun q => q.1 ≠ (r₀ : ZMod 5) ∧ q.2 ^ 2 = q.1 ^ 3 + (A : ZMod 5) * q.1 + (B : ZMod 5)
        have hmapsS : Set.MapsTo red (Finset.Ico 1 p : Set ℕ) (targetS : Set (ZMod 5 × ZMod 5)) := by
          intro k hk
          have hk' := Finset.mem_Ico.mp hk
          simp only [red, dite_eq_left hk', Finset.mem_coe]
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · exact mt (fun h => d5_one_iff_zmod.mpr (by dsimp only at h; rw [Int.cast_sub, h, sub_self]))
              (hex k hk'.1 hk'.2).choose_spec.choose_spec.choose_spec.2
          · have hnu := (hex k hk'.1 hk'.2).choose_spec.choose_spec.choose
            have hz := congrArg (fun z : ℤ => (z : ZMod 5)) (hcurve hnu)
            simpa only [Int.cast_pow, Int.cast_add, Int.cast_mul] using hz
        have hcard := Finset.card_le_card_of_injOn red hmapsS hinj
        have h3 := mod5_split_smooth_card_le (A : ZMod 5) (B : ZMod 5) (r₀ : ZMod 5)
          (mt d5_one_iff_zmod.mpr hr0)
          (by have := d5_one_iff_zmod.mp he1; push_cast at this; exact this)
          (by have := d5_one_iff_zmod.mp hc1; rw [hc0_eq] at this; push_cast at this; exact this)
          (by simpa [Int.cast_mul, Int.cast_ofNat] using hsplit)
        have h3' : targetS.card ≤ 3 := by convert h3 using 2
        simp only [Nat.card_Ico] at hcard; omega
      · -- `p = 3`: `2 • Q = -Q ⇒ (3 x^2 + A)^2 = 12 x y^2`, impossible mod 5!
        have hp_eq3 : p = 3 := by
          have : p ≠ 4 := fun h4 => (by decide : ¬ Nat.Prime 4) (h4 ▸ hp); omega
        obtain ⟨lam, u₂, v₂, h₂, h2Q, hslope, hu2, _⟩ :=
          torsion_double_slope_int (not_two_torsion_of_odd (hp.odd_of_ne_two (by omega)) hord hm)
            (tors_of_mem_zmultiples hp hord hm)
        have h2neg : (2 : ℕ) • Q = -Q := eq_neg_of_add_eq_zero_left (by
          rw [show (2 : ℕ) • Q + Q = (3 : ℕ) • Q by rw [two_nsmul, add_assoc, ← two_nsmul]; rfl,
            ← hp_eq3, ← hordQ, addOrderOf_nsmul_eq_zero Q])
        have hx2_eq : u₂ = x := by
          have hs : (WeierstrassCurve.Affine.Point.some (u₂ : ℚ) (v₂ : ℚ) h₂ : (intCurve A B).Point) = -Q := by
            rw [← h2Q, ← two_nsmul]; exact h2neg
          rw [show -Q = -.some (x : ℚ) (y : ℚ) hns from rfl,
            WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq] at hs
          exact_mod_cast hs.1
        have hsq3 : (3 * x ^ 2 + A) ^ 2 = 12 * x * y ^ 2 := by
          have : lam ^ 2 = 3 * x := by linarith
          calc (3 * x ^ 2 + A) ^ 2 = (2 * y * lam) ^ 2 := by rw [hslope]
            _ = 4 * y ^ 2 * lam ^ 2 := by ring
            _ = 4 * y ^ 2 * (3 * x) := by rw [this]
            _ = 12 * x * y ^ 2 := by ring
        have hsh_z := congrArg (fun z : ℤ => (z : ZMod 5)) (shifted_eq hc0_eq (hcurve hns)); push_cast at hsh_z
        have he1z : (3 * (r₀ : ZMod 5) ^ 2 + (A : ZMod 5)) = 0 := by
          have := d5_one_iff_zmod.mp he1; push_cast at this; exact this
        have hc1z : (c₀ : ZMod 5) = 0 := d5_one_iff_zmod.mp hc1
        rw [he1z, hc1z] at hsh_z
        have hy2z : (y : ZMod 5) ^ 2 = ((x : ZMod 5) - r₀) ^ 2 * ((x : ZMod 5) + 2 * r₀) := by
          linear_combination hsh_z
        have h3xz : (3 * (x : ZMod 5) ^ 2 + (A : ZMod 5)) = 3 * ((x : ZMod 5) - r₀) * ((x : ZMod 5) + r₀) := by
          linear_combination he1z
        have hsq3z := congrArg (fun z : ℤ => (z : ZMod 5)) hsq3; push_cast at hsq3z
        rw [h3xz] at hsq3z
        exact split_mult_p3_impossible (r₀ : ZMod 5) (x : ZMod 5) (y : ZMod 5)
          (mt d5_one_iff_zmod.mpr hr0) (by simpa [Int.cast_mul, Int.cast_ofNat] using hsplit)
          (mt (fun h => d5_one_iff_zmod.mpr (by rw [Int.cast_sub, h, sub_self])) hne) hy2z hsq3z
  refine ⟨hd_x, d5_one_of_sq ?_⟩
  rw [shifted_eq hc0_eq (hcurve hns)]
  exact d5_add (d5_add (d5_add (d5_of_le (j := 1) (by omega) (d5_pow hd_x 3))
    (by simpa using d5_mul (d5_zero_exp (3 * r₀)) (d5_of_le (j := 1) (by omega) (d5_pow hd_x 2))))
    (d5_of_le (j := 1) (by omega) (d5_mul he1 hd_x))) hc1

/-- Helper: for any node point `(δ, y)` with `V5Eq d δ`, `1 ≤ d`, `2 * d < n`, `a = α₀^2 (mod 5^n)`:
`y` matches `+α₀ * δ` or `-α₀ * δ` mod `5^(d+1)`, and NOT both. -/
lemma node_sign {a e c₀ α₀ δ y : ℤ} {n d : ℕ}
    (hα0 : ¬ D5 1 α₀) (hsq : D5 n (α₀ ^ 2 - a)) (he : D5 (n + 1) e) (hc0 : V5Eq n c₀)
    (hd1 : 1 ≤ d) (hd2 : 2 * d < n) (hδ : V5Eq d δ)
    (hcur : y ^ 2 = δ ^ 3 + a * δ ^ 2 + e * δ + c₀) :
    (V5Eq d (y + α₀ * δ) ∧ D5 (d + 1) (y - α₀ * δ)) ∨
    (V5Eq d (y - α₀ * δ) ∧ D5 (d + 1) (y + α₀ * δ)) := by
  have hprod : D5 (2 * d + 1) ((y - α₀ * δ) * (y + α₀ * δ)) := by
    have : (y - α₀ * δ) * (y + α₀ * δ) = δ ^ 3 + (a - α₀ ^ 2) * δ ^ 2 + e * δ + c₀ := by
      linear_combination hcur
    rw [this]
    have h1 : D5 (2 * d + 1) (δ ^ 3) := by
      have := d5_pow hδ.1 3; exact d5_of_le (by omega) this
    have h2 : D5 (2 * d + 1) ((a - α₀ ^ 2) * δ ^ 2) := by
      have hsq_n : D5 n (a - α₀ ^ 2) := by simpa using d5_neg hsq
      have hsq' : D5 1 (a - α₀ ^ 2) := d5_of_le (j := 1) (by omega) hsq_n
      simpa [show 1 + 2 * d = 2 * d + 1 by omega] using d5_mul hsq' (d5_pow hδ.1 2)
    have h3 : D5 (2 * d + 1) (e * δ) := d5_of_le (by omega) (d5_mul he hδ.1)
    have h4 : D5 (2 * d + 1) c₀ := d5_of_le (by omega) hc0.1
    exact d5_add (d5_add (d5_add h1 h2) h3) h4
  have hsum_v : V5Eq (2 * d) (y ^ 2) := by
    rw [hcur]
    have ha : V5Eq 0 a := v5Eq_zero_of_not_d5 (fun h => hα0 (d5_one_of_sq (by
      simpa using d5_add (d5_of_le (j := 1) (by omega) hsq) h)))
    have hδ2 : V5Eq (2 * d) (δ ^ 2) := by simpa [sq, two_mul] using v5Eq_mul hδ hδ
    have had2 : V5Eq (2 * d) (a * δ ^ 2) := by simpa using v5Eq_mul ha hδ2
    have hrest : D5 (2 * d + 1) (δ ^ 3 + e * δ + c₀) :=
      d5_add (d5_add (d5_of_le (by omega) (d5_pow hδ.1 3)) (d5_of_le (by omega) (d5_mul he hδ.1)))
        (d5_of_le (by omega) hc0.1)
    convert v5Eq_add_left (by omega) had2 hrest using 1; ring
  have hy_v : V5Eq d y := ⟨d5_of_sq hsum_v.1, fun h => hsum_v.2 (d5_of_le (j := 2 * d + 1) (by omega) (d5_pow h 2))⟩
  have h2αδ : V5Eq d (2 * α₀ * δ) := by simpa [mul_assoc] using v5Eq_two_mul (v5Eq_mul (v5Eq_zero_of_not_d5 hα0) hδ)
  -- Wait: one factor has `V5Eq d` and the other has `D5 (d + 1)`!
  by_cases hm : D5 (d + 1) (y - α₀ * δ)
  · left; refine ⟨?_, hm⟩
    have : y + α₀ * δ = 2 * α₀ * δ + (y - α₀ * δ) := by ring
    rw [this]; exact v5Eq_add_left (by omega) h2αδ hm
  · right
    have hmd : D5 d (y - α₀ * δ) := d5_sub hy_v.1 (by simpa using d5_mul (d5_zero_exp α₀) hδ.1)
    have hmv : V5Eq d (y - α₀ * δ) := ⟨hmd, hm⟩
    exact ⟨hmv, d5_cancel_left hmv (by simpa [show d + (d + 1) = 2 * d + 1 by omega] using hprod)⟩

/-- For any node point on a multiplicative curve at `5`, `2 * v_5(δ) < n`
(otherwise `2 • Q` reduces off the node, contradicting `mult_all_at_node`). -/
lemma node_val_lt_half {A B r₀ c₀ : ℤ} {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hcase : 17 ≤ p ∨ ∃ α : ZMod 5, α ^ 2 = ((3 * r₀ : ℤ) : ZMod 5))
    (hn : 1 ≤ n) (hr0 : ¬ D5 1 r₀) (he : D5 (n + 1) (3 * r₀ ^ 2 + A))
    (hc0_eq : c₀ = r₀ ^ 3 + A * r₀ + B) (hc0 : V5Eq n c₀)
    {P : (intCurve A B).Point} (hord : addOrderOf P = p)
    {x y : ℤ} {hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)}
    (hm : WeierstrassCurve.Affine.Point.some (x : ℚ) (y : ℚ) hns ∈ AddSubgroup.zmultiples P) :
    ∃ d : ℕ, 1 ≤ d ∧ 2 * d < n ∧ V5Eq d (x - r₀) := by
  have ⟨hδ1, hy1⟩ := mult_all_at_node hp hp3 hcase hn hr0 he hc0_eq hc0 hord hm
  have hsh := shifted_eq hc0_eq (intCurve_equation_int hns)
  set δ : ℤ := x - r₀
  set a : ℤ := 3 * r₀
  set e : ℤ := 3 * r₀ ^ 2 + A
  have ha_ne : ¬ D5 1 a := fun h => hr0 (d5_one_of_three_mul h)
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have hysq : V5Eq n (y ^ 2) := by
      rw [hsh, h0]; simpa using hc0
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hyk : V5Eq k y := ⟨d5_of_sq (by simpa [two_mul] using hysq.1),
        fun h => hysq.2 (d5_of_le (j := k + k + 1) (by omega) (d5_pow h 2))⟩
      obtain ⟨lam, x₂, y₂, h₂, h2P, hslope, hx2, _⟩ :=
        torsion_double_slope_int (not_two_torsion_of_odd (hp.odd_of_ne_two (by omega)) hord hm)
          (tors_of_mem_zmultiples hp hord hm)
      have hm2 : WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ ∈ AddSubgroup.zmultiples P := by
        rw [← h2P]; exact AddSubgroup.add_mem _ hm hm
      have ⟨hδ2, _⟩ := mult_all_at_node hp hp3 hcase hn hr0 he hc0_eq hc0 hord hm2
      have hx_eq : x = r₀ := sub_eq_zero.mp h0
      have h3xA : D5 (k + 1) (3 * x ^ 2 + A) := by
        rw [hx_eq]; exact d5_of_le (by omega) he
      have hld : D5 1 lam := d5_cancel_left (v5Eq_two_mul hyk) (hslope ▸ h3xA)
      have h1 : D5 1 (x₂ - r₀) := hδ2
      have h2 : D5 1 (lam ^ 2 - 3 * r₀) := by
        convert h1 using 1; rw [hx2, hx_eq]; ring
      exact ha_ne (by simpa using d5_sub (d5_of_le (by omega) (d5_pow hld 2)) h2)
    · exact not_v5Eq_odd_sq hysq
  obtain ⟨d, hd⟩ := v5Eq_of_ne_zero hδ_ne
  have hd1 : 1 ≤ d := by
    by_contra h0
    have : d = 0 := by omega
    subst this; exact hd.2 hδ1
  refine ⟨d, hd1, ?_, hd⟩
  by_contra hge
  push Not at hge
  -- `2 * d ≥ n`:
  have hge_y : D5 n (δ ^ 3 + a * δ ^ 2 + e * δ) :=
    d5_add (d5_add (d5_of_le (j := n) (by omega) (d5_pow hd.1 3))
      (by simpa using d5_mul (d5_zero_exp a) (d5_of_le (j := n) (by omega) (d5_pow hd.1 2))))
      (d5_of_le (j := n) (by omega) (d5_mul he hd.1))
  rcases eq_or_lt_of_le hge with heq_2d | hlt_2d
  · -- `2 * d = n` (`n = 2 * d` even):
    have hy_v : V5Eq d y := by
      by_cases hdy : D5 (d + 1) y
      · -- `y^2 ≡ 0 mod 5^(2d+2)`, so `a * δ^2 + c₀ ≡ 0 mod 5^(2d+1)`, so `3 x^2 + A` has `V5Eq d`!
        obtain ⟨lam, _, _, _, _, hslope, _, _⟩ :=
          torsion_double_slope_int (not_two_torsion_of_odd (hp.odd_of_ne_two (by omega)) hord hm)
            (tors_of_mem_zmultiples hp hord hm)
        have h3xA : V5Eq d (3 * x ^ 2 + A) := by
          have : 3 * x ^ 2 + A = 2 * a * δ + (3 * δ ^ 2 + e) := by dsimp only [a, δ, e]; ring
          rw [this]
          exact v5Eq_add_left (j := d) (k := d + 1) (by omega)
            (by simpa [mul_assoc] using v5Eq_two_mul (v5Eq_mul (v5Eq_zero_of_not_d5 ha_ne) hd))
            (d5_add (by simpa using d5_mul (d5_zero_exp 3) (d5_of_le (j := d + 1) (by omega) (d5_pow hd.1 2)))
              (d5_of_le (j := d + 1) (by omega) he))
        exact False.elim (h3xA.2 (hslope ▸ (by simpa using d5_mul (by simpa using d5_mul (d5_zero_exp 2) hdy : D5 (d + 1) (2 * y)) (d5_zero_exp lam))))
      · refine ⟨d5_of_sq (by
          rw [hsh]; exact d5_add (d5_of_le (j := 2 * d) (by omega) hge_y) (by rw [← heq_2d]; exact hc0.1)), hdy⟩
    obtain ⟨lam, x₂, y₂, h₂, h2P, hslope, hx2, _⟩ :=
      torsion_double_slope_int (not_two_torsion_of_odd (hp.odd_of_ne_two (by omega)) hord hm)
        (tors_of_mem_zmultiples hp hord hm)
    have hm2 : WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ ∈ AddSubgroup.zmultiples P := by
      rw [← h2P]; exact AddSubgroup.add_mem _ hm hm
    have ⟨hδ2, _⟩ := mult_all_at_node hp hp3 hcase hn hr0 he hc0_eq hc0 hord hm2
    have hlam_eq : D5 1 (y * lam - a * δ) := by
      have hfac : 2 * (y * lam - a * δ) = 3 * δ ^ 2 + e := by
        dsimp only [a, δ, e] at hslope ⊢; linarith
      have hd_rhs : D5 (d + 1) (3 * δ ^ 2 + e) :=
        d5_add (by simpa using d5_mul (d5_zero_exp 3) (d5_of_le (j := d + 1) (by omega) (d5_pow hd.1 2)))
          (d5_of_le (j := d + 1) (by omega) he)
      have := d5_cancel_left (⟨d5_zero_exp 2, by norm_num [D5]⟩ : V5Eq 0 2)
        (by simpa [← hfac] using hd_rhs)
      exact d5_of_le (by omega) this
    have h2y_lam_sq : D5 (2 * d + 1) (y ^ 2 * lam ^ 2 - a ^ 2 * δ ^ 2) := by
      have hfac : 2 * (y * lam - a * δ) = 3 * δ ^ 2 + e := by
        dsimp only [a, δ, e] at hslope ⊢; linarith
      have hd_rhs : D5 (d + 1) (3 * δ ^ 2 + e) :=
        d5_add (by simpa using d5_mul (d5_zero_exp 3) (d5_of_le (j := d + 1) (by omega) (d5_pow hd.1 2)))
          (d5_of_le (j := d + 1) (by omega) he)
      have hd1_yl : D5 (d + 1) (y * lam - a * δ) :=
        d5_cancel_left (⟨d5_zero_exp 2, by norm_num [D5]⟩ : V5Eq 0 2)
          (by simpa [← hfac] using hd_rhs)
      have hadd_yl : D5 d (y * lam + a * δ) :=
        d5_add (by simpa using d5_mul hy_v.1 (d5_zero_exp lam))
          (by simpa using d5_mul (d5_zero_exp a) hd.1)
      have : y ^ 2 * lam ^ 2 - a ^ 2 * δ ^ 2 = (y * lam - a * δ) * (y * lam + a * δ) := by ring
      rw [this]; exact d5_of_le (j := 2 * d + 1) (by omega) (d5_mul hd1_yl hadd_yl)
    have hlam2_a : D5 1 (lam ^ 2 - a) := by
      have : lam ^ 2 - a = (x₂ - r₀) + 2 * δ := by rw [hx2]; dsimp only [a, δ]; ring
      rw [this]; exact d5_add hδ2 (by simpa using d5_mul (d5_zero_exp 2) (d5_of_le (j := 1) hd1 hd.1))
    have hprod_d : D5 (2 * d + 1) (a * (y ^ 2 - a * δ ^ 2)) := by
      have : a * (y ^ 2 - a * δ ^ 2) = y ^ 2 * (a - lam ^ 2) + (y ^ 2 * lam ^ 2 - a ^ 2 * δ ^ 2) := by ring
      rw [this]
      exact d5_add (d5_mul (by simpa [two_mul] using d5_pow hy_v.1 2)
        (by simpa using d5_neg hlam2_a)) h2y_lam_sq
    have hsub_v : V5Eq (2 * d) (y ^ 2 - a * δ ^ 2) := by
      have : y ^ 2 - a * δ ^ 2 = c₀ + (δ ^ 3 + e * δ) := by linear_combination hsh
      rw [this]; rw [heq_2d] at hc0
      exact v5Eq_add_left (j := 2 * d) (k := 2 * d + 1) (by omega) hc0
        (d5_add (d5_of_le (j := 2 * d + 1) (by omega) (d5_pow hd.1 3))
          (d5_of_le (j := 2 * d + 1) (by omega) (d5_mul he hd.1)))
    exact (v5Eq_mul (v5Eq_zero_of_not_d5 ha_ne) hsub_v).2 (by simpa using hprod_d)
  · -- `2 * d > n`: `y^2 = c₀ + (δ^3 + a δ^2 + e δ)` has `V5Eq n`, so `n = 2 k` even and `V5Eq k y`!
    have hysq : V5Eq n (y ^ 2) := by
      rw [hsh]
      exact v5Eq_add_right (j := n) (k := n + 1) (by omega)
        (d5_add (d5_add (d5_of_le (j := n + 1) (by omega) (d5_pow hd.1 3))
          (by simpa using d5_mul (d5_zero_exp a) (d5_of_le (j := n + 1) (by omega) (d5_pow hd.1 2))))
          (d5_of_le (j := n + 1) (by omega) (d5_mul he hd.1))) hc0
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk' : n = 2 * k := by omega
      have hyk : V5Eq k y := ⟨d5_of_sq (by rw [← hk']; exact hysq.1),
        fun h => hysq.2 (by rw [hk']; exact d5_of_le (j := 2 * k + 1) (by omega) (d5_pow h 2))⟩
      obtain ⟨lam, x₂, y₂, h₂, h2P, hslope, hx2, _⟩ :=
        torsion_double_slope_int (not_two_torsion_of_odd (hp.odd_of_ne_two (by omega)) hord hm)
          (tors_of_mem_zmultiples hp hord hm)
      have hm2 : WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ ∈ AddSubgroup.zmultiples P := by
        rw [← h2P]; exact AddSubgroup.add_mem _ hm hm
      have ⟨hδ2, _⟩ := mult_all_at_node hp hp3 hcase hn hr0 he hc0_eq hc0 hord hm2
      have h3xA : D5 (k + 1) (3 * x ^ 2 + A) := by
        have : 3 * x ^ 2 + A = 2 * a * δ + 3 * δ ^ 2 + e := by dsimp only [a, δ, e]; ring
        rw [this]
        exact d5_add (d5_add
          (by simpa using d5_mul (d5_zero_exp (2 * a)) (d5_of_le (j := k + 1) (by omega) hd.1))
          (by simpa using d5_mul (d5_zero_exp 3) (d5_of_le (j := k + 1) (by omega) (d5_pow hd.1 2))))
          (d5_of_le (j := k + 1) (by omega) he)
      have hld : D5 1 lam := d5_cancel_left (v5Eq_two_mul hyk) (hslope ▸ h3xA)
      have h2 : D5 1 (lam ^ 2 - 3 * r₀) := by
        have : lam ^ 2 - 3 * r₀ = (x₂ - r₀) + 2 * δ := by rw [hx2]; dsimp only [δ]; ring
        rw [this]; exact d5_add hδ2 (by simpa using d5_mul (d5_zero_exp 2) hδ1)
      exact ha_ne (by
        have : D5 1 (lam ^ 2 - a) := by
          have : lam ^ 2 - a = (x₂ - r₀) + 2 * δ := by rw [hx2]; dsimp only [a, δ]; ring
          rw [this]; exact d5_add hδ2 (by simpa using d5_mul (d5_zero_exp 2) hδ1)
        simpa using d5_sub (d5_of_le (j := 1) (by omega) (d5_pow hld 2)) this)
    · exact not_v5Eq_odd_sq (hk ▸ hysq)

/-- Non-split multiplicative reduction at `5` rules out rational prime torsion `p ≥ 17`. -/
lemma nonsplit_mult_impossible {A B r₀ c₀ : ℤ} {p n : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p)
    (hn : 1 ≤ n) (hr0 : ¬ D5 1 r₀) (he : D5 (n + 1) (3 * r₀ ^ 2 + A))
    (hc0_eq : c₀ = r₀ ^ 3 + A * r₀ + B) (hc0 : V5Eq n c₀)
    (hnonsq : ∀ α : ZMod 5, α ^ 2 ≠ ((3 * r₀ : ℤ) : ZMod 5))
    (P : (intCurve A B).Point) (hord : addOrderOf P = p) : False := by
  have hP0 : P ≠ 0 := fun h0 => by simp [h0] at hord; omega
  obtain ⟨x, y, hns, hPeq, hcur⟩ :=
    torsion_int_coords P ⟨p, hp.pos, by rw [← hord]; exact addOrderOf_nsmul_eq_zero P⟩ hP0
  have hm : WeierstrassCurve.Affine.Point.some (x : ℚ) (y : ℚ) hns ∈ AddSubgroup.zmultiples P :=
    ⟨1, by simpa using hPeq⟩
  obtain ⟨d, hd1, hd2, hd⟩ := node_val_lt_half hp (by omega) (Or.inl hp17) hn hr0 he hc0_eq hc0 hord hm
  have hsh := shifted_eq hc0_eq hcur
  set δ := x - r₀; set a := 3 * r₀; set e := 3 * r₀ ^ 2 + A
  have hy_v : V5Eq d y := by
    have ha0 : V5Eq 0 a := v5Eq_zero_of_not_d5 (fun h => hnonsq 0 (by
      rw [zero_pow two_ne_zero, d5_one_iff_zmod.mp h]))
    have hysq : V5Eq (2 * d) (y ^ 2) := by
      rw [hsh]
      have had2 : V5Eq (2 * d) (a * δ ^ 2) := by
        simpa [sq, two_mul] using v5Eq_mul ha0 (v5Eq_mul hd hd)
      have hrest : D5 (2 * d + 1) (δ ^ 3 + e * δ + c₀) :=
        d5_add (d5_add (d5_of_le (by omega) (d5_pow hd.1 3)) (d5_of_le (by omega) (d5_mul he hd.1)))
          (d5_of_le (by omega) hc0.1)
      convert v5Eq_add_left (by omega) had2 hrest using 1; ring
    exact ⟨d5_of_sq hysq.1, fun h => hysq.2 (d5_of_le (j := 2 * d + 1) (by omega) (d5_pow h 2))⟩
  obtain ⟨yu, hyu⟩ := hy_v.1
  obtain ⟨δu, hδu⟩ := hd.1
  have hδu_ne : ¬ D5 1 δu := fun ⟨t, ht⟩ => hd.2 ⟨t, by rw [hδu, ht, pow_succ]; ring⟩
  have hrel : D5 1 (yu ^ 2 - a * δu ^ 2) := by
    have h1 : D5 (2 * d + 1) (y ^ 2 - a * δ ^ 2) := by
      have : y ^ 2 - a * δ ^ 2 = δ ^ 3 + e * δ + c₀ := by linear_combination hsh
      rw [this]
      exact d5_add (d5_add (d5_of_le (by omega) (d5_pow hd.1 3))
        (d5_of_le (by omega) (d5_mul he hd.1))) (d5_of_le (by omega) hc0.1)
    have h2 : (5 : ℤ) ^ (2 * d) * (5 : ℤ) ∣ (5 : ℤ) ^ (2 * d) * (yu ^ 2 - a * δu ^ 2) := by
      have h1' : (5 : ℤ) ^ (2 * d + 1) ∣ y ^ 2 - a * δ ^ 2 := h1
      rw [← pow_succ]
      convert h1' using 1; rw [hyu, hδu]; ring
    exact (mul_dvd_mul_iff_left (by positivity : (5 : ℤ) ^ (2 * d) ≠ 0)).mp h2
  have hz := d5_one_iff_zmod.mp hrel
  push_cast at hz
  have hδu_z : (δu : ZMod 5) ≠ 0 := mt d5_one_iff_zmod.mpr hδu_ne
  exact hnonsq ((yu : ZMod 5) / (δu : ZMod 5)) (by field_simp [hδu_z]; linear_combination hz)

/-- Split multiplicative addition/doubling valuation and sign law. -/
lemma split_double_law {A B r₀ c₀ α₀ : ℤ} {p n d : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hn : 1 ≤ n) (hr0 : ¬ D5 1 r₀) (he : D5 (n + 1) (3 * r₀ ^ 2 + A))
    (hc0_eq : c₀ = r₀ ^ 3 + A * r₀ + B) (hc0 : V5Eq n c₀)
    (hα0 : ¬ D5 1 α₀) (hsq : D5 n (α₀ ^ 2 - 3 * r₀))
    {P : (intCurve A B).Point} (hord : addOrderOf P = p)
    {x y : ℤ} {hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)}
    (hm : WeierstrassCurve.Affine.Point.some (x : ℚ) (y : ℚ) hns ∈ AddSubgroup.zmultiples P)
    (hd1 : 1 ≤ d) (hd2 : 2 * d < n) (hd : V5Eq d (x - r₀))
    (hs1 : D5 (d + 1) (y - α₀ * (x - r₀))) :
    ∃ (x₂ y₂ : ℤ) (h₂ : (intCurve A B).Nonsingular (x₂ : ℚ) (y₂ : ℚ)),
      (2 : ℕ) • (WeierstrassCurve.Affine.Point.some (x : ℚ) (y : ℚ) hns : (intCurve A B).Point) =
        .some (x₂ : ℚ) (y₂ : ℚ) h₂ ∧
      ((4 * d < n ∧ V5Eq (2 * d) (x₂ - r₀) ∧ D5 (2 * d + 1) (y₂ - α₀ * (x₂ - r₀))) ∨
       (n < 4 * d ∧ V5Eq (n - 2 * d) (x₂ - r₀) ∧ D5 (n - 2 * d + 1) (y₂ + α₀ * (x₂ - r₀)))) := by
  set δ := x - r₀; set a := 3 * r₀; set e := 3 * r₀ ^ 2 + A
  have hcur := shifted_eq hc0_eq (intCurve_equation_int hns)
  obtain ⟨hplus, _⟩ := (node_sign hα0 hsq he hc0 hd1 hd2 hd hcur).resolve_right (fun h => h.1.2 hs1)
  have hy_v : V5Eq d y := ⟨by
    have h1 : D5 d (y - α₀ * δ) := d5_of_le (j := d) (by omega) hs1
    have h2 : D5 d (α₀ * δ) := by simpa using d5_mul (d5_zero_exp α₀) hd.1
    simpa [sub_add_cancel] using d5_add h1 h2, fun h =>
      hplus.2 (by
        have h1 : D5 (d + 1) (2 * y - (y - α₀ * δ)) :=
          d5_sub (by simpa using d5_mul (d5_zero_exp 2) h) hs1
        rwa [show 2 * y - (y - α₀ * δ) = y + α₀ * δ by ring] at h1)⟩
  obtain ⟨lam, x₂, y₂, h₂, h2P, hslope, hx2, hy2⟩ :=
    torsion_double_slope_int (not_two_torsion_of_odd (hp.odd_of_ne_two (by omega)) hord hm)
      (tors_of_mem_zmultiples hp hord hm)
  have h2P' : (2 : ℕ) • (WeierstrassCurve.Affine.Point.some (x : ℚ) (y : ℚ) hns : (intCurve A B).Point) =
      .some (x₂ : ℚ) (y₂ : ℚ) h₂ := by rw [two_nsmul]; exact h2P
  have hm2 : WeierstrassCurve.Affine.Point.some (x₂ : ℚ) (y₂ : ℚ) h₂ ∈ AddSubgroup.zmultiples P := by
    rw [← h2P']; exact AddSubgroup.nsmul_mem _ hm 2
  set δ₂ := x₂ - r₀
  have hident : 4 * y ^ 2 * δ₂ = (δ ^ 2 - e) ^ 2 - 4 * c₀ * (2 * δ + a) := by
    have h1 : 2 * y * lam = 3 * δ ^ 2 + 2 * a * δ + e := by dsimp only [a, δ, e] at hslope ⊢; linarith
    have h2 : δ₂ = lam ^ 2 - 2 * δ - a := by dsimp only [δ₂]; rw [hx2]; dsimp only [a, δ]; ring
    linear_combination 4 * y ^ 2 * h2 + (2 * y * lam + 3 * δ ^ 2 + 2 * a * δ + e) * h1 -
      4 * (2 * δ + a) * hcur
  have h4y2 : V5Eq (2 * d) (4 * y ^ 2) := by
    have h4 : V5Eq 0 (4 : ℤ) := ⟨by simp [D5], by norm_num [D5]⟩
    simpa [sq, two_mul] using v5Eq_mul h4 (v5Eq_mul hy_v hy_v)
  have ht1 : V5Eq (4 * d) ((δ ^ 2 - e) ^ 2) := by
    have hsub : V5Eq (2 * d) (δ ^ 2 - e) :=
      v5Eq_sub_left (by omega) (by simpa [sq, two_mul] using v5Eq_mul hd hd) he
    simpa [sq, show 2 * d + 2 * d = 4 * d by omega] using v5Eq_mul hsub hsub
  have ha0 : V5Eq 0 a := v5Eq_zero_of_not_d5 (fun h => hα0 (d5_one_of_sq (by
    simpa using d5_add (d5_of_le (j := 1) hn hsq) h)))
  have ht2 : V5Eq n (-4 * c₀ * (2 * δ + a)) := by
    have h4 : V5Eq 0 (-4 : ℤ) := ⟨by simp [D5], by norm_num [D5]⟩
    have h2da : V5Eq 0 (2 * δ + a) :=
      v5Eq_add_right (j := 0) (k := 1) (by omega)
        (by simpa using d5_mul (d5_zero_exp 2) (d5_of_le (j := 1) hd1 hd.1)) ha0
    simpa using v5Eq_mul (v5Eq_mul h4 hc0) h2da
  have h4d_ne : 4 * d ≠ n := by
    intro heq
    have hδ2_d : D5 (2 * d) δ₂ := d5_cancel_left h4y2 (by
      rw [hident]
      convert d5_add ht1.1 (by rw [heq]; exact ht2.1) using 1 <;> ring)
    have hsplit_r : ∃ α : ZMod 5, α ^ 2 = ((3 * r₀ : ℤ) : ZMod 5) :=
      ⟨(α₀ : ZMod 5), by
        have := d5_one_iff_zmod.mp (d5_of_le hn hsq); push_cast at this; linear_combination this⟩
    obtain ⟨d2, _, hd2_lt, hd2_v⟩ := node_val_lt_half hp hp3 (Or.inr hsplit_r) hn hr0 he hc0_eq hc0 hord hm2
    have : d2 < 2 * d := by omega
    exact hd2_v.2 (d5_of_le (by omega) hδ2_d)
  -- `lam - α₀` satisfies `D5 1 (lam - α₀)`:
  have hsq_n : D5 n (a - α₀ ^ 2) := by simpa using d5_neg hsq
  have hlam_α : D5 1 (lam - α₀) := by
    have h1 : 2 * y * (lam - α₀) = 3 * δ ^ 2 + e + 2 * (a - α₀ ^ 2) * δ - 2 * α₀ * (y - α₀ * δ) := by
      have : 2 * y * lam = 3 * δ ^ 2 + 2 * a * δ + e := by dsimp only [a, δ, e] at hslope ⊢; linarith
      linarith
    have hrhs : D5 (d + 1) (3 * δ ^ 2 + e + 2 * (a - α₀ ^ 2) * δ - 2 * α₀ * (y - α₀ * δ)) := by
      have htA : D5 (d + 1) (3 * δ ^ 2) := by
        simpa using d5_mul (d5_zero_exp 3) (d5_of_le (j := d + 1) (by omega) (d5_pow hd.1 2))
      have htB : D5 (d + 1) e := d5_of_le (j := d + 1) (by omega) he
      have htC : D5 (d + 1) (2 * (a - α₀ ^ 2) * δ) := by
        have hsub1 : D5 1 (a - α₀ ^ 2) := d5_of_le (j := 1) hn hsq_n
        have := d5_mul hsub1 hd.1
        rw [show 1 + d = d + 1 by omega] at this
        simpa [mul_assoc] using d5_mul (d5_zero_exp 2) this
      have htD : D5 (d + 1) (2 * α₀ * (y - α₀ * δ)) := by
        simpa using d5_mul (d5_zero_exp (2 * α₀)) hs1
      exact d5_sub (d5_add (d5_add htA htB) htC) htD
    exact d5_cancel_left (v5Eq_two_mul hy_v) (h1 ▸ hrhs)
  refine ⟨x₂, y₂, h₂, h2P', ?_⟩
  rcases lt_or_gt_of_ne h4d_ne with hlt | hgt
  · left
    have hrhs : V5Eq (4 * d) ((δ ^ 2 - e) ^ 2 - 4 * c₀ * (2 * δ + a)) := by
      have h := v5Eq_add_left (j := 4 * d) (k := n) hlt ht1 ht2.1
      convert h using 1; ring
    have hδ2_v : V5Eq (2 * d) δ₂ :=
      ⟨d5_cancel_left h4y2 (by simpa [show 2 * d + 2 * d = 4 * d by omega, ← hident] using hrhs.1),
       fun h => hrhs.2 (by simpa [show 2 * d + (2 * d + 1) = 4 * d + 1 by omega, ← hident] using d5_mul h4y2.1 h)⟩
    -- Sign: `2 * y * (y₂ - α₀ * δ₂) = ...`
    have hsign : D5 (2 * d + 1) (y₂ - α₀ * δ₂) := by
      have hsub_u : D5 (2 * d) (y - α₀ * δ) := by
        have hpr : (y + α₀ * δ) * (y - α₀ * δ) = δ ^ 3 + (a - α₀ ^ 2) * δ ^ 2 + e * δ + c₀ := by
          linear_combination hcur
        have hd3 : D5 (3 * d) ((y + α₀ * δ) * (y - α₀ * δ)) := by
          rw [hpr]
          have hsq' : D5 d (a - α₀ ^ 2) := d5_of_le (j := d) (by omega) hsq_n
          exact d5_add (d5_add (d5_add (by simpa using d5_pow hd.1 3)
            (by simpa [show d + 2 * d = 3 * d by omega] using d5_mul hsq' (d5_pow hd.1 2)))
            (d5_of_le (j := 3 * d) (by omega) (d5_mul he hd.1)))
            (d5_of_le (j := 3 * d) (by omega) hc0.1)
        exact d5_cancel_left hplus (by simpa [show d + 2 * d = 3 * d by omega] using hd3)
      have hylam : D5 (2 * d + 1) (2 * y * (lam - α₀) - 3 * δ ^ 2 + 2 * α₀ * (y - α₀ * δ)) := by
        have h1 : 2 * y * lam = 3 * δ ^ 2 + 2 * a * δ + e := by dsimp only [a, δ, e] at hslope ⊢; linarith
        have heq : 2 * y * (lam - α₀) - 3 * δ ^ 2 + 2 * α₀ * (y - α₀ * δ) =
            e + 2 * (a - α₀ ^ 2) * δ := by linarith
        rw [heq]
        have hsq' : D5 (d + 1) (a - α₀ ^ 2) := d5_of_le (j := d + 1) (by omega) hsq_n
        exact d5_add (d5_of_le (j := 2 * d + 1) (by omega) he)
          (by simpa [show (d + 1) + d = 2 * d + 1 by omega, mul_assoc] using
            d5_mul (d5_zero_exp 2) (d5_mul hsq' hd.1))
      have h2a_u_eq : D5 (3 * d + 1) (2 * α₀ * (y - α₀ * δ) * δ - δ ^ 3) := by
        have heq : 2 * α₀ * (y - α₀ * δ) * δ - δ ^ 3 =
            -(y - α₀ * δ) ^ 2 + (a - α₀ ^ 2) * δ ^ 2 + e * δ + c₀ := by linear_combination hcur
        rw [heq]
        have hsq' : D5 (d + 1) (a - α₀ ^ 2) := d5_of_le (j := d + 1) (by omega) hsq_n
        exact d5_add (d5_add (d5_add
          (d5_neg (d5_of_le (j := 3 * d + 1) (by omega) (d5_pow hsub_u 2)))
          (by simpa [show (d + 1) + 2 * d = 3 * d + 1 by omega] using d5_mul hsq' (d5_pow hd.1 2)))
          (d5_of_le (j := 3 * d + 1) (by omega) (d5_mul he hd.1)))
          (d5_of_le (j := 3 * d + 1) (by omega) hc0.1)
      have hy_u_eq : D5 (3 * d + 1) (2 * y * (y - α₀ * δ) - δ ^ 3) := by
        have heq : 2 * y * (y - α₀ * δ) - δ ^ 3 =
            (y - α₀ * δ) ^ 2 + (a - α₀ ^ 2) * δ ^ 2 + e * δ + c₀ := by linear_combination hcur
        rw [heq]
        have hsq' : D5 (d + 1) (a - α₀ ^ 2) := d5_of_le (j := d + 1) (by omega) hsq_n
        exact d5_add (d5_add (d5_add
          (d5_of_le (j := 3 * d + 1) (by omega) (d5_pow hsub_u 2))
          (by simpa [show (d + 1) + 2 * d = 3 * d + 1 by omega] using d5_mul hsq' (d5_pow hd.1 2)))
          (d5_of_le (j := 3 * d + 1) (by omega) (d5_mul he hd.1)))
          (d5_of_le (j := 3 * d + 1) (by omega) hc0.1)
      have h4a_d2 : D5 (4 * d + 1) (4 * y ^ 2 * δ₂ - δ ^ 4) := by
        have heq : 4 * y ^ 2 * δ₂ - δ ^ 4 =
            e ^ 2 - 2 * e * δ ^ 2 - 4 * c₀ * (2 * δ + a) := by rw [hident]; ring
        rw [heq]
        have h2e : D5 (4 * d + 1) (2 * e * δ ^ 2) := by
          have he' : D5 (2 * d + 1) e := d5_of_le (j := 2 * d + 1) (by omega) he
          simpa [show (2 * d + 1) + 2 * d = 4 * d + 1 by omega, mul_assoc] using
            d5_mul (d5_zero_exp 2) (d5_mul he' (d5_pow hd.1 2))
        have ht2_pos : D5 n (4 * c₀ * (2 * δ + a)) := by simpa using d5_neg ht2.1
        exact d5_sub (d5_sub (d5_of_le (j := 4 * d + 1) (by omega) (d5_pow he 2)) h2e)
          (d5_of_le (j := 4 * d + 1) (by omega) ht2_pos)
      have h4a_d2' : D5 (2 * d + 1) (4 * α₀ ^ 2 * δ₂ - δ ^ 2) := by
        have h1 : D5 (4 * d + 1) (4 * (y ^ 2 - α₀ ^ 2 * δ ^ 2) * δ₂) := by
          have : y ^ 2 - α₀ ^ 2 * δ ^ 2 = (y - α₀ * δ) * (y + α₀ * δ) := by ring
          rw [this]
          have hprod' : D5 (3 * d) ((y - α₀ * δ) * (y + α₀ * δ)) := by
            simpa [show 2 * d + d = 3 * d by omega] using d5_mul hsub_u hplus.1
          have hprod5 : D5 (5 * d) (4 * ((y - α₀ * δ) * (y + α₀ * δ)) * δ₂) := by
            have := d5_mul (by simpa using d5_mul (d5_zero_exp 4) hprod') hδ2_v.1
            rwa [show 3 * d + 2 * d = 5 * d by omega] at this
          exact d5_of_le (j := 4 * d + 1) (by omega) hprod5
        have h2 : D5 (4 * d + 1) (δ ^ 2 * (4 * α₀ ^ 2 * δ₂ - δ ^ 2)) := by
          convert d5_sub h4a_d2 h1 using 1; ring
        have hδ2v : V5Eq (2 * d) (δ ^ 2) := by simpa [sq, two_mul] using v5Eq_mul hd hd
        exact d5_cancel_left hδ2v (by simpa [show 2 * d + (2 * d + 1) = 4 * d + 1 by omega] using h2)
      have hcomb : 2 * y * (y₂ - α₀ * δ₂) =
          -2 * y * (lam - α₀) * δ₂ + (-4 * α₀ * (y - α₀ * δ) * δ₂) -
            (4 * α₀ ^ 2 * δ₂ - δ ^ 2) * δ +
            (2 * y * (lam - α₀) - 3 * δ ^ 2 + 2 * α₀ * (y - α₀ * δ)) * δ -
            (2 * y * (y - α₀ * δ) - δ ^ 3) -
            (2 * α₀ * (y - α₀ * δ) * δ - δ ^ 3) := by
        have : y₂ = -lam * (δ₂ - δ) - y := by rw [hy2]; dsimp only [δ₂, δ]; ring
        rw [this]; ring
      have hlhs : D5 (3 * d + 1) (2 * y * (y₂ - α₀ * δ₂)) := by
        rw [hcomb]
        have t1 : D5 (3 * d + 1) (-2 * y * (lam - α₀) * δ₂) := by
          have : D5 (d + 1) (2 * y * (lam - α₀)) := by
            simpa [mul_assoc] using d5_mul (d5_zero_exp 2) (d5_mul hy_v.1 hlam_α)
          simpa [show d + 1 + 2 * d = 3 * d + 1 by omega] using d5_mul (d5_neg this) hδ2_v.1
        have t2 : D5 (3 * d + 1) (-4 * α₀ * (y - α₀ * δ) * δ₂) := by
          have h4d : D5 (4 * d) (-4 * α₀ * (y - α₀ * δ) * δ₂) := by
            have := d5_mul (d5_zero_exp (-4 * α₀)) (d5_mul hsub_u hδ2_v.1)
            simpa [show 2 * d + 2 * d = 4 * d by omega, mul_assoc] using this
          exact d5_of_le (j := 3 * d + 1) (by omega) h4d
        have t3 : D5 (3 * d + 1) ((4 * α₀ ^ 2 * δ₂ - δ ^ 2) * δ) := by
          simpa [show 2 * d + 1 + d = 3 * d + 1 by omega] using d5_mul h4a_d2' hd.1
        have t4 : D5 (3 * d + 1) ((2 * y * (lam - α₀) - 3 * δ ^ 2 + 2 * α₀ * (y - α₀ * δ)) * δ) := by
          simpa [show 2 * d + 1 + d = 3 * d + 1 by omega] using d5_mul hylam hd.1
        exact d5_sub (d5_sub (d5_add (d5_sub (d5_add t1 t2) t3) t4) hy_u_eq) h2a_u_eq
      exact d5_cancel_left (v5Eq_two_mul hy_v) (by simpa [show d + (2 * d + 1) = 3 * d + 1 by omega] using hlhs)
    exact ⟨hlt, hδ2_v, hsign⟩
  · right
    have hrhs : V5Eq n ((δ ^ 2 - e) ^ 2 - 4 * c₀ * (2 * δ + a)) := by
      have h := v5Eq_add_right (j := n) (k := 4 * d) hgt ht1.1 ht2
      convert h using 1; ring
    have hδ2_v : V5Eq (n - 2 * d) δ₂ :=
      ⟨d5_cancel_left h4y2 (by simpa [show 2 * d + (n - 2 * d) = n by omega] using hident ▸ hrhs.1),
       fun h => hrhs.2 (hident ▸ (by simpa [show 2 * d + (n - 2 * d + 1) = n + 1 by omega] using d5_mul h4y2.1 h))⟩
    have hsign : D5 (n - 2 * d + 1) (y₂ + α₀ * δ₂) := by
      have heq : y₂ + α₀ * δ₂ = -(lam - α₀) * δ₂ + (lam - α₀) * δ - (y - α₀ * δ) := by
        have : y₂ = -lam * (δ₂ - δ) - y := by rw [hy2]; dsimp only [δ₂, δ]; ring
        rw [this]; ring
      have hsub_u : D5 (min (2 * d) (n - d)) (y - α₀ * δ) := by
        have hpr : (y + α₀ * δ) * (y - α₀ * δ) = δ ^ 3 + (a - α₀ ^ 2) * δ ^ 2 + e * δ + c₀ := by
          linear_combination hcur
        have hd3 : D5 (d + min (2 * d) (n - d)) ((y + α₀ * δ) * (y - α₀ * δ)) := by
          rw [hpr]
          exact d5_add (d5_add (d5_add
            (d5_of_le (j := d + min (2 * d) (n - d)) (by omega) (d5_pow hd.1 3))
            (d5_of_le (j := d + min (2 * d) (n - d)) (by omega) (d5_mul hsq_n (d5_pow hd.1 2))))
            (d5_of_le (j := d + min (2 * d) (n - d)) (by omega) (d5_mul he hd.1)))
            (d5_of_le (j := d + min (2 * d) (n - d)) (by omega) hc0.1)
        exact d5_cancel_left hplus hd3
      have hlam_d : D5 (min d (n - 2 * d)) (lam - α₀) := by
        have h1 : 2 * y * (lam - α₀) = 3 * δ ^ 2 + e + 2 * (a - α₀ ^ 2) * δ - 2 * α₀ * (y - α₀ * δ) := by
          have : 2 * y * lam = 3 * δ ^ 2 + 2 * a * δ + e := by dsimp only [a, δ, e] at hslope ⊢; linarith
          linarith
        have hmin_eq : d + min d (n - 2 * d) = min (2 * d) (n - d) := by omega
        have hterm1 : D5 (2 * d) (3 * δ ^ 2) := by
          simpa using d5_mul (d5_zero_exp 3) (d5_pow hd.1 2)
        have hterm3 : D5 (n + d) (2 * (a - α₀ ^ 2) * δ) := by
          simpa [mul_assoc] using d5_mul (d5_zero_exp 2) (d5_mul hsq_n hd.1)
        have hterm4 : D5 (min (2 * d) (n - d)) (2 * α₀ * (y - α₀ * δ)) := by
          simpa using d5_mul (d5_zero_exp (2 * α₀)) hsub_u
        have hrhs' : D5 (d + min d (n - 2 * d))
            (3 * δ ^ 2 + e + 2 * (a - α₀ ^ 2) * δ - 2 * α₀ * (y - α₀ * δ)) :=
          d5_sub (d5_add (d5_add
            (d5_of_le (j := d + min d (n - 2 * d)) (by omega) hterm1)
            (d5_of_le (j := d + min d (n - 2 * d)) (by omega) he))
            (d5_of_le (j := d + min d (n - 2 * d)) (by omega) hterm3))
            (d5_of_le (j := d + min d (n - 2 * d)) (by omega) hterm4)
        exact d5_cancel_left (v5Eq_two_mul hy_v) (h1 ▸ hrhs')
      rw [heq]
      have ht1' : D5 (n - 2 * d + 1) (-(lam - α₀) * δ₂) :=
        d5_of_le (j := n - 2 * d + 1) (by omega) (d5_mul (d5_neg hlam_α) hδ2_v.1)
      have ht2' : D5 (n - 2 * d + 1) ((lam - α₀) * δ) :=
        d5_of_le (j := n - 2 * d + 1) (by omega) (d5_mul hlam_d hd.1)
      have ht3' : D5 (n - 2 * d + 1) (y - α₀ * δ) :=
        d5_of_le (j := n - 2 * d + 1) (by omega) hsub_u
      exact d5_sub (d5_add ht1' ht2') ht3'
    exact ⟨hgt, hδ2_v, hsign⟩

end MultiplicativeFiveAdic

end CoreHilbert
