import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.VeluStrip
import Mathlib.Tactic.NormNum

namespace VeluStrip

section Witnesses

/-- Verified `p = 3` witness over `ℚ`: Mordell curve `y^2 = x^3 + 1`, `3`-torsion point `(0, 1)`,
quotient `y^2 = x^3 - 27`, and non-kernel point `(2, 3)`. -/
theorem witness_p3_mordell :
    ∃ G : VeluKernel (0 : ℚ) 1,
      G.pos = {(0, 1)} ∧
      veluA (0 : ℚ) G.pos = 0 ∧
      veluB (0 : ℚ) 1 G.pos = -27 ∧
      shortDisc (veluA (0 : ℚ) G.pos) (veluB (0 : ℚ) 1 G.pos) ≠ 0 ∧
      shortEq (veluA (0 : ℚ) G.pos) (veluB (0 : ℚ) 1 G.pos)
        (veluX (0 : ℚ) G.pos 2) (veluY (0 : ℚ) G.pos 2 3) := by
  have hΔ : shortDisc (0 : ℚ) 1 ≠ 0 := by norm_num [shortDisc]
  have hns : (shortCurve (0 : ℚ) 1).toAffine.Nonsingular 0 1 :=
    shortCurve_nonsingular_of_disc_ne hΔ (by norm_num [shortEq])
  let P : (shortCurve (0 : ℚ) 1).toAffine.Point := .some 0 1 hns
  have h2P : P + P = -P := by
    have := WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := hns)
      (by rw [shortCurve_negY]; norm_num)
    rw [this, WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
    constructor <;> simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, shortCurve] <;> norm_num
  have h3P : (3 : ℤ) • P = 0 := by
    rw [show (3 : ℤ) • P = (P + P) + P by abel, h2P, neg_add_cancel]
  let G : VeluKernel (0 : ℚ) 1 :=
    { grp := AddSubgroup.zmultiples P
      pts := {0, P, -P}
      mem_pts := fun Q => ⟨fun hQ => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
          rcases hQ with rfl | rfl | rfl
          · exact AddSubgroup.zero_mem _
          · exact ⟨1, by simp⟩
          · exact ⟨-1, by simp⟩,
        fun ⟨m, hm⟩ => by
          subst hm; dsimp only
          have heq : m • P = (m % 3) • P := by
            conv_lhs => rw [← Int.mul_ediv_add_emod m 3]
            rw [add_zsmul, mul_comm, mul_zsmul, h3P, zsmul_zero, zero_add]
          rw [heq]; simp only [Finset.mem_insert, Finset.mem_singleton]
          have hrem : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
          rcases hrem with hr | hr | hr <;> rw [hr]
          · left; simp
          · right; left; simp
          · right; right; rw [show (2 : ℤ) • P = P + P by abel, h2P]⟩
      pos := {(0, 1)}
      pos_ns := fun Q hQ => by simp at hQ; subst hQ; exact hns
      pos_y_ne := fun Q hQ => by simp at hQ; subst hQ; norm_num
      pos_x_inj := fun Q₁ hQ₁ Q₂ hQ₂ _ => by simp at hQ₁ hQ₂; rw [hQ₁, hQ₂]
      pos_mem_grp := fun Q hQ => by simp at hQ; subst hQ; exact ⟨1, by simp [P]⟩
      grp_cover := fun Q ⟨m, hm⟩ => by
        subst hm; dsimp only
        have heq : m • P = (m % 3) • P := by
          conv_lhs => rw [← Int.mul_ediv_add_emod m 3]
          rw [add_zsmul, mul_comm, mul_zsmul, h3P, zsmul_zero, zero_add]
        rw [heq]
        have hrem : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
        rcases hrem with hr | hr | hr <;> rw [hr]
        · exact Or.inl (by simp)
        · exact Or.inr ⟨(0, 1), by simp, hns, Or.inl (by simp [P])⟩
        · exact Or.inr ⟨(0, 1), by simp, hns, Or.inr (by
            rw [show (2 : ℤ) • P = P + P by abel, h2P])⟩ }
  refine ⟨G, rfl, ?_, ?_, velu_disc_ne_zero G hΔ,
    velu_on_curve G (by norm_num [shortEq]) (by simp [G])⟩
  · norm_num [G, veluA, veluV, veluGx]
  · norm_num [G, veluB, veluW, veluU, veluGy, veluV, veluGx]

/-- Verified `p = 7` witness over `ℚ`: `y^2 = x^3 - 43*x + 166`, `7`-torsion point `(-5, -16)`,
quotient `y^2 = x^3 - 3403*x - 83834`, and curve preservation at `x = 1` over `ℚ`. -/
theorem witness_p7_tate :
    ∃ G : VeluKernel (-43 : ℚ) 166,
      G.pos = {(-5, -16), (11, 32), (3, -8)} ∧
      veluA (-43 : ℚ) G.pos = -3403 ∧
      veluB (-43 : ℚ) 166 G.pos = -83834 ∧
      shortDisc (veluA (-43 : ℚ) G.pos) (veluB (-43 : ℚ) 166 G.pos) ≠ 0 := by
  have hΔ : shortDisc (-43 : ℚ) 166 ≠ 0 := by norm_num [shortDisc]
  have hns1 : (shortCurve (-43 : ℚ) 166).toAffine.Nonsingular (-5) (-16) :=
    shortCurve_nonsingular_of_disc_ne hΔ (by norm_num [shortEq])
  have hns2 : (shortCurve (-43 : ℚ) 166).toAffine.Nonsingular 11 32 :=
    shortCurve_nonsingular_of_disc_ne hΔ (by norm_num [shortEq])
  have hns3 : (shortCurve (-43 : ℚ) 166).toAffine.Nonsingular 3 (-8) :=
    shortCurve_nonsingular_of_disc_ne hΔ (by norm_num [shortEq])
  let P1 : (shortCurve (-43 : ℚ) 166).toAffine.Point := .some (-5) (-16) hns1
  let P2 : (shortCurve (-43 : ℚ) 166).toAffine.Point := .some 11 32 hns2
  let P3 : (shortCurve (-43 : ℚ) 166).toAffine.Point := .some 3 (-8) hns3
  have h2 : P1 + P1 = P2 := by
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := hns1)
      (by rw [shortCurve_negY]; norm_num), WeierstrassCurve.Affine.Point.some.injEq]
    constructor <;> simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, shortCurve] <;> norm_num
  have h3 : P2 + P1 = P3 := by
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := hns2) (h₂ := hns1) (by norm_num),
      WeierstrassCurve.Affine.Point.some.injEq]
    constructor <;> simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, shortCurve] <;> norm_num
  have h4 : P3 + P1 = -P3 := by
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := hns3) (h₂ := hns1) (by norm_num),
      WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
    constructor <;> simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, shortCurve] <;> norm_num
  have h7 : (7 : ℤ) • P1 = 0 := by
    have h4' : (4 : ℤ) • P1 = -((3 : ℤ) • P1) := by
      calc (4 : ℤ) • P1 = ((P1 + P1) + P1) + P1 := by abel
        _ = -P3 := by rw [h2, h3, h4]
        _ = -((P1 + P1) + P1) := by rw [h2, h3]
        _ = -((3 : ℤ) • P1) := by abel
    calc (7 : ℤ) • P1 = (4 : ℤ) • P1 + (3 : ℤ) • P1 := by abel
      _ = 0 := by rw [h4', neg_add_cancel]
  have hcover : ∀ P ∈ AddSubgroup.zmultiples P1, P = 0 ∨
      ∃ Q ∈ ({(-5, -16), (11, 32), (3, -8)} : Finset (ℚ × ℚ)),
        ∃ h : (shortCurve (-43 : ℚ) 166).toAffine.Nonsingular Q.1 Q.2,
          P = .some Q.1 Q.2 h ∨ P = -.some Q.1 Q.2 h := by
    rintro _ ⟨m, rfl⟩; dsimp only
    have heq : m • P1 = (m % 7) • P1 := by
      conv_lhs => rw [← Int.mul_ediv_add_emod m 7]
      rw [add_zsmul, mul_comm, mul_zsmul, h7, zsmul_zero, zero_add]
    have hneg_eq : ∀ k : ℤ, (7 - k) • P1 = -(k • P1) := fun k => by
      exact add_eq_zero_iff_eq_neg.mp (by rw [← add_zsmul, show 7 - k + k = 7 by omega, h7])
    have hr : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨
        m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by omega
    rw [heq]; rcases hr with h | h | h | h | h | h | h <;> rw [h]
    · exact Or.inl (by simp)
    · exact Or.inr ⟨(-5, -16), by simp, hns1, Or.inl (by simp [P1])⟩
    · exact Or.inr ⟨(11, 32), by simp, hns2, Or.inl (by rw [show (2 : ℤ) • P1 = P1 + P1 by abel, h2])⟩
    · exact Or.inr ⟨(3, -8), by simp, hns3, Or.inl (by rw [show (3 : ℤ) • P1 = (P1 + P1) + P1 by abel, h2, h3])⟩
    · exact Or.inr ⟨(3, -8), by simp, hns3, Or.inr (by
        rw [show (4 : ℤ) = 7 - 3 by norm_num, hneg_eq, show (3 : ℤ) • P1 = (P1 + P1) + P1 by abel, h2, h3])⟩
    · exact Or.inr ⟨(11, 32), by simp, hns2, Or.inr (by
        rw [show (5 : ℤ) = 7 - 2 by norm_num, hneg_eq, show (2 : ℤ) • P1 = P1 + P1 by abel, h2])⟩
    · exact Or.inr ⟨(-5, -16), by simp, hns1, Or.inr (by
        rw [show (6 : ℤ) = 7 - 1 by norm_num, hneg_eq]; simp [P1])⟩
  let G : VeluKernel (-43 : ℚ) 166 :=
    { grp := AddSubgroup.zmultiples P1
      pts := {0, P1, P2, P3, -P3, -P2, -P1}
      mem_pts := fun Q => ⟨fun hQ => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
          rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact AddSubgroup.zero_mem _
          · exact ⟨1, by simp⟩
          · exact ⟨2, by dsimp only; rw [show (2 : ℤ) • P1 = P1 + P1 by abel, h2]⟩
          · exact ⟨3, by dsimp only; rw [show (3 : ℤ) • P1 = (P1 + P1) + P1 by abel, h2, h3]⟩
          · exact ⟨4, by dsimp only; rw [show (4 : ℤ) • P1 = ((P1 + P1) + P1) + P1 by abel, h2, h3, h4]⟩
          · exact ⟨-2, by dsimp only; rw [neg_zsmul, show (2 : ℤ) • P1 = P1 + P1 by abel, h2]⟩
          · exact ⟨-1, by simp⟩,
        fun hQ => by
          rcases hcover Q hQ with rfl | ⟨R, hR, _, rfl | rfl⟩
          · simp
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hR ⊢
            rcases hR with rfl | rfl | rfl <;> simp [P1, P2, P3]
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hR ⊢
            rcases hR with rfl | rfl | rfl <;> simp [P1, P2, P3]⟩
      pos := {(-5, -16), (11, 32), (3, -8)}
      pos_ns := fun Q hQ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
        rcases hQ with rfl | rfl | rfl
        · exact hns1
        · exact hns2
        · exact hns3
      pos_y_ne := fun Q hQ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
        rcases hQ with rfl | rfl | rfl <;> norm_num
      pos_x_inj := fun Q₁ hQ₁ Q₂ hQ₂ hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hQ₁ hQ₂
        rcases hQ₁ with rfl | rfl | rfl <;> rcases hQ₂ with rfl | rfl | rfl
        all_goals first | rfl | norm_num at hx
      pos_mem_grp := fun Q hQ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
        rcases hQ with rfl | rfl | rfl
        · exact ⟨1, by simp [P1]⟩
        · exact ⟨2, by dsimp only; rw [show (2 : ℤ) • P1 = P1 + P1 by abel, h2]⟩
        · exact ⟨3, by dsimp only; rw [show (3 : ℤ) • P1 = (P1 + P1) + P1 by abel, h2, h3]⟩
      grp_cover := hcover }
  refine ⟨G, rfl, ?_, ?_, velu_disc_ne_zero G hΔ⟩
  · norm_num [G, veluA, veluV, veluGx]
  · norm_num [G, veluB, veluW, veluU, veluGy, veluV, veluGx]

end Witnesses

end VeluStrip
