import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.TateBase

namespace M25

open Kubert WeierstrassCurve.Affine

abbrev E (c : ℚ) := tateNormalCurve c c

def HasLift : Prop :=
  ∃ (c : ℚ) (_ : c ≠ 0) (_ : c^2-11*c-1 ≠ 0)
    (h00 : (E c).toAffine.Nonsingular 0 0) (P : (E c).toAffine.Point),
    (5:ℕ) • P = Point.some 0 0 h00 ∧ (25:ℕ) • P = 0

private theorem five_Δ (b : ℚ) :
    (tateNormalCurve b b).Δ = b^5*(b^2-11*b-1) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, tateNormalCurve]
  ring

private theorem lift_of_torsion {W : WeierstrassCurve ℚ}
    (hΔ : W.Δ ≠ 0) {P : W.toAffine.Point} (h25 : (25:ℕ) • P = 0)
    (hne : (5:ℕ) • P ≠ 0) : HasLift := by
  let Q := (5:ℕ) • P
  have h : (5:ℕ) • Q = 0 := by rw [show Q = (5:ℕ) • P from rfl, ← mul_smul]; exact h25
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ho := addOrderOf_eq_prime h hne
  have hl (m : ℕ) (hm : 0 < m) (hm' : m ≤ 3) : m • Q ≠ 0 := by
    intro he
    have := Nat.le_of_dvd hm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr he)
    omega
  have h2 : Q+Q ≠ 0 := by rw [← two_nsmul]; exact hl 2 (by decide) (by decide)
  have h3 : Q+Q+Q ≠ 0 := by
    rw [show Q+Q+Q = (3:ℕ) • Q by abel]
    exact hl 3 (by decide) (by decide)
  obtain ⟨b,c,u,hu,hb,h00,e,hP,hD,_⟩ := exists_tateNormalCurve_scaled W Q h2 h3
  have h5 : (5:ℕ) • Point.some 0 0 h00 = 0 := by rw [← hP, ← map_nsmul, h, map_zero]
  obtain ⟨h₂,h2⟩ := two_nsmul_origin_coordinates b c hb h00
  obtain ⟨h₃,h3⟩ := three_nsmul_origin_coordinates b c hb h00
  have hbc : b = c := by
    apply (Point.X_eq_iff (h₁ := h₂) (h₂ := h₃)).mpr
    right
    rw [← h2, ← h3]
    apply eq_neg_of_add_eq_zero_left
    rw [← add_nsmul]
    exact h5
  subst c
  have hn : b^2-11*b-1 ≠ 0 := by
    intro hk
    apply mul_ne_zero (pow_ne_zero 12 hu) hΔ
    rw [hD, five_Δ, hk, mul_zero]
  exact ⟨b,hb,hn,h00,e P,(map_nsmul e 5 P).symm.trans hP,
    (map_nsmul e 25 P).symm.trans (by rw [h25, map_zero])⟩

private def step (b c : ℚ) (p : ℚ × ℚ) : ℚ × ℚ :=
  let m := p.2 / p.1
  let x := m^2 + (1-c)*m + b - p.1
  (x,b-(m+1-c)*x)

private def site (b c : ℚ) (n : ℕ) : ℚ × ℚ := (step b c)^[n] (b,b*c)

private theorem at_step (b c : ℚ) (p : ℚ × ℚ) (hp : p.1 ≠ 0) :
    step b c p = (tateNextX b c p.1 p.2, tateNextY b c p.1 p.2) := by
  refine Prod.ext rfl ?_
  simp only [step, tateNextY, tateNextX]
  field_simp
  ring

private theorem coordinates {b c : ℚ} (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (hx : ∀ i : ℕ, i ≤ 10 → (site b c i).1 ≠ 0) (n : ℕ) (hn : n ≤ 11) :
    ∃ h : (tateNormalCurve b c).toAffine.Nonsingular (site b c n).1 (site b c n).2,
      (n+2) • Point.some 0 0 h00 = Point.some (site b c n).1 (site b c n).2 h := by
  induction n with
  | zero => exact two_nsmul_origin_coordinates b c hb h00
  | succ n ih =>
    obtain ⟨hp,he⟩ := ih (by omega)
    have hpn := hx n (by omega)
    obtain ⟨hr,hr'⟩ := add_origin_coordinates b c _ _ hpn hp h00
    have hstep : site b c n.succ = step b c (site b c n) :=
      Function.iterate_succ_apply' _ _ _
    rw [hstep, at_step _ _ _ hpn]
    refine ⟨hr, ?_⟩
    rw [show n.succ+2 = (n+2)+1 by omega, add_nsmul, he, one_nsmul]
    exact hr'

private theorem torsion {b c : ℚ} (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (hx : ∀ i : ℕ, i ≤ 10 → (site b c i).1 ≠ 0)
    (hy : (site b c 10).1 = (site b c 11).1) :
    let P := Point.some 0 0 h00
    (25:ℕ) • P = 0 ∧ (5:ℕ) • P ≠ 0 := by
  intro P
  obtain ⟨h10,e10⟩ := coordinates hb h00 hx 10 (by decide)
  obtain ⟨h11,e11⟩ := coordinates hb h00 hx 11 (by decide)
  have hm : (12:ℕ) • P = (13:ℕ) • P ∨ (12:ℕ) • P = -((13:ℕ) • P) := by
    change (10+2:ℕ) • P = (11+2:ℕ) • P ∨ (10+2:ℕ) • P = -((11+2:ℕ) • P)
    rw [e10, e11]
    exact Point.X_eq_iff.mp hy
  refine ⟨?_, ?_⟩
  · rcases hm with h | h
    · exfalso
      apply Point.some_ne_zero h00
      change P = 0
      calc
        P = (13:ℕ) • P - (12:ℕ) • P := by abel
        _ = 0 := by rw [h, sub_self]
    · rw [show (25:ℕ) = 12+13 by decide, add_nsmul, h, neg_add_cancel]
  · obtain ⟨h3,e3⟩ := coordinates hb h00 hx 3 (by decide)
    change (3+2:ℕ) • P ≠ 0
    rw [e3]
    exact Point.some_ne_zero h3

theorem reduction (b c : ℚ) :
    let W : WeierstrassCurve ℚ := ⟨1-c,-b,-b,0,0⟩
    b ≠ 0 → W.Δ ≠ 0 →
    let step : ℚ × ℚ → ℚ × ℚ := fun p =>
      let m := p.2 / p.1
      let x := m^2 + (1-c)*m + b - p.1
      (x,b-(m+1-c)*x)
    let X : ℕ → ℚ := fun i => ((step^[i]) (b,b*c)).1
    ((∀ i : ℕ, i ≤ 10 → X i ≠ 0) ∧ X 10 = X (10+1)) →
    HasLift := by
  intro W hb hΔ step X he
  change (tateNormalCurve b c).Δ ≠ 0 at hΔ
  have h00 := tateNormalCurve_nonsingular_origin b c hb
  obtain ⟨h25,h5⟩ := torsion hb h00 he.1 he.2
  exact lift_of_torsion hΔ h25 h5

end M25
