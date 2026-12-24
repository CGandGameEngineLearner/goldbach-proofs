import Mathlib
import Conjectures.CenterManuscripts.MazurTateThirtyFiveObstruction.TateBase

namespace X35

open Kubert WeierstrassCurve.Affine

private theorem normalize {W : WeierstrassCurve ℚ} {p : ℕ}
    (hp : Nat.Prime p) (hlt : 3 < p) {P : W.toAffine.Point} (hne : P ≠ 0) (h : p • P = 0) :
    ∃ (b c u : ℚ) (_ : u ≠ 0) (_ : b ≠ 0)
      (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0),
      p • Point.some 0 0 h00 = 0 ∧
      u^12*W.Δ = (tateNormalCurve b c).Δ ∧ u^4*W.c₄ = (tateNormalCurve b c).c₄ := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have ho := addOrderOf_eq_prime h hne
  have hl (m : ℕ) (hm : 0 < m) (hm' : m ≤ 3) : m • P ≠ 0 := by
    intro he
    have := Nat.le_of_dvd hm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr he)
    omega
  have h2 : P + P ≠ 0 := by rw [← two_nsmul]; exact hl 2 (by decide) (by decide)
  have h3 : P + P + P ≠ 0 := by
    rw [show P+P+P = (3:ℕ) • P by abel]
    exact hl 3 (by decide) (by decide)
  obtain ⟨b,c,u,hu,hb,h00,e,hP,hD,hC,_⟩ := exists_tateNormalCurve_scaled W P h2 h3
  refine ⟨b,c,u,hu,hb,h00,?_,hD,hC⟩
  rw [← hP, ← map_nsmul, h, map_zero]

private theorem clear_j {x y u A B : ℚ} (hu : u ≠ 0)
    (he : A*(u^12*x) = B*(u^4*y)^3) : A*x = B*y^3 := by
  apply mul_left_cancel₀ (pow_ne_zero 12 hu)
  linear_combination he

private theorem five_Δ (b : ℚ) :
    (tateNormalCurve b b).Δ = b^5*(b^2-11*b-1) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, tateNormalCurve]
  ring

private theorem five_c₄ (b : ℚ) :
    (tateNormalCurve b b).c₄ = b^4 - 12*b^3 + 14*b^2 + 12*b + 1 := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, tateNormalCurve]
  ring

private theorem five_parameter {W : WeierstrassCurve ℚ} (hΔ : W.Δ ≠ 0)
    {P : W.toAffine.Point} (hne : P ≠ 0) (h : (5:ℕ) • P = 0) :
    ∃ a : ℚ, a ≠ 0 ∧ (a^2+10*a+5)^3*W.Δ = a*W.c₄^3 := by
  obtain ⟨b,c,u,hu,hb,h00,h5,hD,hC⟩ := normalize (by decide) (by decide) hne h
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
  refine ⟨(b^2-11*b-1)/b, div_ne_zero hn hb, clear_j hu ?_⟩
  rw [hD, hC, five_Δ, five_c₄]
  field_simp
  ring

private theorem seven_parameter {W : WeierstrassCurve ℚ} (hΔ : W.Δ ≠ 0)
    {P : W.toAffine.Point} (hne : P ≠ 0) (h : (7:ℕ) • P = 0) :
    ∃ a : ℚ, a ≠ 0 ∧ (a^2+13*a+49)*(a^2+5*a+1)^3*W.Δ = a*W.c₄^3 := by
  obtain ⟨b,c,u,hu,hb,h00,h7,hD,hC⟩ := normalize (by decide) (by decide) hne h
  obtain ⟨hc,hr⟩ := orderSeven_tate_relation b c hb h00 (Point.some_ne_zero _) h7
  obtain ⟨d,hd0,hd1,rfl,rfl⟩ := orderSeven_parametrization b c hb hc hr
  have hn : d^3-8*d^2+5*d+1 ≠ 0 := by
    intro hk
    apply mul_ne_zero (pow_ne_zero 12 hu) hΔ
    rw [hD, orderSeven_Δ, hk, mul_zero]
  have hdd := mul_ne_zero hd0 (sub_ne_zero.mpr hd1)
  refine ⟨(d^3-8*d^2+5*d+1)/(d*(d-1)), div_ne_zero hn hdd, clear_j hu ?_⟩
  rw [hD, hC, orderSeven_Δ, orderSeven_c₄]
  field_simp [sub_ne_zero.mpr hd1]
  ring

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
    (hx : ∀ i : ℕ, i ≤ 15 → (site b c i).1 ≠ 0) (n : ℕ) (hn : n ≤ 16) :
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
    (hx : ∀ i : ℕ, i ≤ 15 → (site b c i).1 ≠ 0)
    (hy : (site b c 15).1 = (site b c 16).1) :
    let P := Point.some 0 0 h00
    (35:ℕ) • P = 0 ∧ (5:ℕ) • P ≠ 0 ∧ (7:ℕ) • P ≠ 0 := by
  intro P
  obtain ⟨h15,e15⟩ := coordinates hb h00 hx 15 (by decide)
  obtain ⟨h16,e16⟩ := coordinates hb h00 hx 16 (by decide)
  have hm : (17:ℕ) • P = (18:ℕ) • P ∨ (17:ℕ) • P = -((18:ℕ) • P) := by
    change (15+2:ℕ) • P = (16+2:ℕ) • P ∨ (15+2:ℕ) • P = -((16+2:ℕ) • P)
    rw [e15, e16]
    exact Point.X_eq_iff.mp hy
  refine ⟨?_, ?_, ?_⟩
  · rcases hm with h | h
    · exfalso
      apply Point.some_ne_zero h00
      change P = 0
      calc
        P = (18:ℕ) • P - (17:ℕ) • P := by abel
        _ = 0 := by rw [h, sub_self]
    · rw [show (35:ℕ) = 17+18 by decide, add_nsmul, h, neg_add_cancel]
  · obtain ⟨h3,e3⟩ := coordinates hb h00 hx 3 (by decide)
    change (3+2:ℕ) • P ≠ 0
    rw [e3]
    exact Point.some_ne_zero h3
  · obtain ⟨h5,e5⟩ := coordinates hb h00 hx 5 (by decide)
    change (5+2:ℕ) • P ≠ 0
    rw [e5]
    exact Point.some_ne_zero h5

theorem parameters (b c : ℚ) :
    let W : WeierstrassCurve ℚ := ⟨1-c,-b,-b,0,0⟩
    b ≠ 0 → W.Δ ≠ 0 →
    let step : ℚ × ℚ → ℚ × ℚ := fun p =>
      let m := p.2 / p.1
      let x := m^2 + (1-c)*m + b - p.1
      (x,b-(m+1-c)*x)
    let X : ℕ → ℚ := fun i => ((step^[i]) (b,b*c)).1
    ((∀ i : ℕ, i ≤ 15 → X i ≠ 0) ∧ X 15 = X (15+1)) →
    ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ (a^2+10*a+5)^3*b = a*(b^2+13*b+49)*(b^2+5*b+1)^3 := by
  intro W hb hΔ step X he
  change (tateNormalCurve b c).Δ ≠ 0 at hΔ
  have h00 := tateNormalCurve_nonsingular_origin b c hb
  obtain ⟨h35,h5,h7⟩ := torsion hb h00 he.1 he.2
  obtain ⟨u,hu,eu⟩ := five_parameter hΔ h7 (by rw [← mul_smul]; exact h35)
  obtain ⟨v,hv,ev⟩ := seven_parameter hΔ h5 (by rw [← mul_smul]; exact h35)
  refine ⟨u,v,hu,hv,?_⟩
  apply mul_right_cancel₀ hΔ
  linear_combination v * eu - u * ev

end X35
