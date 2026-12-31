import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Multiples
-- SPDX-License-Identifier: Apache-2.0

/-! ### AvgBase -/

/-! Initialization by the individual Weil estimate on the sparse interval. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open WattEnergy
namespace Line
variable {l : Line}


lemma kp_real (l : Line) : 1 ≤ (l.k:ℝ) := by exact_mod_cast l.kp

lemma initial {Q u X Y T : ℝ} (hq : 0 < Q) (hu : 0 < u) (hx : l.M ≤ X)
    (ha : (l.A:ℝ) ≤ X) (hs : X ≤ Y) (hr : 4*u^2 ≤ Y) (ht : Allowance Y T) :
    l.Grade Q (u^2) (5760*T^3*(Q+X^2*u)) := by
  intro e he he' x i t B hB
  have hx' := l.mp.trans_le hx
  have hy := ht.pos
  have hp := e.area_pos
  have hm := l.mp
  let a := l.edge x e he
  let d := t.batch a i
  have hh (v : ℕ) (hv : v ∈ span Q) : power a i t B (l.stage v) ≤
      720*e.area*T^3*l.M*(1+X^2*u/Q) := by
    let L := l.stage v
    have hl : Q ≤ (L.q:ℝ) := by
      dsimp only [L]
      rw [stage_q _ (span_iff.mp hv).1,Nat.cast_mul]
      exact (span_iff.mp hv).2.1.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) l.kp_real)
    have hg : Real.sqrt (gfac L.q l.A) ≤ X := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨hx'.le,(Nat.cast_le.mpr (Nat.gcd_le_right _ l.ap)).trans
        (ha.trans (le_self_pow₀ (l.one.trans hx) (by decide : 2 ≠ 0)))⟩
    have hs' : d.Sparse l.A l.M := a.sparse i (t.meas a i) zero_le_one
    have hcost : e.cost L l.A l.M ≤ 1+X^2*u/Q := by
      rw [Strip.cost,he',Real.sqrt_sq hu.le]
      refine add_le_add le_rfl ((min_le_right ..).trans ?_)
      rw [pow_two]
      gcongr
    rw [power,same_corr (L:=L) rfl 0]
    have hd : 0 ≤ d.power := d.nn
    change ‖(L.window 0 B).corr i i d.signal d.signal‖ ≤ _
    refine (hs'.sieve L 0 hm.le hB ht l.ap (ha.trans hs) (by change 4*e.area ≤ Y; rwa [he'])).trans ?_
    have hb : d.power ≤ l.M := l.batch_le x e he t i
    change 720*e.area*T^3*d.power*e.cost L l.A l.M ≤ _
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) hcost
      (zero_le_one.trans (e.cost_one _ _ hm.le)) (by positivity)
  have h₀ : 1 ≤ (1+|x.u|)^2 := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  have h₁ : 1 ≤ (1+|t.w|)^2 := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  refine (sum_le_card_nsmul _ _ _ hh).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (span_card hq.le) (by positivity)).trans ?_
  change _ ≤ e.area * (l.M*(5760*T^3*(Q+X^2*u))*(1+|x.u|)^2)*(1+|t.w|)^2
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h₁)
  rw [←mul_assoc e.area]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h₀)
  exact le_of_eq (by field_simp; norm_num)

end Line
end MovingPlane.Average
end

/-! ### AvgBounds -/

/-! Common constants for the two finite inductions. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open WattEnergy
namespace Line
variable {l : Line}


structure Ambient (l : Line) where
  X : ℝ
  S : ℝ
  Y : ℝ
  T : ℝ
  L : ℝ
  b : ℝ
  N : ℕ
  m : l.M ≤ X
  a : (l.A:ℝ) ≤ X
  top : X ≤ Y
  rad : 4*S^2 ≤ Y
  gap : (l.A:ℝ) ≤ l.M*b^2
  b_one : 1 ≤ b
  L_one : 1 ≤ L
  ht : Allowance Y T
  safe : ∀ Z : ℝ, 0 < Z → Z ≤ 4*S^2 → l.Safe Z Y
  large : 4*S^2 ≤ length N

namespace Ambient
variable (a : Ambient l) {Q u z C R : ℝ}

def coeff (T : ℝ) := 2048 * tax fixed 2 * T^5
def fee (T : ℝ) (N : ℕ) := 8192 * (N+1) * coeff T

def J := coeff a.T
def K := fee a.T a.N
def H := a.L*a.b
def cost (Q u : ℝ) := (l.k:ℝ)^2 * (Q+l.M+a.H*u)
def Family (R C : ℝ) :=
  ∀ Q : ℝ, 0 < Q → Q ≤ R → ∀ u : ℝ, 0 < u → u ≤ a.X →
    l.Grade Q (u^2) (C*a.cost Q u)

lemma x_one : 1 ≤ a.X := l.one.trans a.m
lemma xp : 0 < a.X := l.mp.trans_le a.m
lemma bp : 0 < a.b := zero_lt_one.trans_le a.b_one
lemma lp : 0 < a.L := zero_lt_one.trans_le a.L_one
lemma H_one : 1 ≤ a.H := one_le_mul_of_one_le_of_one_le a.L_one a.b_one
lemma hp : 0 < a.H := zero_lt_one.trans_le a.H_one
lemma hl : a.L ≤ a.H := le_mul_of_one_le_right a.lp.le a.b_one
lemma hb : a.b ≤ a.H := le_mul_of_one_le_left a.bp.le a.L_one

lemma base : 5760*a.T^3 ≤ a.K := by
  have hh : 1 ≤ tax fixed 2 := tax_one _ _
  have ht := a.ht.one
  have he : (5760:ℝ) ≤ 8192 * (a.N+1) * (2048 * tax fixed 2) := by
    have hn : 1 ≤ (a.N:ℝ)+1 := le_add_of_nonneg_left (by positivity)
    have h' := mul_le_mul hn hh zero_le_one (by positivity)
    linarith only [h']
  rw [K,fee,coeff,←mul_assoc]
  exact mul_le_mul he (pow_le_pow_right₀ ht (by decide)) (by positivity)
    ((by norm_num : (0:ℝ) ≤ 5760).trans he)

lemma K_one : 1 ≤ a.K := le_trans
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 5760)
      (one_le_pow₀ a.ht.one)) a.base
lemma kp : 0 < a.K := zero_lt_one.trans_le a.K_one

lemma J_one : 1 ≤ a.J := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (tax_one _ _)) (one_le_pow₀ a.ht.one)
lemma jp : 0 < a.J := zero_lt_one.trans_le a.J_one

lemma cost_pos (hq : 0 < Q) (hu : 0 < u) : 0 < a.cost Q u := by
  have := a.hp; have := l.mp; have := l.kp
  unfold cost; positivity

lemma cost_ge (hq : 0 < Q) (hu : 0 < u) : Q+l.M+a.H*u ≤ a.cost Q u :=
  le_mul_of_one_le_left (add_nonneg (add_pos hq l.mp).le (mul_pos a.hp hu).le)
    (one_le_pow₀ l.kp_real)

lemma covers (hq : 0 < Q) (hu : 0 < u) : Q ≤ a.cost Q u :=
  le_trans (by linarith only [l.mp,mul_pos a.hp hu]) (a.cost_ge hq hu)

lemma seed : l.rate ≤ (l.M*a.b)^2 := by
  rw [rate]
  exact (mul_le_mul_of_nonneg_right a.gap l.mp.le).trans_eq (by ring)

lemma tax_J : 2048 * tax fixed 2 ≤ a.J := le_mul_of_one_le_right
  (mul_nonneg (by norm_num) (zero_le_one.trans (tax_one _ _))) (one_le_pow₀ a.ht.one)

lemma pow_J : 2048 * a.T^5 ≤ a.J :=
  mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) (tax_one _ _))
    (pow_nonneg a.ht.pos.le _)

lemma scalar (hq : 0 < Q) (hu : 0 < u) (hc : 1 ≤ C) :
    480*Q + 128*a.N*(a.J*(C*a.cost Q u)) ≤ a.K*C*a.cost Q u := by
  have he : Q ≤ a.J*(C*a.cost Q u) :=
    (a.covers hq hu).trans (le_trans (le_mul_of_one_le_left (a.cost_pos hq hu).le hc)
      (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hc) (a.cost_pos hq hu).le) a.J_one))
  have hn := mul_nonneg (Nat.cast_nonneg a.N) (hq.le.trans he)
  change _ ≤ 8192 * (a.N+1) * a.J * C * a.cost Q u
  linarith only [he,hn,hq]

theorem local_to_global (hq : 0 < Q) (hu : 0 < u) (hs : u ≤ a.S) (hc : 1 ≤ C)
    (h : ∀ z : ℝ, 0 < z → z ≤ 2*u → ∀ W : ℝ, 16*z^2 ≤ W →
      l.Bill Q W (z^2) (a.J*(C*a.cost Q u))) :
    l.Grade Q (u^2) (a.K*C*a.cost Q u) := by
  let W := 8*Q+64*u^2
  have he := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hs 2)
    (by norm_num : (0:ℝ) ≤ 4)).trans a.large
  refine Grade.mono (bill_grade hq (W:=W) (by unfold W; linarith [sq_nonneg u])
    (by unfold W; linarith [sq_nonneg u]) he (mul_nonneg a.jp.le
      (mul_nonneg (zero_le_one.trans hc) (a.cost_pos hq hu).le)) ?_) (a.scalar hq hu hc)
  intro Z hz hZ
  have hr : Real.sqrt Z ≤ 2*u := (Real.sqrt_le_iff.mpr
    ⟨by positivity,by linarith only [hZ]⟩)
  have hb := h _ (Real.sqrt_pos.mpr hz) hr W (by rw [Real.sq_sqrt hz.le]; unfold W; linarith)
  rwa [Real.sq_sqrt hz.le] at hb

end Ambient

end Line
end MovingPlane.Average
end

/-! ### AvgLow -/

/-! The two small-scale bounds, including the gain in the level after switching. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open WattEnergy
namespace Line
variable {l : Line}


namespace Ambient
variable (a : Ambient l) {Q u z C R W E P v : ℝ}

lemma short_algebra (hq : 0 < Q) (hu : 0 < u) (hz : 0 < z) (hz' : z ≤ 2*u)
    (hd : z ≤ 2*l.M*a.b) :
    a.T^5*(20*l.M + 128*(l.k:ℝ)^2*z^2/l.M) ≤ a.J*a.cost Q u := by
  have hm := l.mp
  have ht := a.ht.pos
  have h₀ : z^2 ≤ 4*l.M*(a.H*u) := by
    have hv : z ≤ 2*l.M*a.H := hd.trans
      (mul_le_mul_of_nonneg_left a.hb (by positivity))
    rw [sq]
    exact (mul_le_mul hv hz' hz.le (hz.le.trans hv)).trans_eq (by ring)
  have h₁ : 128*(l.k:ℝ)^2*z^2/l.M ≤ 512*(l.k:ℝ)^2*(a.H*u) :=
    (div_le_iff₀ hm).mpr ((mul_le_mul_of_nonneg_left h₀
      (by positivity : 0 ≤ 128*(l.k:ℝ)^2)).trans_eq (by ring))
  have h₂ : l.M ≤ (l.k:ℝ)^2*l.M :=
    le_mul_of_one_le_left hm.le (one_le_pow₀ l.kp_real)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right a.pow_J (a.cost_pos hq hu).le)
  rw [mul_comm 2048, mul_assoc (a.T^5) 2048]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht.le 5)
  unfold cost
  linarith only [h₁,h₂,hm,mul_nonneg (sq_nonneg (l.k:ℝ)) hq.le,
    mul_nonneg (sq_nonneg (l.k:ℝ)) (mul_pos a.hp hu).le]

lemma short_bill (hq : 0 < Q) (hu : 0 < u) (hs : u ≤ a.S) (hz : 0 < z) (hz' : z ≤ 2*u)
    (hd : z ≤ 2*l.M*a.b) (W : ℝ) :
    l.Bill Q W (z^2) (a.J*a.cost Q u) := by
  have he : z^2 ≤ 4*a.S^2 := by
    have hh : z ≤ 2*a.S := by linarith
    linarith only [pow_le_pow_left₀ hz.le hh 2]
  exact (direct (a.safe _ (sq_pos_of_pos hz) he) a.ht Q W).mono
    (sq_pos_of_pos hz) (a.short_algebra hq hu hz hz' hd)

lemma swapped (hq : 0 < Q) (hz : 0 < z) (hd : a.H*z ≤ Q)
    (he : E ∈ Set.Icc (l.lower Q (z^2)) (8*l.lower Q (z^2))) :
    0 < E ∧ E ≤ z ∧ a.L*z ≤ Q := by
  have hz' : z ≤ Q := (le_mul_of_one_le_left hz.le a.H_one).trans hd
  have hk : 0 < (l.k:ℝ) := zero_lt_one.trans_le l.kp_real
  refine ⟨(l.lower_pos hq (sq_pos_of_pos hz)).trans_le he.1,he.2.trans ?_,
    (mul_le_mul_of_nonneg_right a.hl hz.le).trans hd⟩
  rw [lower,←mul_div_assoc,div_le_iff₀ (by positivity)]
  have h : z ≤ (l.k:ℝ)*Q := hz'.trans (le_mul_of_one_le_left hq.le l.kp_real)
  linarith only [mul_le_mul_of_nonneg_left h hz.le,sq_nonneg z]

lemma switch_cost (_hq : 0 < Q) (hu : 0 < u) (he : E ≤ Q)
    (hd : a.H*z ≤ Q) : a.cost E z ≤ 2*a.cost Q u := by
  rw [cost,cost,←mul_assoc,mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [he,hd,l.mp,mul_pos a.hp hu])
    (sq_nonneg _)

lemma fixed_loss (hq : 0 < Q) (hu : 0 < u) (hc : 1 ≤ C) :
    importCost (2*(C*a.cost Q u)) (2*(C*a.cost Q u)) ≤ a.J*(C*a.cost Q u) := by
  have he := a.cost_pos hq hu
  have hh := (zero_lt_one.trans_le hc)
  rw [importCost,←sq,Real.sqrt_sq (by positivity)]
  refine le_trans (le_of_eq (show _ = (4*tax fixed 2)*(C*a.cost Q u) by ring)) ?_
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 2048)
    (zero_le_one.trans (tax_one _ _))).trans a.tax_J) (by positivity)

lemma swap_bill (hq : 0 < Q) (hu : 0 < u) (hz : 0 < z) (hr : 2*l.M*a.b ≤ z)
    (hd : a.H*z ≤ Q) (hw : 16*z^2 ≤ W) (hc : 1 ≤ C)
    (hR : Q ≤ a.L*R) (hX : Q ≤ a.L*a.X) (h : a.Family R C) :
    l.Bill Q W (z^2) (a.J*(C*a.cost Q u)) := by
  have hb := a.bp
  have hm := l.mp
  have h₁ : l.rate ≤ z^2 := a.seed.trans (pow_le_pow_left₀ (by positivity)
    (by linarith only [hr,mul_pos hm hb]) 2)
  have hg : 0 ≤ 2*(C*a.cost Q u) := by
    have := a.cost_pos hq hu
    have := zero_lt_one.trans_le hc
    positivity
  refine (exchange hq (sq_pos_of_pos hz) h₁ hw hg hg ?_).mono (sq_pos_of_pos hz)
    (a.fixed_loss hq hu hc)
  intro E hE
  obtain ⟨hp,he,hl⟩ := a.swapped hq hz hd hE
  have heR : E ≤ R := he.trans (le_of_mul_le_mul_left (hl.trans hR) a.lp)
  have heX : z ≤ a.X := le_of_mul_le_mul_left (hl.trans hX) a.lp
  have hh := a.switch_cost hq hu (he.trans ((le_mul_of_one_le_left hz.le a.H_one).trans hd)) hd
  have hG := (h E hp heR z hz heX).mono
    ((mul_le_mul_of_nonneg_left hh (zero_le_one.trans hc)).trans_eq
      (show C*(2*a.cost Q u)=2*(C*a.cost Q u) by ring))
  exact ⟨z^2,z^2,h₁,h₁,(sq _).symm,hG,hG⟩

end Ambient

end Line
end MovingPlane.Average
end

/-! ### AvgTiny -/

/-! Converting the two small-scale bounds to a base point for interpolation. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open WattEnergy
namespace Line
variable {l : Line}


namespace Ambient
variable (a : Ambient l) {Q u z C R W E P v : ℝ}

def Near (Q z : ℝ) := z ≤ 2*l.M*a.b ∨ a.H*z ≤ Q

lemma near_bill (hq : 0 < Q) (hu : 0 < u) (hs : u ≤ a.S) (hz : 0 < z) (hz' : z ≤ 2*u)
    (hw : 16*z^2 ≤ W) (hc : 1 ≤ C) (hR : Q ≤ a.L*R) (hX : Q ≤ a.L*a.X)
    (h : a.Family R C) (hn : a.Near Q z) :
    l.Bill Q W (z^2) (a.J*(C*a.cost Q u)) := by
  by_cases ht : z ≤ 2*l.M*a.b
  · exact (a.short_bill hq hu hs hz hz' ht W).mono (sq_pos_of_pos hz)
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (a.cost_pos hq hu).le hc) a.jp.le)
  exact a.swap_bill hq hu hz (le_of_not_ge ht) (hn.resolve_left ht) hw hc hR hX h

lemma near_grade (hq : 0 < Q) (hu : 0 < u) (hs : u ≤ a.S) (hc : 1 ≤ C)
    (hR : Q ≤ a.L*R) (hX : Q ≤ a.L*a.X) (h : a.Family R C) (hn : a.Near Q (2*u)) :
    l.Grade Q (u^2) (a.K*C*a.cost Q u) := by
  refine a.local_to_global hq hu hs hc (fun z hz hz' W hw => ?_)
  refine a.near_bill hq hu hs hz hz' hw hc hR hX h ?_
  exact hn.imp (hz'.trans ·) (fun he => (mul_le_mul_of_nonneg_left hz' a.hp.le).trans he)

def pivot (Q : ℝ) := max (l.M*a.b) (Q/(8*a.H))

lemma pivot_ge (Q : ℝ) : l.M*a.b ≤ a.pivot Q := le_max_left _ _
lemma pivot_size (Q : ℝ) : l.M ≤ a.pivot Q :=
  (le_mul_of_one_le_right l.mp.le a.b_one).trans (a.pivot_ge _)
lemma pivot_one (Q : ℝ) : 1 ≤ a.pivot Q := l.one.trans (a.pivot_size _)
lemma pivot_pos (Q : ℝ) : 0 < a.pivot Q := l.mp.trans_le (a.pivot_size _)

lemma pivot_near (hE : Q/2 ≤ E) (hq : 0 < Q) : a.Near E (2*a.pivot Q) := by
  rcases max_choice (l.M*a.b) (Q/(8*a.H)) with h|h
  · left
    rw [pivot,h]
    exact le_of_eq (by ring)
  right
  have hh := a.hp
  rw [pivot,h,show a.H*(2*(Q/(8*a.H))) = Q/4 by field_simp; norm_num]
  linarith

lemma farther (hn : ¬a.Near Q z) : a.pivot Q ≤ z := by
  rw [Near,not_or] at hn
  have hv := mul_pos l.mp a.bp
  have hh := a.hp
  have hz : 0 < z := by linarith only [hn.1,hv]
  exact max_le (by linarith only [hn.1,hv]) ((div_le_iff₀ (by positivity)).mpr
    (by linarith only [hn.2,mul_pos hz hh]))

lemma pivot_rate (hv : a.pivot Q ≤ v) : l.rate ≤ v^2 :=
  a.seed.trans (pow_le_pow_left₀ (mul_pos l.mp a.bp).le ((a.pivot_ge Q).trans hv) _)

def unitCost := 34*(l.k:ℝ)^2*a.H

lemma unit_pos : 0 < a.unitCost := by
  have := l.kp; have := a.hp; unfold unitCost; positivity

lemma far_cost (he : E ≤ 4*Q) (hv : a.pivot Q ≤ v) :
    a.cost E v ≤ a.unitCost*v := by
  have hp := a.hp
  have hm := (a.pivot_size Q).trans hv
  have hn := hm.trans (le_mul_of_one_le_left (l.mp.le.trans hm) a.H_one)
  have hq := (div_le_iff₀ (by positivity : 0 < 8*a.H)).mp
    ((le_max_right (l.M*a.b) (Q/(8*a.H))).trans hv)
  rw [cost,unitCost]
  refine le_trans (mul_le_mul_of_nonneg_left
    (show E+l.M+a.H*v ≤ 34*a.H*v by linarith only [he,hn,hq]) (sq_nonneg (l.k:ℝ))) ?_
  exact le_of_eq (by ring)

lemma here_cost (hq : 0 < Q) (_hu : 0 < u) (hz : z ≤ 2*u) :
    a.unitCost*z ≤ 68*a.cost Q u := by
  rw [unitCost,cost]
  linarith only [mul_le_mul_of_nonneg_left hz (mul_nonneg (sq_nonneg (l.k:ℝ)) a.hp.le),
    mul_pos (sq_pos_of_pos (zero_lt_one.trans_le l.kp_real)) (add_pos hq l.mp)]

end Ambient

end Line
end MovingPlane.Average
end

/-! ### AvgFar -/

/-! One improvement of the mean square estimate by interpolating the strip areas. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open WattEnergy
namespace Line
variable {l : Line}


namespace Ambient
variable (a : Ambient l) {Q u z C R W E P v : ℝ}

variable {D B : ℝ}

lemma pivot_fit (hq : 0 < Q) (hs : z^2 ≤ a.S) (hz : 0 < z) (hn : ¬a.Near Q z)
    (hc : 1 ≤ C) (hR : 4*Q ≤ a.L*R) (hX : 4*Q ≤ a.L*a.X) (h : a.Family R C)
    (hd : a.K*C ≤ D) (hb : 1 ≤ B)
    (hi : ∀ E ∈ Set.Icc (Q/2) (4*Q), ∀ w : ℝ, 0 < w → w ≤ z^2 →
      l.Grade E (w^2) (D*B*a.cost E w))
    (he : E ∈ Set.Icc (Q/2) (4*Q)) :
    l.Fits E (z^2) (D*(a.unitCost*a.pivot Q)) (D*B*(a.unitCost*(z^2/a.pivot Q))) := by
  let v := a.pivot Q
  let w := z^2/v
  have hv : 0 < v := a.pivot_pos Q
  have hw : 0 < w := by unfold w; positivity
  have hv' : v ≤ z := a.farther hn
  have hz' : z ≤ w := (le_div_iff₀ hv).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hv' hz.le])
  have hw' : w ≤ z^2 := div_le_self (sq_nonneg _) (a.pivot_one Q)
  have hp := div_pos hq (by norm_num : (0:ℝ) < 2) |>.trans_le he.1
  have hd' := one_le_mul_of_one_le_of_one_le a.K_one hc
  have hd₀ := zero_lt_one.trans_le (hd'.trans hd)
  have hb' := zero_lt_one.trans_le hb
  refine ⟨v^2,w^2,a.pivot_rate (Q:=Q) le_rfl,a.pivot_rate (hv'.trans hz'),?_,?_,?_⟩
  · rw [←mul_pow,show v*w = z^2 from mul_div_cancel₀ _ hv.ne']
  · have hv'' := hv'.trans (hz'.trans (hw'.trans hs))
    refine (a.near_grade hp hv hv'' hc (he.2.trans hR) (he.2.trans hX) h
      (a.pivot_near he.1 hq)).mono ?_
    exact mul_le_mul hd (a.far_cost he.2 le_rfl) (a.cost_pos hp hv).le hd₀.le
  exact (hi E he w hw hw').mono (mul_le_mul_of_nonneg_left
    (a.far_cost he.2 (hv'.trans hz')) (by positivity))

lemma import_cost (hq : 0 < Q) (hu : 0 < u) (hz : 0 < z) (hZ : z ≤ 2*u)
    (hd : 0 ≤ D) (_hb : 0 ≤ B) : importCost (D*(a.unitCost*a.pivot Q))
      (D*B*(a.unitCost*(z^2/a.pivot Q))) ≤ a.J*(D*Real.sqrt B*a.cost Q u) := by
  have hv := a.pivot_pos Q
  have hk := a.unit_pos
  have ht := zero_lt_one.trans_le (tax_one fixed 2)
  have he : D*(a.unitCost*a.pivot Q) * (D*B*(a.unitCost*(z^2/a.pivot Q))) =
      (D*a.unitCost*z)^2 * B := by field_simp
  rw [importCost,he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  have hi := a.here_cost hq hu hZ
  have hc := a.cost_pos hq hu
  calc
    _ = (2*tax fixed 2*D*Real.sqrt B)*(a.unitCost*z) := by ring
    _ ≤ (2*tax fixed 2*D*Real.sqrt B)*(68*a.cost Q u) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = (136*tax fixed 2)*(D*Real.sqrt B*a.cost Q u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (by norm_num : (136:ℝ) ≤ 2048) ht.le).trans a.tax_J)
      (by positivity)

lemma improve (hq : 0 < Q) (hu : 0 < u) (hs : u ≤ a.S) (hs' : 4*u^2 ≤ a.S)
    (hc : 1 ≤ C) (hR : 4*Q ≤ a.L*R) (hX : 4*Q ≤ a.L*a.X) (h : a.Family R C)
    (hd : a.K*C ≤ D) (hb : 1 ≤ B)
    (hi : ∀ E ∈ Set.Icc (Q/2) (4*Q), ∀ w : ℝ, 0 < w → w ≤ 4*u^2 →
      l.Grade E (w^2) (D*B*a.cost E w)) :
    l.Grade Q (u^2) (a.K*(D*Real.sqrt B)*a.cost Q u) := by
  have hc' : C ≤ D := (le_mul_of_one_le_left (zero_le_one.trans hc) a.K_one).trans hd
  have hb' := Real.one_le_sqrt.mpr hb
  have hD := zero_lt_one.trans_le (hc.trans hc')
  have hB := zero_lt_one.trans_le hb
  have hd' : 1 ≤ D*Real.sqrt B := one_le_mul_of_one_le_of_one_le (hc.trans hc') hb'
  refine a.local_to_global hq hu hs hd' (fun z hz hZ W hw => ?_)
  by_cases hn : a.Near Q z
  · refine (a.near_bill hq hu hs hz hZ hw hc (by linarith) (by linarith) h hn).mono
      (sq_pos_of_pos hz) ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (hc'.trans (le_mul_of_one_le_right hD.le hb')) (a.cost_pos hq hu).le) a.jp.le
  have hz' : z^2 ≤ 4*u^2 := by linarith only [pow_le_pow_left₀ hz.le hZ 2]
  have h₁ := a.pivot_rate (a.farther hn)
  have hv := a.pivot_pos Q
  have hk := a.unit_pos
  refine (stay hq (sq_pos_of_pos hz) h₁ hw ?_ ?_ (fun E he =>
    a.pivot_fit hq (hz'.trans hs') hz hn hc hR hX h hd hb (fun e h w hp h' =>
      hi e h w hp (h'.trans hz')) he)).mono (sq_pos_of_pos hz)
    (a.import_cost hq hu hz hZ hD.le hB.le)
  all_goals positivity

end Ambient

end Line
end MovingPlane.Average
end

/-! ### AvgIterate -/

/-! Iteration of the square-root improvement in the radius variable. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open WattEnergy
namespace Line
variable {l : Line}


namespace Ambient
variable (a : Ambient l) {Q u z C R W E P v : ℝ}

def scope (n : ℕ) (u : ℝ) := (4*(1+u))^(2^n:ℕ)
def remnant (n : ℕ) := a.X^((2:ℝ)/2^n)

lemma scope_le (n : ℕ) (hu : 0 < u) : u ≤ scope n u :=
  (by linarith only [hu] : u ≤ 4*(1+u)).trans
    (le_self_pow₀ (by linarith only [hu]) (by positivity))

lemma scope_more (n : ℕ) (hu : 0 < u) {w : ℝ} (hw : 0 < w) (hh : w ≤ 4*u^2) :
    scope n w ≤ scope (n+1) u := by
  unfold scope
  rw [pow_succ, mul_comm (2^n:ℕ), pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith only [hu,hh]

lemma remnant_one (n : ℕ) : 1 ≤ a.remnant n := Real.one_le_rpow a.x_one (by positivity)
lemma remnant_zero : a.remnant 0 = a.X^2 := by
  simp [remnant]
lemma remnant_succ (n : ℕ) : a.remnant (n+1) = Real.sqrt (a.remnant n) := by
  rw [remnant,remnant,Real.sqrt_eq_rpow,←Real.rpow_mul a.xp.le,pow_succ]
  congr 1
  ring

lemma base_grade (hq : 0 < Q) (hu : 0 < u) (hs : u ≤ a.S) (hc : 1 ≤ C) :
    l.Grade Q (u^2) (a.K*C*a.remnant 0*a.cost Q u) := by
  have he : 4*u^2 ≤ a.Y := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hs 2)
    (by norm_num : (0:ℝ) ≤ 4)).trans a.rad
  have hk := a.kp
  have ht := a.ht.pos
  refine (initial hq hu a.m a.a a.top he a.ht).mono ?_
  rw [a.remnant_zero,mul_assoc (a.K*C)]
  have h : Q+u ≤ a.cost Q u :=
    le_trans (by linarith only [l.mp,le_mul_of_one_le_left hu.le a.H_one]) (a.cost_ge hq hu)
  refine mul_le_mul (a.base.trans (le_mul_of_one_le_right hk.le hc)) ?_
    (by positivity) (mul_nonneg hk.le (zero_le_one.trans hc))
  have hx : 1 ≤ a.X^2 := one_le_pow₀ a.x_one
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a.X),le_mul_of_one_le_left hq.le hx]

theorem rounds (n : ℕ) (hq : 0 < Q) (hu : 0 < u) (hs : scope n u ≤ a.S)
    (hc : 1 ≤ C) (hR : 4^n*Q ≤ a.L*R) (hX : 4^n*Q ≤ a.L*a.X) (h : a.Family R C) :
    l.Grade Q (u^2) (a.K^(n+1)*C*a.remnant n*a.cost Q u) := by
  induction n generalizing Q u with
  | zero =>
    rw [zero_add,pow_one]
    exact a.base_grade hq hu ((scope_le _ hu).trans hs) hc
  | succ n ih =>
    have hx : 4*Q ≤ 4^(n+1)*Q := mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num) (by omega)) hq.le
    have hs' : 4*u^2 ≤ a.S := (scope_le n (by positivity : 0 < 4*u^2)).trans
      ((scope_more n hu (by positivity) le_rfl).trans hs)
    have hd : a.K*C ≤ a.K^(n+1)*C :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ a.K_one (by omega)) (zero_le_one.trans hc)
    rw [a.remnant_succ,pow_succ a.K (n+1),mul_comm (a.K^(n+1)),mul_assoc a.K _ C,
      mul_assoc a.K _ (Real.sqrt _)]
    refine a.improve hq hu ((scope_le _ hu).trans hs) hs' hc (hx.trans hR)
      (hx.trans hX) h hd (a.remnant_one n) ?_
    intro E hE w hw he
    have hi : 4^n*E ≤ 4^(n+1)*Q := by
      rw [pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left hE.2 (by positivity)
    exact ih ((by positivity : 0 < Q/2).trans_le hE.1) hw
      ((scope_more n hu hw he).trans hs) (hi.trans hR) (hi.trans hX)

end Ambient

end Line
end MovingPlane.Average
end

/-! ### AvgOuter -/

/-! Induction over shorter levels with the level loss paid once at the end. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open WattEnergy
namespace Line
variable {l : Line}


namespace Ambient
variable (a : Ambient l) {Q u z C R W E P v : ℝ}

def roundsCost (n : ℕ) := a.K^(n+1)*a.remnant n

lemma rounds_one (n : ℕ) : 1 ≤ a.roundsCost n :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ a.K_one) (a.remnant_one _)

lemma empty (hq : 0 < Q) (hu : 0 < u) (hs : 16*Q ≤ 1) :
    l.Grade Q (u^2) (a.cost Q u) := by
  have he : span Q = ∅ := by
    apply eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨hv,h₁,h₂⟩ := span_iff.mp hv
    have hp : 1 ≤ (v:ℝ) := by exact_mod_cast hv
    linarith
  intro e _ _ x i t _ _
  rw [he,sum_empty]
  have h₁ := e.area_pos
  have h₂ := a.cost_pos hq hu
  have h₃ := l.mp
  change 0 ≤ e.area * _ * _
  positivity

theorem levels (n m : ℕ) {Y : ℝ} (hy : 1 ≤ Y) (hY : 4^n*Y ≤ a.L)
    (hs : scope n a.X ≤ a.S) (hr : R ≤ a.X) (hm : 16*R ≤ Y^m) :
    a.Family R (a.roundsCost n ^ m) := by
  induction m generalizing R with
  | zero =>
    rw [pow_zero] at hm
    intro Q hq hR u hu _
    rw [pow_zero,one_mul]
    exact a.empty hq hu (by linarith)
  | succ m ih =>
    intro Q hq hR u hu hu'
    have hp := zero_lt_one.trans_le hy
    have h₁ : R/Y ≤ a.X := (div_le_self (hq.le.trans hR) hy).trans hr
    have h₂ : 16*(R/Y) ≤ Y^m := by
      rw [←mul_div_assoc,div_le_iff₀ hp,←pow_succ]
      exact hm
    have hf := ih h₁ h₂
    have h₃ : 4^n*Q ≤ a.L*(R/Y) := by
      rw [←mul_div_assoc,le_div_iff₀ hp,mul_right_comm]
      exact mul_le_mul hY hR hq.le a.lp.le
    have h₄ : 4^n*Q ≤ a.L*a.X :=
      h₃.trans (mul_le_mul_of_nonneg_left h₁ a.lp.le)
    have h₅ : scope n u ≤ a.S := le_trans
      (show scope n u ≤ scope n a.X by unfold scope; gcongr) hs
    have hco := one_le_pow₀ (n:=m) (a.rounds_one n)
    have he := a.rounds n hq hu h₅ hco h₃ h₄ hf
    refine he.mono (le_of_eq ?_)
    rw [pow_succ,roundsCost]
    ring

lemma finish (n m : ℕ) {Y : ℝ} (hy : 1 ≤ Y) (hY : 4^n*Y ≤ a.L)
    (hs : scope n a.X ≤ a.S) (hm : 16*a.X ≤ Y^m)
    (hq : 0 < Q) (hQ : Q ≤ a.X) (hu : 0 < u) (hU : u ≤ a.X) :
    l.Grade Q (u^2) ((a.roundsCost n^m*a.L) * (l.k:ℝ)^2 * (Q+l.M+a.b*u)) := by
  have he := a.levels n m hy hY hs le_rfl hm Q hq hQ u hu hU
  refine he.mono ?_
  have hh := one_le_pow₀ (n:=m) (a.rounds_one n)
  rw [cost,H]
  have hp := mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (add_pos hq l.mp).le a.L_one)
    (mul_nonneg (zero_le_one.trans hh) (sq_nonneg (l.k:ℝ)))
  linarith only [hp]

end Ambient

end Line
end MovingPlane.Average
end

/-! ### AvgRange -/

/-! Polynomial radii, logarithmic partitions and a uniform divisor allowance. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open WattEnergy
namespace Line
variable {l : Line}


namespace Ambient
variable {X S Z T : ℝ}

def widthExp (n : ℕ) := 4 * 2^n
def depth (n : ℕ) := widthExp n * 10

lemma width_pos (n : ℕ) : 0 < widthExp n := by unfold widthExp; positivity
lemma depth_pos (n : ℕ) : 0 < depth n := Nat.mul_pos (width_pos n) (by decide)
lemma width_ge (n : ℕ) (hx : 2 ≤ X) : X ≤ X^widthExp n :=
  le_self_pow₀ (by linarith) (width_pos n).ne'

lemma scope_bound (n : ℕ) (hx : 2 ≤ X) : scope n X ≤ X^widthExp n := by
  unfold scope widthExp
  rw [pow_mul]
  apply pow_le_pow_left₀ (by linarith)
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx 3
  have hh := mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ X)
  linarith

lemma reserve (hs : 2 ≤ S) : 64*S^6 ≤ 4*S^10 := by
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hs 4
  linarith only [mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ S^6)]

lemma room (hs : 2 ≤ S) : 8*S^2+1 ≤ 4*S^10 := by
  have hh : 1 ≤ S := by linarith
  have h₁ := pow_le_pow_right₀ hh (by decide : 2 ≤ 6)
  linarith only [h₁,reserve hs,one_le_pow₀ (n:=2) hh]

lemma secure (hs : 2 ≤ S) (hk : (l.k:ℝ) ≤ S) (ha : (l.A:ℝ) ≤ S)
    (hz : 0 < Z) (hu : Z ≤ 4*S^2) : l.Safe Z (4*S^10) := by
  have hp : 1 ≤ S := by linarith
  have hs' : 0 < S := zero_lt_one.trans_le hp
  have h₁ : (l.k:ℝ)*Z ≤ S*(4*S^2) := mul_le_mul hk hu hz.le hs'.le
  have h₂ : (l.k:ℝ)*l.A ≤ S^2 := (mul_le_mul hk ha (by positivity) hs'.le).trans_eq (sq S).symm
  have h₃ := pow_le_pow_right₀ hp (by decide : 2 ≤ 3)
  refine ⟨hz,?_,?_⟩
  · linarith only [h₁,pow_le_pow_right₀ hp (by decide : 3 ≤ 6),reserve hs,pow_nonneg hs'.le 6]
  have h₄ : (l.k:ℝ)*Z + 2*l.k*l.A ≤ 6*S^3 := by linarith only [h₁,h₂,h₃]
  linarith only [pow_le_pow_left₀ (by positivity) h₄ 2,
    pow_le_pow_left₀ (by positivity) (h₂.trans h₃) 2,pow_nonneg hs'.le 6,reserve hs]

lemma length_enough (hs : 2 ≤ S) (ht : Allowance (4*S^10) T) :
    4*S^2 ≤ length ⌈4*T⌉₊ := by
  have hp : 0 < 8*S^2 := by positivity
  have hx : (↑⌈8*S^2⌉₊:ℝ) ≤ 4*S^10 := (Nat.ceil_lt_add_one hp.le).le.trans (room hs)
  have hu := ht.logarithms _ (Nat.ceil_pos.mpr hp) hx
  have he := Real.log_le_log hp (Nat.le_ceil (8*S^2))
  have hl : (1:ℝ)/4 ≤ Real.log (4/3) := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 4/3)
    norm_num at hh ⊢
    linarith
  rw [length,le_div_iff₀ (by norm_num : (0:ℝ) < 2),show 4*S^2*2 = 8*S^2 by ring,
    ←Real.log_le_log_iff hp (by positivity),Real.log_pow]
  linarith only [hu,he,Nat.le_ceil (4*T),mul_le_mul_of_nonneg_left hl
    (Nat.cast_nonneg ⌈4*T⌉₊ : (0:ℝ) ≤ _)]

def constant := 8192 * 6 * (2048*tax fixed 2)

lemma constant_pos : 0 < constant :=
  mul_pos (by norm_num) (mul_pos (by norm_num) (zero_lt_one.trans_le (tax_one ..)))

lemma fee_up (ht : 1 ≤ T) : fee T ⌈4*T⌉₊ ≤ constant*T^6 := by
  have hp := zero_lt_one.trans_le ht
  have he : (↑⌈4*T⌉₊:ℝ)+1 ≤ 6*T := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*T)]
  have hh := zero_lt_one.trans_le (tax_one fixed 2)
  rw [fee,coeff,constant]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 8192)) (by positivity : 0 ≤ 2048 * tax fixed 2 * T^5)).trans_eq ?_
  ring

end Ambient

end Line
end MovingPlane.Average
end

/-! ### AvgCost -/

/-! Allocation of a prescribed arbitrary exponent across all induction stages. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open WattEnergy
namespace Line
variable {l : Line}


namespace Ambient
variable (a : Ambient l) {Q u z C R W E P v : ℝ}

variable {δ ε X T : ℝ} {m n : ℕ}

lemma fee_bound (n : ℕ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      ∃ T : ℝ, Allowance (4*(X^widthExp n)^10) T ∧ fee T ⌈4*T⌉₊ ≤ C*X^δ := by
  have hp : 0 < (depth n:ℝ) := Nat.cast_pos.mpr (depth_pos n)
  let e := δ/((depth n:ℝ)*6)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨A,hA,h⟩ := allowance_exists he
  refine ⟨constant*A^6, mul_pos constant_pos (by positivity),fun X hx => ?_⟩
  have hu : 1 ≤ X := by linarith
  have hx' := zero_lt_one.trans_le hu
  obtain ⟨T,ht,htt⟩ := h (X^depth n) (one_le_pow₀ hu)
  have hb := ht.one
  have hh := ht.pos
  rw [depth,pow_mul] at ht
  refine ⟨T,ht,(fee_up hb).trans ?_⟩
  have ht' : T ≤ A*(X^depth n)^e :=
    (le_self_pow₀ hb (by decide : 4 ≠ 0)).trans_eq htt
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le ht' 6)
    constant_pos.le).trans_eq ?_
  rw [mul_pow,←Real.rpow_natCast_mul hx'.le,←Real.rpow_mul_natCast hx'.le,
    show (depth n:ℝ)*e*↑(6:ℕ) = δ by unfold e; norm_num; field_simp,mul_assoc]

lemma choices (hε : 0 < ε) : ∃ n m : ℕ, 0 < m ∧
    1 ≤ (ε/3)*m ∧ ((2:ℝ)/2^n)*m ≤ ε/3 := by
  have hp : 0 < ε/3 := by positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(ε/3))
  have hm' : 0 < (m:ℝ) := lt_trans (by positivity) hm
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*m/(ε/3)) (by norm_num : (1:ℝ) < 2)
  refine ⟨n,m,Nat.cast_pos.mp hm',by linarith only [(div_lt_iff₀ hp).mp hm],?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [(div_lt_iff₀ hp).mp hn]

lemma level_cover (hx : 2 ≤ X) (hε : 0 < ε) (hm : 0 < m) (hc : 1 ≤ ε*m) :
    1 ≤ 16*X^ε ∧ 16*X ≤ (16*X^ε)^m := by
  have hp : 1 ≤ X := by linarith
  refine ⟨one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_rpow hp hε.le),?_⟩
  rw [mul_pow,←Real.rpow_mul_natCast (zero_le_one.trans hp)]
  exact mul_le_mul (le_self_pow₀ (by norm_num) hm.ne')
    (by simpa using Real.rpow_le_rpow_of_exponent_le hp hc)
    (zero_le_one.trans hp) (by positivity)

def loss (n m : ℕ) (ε : ℝ) := (ε/3)/((n+1 : ℕ)* (m:ℝ))
def total (C : ℝ) (n m : ℕ) := (C^(n+1))^m * (4^n*16)

lemma total_bound (hx : 2 ≤ X) (hc : 0 < C) (_hε : 0 < ε) (hm : 0 < m)
    (he : ((2:ℝ)/2^n)*m ≤ ε/3) {f : ℝ} (hf : 0 ≤ f)
    (h : f ≤ C*X^loss n m ε) :
    (f^(n+1)*X^((2:ℝ)/2^n))^m * (4^n*(16*X^(ε/3))) ≤ total C n m*X^ε := by
  have hx' : 1 ≤ X := by linarith
  have hp := zero_lt_one.trans_le hx'
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hl : (loss n m ε*(↑(n+1:ℕ):ℝ) + (2:ℝ)/2^n)*m + ε/3 ≤ ε := by
    have hw : loss n m ε*(↑(n+1:ℕ):ℝ)*m = ε/3 := by
      rw [loss]
      field_simp
    linarith only [he,hw]
  calc
    _ ≤ ((C*X^loss n m ε)^(n+1)*X^((2:ℝ)/2^n))^m * (4^n*(16*X^(ε/3))) := by gcongr
    _ = total C n m * X^((loss n m ε*(↑(n+1:ℕ):ℝ) + (2:ℝ)/2^n)*m + ε/3) := by
      rw [Real.rpow_add hp,Real.rpow_mul_natCast hp.le,Real.rpow_add hp,
        Real.rpow_mul_natCast hp.le]
      simp only [total,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx' hl) (by unfold total; positivity)

end Ambient

end Line
end MovingPlane.Average
end

/-! ### AvgUniform -/

/-! An unconditional geometric level average with a square-root dependence on the strip area. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open WattEnergy
namespace Line
variable {l : Line}


open Ambient

/-- Geometric mean square for a full interval, averaged over the congruence level. -/
theorem uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : Line) (X Q U b : ℝ),
      2 ≤ X → (l.k:ℝ) ≤ X → (l.A:ℝ) ≤ X → l.M ≤ X →
      0 < Q → Q ≤ X → 0 < U → U ≤ X^2 → 1 ≤ b → (l.A:ℝ) ≤ l.M*b^2 →
      l.Grade Q U (C*X^ε*l.k^2*(Q+l.M+b*Real.sqrt U)) := by
  obtain ⟨n,m,hm,hl,hr⟩ := choices hε
  have hd : 0 < loss n m ε := by unfold loss; positivity
  obtain ⟨C,hC,hfee⟩ := fee_bound n hd
  refine ⟨total C n m,by unfold total; positivity,?_⟩
  intro l X Q U b hx hk ha hM hq hQ hu hU hb hg
  have hs := width_ge n hx
  let S := X^widthExp n
  have hs' : 2 ≤ S := hx.trans hs
  have hs₁ : 1 ≤ S := one_le_two.trans hs'
  have h₀ : X ≤ 4*S^10 := hs.trans ((le_self_pow₀ hs₁ (by decide : 10 ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num)))
  have h₁ : 4*S^2 ≤ 4*S^10 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs₁ (by decide)) (by norm_num)
  obtain ⟨T,ht,he⟩ := hfee X hx
  obtain ⟨hy,hY⟩ := level_cover hx (by positivity : 0 < ε/3) hm hl
  let a : Ambient l := ⟨X,S,4*S^10,T,4^n*(16*X^(ε/3)),b,⌈4*T⌉₊,hM,ha,h₀,h₁,hg,hb,
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hy,ht,
    fun _ hz hu => secure hs' (hk.trans hs) (ha.trans hs) hz hu, length_enough hs' ht⟩
  have h₂ := a.finish n m hy le_rfl (scope_bound n hx) hY hq hQ
    (Real.sqrt_pos.mpr hu) (Real.sqrt_le_iff.mpr ⟨by change 0 ≤ X; linarith,hU⟩)
  rw [Real.sq_sqrt hu.le] at h₂
  refine h₂.mono ?_
  have h₃ : a.roundsCost n ^ m * a.L ≤ total C n m * X^ε :=
    total_bound hx hC hε hm hr a.kp.le he
  have hp := zero_lt_one.trans_le hb
  have hM' := l.mp
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    h₃ (sq_nonneg (l.k:ℝ))) (show 0 ≤ Q+l.M+b*Real.sqrt U by positivity)

/-- Fixed progression and shifted frequencies. -/
def offset (l : Line) := Real.sqrt (max 1 ((l.A:ℝ)/l.M))

lemma offset_one (l : Line) : 1 ≤ l.offset := Real.one_le_sqrt.mpr (le_max_left _ _)

lemma offset_bound (l : Line) : (l.A:ℝ) ≤ l.M*l.offset^2 := by
  rw [offset,Real.sq_sqrt (zero_le_one.trans (le_max_left _ _))]
  exact (div_le_iff₀' l.mp).mp (le_max_right ..)

theorem averaged {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : Line) (X Q : ℝ) (e : Strip) (h : 2*e.W ≤ e.P),
      2 ≤ X → (l.k:ℝ) ≤ X → (l.A:ℝ) ≤ X → l.M ≤ X → 0 < Q → Q ≤ X → e.area ≤ X^2 →
      ∀ (x : Twist) (i : Bool) (t : Tone) (B : ℝ), e.cover ≤ B →
        (∑ u ∈ span Q, power (l.edge x e h) i t B (l.stage u)) ≤
        e.area * (l.M * (C*X^ε*l.k^2*(Q+l.M+l.offset*Real.sqrt e.area)) *
          (1+|x.u|)^2) * (1+|t.w|)^2 := by
  obtain ⟨C,hC,hs⟩ := uniform hε
  exact ⟨C,hC,fun l X Q e h hX hk ha hM hq hQ hU =>
    hs l X Q e.area l.offset hX hk ha hM hq hQ e.area_pos hU
      l.offset_one l.offset_bound e h rfl⟩

end Line
end MovingPlane.Average
end
