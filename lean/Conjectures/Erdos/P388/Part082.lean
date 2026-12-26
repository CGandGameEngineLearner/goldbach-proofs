import Conjectures.Erdos.P388.Part057
import Conjectures.Erdos.P388.Part079

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.FinalCost
section FileFinalCost
section
namespace Consecutive.Final

open Detect

structure Window (g Γ j d t v r f : ℝ) : Prop where
  left : leftCost j d t v r f ≤ Γ - 8*g
  factor : d+t ≤ Γ+g

variable {g Γ Δ τ j d t v r q f L e ef eL s : ℝ}

theorem window_of_bounds (hg : 0 ≤ g) (hj : j ≤ g)
    (hd : d ≤ Δ+g/2) (ht : t ≤ τ+g/2)
    (hv : v ≤ τ-16*g) (hr : r ≤ τ+4*g) (hf : f ≤ Δ-16*g) :
    Window g (Δ+τ) j d t v r f := by
  constructor
  · unfold leftCost
    rw [← le_sub_iff_add_le', max_le_iff, max_le_iff]
    exact ⟨by linarith,by linarith,by linarith⟩
  · linarith

theorem Window.scale (h : Window g Γ j d t v r f) (hs : 0 ≤ s) :
    Window (g*s) (Γ*s) (j*s) (d*s) (t*s) (v*s) (r*s) (f*s) := by
  constructor
  · rw [← Detect.leftCost_mul _ _ _ _ _ _ _ hs]
    linarith only [mul_le_mul_of_nonneg_right h.left hs]
  · rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right h.factor hs

theorem Window.bounded_right (h : Window g Γ j d t v r f)
    {Q H : ℝ} (hQ : 0 ≤ Q) (hH : 0 ≤ H) (hj : j ≤ g)
    (hq : q ≤ Q) (hL : L ≤ H) (hg : 0 ≤ g) :
    rightCost j d t q L ≤ Γ+2*g+Q+H := by
  unfold rightCost
  rw [← le_sub_iff_add_le', max_le_iff, max_le_iff]
  have := h.factor
  exact ⟨by linarith,by linarith,by linarith⟩

theorem leftCost_energy (he : 0 ≤ e) (hf : 0 ≤ ef) :
    leftCost 0 0 0 0 e ef = e+ef := by
  simp [leftCost, le_add_of_nonneg_left he, add_nonneg he hf]

theorem rightCost_energy (he : 0 ≤ e) (hL : 0 ≤ eL) :
    rightCost 0 0 0 e eL = e+eL := by
  simp [rightCost, le_add_of_nonneg_left he, add_nonneg he hL]

end Consecutive.Final
end
end FileFinalCost

-- Runs.FinalCostCap
section FileFinalCostCap
section
noncomputable section

namespace Consecutive.Final

open Detect OAI.NumberTheory.ABC.Witt

def cap (G R H e C W : ℝ) : ℝ := G + 2 + R + H + e + C + W

structure Capped (g Γ j d t v r q f L e C W Z : ℝ) : Prop extends
    Window g Γ j d t v r f where
  gamma : Γ ≤ Z
  right : rightCost j d t q L ≤ Z
  eLeft : leftCost 0 0 0 0 e C ≤ Z
  eRight : rightCost 0 0 0 e W ≤ Z
  key : 1 ≤ Z

variable {G H R g Γ j d t v r q f L e C W Z : ℝ}

theorem Window.capped (h : Window g Γ j d t v r f)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hj : j ≤ g)
    (hG : 0 ≤ G) (hΓ : Γ ≤ G) (hR : 0 ≤ R) (hq : q ≤ R)
    (hH : 0 ≤ H) (hL : L ≤ H) (he : 0 ≤ e) (hC : 0 ≤ C) (hW : 0 ≤ W) :
    Capped g Γ j d t v r q f L e C W (cap G R H e C W) := by
  have hr := h.bounded_right hR hH hj hq hL hg
  refine ⟨h,?_,?_,?_,?_,?_⟩
  · unfold cap; linarith
  · unfold cap; linarith
  · rw [leftCost_energy he hC]
    unfold cap; linarith
  · rw [rightCost_energy he hW]
    unfold cap; linarith
  · unfold cap; linarith

theorem Capped.close {σ α K : Type} [Field K] {p m : ℕ} [Fact p.Prime]
    {w : σ → ℝ} {S : Set (σ → OAI.NumberTheory.ABC.Witt.W p (m+1) K)}
    {T : α → σ → OAI.NumberTheory.ABC.Witt.W p (m+1) K}
    {m₀ : MvPolynomial σ K}
    (h : Capped g Γ j d t v r q f L e C W Z)
    (hdet : ∃ F J, Pair w S T m₀ (leftCost j d t v r f)
        (rightCost j d t q L) (leftCost 0 0 0 0 e C) (rightCost 0 0 0 e W) F J) :
    ∃ F J, Pair w S T m₀ (Γ-8*g) Z Z Z F J := by
  obtain ⟨F,J,hF⟩ := hdet
  exact ⟨F,J,hF.mono h.left h.right h.eLeft h.eRight⟩

end Consecutive.Final
end
end
end FileFinalCostCap

-- Runs.FinalCostMoving
section FileFinalCostMoving
section
namespace Consecutive.Final

open Detect

theorem moving_window {A b k l e Bx By : ℕ} {g Δ τ δ δ₀ γ U : ℝ}
    {wx wy Dw rw ω : ℝ}
    (hA : 2*b = A) (hb : 0 < b)
    (hg : 0 < g) (hγ : 32*g ≤ γ) (hδ : 0 < δ) (hδ' : 8*δ*U ≤ γ)
    (hδ₀ : 16*g ≤ δ₀) (hω : 6*(b:ℝ)*ω ≤ g)
    (hxx : k*wx ≤ U) (hyy : l*wy ≤ U)
    (hd : b * Dw ≤ Δ + 3*b*ω) (hΔ : b*γ ≤ Δ)
    (hr : rw ≤ τ+g) (he : e*max wx wy ≤ g)
    (hBx : Bx*wx ≤ g) (hBy : By*wy ≤ g) :
    Window g (Δ+τ) 0 (b*Dw) τ (τ-δ₀)
      ((Bx*wx + By*wy + e*max wx wy) + rw)
      ((δ*k*A)*wx + (δ*l*A)*wy) := by
  refine window_of_bounds hg.le hg.le (by linarith only [hω,hd])
    (by linarith only [hg]) (by linarith only [hδ₀])
    (by linarith only [hr,hBx,hBy,he]) ?_
  have h₁ := mul_le_mul_of_nonneg_left hxx
    (show (0:ℝ) ≤ δ*b by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hyy
    (show (0:ℝ) ≤ δ*b by positivity)
  have h₃ := le_mul_of_one_le_left (show 0 ≤ γ by linarith only [hg,hγ])
    (Nat.one_le_cast.mpr hb)
  rw [← hA, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [h₁,h₂,h₃,hγ,hg,hΔ,mul_le_mul_of_nonneg_left hδ' (Nat.cast_nonneg b)]

theorem exists_moving_degree {U γ : ℝ} (hU : 1 ≤ U) (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ 8*δ*U ≤ γ := by
  have hU' : 0 < U := zero_lt_one.trans_le hU
  refine ⟨γ/(8*U),by positivity,?_⟩
  linarith only [div_mul_cancel₀ γ (show 8*U ≠ 0 by positivity)]

end Consecutive.Final
end
end FileFinalCostMoving

-- Runs.FinalCostTwo
section FileFinalCostTwo
section
noncomputable section

namespace Consecutive.Final

open Detect WittGrid Five OAI.NumberTheory.ABC.Witt

def movingCap (A e C W : ℕ) (δ U G R : ℝ) : ℝ :=
  cap G (R+3) (2*δ*A*U + 84*W*U + 3*W*R) e C W

structure MovingBudget (A b k l e W Bx By : ℕ) (v : Five → ℝ)
    (wx wy δ U γ Δ τ g δ₀ ω rs qs R G : ℝ) : Prop where
  count : 2*b = A
  power : 0 < b
  kpos : 0 < k
  lpos : 0 < l
  saving : 0 < g
  small : g ≤ 1
  scale : 32*g ≤ γ
  precision : 6*(b:ℝ)*ω ≤ g
  degree : 0 < δ
  tiny : 8*δ*U ≤ γ
  drop : 16*g ≤ δ₀
  x : v (.coord false) = wx
  y : v (.coord true) = wy
  xupper : k*wx ≤ U
  yupper : l*wy ≤ U
  encoded : b * v .common ≤ Δ + 3*b*ω
  gain : b*γ ≤ Δ
  rem : rs ≤ τ+g
  heights : e * max wx wy ≤ g
  xb : Bx*wx ≤ g
  yb : By*wy ≤ g
  nonneg : ∀ i, 0 ≤ v i
  bound : Δ+τ ≤ G
  capNonneg : 0 ≤ G
  boundNonneg : 0 ≤ U
  rangeNonneg : 0 ≤ R
  boundD : v .common ≤ R
  boundR : v (.aux false) ≤ R
  boundS : v (.aux true) ≤ R
  boundQ : qs ≤ R

variable {A b k l e W Bx By C : ℕ} {v : Five → ℝ}
  {wx wy δ U γ Δ τ g δ₀ ω rs qs R G : ℝ}

namespace MovingBudget

variable (h : MovingBudget A b k l e W Bx By v wx wy δ U γ Δ τ g δ₀ ω rs qs R G)
include h

theorem left :
    Window g (Δ+τ) 0 (b*v common) τ (τ-δ₀)
      ((Bx*wx + By*wy + e*max wx wy) + rs)
      (movingInputCost v (δ*k*A) (δ*l*A)) := by
  unfold movingInputCost
  rw [h.x,h.y]
  exact moving_window h.count h.power h.saving h.scale h.degree h.tiny h.drop h.precision
    h.xupper h.yupper h.encoded h.gain h.rem h.heights h.xb h.yb

theorem contact :
    movingContactCost k l W v (δ*k*A) (δ*l*A) ≤
      2*δ*A*U + 84*W*U + 3*W*R := by
  have hx : 0 ≤ wx := by rw [← h.x]; exact h.nonneg _
  have hy : 0 ≤ wy := by rw [← h.y]; exact h.nonneg _
  have ho (u : ℕ) (hu : 0 < u) : (↑(outer u).card : ℝ) ≤ 21*u := by
    exact_mod_cast outer_le hu
  have hx' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ho k h.kpos) hx)
    (Nat.cast_nonneg W)
  have hy' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ho l h.lpos) hy)
    (Nat.cast_nonneg W)
  have hδ : 0 ≤ δ * A := mul_nonneg h.degree.le (Nat.cast_nonneg _)
  unfold movingContactCost
  rw [h.x,h.y]
  linarith only [hx',hy',
    mul_le_mul_of_nonneg_left h.xupper (Nat.cast_nonneg W),
    mul_le_mul_of_nonneg_left h.yupper (Nat.cast_nonneg W),
    mul_le_mul_of_nonneg_left h.xupper hδ,
    mul_le_mul_of_nonneg_left h.yupper hδ,
    mul_le_mul_of_nonneg_left h.boundD (Nat.cast_nonneg W),
    mul_le_mul_of_nonneg_left h.boundR (Nat.cast_nonneg W),
    mul_le_mul_of_nonneg_left h.boundS (Nat.cast_nonneg W)]

theorem capped (C : ℕ) :
    Capped g (Δ+τ) 0 (b*v common) τ (τ-δ₀)
      ((Bx*wx + By*wy + e*max wx wy) + rs)
      ((Bx*wx + By*wy + e*max wx wy) + qs)
      (movingInputCost v (δ*k*A) (δ*l*A)) (movingContactCost k l W v (δ*k*A) (δ*l*A))
      e C W (movingCap A e C W δ U G R) := by
  have hR := h.rangeNonneg
  have hU := h.boundNonneg
  have hd := h.degree
  have hq : Bx*wx + By*wy + e*max wx wy + qs ≤ R+3 := by
    linarith only [h.xb,h.yb,h.heights,h.small,h.boundQ]
  exact h.left.capped h.saving.le h.small h.saving.le h.capNonneg h.bound (by positivity) hq
    (by positivity) h.contact (Nat.cast_nonneg e) (Nat.cast_nonneg C) (Nat.cast_nonneg W)

theorem output {α σ K : Type} [Field K] {p m : ℕ} [Fact p.Prime]
    {w : σ → ℝ} {S : Set (σ → OAI.NumberTheory.ABC.Witt.W p (m+1) K)}
    {T : α → σ → OAI.NumberTheory.ABC.Witt.W p (m+1) K}
    {m₀ : MvPolynomial σ K}
    (hdet : ∃ F J, Pair w S T m₀
      (leftCost 0 (b*v common) τ (τ-δ₀) ((Bx*wx + By*wy + e*max wx wy) + rs)
        (movingInputCost v (δ*k*A) (δ*l*A)))
      (rightCost 0 (b*v common) τ ((Bx*wx + By*wy + e*max wx wy) + qs)
        (movingContactCost k l W v (δ*k*A) (δ*l*A)))
      (leftCost 0 0 0 0 e C) (rightCost 0 0 0 e W) F J) :
    let H := movingCap A e C W δ U G R
    1 ≤ H ∧ Δ+τ ≤ H ∧ b*v common + τ ≤ Δ+τ+g ∧
      ∃ F J, Pair w S T m₀ (Δ+τ-8*g) H H H F J := by
  have h' := h.capped C
  exact ⟨h'.key,h'.gamma,h'.factor,h'.close hdet⟩

end MovingBudget

end Consecutive.Final
end
end
end FileFinalCostTwo

-- Runs.FinalCostFixed
section FileFinalCostFixed
section
namespace Consecutive.Final

open Detect

variable {g Δ τ j d t v r q f L e ef eL s : ℝ}

theorem fixed_window {A b k n z W Bx Bθ : ℕ}
    {wx wy Yw Dw rw wu wθ ω : ℝ}
    (hA : 100 ≤ A) (hn : k ≤ n) (hz : 1 ≤ z)
    (hg : 0 < g) (hg' : g ≤ 1/64)
    (hω : 6 * ((W : ℝ) + b + z + 1)*ω ≤ g)
    (hx : 0 ≤ wx) (hxs : wx ≤ ω) (hts : wθ ≤ ω)
    (hwu : wu ≤ ω)
    (hx₁ : 32*g ≤ k*wx) (hx₂ : k*wx ≤ 1) (hy₁ : 32*g ≤ wy)
    (hY₁ : Yw ≤ wy+3*ω) (hY₂ : Yw ≤ 0.35)
    (hd : b * Dw ≤ Δ + 3*b*ω) (hΔ : (A : ℝ)/2 ≤ Δ)
    (hr : rw ≤ n*wx + z*wy + 3*ω)
    (hBx : Bx*wx ≤ g) (hBθ : Bθ*wθ ≤ g) :
    Window g (Δ+(n*wx+z*wy)) (W*wu) (b*Dw) (n*wx+z*Yw)
      (max (↑(n-k : ℕ)*wx + z*Yw) (n*wx + ↑(z-1 : ℕ)*Yw))
      ((Bx*wx + Bθ*wθ + ↑(z+z : ℕ)*ω + z*max wx wθ) + rw)
      ((0.03*k*A)*wx + (1.20*A)*Yw) := by
  have hω' : 0 ≤ ω := hx.trans hxs
  have hW := mul_nonneg (Nat.cast_nonneg W) hω'
  have hb := mul_nonneg (Nat.cast_nonneg b) hω'
  have hm := mul_nonneg (Nat.cast_nonneg z) hω'
  have h₁ : 3 * b * ω ≤ g/2 := by linarith only [hω,hW,hm,hω']
  have h₂ : 3 * z * ω ≤ g/2 := by linarith only [hω,hW,hb,hω']
  have h₃ : W * ω ≤ g := by linarith only [hω,hb,hm,hW,hω']
  have h₄ : 3 * ω ≤ g/2 := by linarith only [hω,hW,hb,hm]
  have hY := mul_le_mul_of_nonneg_left hY₁ (Nat.cast_nonneg z)
  refine window_of_bounds hg.le
    ((mul_le_mul_of_nonneg_left hwu (Nat.cast_nonneg W)).trans h₃)
    (hd.trans (add_le_add le_rfl h₁)) ?_ ?_ ?_ ?_
  · linarith only [hY,h₂]
  · apply max_le
    · rw [Nat.cast_sub hn]
      linarith only [hY,h₂,hx₁,hg]
    · have hs := mul_le_mul_of_nonneg_left hY₁
        (show 0 ≤ (z : ℝ)-1 from sub_nonneg.mpr (Nat.one_le_cast.mpr hz))
      rw [Nat.cast_sub hz, Nat.cast_one]
      linarith only [hs,h₂,hy₁,hg,hω']
  · rw [Nat.cast_add]
    have hm' := mul_le_mul_of_nonneg_left (max_le hxs hts) (Nat.cast_nonneg z)
    linarith only [hr,hBx,hBθ,hm',h₂,h₄,hg]
  · have hA' : (100 : ℝ) ≤ A := by exact_mod_cast hA
    linarith only [hΔ,hA',hg',mul_le_mul_of_nonneg_left hx₂ (Nat.cast_nonneg A),
      mul_le_mul_of_nonneg_left hY₂ (Nat.cast_nonneg A)]

end Consecutive.Final
end
end FileFinalCostFixed
