import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.LowPowers
-- SPDX-License-Identifier: Apache-2.0

/-! ### DispLast -/

/-! Geometric estimate in the upper range for arbitrary left twists. -/

noncomputable section
namespace MovingPlane.Dispersion
open Finset Goldbach.Dyadic2k.HighModulus Bfi47 MovingPlane.Transfer MovingPlane.Folding MovingPlane.Sep WattEnergy
open scoped Classical ContDiff

variable {r s c m n A i : ℕ} {X T U V C ξ : ℝ}


open Bfi47Spec.Bilinear
variable {u v D L : ℕ} {B K N₀ : ℝ} {χ W₁ W₂ : ℝ → ℂ}

open MeasureTheory
open scoped FourierTransform SchwartzMap
variable {M Z W Q : ℝ} {G Y : ℕ} {σ : ℤ}

variable {F E R S z a : ℝ} {d w j : ℕ}

lemma last_case {P : Finset (ℕ × ℕ)} {J R₀ : ℝ}
    (hc : Coverage X T (2*J) (S*C*Real.sqrt R₀) B L G ((G:ℝ)*L^2) a W (16*S) E R)
    (ht : Allowance (X^5) T) (he : 0 ≤ E) (hg : 0 < G)
    (hL : 0 < L) (hy : 0 < Y) (hD : 0 < D) (ha : (↑(Y*D:ℕ):ℝ) = a)
    (hS : 1 ≤ S) (hR : 1 ≤ R₀) (hC : 0 < C) (hj : 0 < J) (hb : 0 < B)
    (fr fs : ℕ × ℕ → ℕ)
    (hp : ∀ p ∈ P, L ≤ p.1 ∧ p.1 ≤ 4*L ∧ L ≤ p.2 ∧ p.2 ≤ 4*L ∧ p.1.Coprime p.2 ∧
      fr p*fs p = G*p.1*p.2 ∧ R₀ ≤ (fr p:ℝ) ∧ (fr p:ℝ) ≤ 16*R₀ ∧ S ≤ (fs p:ℝ) ∧
      (fs p:ℝ) ≤ 16*S)
    (sign : ℕ × ℕ → ℤ) (hs : ∀ p ∈ P, |sign p| = 1)
    (α : ℝ → ℕ × ℕ → ℕ → ℂ) (hα : ∀ ξ, ∀ p ∈ P, ∀ j, ‖α ξ p j‖ ≤ 1)
    (h₁ : ∀ x, ‖W₁ x‖ ≤ K) (h₂ : ∀ x, ‖W₂ x‖ ≤ K)
    (k : ℕ) (N₀ y : ℝ) :
    E * ‖∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y : ℝ → ℂ) ξ * crossCuspExp (ξ*Real.log 4) *
        (∑ p ∈ P, lastSum (α ξ p) J k W₁ W₂ B N₀ D p.1 p.2 (fr p) (fs p)
          (sign p) C ξ Y)‖ ≤ multiplierInt * K^2 * R := by
  refine basic_cost (P:=P) hc he (fun ξ p => lastSum (α ξ p) J k W₁ W₂ B N₀ D p.1 p.2
    (fr p) (fs p) (sign p) C ξ Y) y hL ?_ (mul_pos hy hD) ha ht (by linarith) ?_
  · intro p h
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hp p h
    exact ⟨h₁,h₂,h₃,h₄⟩
  intro ξ p h
  obtain ⟨hu,hu',hv,_,hcop,hprod,hr₀,hr₁,hs₀,hs₁⟩ := hp p h
  have hbound := range2 (one_pos.trans_le hR) (one_pos.trans_le hS) hC hr₀ hr₁ hs₀ hs₁
  have hr := Nat.cast_pos.mp (one_pos.trans_le (hR.trans hr₀))
  have hs' := Nat.cast_pos.mp (one_pos.trans_le (hS.trans hs₀))
  have H := slot_of hc hr hs' hg hL hy hD ha hs₁
    (by positivity) hb (by positivity) hC hu hu' hv hcop hprod hbound.1 hbound.2
  exact lastSum_le hj le_rfl k h₁ h₂ H ht (hs p h) ξ N₀ (hα ξ p h)

end MovingPlane.Dispersion
end

/-! ### DispLog2 -/

/-! Rational verification of the power savings in dispersion case 2. -/

noncomputable section
namespace MovingPlane.Dispersion
open Real Filter
open scoped Classical
set_option maxHeartbeats 2800000 in
theorem log_case2 {h x τ m n d r g t w y v a L z F b J i P ε : ℝ}
    (e1 : 1000000*h ≤ x)
    (e2 : τ ≤ x/100000)
    (e3 : 0 ≤ ε*x)
    (e4 : ε*x ≤ x/100)
    (e5 : 0 ≤ x)
    (e6 : 0 ≤ m)
    (e7 : 0 ≤ n)
    (e8 : 0 ≤ d)
    (e10 : 0 ≤ g)
    (e11 : 0 ≤ t)
    (e12 : 0 ≤ w)
    (e13 : 0 ≤ y)
    (e14 : 0 ≤ v)
    (e17 : 0 ≤ F)
    (e20 : a ≤ (1001/1000)*x)
    (e21 : (1-ε/40)*x ≤ (m+n))
    (e23 : d ≤ (n-(ε/10)*x))
    (e24 : r ≤ ((4*h+(14/25-ε+ε/10)*x)-n))
    (e29 : b ≤ ((4*h+((d+(2)*r)-(g+m)))+(ε/200)*x))
    (e30 : (11/25)*x ≤ n)
    (e31 : n ≤ (4*h+(1/2)*x))
    (e32 : 0 ≤ i)
    (e36 : (v+F) ≤ ((2*h+n)-((d+g)+t)))
    (e37 : y ≤ F)
    (e38 : ((2)*r-((((4*h+(2)*g)+t)+w)+i)) ≤ L)
    (e39 : L ≤ ((4*h+(2)*r)-((((2)*g+t)+w)+i)))
    (e40 : ((2)*r-((4*h+(2)*g)+w)) ≤ P)
    (e41 : P ≤ ((4*h+(2)*r)-((2)*g+w)))
    (e42 : ((y+(2)*r)-(((4*h+(2)*g)+(2)*t)+i)) ≤ z)
    (e43 : z ≤ (((4*h+y)+(2)*r)-(((2)*g+(2)*t)+i)))
    (e44 : J ≤ ((7*h+((F+(2)*r)-(((2)*g+(2)*t)+i)))+(ε/200)*x)) :
    logFit h x ((h+J)) (((z+(n-y))+(P)/2)) b L ((a+v)) (v) ((4*h+z)) ∧
    (((n-F)+((4*h+P))/2)) + account h τ ((h+J)) (((z+(n-y))+(P)/2)) b L (((y+w)+i)) ((((y+w)+i)+(2)*L))
      (low x v) (high h x v (((z+(n-y))+(P)/2))) ≤ ((((((2)*n+(4)*r)+v)-(((((3)*g+t)+F)+w)+i))+(-(ε/2))*x)) := by
  constructor
  · unfold logFit low high
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · linarith only [e5]
    · linarith only [e20]
    · linarith only [e1, e4, e6, e7, e21, e29, e36, e39, e40, e42, e44]
    · linarith only [e1, e5, e8, e10, e11, e17, e31, e36]
    · linarith only [e1, e3, e5, e7, e10, e11, e12, e14, e24, e32, e41, e43]
    · linarith only [e1, e5, e8, e10, e11, e17, e20, e31, e36]
    · linarith only [e1, e3, e5, e7, e10, e11, e12, e14, e21, e24, e29, e32, e36, e39, e44]
    · linarith only [e1, e3, e5, e7, e10, e11, e12, e17, e20, e21, e24, e29, e32, e36, e39]
    · linarith only [e1, e3, e5, e7, e8, e10, e11, e14, e24, e32, e36, e37, e43]
    · linarith only [e1, e3, e5, e7, e8, e10, e11, e14, e24, e32, e36, e44]
  unfold account
  rcases max_choice 0 (h+b-L) with h₁ | h₁ <;> rw [h₁] <;>
    rcases max_choice 0 (((((y+w)+i))+low x v)/2-((((y+w)+i)+(2)*L))) with h₂ | h₂ <;> rw [h₂] <;>
    rcases max_choice 0 (high h x v (((z+(n-y))+(P)/2))-((((y+w)+i)+(2)*L))) with h₃ | h₃ <;> rw [h₃] <;>
    unfold low high
  · linarith only [e1, e2, e3, e7, e10, e11, e12, e14, e21, e23, e24, e29, e30, e32, e36, e39, e41, e44]
  · linarith only [e1, e2, e3, e7, e10, e11, e12, e13, e14, e21, e23, e24, e29, e30, e32, e36, e39, e41, e43, e44]
  · linarith only [e1, e2, e3, e7, e10, e11, e12, e13, e14, e21, e23, e24, e29, e30, e32, e36, e39, e41, e44]
  · linarith only [e1, e2, e3, e7, e10, e11, e12, e13, e14, e21, e23, e24, e29, e30, e32, e36, e41, e43, e44]
  · linarith only [e1, e2, e3, e7, e10, e11, e12, e14, e21, e23, e24, e29, e30, e32, e36, e39, e41, e44]
  · linarith only [e1, e2, e3, e7, e10, e11, e12, e13, e14, e21, e23, e24, e29, e30, e32, e36, e39, e41, e43, e44]
  · linarith only [e1, e2, e3, e5, e10, e11, e12, e13, e14, e21, e23, e24, e29, e32, e36, e39, e41, e44]
  · linarith only [e1, e2, e3, e5, e10, e11, e12, e13, e14, e21, e23, e24, e29, e32, e36, e38, e41, e43, e44]

end MovingPlane.Dispersion
end

/-! ### DispPowers2 -/

noncomputable section
namespace MovingPlane.Dispersion
open Real Filter
open scoped Classical
set_option maxHeartbeats 1500000 in
theorem powers2 {X T m n d r g t w y v a L z F b J i P ε : ℝ}
    (ht : 0 < T) (e1 : 1000000 * log 2 ≤ log X) (e2 : log T ≤ log X / 100000)
    (hε : 0 < ε) (hε' : ε ≤ 1/100)
    (h5 : 1 ≤ X)
    (h6 : 1 ≤ m)
    (h7 : 1 ≤ n)
    (h8 : 1 ≤ d)
    (h9 : 1 ≤ r)
    (h10 : 1 ≤ g)
    (h11 : 1 ≤ t)
    (h12 : 1 ≤ w)
    (h13 : 1 ≤ y)
    (h14 : 1 ≤ v)
    (h15 : 1 ≤ a)
    (h16 : 1 ≤ L)
    (h17 : 1 ≤ F)
    (h18 : 1 ≤ b)
    (h19 : 1 ≤ J)
    (h20 : a ≤ X^((1001:ℝ)/1000))
    (h21 : X^(1-ε/40) ≤ m*n)
    (_h22 : m*n ≤ X)
    (h23 : d ≤ n/X^(ε/10))
    (h24 : r ≤ 16*X^(14/25-ε+ε/10)/n)
    (_h25 : X^(1/2-ε/5) ≤ d*r)
    (_h26 : d*g*t ≤ n)
    (_h27 : t ≤ 2*r/g)
    (_h28 : w ≤ 2*r/g)
    (h29 : b ≤ 16*(d*r^2/(g*m))*X^(ε/200))
    (h30 : X^((11:ℝ)/25) ≤ n)
    (h31 : n ≤ 16*X^((1:ℝ)/2))
    (h32 : 1 ≤ i)
    (h33 : 1 ≤ P)
    (h34 : 1 ≤ z)
    (_h35 : i ≤ 2*r/(g*t))
    (h36 : v*F ≤ 4*n/(d*g*t))
    (h37 : y ≤ F)
    (h38 : r^2/(16*g^2*t*w*i) ≤ L)
    (h39 : L ≤ 16*r^2/(g^2*t*w*i))
    (h40 : r^2/(16*g^2*w) ≤ P)
    (h41 : P ≤ 16*r^2/(g^2*w))
    (h42 : y*r^2/(16*g^2*t^2*i) ≤ z)
    (h43 : z ≤ 16*y*r^2/(g^2*t^2*i))
    (h44 : J ≤ 128*(F*r^2/(g^2*t^2*i))*X^(ε/200)) :
    Coverage X T (2*J) (z*(n/y)*Real.sqrt (P)) b L (y*w*i) (y*w*i*L^2) (a*v) v (16*z) ((n/F)*Real.sqrt (16*P)) (n^2*r^4*v/(g^3*t*F*w*i)*X^(-(ε/2))) := by
  have e3 := mul_nonneg hε.le (log_nonneg h5)
  have e4 : ε * log X ≤ log X/100 := by
    linarith only [mul_le_mul_of_nonneg_right hε' (log_nonneg h5)]
  have e5 := log_nonneg h5
  have e6 := log_nonneg h6
  have e7 := log_nonneg h7
  have e8 := log_nonneg h8
  have e10 := log_nonneg h10
  have e11 := log_nonneg h11
  have e12 := log_nonneg h12
  have e13 := log_nonneg h13
  have e14 := log_nonneg h14
  have e17 := log_nonneg h17
  have e20 := log_le_log (by positivity) h20
  have e21 := log_le_log (by positivity) h21
  have e23 := log_le_log (by positivity) h23
  have e24 := log_le_log (by positivity) h24
  have e29 := log_le_log (by positivity) h29
  have e30 := log_le_log (by positivity) h30
  have e31 := log_le_log (by positivity) h31
  have e32 := log_nonneg h32
  have e36 := log_le_log (by positivity) h36
  have e37 := log_le_log (by positivity) h37
  have e38 := log_le_log (by positivity) h38
  have e39 := log_le_log (by positivity) h39
  have e40 := log_le_log (by positivity) h40
  have e41 := log_le_log (by positivity) h41
  have e42 := log_le_log (by positivity) h42
  have e43 := log_le_log (by positivity) h43
  have e44 := log_le_log (by positivity) h44
  simp (disch:=positivity) only [log_one,log_mul,log_div,log_pow,log_rpow,log_sqrt,log_four,log_eight,log_sixteen,log_128,Nat.cast_ofNat] at e20 e21 e23 e24 e29 e30 e31 e36 e37 e38 e39 e40 e41 e42 e43 e44
  have hc := log_case2 e1 e2 e3 e4 e5 e6 e7 e8 e10 e11 e12 e13 e14 e17 e20 e21 e23 e24 e29 e30 e31 e32 e36 e37 e38 e39 e40 e41 e42 e43 e44
  refine covers h5 ht (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    ?_ ?_
  · simpa (disch:=positivity) only [log_one,log_mul,log_div,log_pow,log_rpow,log_sqrt,log_four,log_eight,log_sixteen,log_128,Nat.cast_ofNat] using hc.1
  simpa (disch:=positivity) only [log_one,log_mul,log_div,log_pow,log_rpow,log_sqrt,log_four,log_eight,log_sixteen,log_128,Nat.cast_ofNat] using hc.2

end MovingPlane.Dispersion
end

/-! ### UniformCore2 -/

/- Adapted from BfiS1Case2BCore (statement only) in the BFI 1986 formalization
   of the Goldbach-Proofs contributors (Apache-2.0). -/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Bfi47Spec.Exc Bfi47Spec.Weighted Bfi47Spec.Watt Bfi47Spec.Sparse Bfi47Spec.Bilinear

noncomputable section

open MovingPlane.Dispersion

set_option maxHeartbeats 700000 in
theorem motion_case2B_kuz_shell_bound {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) :
    ∃ (C_c2b X₀ : ℝ), 0 < C_c2b ∧ Real.exp 2000 ≤ X₀ ∧
      ∀ (X : ℕ), X₀ ≤ (X : ℝ) →
        ∀ (a : ℤ), a ≠ 0 → (a.natAbs : ℝ) ≤ (X:ℝ)^((1001:ℝ)/1000) →
        ∀ (M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ : ℕ),
          1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
          1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 2 * K₁ →
          (X : ℝ) ^ ((11 : ℝ) / 25) ≤ (K₁ : ℝ) →
          (K₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) →
          (X : ℝ) ^ (1 - ε / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
          M₂ * K₂ ≤ X →
          1 ≤ D₁ → D₁ ≤ D₂ → D₂ ≤ 2 * D₁ →
          1 ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
          (D₂ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) →
          (R₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((14 : ℝ) / 25 - ε + ε / 10) / (K₁ : ℝ) →
          (X : ℝ) ^ ((1 : ℝ) / 2 - ε / 5) ≤ ((D₁ * R₁ : ℕ) : ℝ) →
          ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((14 : ℝ) / 25 - ε) →
        ∀ (g d₀ g₁ g₂ f_odd d₁ v_a v_f a_odd U₀ k_j : ℕ),
          1 ≤ g → g ≤ R₂ → D₁ * g ≤ K₁ →
          1 ≤ d₀ → d₀ ≤ K₁ / (D₁ * g) → (d₀ : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) →
          1 ≤ g₁ → Odd g₁ → (g₁ : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) →
          1 ≤ g₂ → Odd g₂ → (g₂ : ℝ) ≤ 2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) →
          1 ≤ f_odd → Odd f_odd →
          (2 : ℝ) ^ v_f * (f_odd : ℝ) ≤ 4 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) →
          1 ≤ d₁ → Odd d₁ → d₁ ∣ f_odd →
          1 ≤ a_odd → a_odd ≤ a.natAbs → (2 : ℕ) ^ v_a * a_odd = a.natAbs →
          1 ≤ U₀ →
          (R₁ : ℝ) ^ 2 / (16 * (g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ)) ≤ (U₀ : ℝ) →
          (U₀ : ℝ) ≤ 16 * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ)) →
        ∀ (R₀ S₀ B N₀ y_j Kw : ℝ),
          1 ≤ R₀ →
          (R₁ : ℝ) ^ 2 / (16 * (g : ℝ) ^ 2 * (g₁ : ℝ)) ≤ R₀ →
          R₀ ≤ 16 * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (g₁ : ℝ)) →
          1 ≤ S₀ →
          (d₁ : ℝ) * (R₁ : ℝ) ^ 2 / (16 * (g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)) ≤ S₀ →
          S₀ ≤ 16 * (d₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)) →
          1 ≤ B → B ≤ 16 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) * (M₁ : ℝ))) * (X : ℝ) ^ (ε / 200) →
          ((2 : ℝ) ^ k_j) ≤ 128 * ((f_odd : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ))) * (X : ℝ) ^ (ε / 200) →
          1 ≤ N₀ → N₀ ≤ 16 * (a_odd : ℝ) * B * (U₀ : ℝ) → 0 ≤ Kw →
        ∀ (Pairs : Finset (ℕ × ℕ)) (r_f s_f : (ℕ × ℕ) → ℕ),
          (∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2 ∧
            Odd (r_f p) ∧ Odd (s_f p) ∧ (r_f p).Coprime (s_f p) ∧
            r_f p * s_f p = (d₁ * g₁ * g₂) * p.1 * p.2 ∧
            R₀ ≤ (r_f p : ℝ) ∧ (r_f p : ℝ) ≤ 16 * R₀ ∧
            S₀ ≤ (s_f p : ℝ) ∧ (s_f p : ℝ) ≤ 16 * S₀) →
        ∀ (εp : (ℕ × ℕ) → ℤ), (∀ p ∈ Pairs, |εp p| = 1) →
        ∀ (a_twist : ℝ → (ℕ × ℕ) → ℕ → ℂ),
          (∀ p ∈ Pairs, ∀ j, Continuous (fun ξ => a_twist ξ p j)) →
          (∀ ξ, ∀ p ∈ Pairs, ∀ j, ‖a_twist ξ p j‖ ≤ 1) →
        ∀ (W₁ W₂ : ℝ → ℂ),
          ContDiff ℝ 4 W₁ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0) →
          (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
          ContDiff ℝ 4 W₂ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0) →
          (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        let M_j : ℝ := (2 : ℝ) ^ k_j
        let C_arg : ℝ := (K₁ : ℝ) / (d₁ : ℝ)
        (((K₁ : ℝ) / (f_odd : ℝ)) * Real.sqrt (16 * R₀)) *
          ‖∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
            (∑ p ∈ Pairs,
              ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
              ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
                a_twist ξ p j *
                (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
                bilDiffCoeff dyadBumpC W₁ W₂ B N₀ 0 0 a_odd p.1 p.2 n *
                geomDisp (r_f p) (s_f p) (εp p) C_arg (-ξ) j (2 ^ (v_a + v_f) * n))‖ ≤
          C_c2b * Kw ^ 2 *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) /
              ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))) *
            (X : ℝ) ^ (-(ε / 2)) := by
  obtain ⟨H,hH,h⟩ := exists_threshold
  refine ⟨multiplierInt,H,multInt_pos,hH,?_⟩
  intro X hX a ha ha_bound M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo hMK_hi
    hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi hDR_lo hDR_hi
    g d₀ g₁ g₂ f_odd d₁ v_a v_f a_odd U₀ k_j hg1 hg2 hDg hd01 hd0F hd0R hg1_1 hg1_odd hg1R
    hg2_1 hg2_odd hg2R hf1 hf_odd hvf_f hd1_1 hd1_odd hd1_dvd
    haodd1 haodd_le hva_eq hU1 hU_lo hU_hi
    R₀ S₀ B N₀ y_j Kw hR₀1 hR₀_lo hR₀_hi hS₀1 hS₀_lo hS₀_hi
    hB1 hB_hi hMj_hi hN1 hN2 hKw
    Pairs r_f s_f hPairs εp hεp a_twist htw_cont htw W₁ W₂ hW₁_sm hW₁_supp hW₁_bd hW₂_sm hW₂_supp hW₂_bd M_j C_arg
  obtain ⟨hx,hlog,T,ht,htlog⟩ := h X hX
  have hmp : (1:ℝ) ≤ M₁ := by exact_mod_cast hM₁
  have hnp : (1:ℝ) ≤ K₁ := by exact_mod_cast hK₁
  have hdp : (1:ℝ) ≤ D₁ := by exact_mod_cast hD₁
  have hrp : (1:ℝ) ≤ R₁ := by exact_mod_cast hR₁
  have hgp : (1:ℝ) ≤ g := by exact_mod_cast hg1
  have htp : (1:ℝ) ≤ d₀ := by exact_mod_cast hd01
  have hwpos : (1:ℝ) ≤ g₁ := by exact_mod_cast hg1_1
  have hvp : (1:ℝ) ≤ 2 ^ v_f := one_le_pow₀ (by norm_num)
  have hap : (1:ℝ) ≤ a.natAbs := by exact_mod_cast (show 1 ≤ a.natAbs from Int.natAbs_pos.mpr ha)
  have hlp : (1:ℝ) ≤ U₀ := by exact_mod_cast hU1
  have hjp : 1 ≤ M_j := one_le_pow₀ (by norm_num)
  have hmn : (M₁:ℝ)*K₁ ≤ X := by exact_mod_cast (Nat.mul_le_mul hM hK).trans hMK_hi
  have hdt : (D₁:ℝ)*g*d₀ ≤ K₁ := by
    have he := (Nat.le_div_iff_mul_le (Nat.mul_pos hD₁ hg1)).mp hd0F
    rw [mul_comm] at he
    exact_mod_cast he
  have hdh := (Nat.cast_le.mpr hD).trans hD_hi
  have hrh := (Nat.cast_le.mpr hR).trans hR_hi
  rw [Nat.cast_mul] at hMK_lo hDR_lo
  have hY : 0 < (2:ℕ)^(v_a+v_f) := by positivity
  have hprod : (↑((2:ℕ)^(v_a+v_f)*a_odd:ℕ):ℝ) = a.natAbs*(2:ℝ)^v_f := by
    rw [pow_add,mul_right_comm, hva_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have h₁ := deriv_zero_norm W₁ hW₁_bd
  have h₂ := deriv_zero_norm W₂ hW₂_bd
  have hyp : (1:ℝ) ≤ d₁ := by exact_mod_cast hd1_1
  have hfp : (1:ℝ) ≤ f_odd := by exact_mod_cast hf1
  have hip : (1:ℝ) ≤ g₂ := by exact_mod_cast hg2_1
  have hf : (d₁:ℝ) ≤ f_odd := Nat.cast_le.mpr (Nat.le_of_dvd hf1 hd1_dvd)
  have hKhi := (Nat.cast_le.mpr hK).trans hK_hi
  have hc := powers2 ht.pos hlog htlog hε hε_le hx hmp hnp hdp hrp hgp htp hwpos hyp hvp hap
    hlp hfp hB1 hjp ha_bound hMK_lo hmn hdh hrh hDR_lo hdt hd0R hg1R hB_hi hK_lo hKhi
    hip hR₀1 hS₀1 hg2R hvf_f hf hU_lo hU_hi hR₀_lo hR₀_hi hS₀_lo hS₀_hi hMj_hi
  rw [←Nat.cast_mul d₁ g₁,←Nat.cast_mul (d₁*g₁) g₂] at hc
  have hp : ∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4*U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4*U₀ ∧ p.1.Coprime p.2 ∧
      r_f p*s_f p = (d₁*g₁*g₂)*p.1*p.2 ∧ R₀ ≤ (r_f p:ℝ) ∧ (r_f p:ℝ) ≤ 16*R₀ ∧
      S₀ ≤ (s_f p:ℝ) ∧ (s_f p:ℝ) ≤ 16*S₀ := by
    intro p h
    obtain ⟨h₁,h₂,h₃,h₄,h₅,_,_,_,h₆⟩ := hPairs p h
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  have hb := last_case hc ht (by positivity) (Nat.mul_pos (Nat.mul_pos hd1_1 hg1_1) hg2_1) hU1
    hY haodd1 hprod hS₀1 hR₀1 (by positivity) (one_pos.trans_le hjp) (one_pos.trans_le hB1)
    r_f s_f hp εp hεp a_twist htw h₁ h₂ k_j N₀ y_j
  rw [←mul_assoc (multiplierInt*Kw^2)] at hb
  exact hb

end
end Bfi47
