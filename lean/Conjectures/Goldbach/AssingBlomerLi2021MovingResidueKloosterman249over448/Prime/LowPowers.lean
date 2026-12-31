import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.Dispersion
-- SPDX-License-Identifier: Apache-2.0

/-! ### DispLogBill -/

/-! Logarithmic majorant with three positive-part terms. -/

noncomputable section
namespace MovingPlane.Dispersion
open Finset Goldbach.Dyadic2k.HighModulus Bfi47 MovingPlane.Transfer MovingPlane.Folding MovingPlane.Sep WattEnergy
open scoped Classical ContDiff

variable {r s c m n A i : ℕ} {X T U V C ξ : ℝ}


open Real Filter
variable {M Z W Q B L G J : ℝ}

def account (h t m z b l g q u v : ℝ) :=
  9*t + 2*l + ((2*z-u-v) +
    (m + (h+max 0 (h+b-l)) + 2*(h+b)) +
    ((h+max 0 ((g+u)/2-q))+(h+max 0 (v-q)))) / 2

lemma log_plus (h : 0 < W) : log (1+W) ≤ log 2 + max 0 (log W) := by
  by_cases he : W ≤ 1
  · exact (log_le_log (by positivity) (show 1+W ≤ 2 by linarith)).trans
      (le_add_of_nonneg_right (le_max_left ..))
  refine (log_le_log (by positivity) (show 1+W ≤ 2*W by linarith)).trans ?_
  rw [log_mul (by norm_num) h.ne']
  exact add_le_add_right (le_max_right ..) _

lemma bill_pos (ht : 0 < T) (hm : 0 < M) (hz : 0 < Z) (hb : 0 < B)
    (hl : 0 < L) (g : ℝ) (hq : 0 < Q) (hu : 0 < U) (hv : 0 < V) :
    0 < bill T M Z B L g Q U V := by unfold bill tariff; positivity

lemma log_bill (ht : 0 < T) (hm : 0 < M) (hz : 0 < Z) (hb : 0 < B)
    (hl : 0 < L) (hg : 0 < G) (hq : 0 < Q) (hu : 0 < U) (hv : 0 < V) :
    log (bill T M Z B L G Q U V) ≤
      account (log 2) (log T) (log M) (log Z) (log B) (log L) (log G) (log Q) (log U) (log V) := by
  have h₁ := log_plus (show 0 < 2*B/L by positivity)
  have h₂ := log_plus (show 0 < √(G*U)/Q by positivity)
  have h₃ := log_plus (div_pos hv hq)
  unfold bill tariff account
  simp (disch:=positivity) only [log_mul,log_div,log_sqrt,log_pow,Nat.cast_ofNat] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

lemma log_four : log 4 = 2*log 2 := by
  rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num),two_mul]
lemma log_eight : log 8 = 3*log 2 := by
  rw [show (8:ℝ) = 2*4 by norm_num,log_mul (by norm_num) (by norm_num),log_four]
  ring
lemma log_sixteen : log 16 = 4*log 2 := by
  rw [show (16:ℝ) = 4*4 by norm_num,log_mul (by norm_num) (by norm_num),log_four]
  ring
lemma log_128 : log 128 = 7*log 2 := by
  rw [show (128:ℝ) = 8*16 by norm_num,log_mul (by norm_num) (by norm_num),log_sixteen,log_eight]
  ring

end MovingPlane.Dispersion
end

/-! ### DispAreas -/

/-! Converting real logarithmic inequalities into all area and price conditions. -/

noncomputable section
namespace MovingPlane.Dispersion
open Finset Goldbach.Dyadic2k.HighModulus Bfi47 MovingPlane.Transfer MovingPlane.Folding MovingPlane.Sep WattEnergy
open scoped Classical ContDiff

variable {r s c m n A i : ℕ} {X T U V C ξ : ℝ}


open Real Filter
variable {M Z W Q B L G J : ℝ}

def width (X J : ℝ) := X^((999:ℝ)/1000)*J
def height (X J Z : ℝ) := Z^2/(2*X^((1001:ℝ)/1000)*J)
def low (x j : ℝ) := (999:ℝ)/1000*x+j
def high (h x j z : ℝ) := 2*z-(h+(1001:ℝ)/1000*x+j)
def logFit (h x m z b l a j s : ℝ) : Prop :=
  let u := low x j
  let v := high h x j z
  let n := 3*h+b+l
  u+v ≤ 2*z-h ∧ a+v ≤ 2*z-h ∧ m+n+u ≤ 2*z-h ∧
  2*h+u ≤ 5*x ∧ 2*h+v ≤ 5*x ∧ a ≤ 5*x ∧ m+n ≤ 5*x ∧ a+n ≤ 5*x ∧
  s ≤ 5*x ∧ m ≤ 5*x

structure Coverage (X T M Z B L G Q A J S E R : ℝ) : Prop where
  fit : ∀ {i s : ℕ}, (i:ℝ) = A → (s:ℝ) ≤ S →
    Admissible M (8*B*L) i s Z (width X J) (height X J Z) (X^5)
  price : E * bill T M Z B L G Q (width X J) (height X J Z) ≤ R

variable {S E R a : ℝ}
lemma low_log (hx : 0 < X) (hj : 0 < J) : log (width X J) = low (log X) (log J) := by
  rw [width,low,log_mul (by positivity) hj.ne',log_rpow hx]
lemma high_log (hx : 0 < X) (hj : 0 < J) (hz : 0 < Z) :
    log (height X J Z) = high (log 2) (log X) (log J) (log Z) := by
  unfold height high
  simp (disch:=positivity) only [log_div,log_mul,log_rpow,log_pow,Nat.cast_ofNat]

lemma covers (hx : 1 ≤ X) (ht : 0 < T) (hm : 0 < M) (hz : 0 < Z)
    (hb : 0 < B) (hl : 0 < L) (hg : 0 < G) (hq : 0 < Q)
    (ha : 0 < a) (hj : 0 < J) (hs : 0 < S) (he : 0 < E) (hr : 0 < R)
    (hf : logFit (log 2) (log X) (log M) (log Z) (log B) (log L) (log a) (log J) (log S))
    (hw : log E + account (log 2) (log T) (log M) (log Z) (log B) (log L) (log G) (log Q)
      (low (log X) (log J)) (high (log 2) (log X) (log J) (log Z)) ≤ log R) :
    Coverage X T M Z B L G Q a J S E R := by
  have hx' := one_pos.trans_le hx
  have hu : 0 < width X J := by unfold width; positivity
  have hv : 0 < height X J Z := by unfold height; positivity
  constructor
  · intro i s hi h
    have hw' : S ≤ X^5 := by
      apply (log_le_log_iff hs (by positivity)).mp
      rw [log_pow,Nat.cast_ofNat]
      exact hf.2.2.2.2.2.2.2.2.1
    obtain ⟨ha₁,ha₂,ha₃,ha₄,ha₅,ha₆,ha₇,ha₈,_,ha₁₀⟩ := hf
    refine ⟨hu,hv,?_,?_,?_,one_le_pow₀ hx,?_,?_,?_,?_,?_,h.trans hw',?_⟩
    all_goals
      try rw [hi]
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      simp (disch:=positivity) only [log_div,log_mul,log_pow,Nat.cast_ofNat,log_four,log_eight,
        low_log hx' hj,high_log hx' hj hz]
      assumption
  apply (log_le_log_iff (mul_pos he (bill_pos ht hm hz hb hl G hq hu hv)) hr).mp
  rw [log_mul he.ne' (bill_pos ht hm hz hb hl G hq hu hv).ne']
  refine (add_le_add_right (log_bill ht hm hz hb hl hg hq hu hv) _).trans ?_
  rw [low_log hx' hj,high_log hx' hj hz]
  exact hw

end MovingPlane.Dispersion
end

/-! ### DispThreshold -/

/-! A uniform divisor and logarithm allowance on the enlarged range. -/

noncomputable section
namespace MovingPlane.Dispersion
open Finset Goldbach.Dyadic2k.HighModulus Bfi47 MovingPlane.Transfer MovingPlane.Folding MovingPlane.Sep WattEnergy
open scoped Classical ContDiff

variable {r s c m n A i : ℕ} {X T U V C ξ : ℝ}


open Real Filter
variable {M Z W Q B L G J : ℝ}

lemma exists_threshold :
    ∃ H : ℝ, exp 2000 ≤ H ∧ ∀ X : ℝ, H ≤ X →
      1 ≤ X ∧ 1000000 * log 2 ≤ log X ∧
      ∃ T, Allowance (X^5) T ∧ log T ≤ log X / 100000 := by
  let e : ℝ := 1/1000000
  obtain ⟨k,hk,h⟩ := allowance_exists (ε:=e) (by unfold e; norm_num)
  refine ⟨max (exp 2000) (max (exp (1000000 * log 2)) (exp (100000 * log k))),
    le_max_left _ _,fun X hX => ?_⟩
  rw [max_le_iff,max_le_iff] at hX
  have hx : 1 ≤ X := (one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 2000)).trans hX.1
  have hp := one_pos.trans_le hx
  have he := log_le_log (exp_pos _) hX.2.1
  have hf := log_le_log (exp_pos _) hX.2.2
  rw [log_exp] at he hf
  obtain ⟨T,ht,hT⟩ := h (X^5) (one_le_pow₀ hx)
  have hcap : X^5 ≤ 4*X^5 := le_mul_of_one_le_left (by positivity) (by norm_num)
  refine ⟨hx,he,T,⟨ht.one,fun m hm ha => ht.divisors _ hm (ha.trans hcap),
    fun m hm ha => ht.logarithms _ hm (ha.trans hcap)⟩,?_⟩
  have h' := congrArg log hT
  rw [log_pow,log_mul hk.ne' (by positivity), log_rpow (by positivity),log_pow] at h'
  norm_num [e] at h'
  linarith only [h',hf,log_nonneg hx]

end MovingPlane.Dispersion
end

/-! ### DispSlot -/

/-! The geometric ranges and the two forms of the normalization. -/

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

lemma slot_of (hc : Coverage X T M Z B L G ((G:ℝ)*L^2) a W S E R)
    (hr : 0 < r) (hs : 0 < s) (hg : 0 < G) (hl : 0 < L)
    (hy : 0 < Y) (hd : 0 < D) (ha : (↑(Y*D:ℕ):ℝ) = a) (hs' : (s:ℝ) ≤ S)
    (hm : 0 < M) (hb : 0 < B) (hz : 0 < Z) (hC : 0 < C)
    (hu : L ≤ u) (hu' : u ≤ 4*L) (hv : L ≤ v) (h : u.Coprime v)
    (he : r*s=G*u*v)
    (hlo : Z ≤ (s:ℝ)*C*Real.sqrt r) (hhi : (s:ℝ)*C*Real.sqrt r ≤ 64*Z) :
    Slot (X^5) M B C Z ((G:ℝ)*L^2) (width X W) (height X W Z) G L Y D u v r s := by
  refine ⟨hr,hs,hC,hg,hl,hy,hd,hm,hb,by positivity,hz,hu',hv,h,he,?_,hlo,hhi,hc.fit ha hs'⟩
  rw [he,Nat.cast_mul,Nat.cast_mul,sq,←mul_assoc]
  gcongr

lemma range1 (hd : 0 < d) (hw : 0 < w) (hl : 0 < L) (hz : 0 < z)
    (hu : L ≤ u) (hu' : u ≤ 4*L) (hv : L ≤ v) (hv' : v ≤ 4*L) :
    z*L*Real.sqrt w ≤ (d:ℝ)*(z/d)*Real.sqrt (↑(w*u*v:ℕ):ℝ) ∧
    (d:ℝ)*(z/d)*Real.sqrt (↑(w*u*v:ℕ):ℝ) ≤ 64*(z*L*Real.sqrt w) := by
  have ht : (L:ℝ)*Real.sqrt w ≤ Real.sqrt (↑(w*u*v:ℕ):ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_comm,sq,Nat.cast_mul,Nat.cast_mul,←mul_assoc]
    gcongr
  have ht' : Real.sqrt (↑(w*u*v:ℕ):ℝ) ≤ 4*(L:ℝ)*Real.sqrt w := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_comm _ (w:ℝ),sq,Nat.cast_mul,Nat.cast_mul,←mul_assoc]
    have hu'' : (u:ℝ) ≤ 4*L := by exact_mod_cast hu'
    have hv'' : (v:ℝ) ≤ 4*L := by exact_mod_cast hv'
    gcongr
  rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hd).ne']
  constructor
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht hz.le
  refine (mul_le_mul_of_nonneg_left ht' hz.le).trans ?_
  rw [show z*(4*L*Real.sqrt w) = 4*(z*L*Real.sqrt w) by ring]
  gcongr
  norm_num

lemma range2 {P : ℝ} (hp : 0 < P) (hs : 0 < S) (hc : 0 < C)
    (hr₀ : P ≤ (r:ℝ)) (hr₁ : (r:ℝ) ≤ 16*P)
    (hs₀ : S ≤ (s:ℝ)) (hs₁ : (s:ℝ) ≤ 16*S) :
    S*C*Real.sqrt P ≤ (s:ℝ)*C*Real.sqrt r ∧
    (s:ℝ)*C*Real.sqrt r ≤ 64*(S*C*Real.sqrt P) := by
  have ht : Real.sqrt (r:ℝ) ≤ 4*Real.sqrt P := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    rw [mul_pow,Real.sq_sqrt hp.le]
    exact hr₁.trans_eq (by ring)
  constructor
  · gcongr
  rw [show 64*(S*C*Real.sqrt P) = 16*S*C*(4*Real.sqrt P) by ring]
  gcongr

end MovingPlane.Dispersion
end

/-! ### DispGeneral -/

/-! A uniform interface to the two dispersion estimates from the power bounds. -/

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

lemma basic_cost {P : Finset (ℕ × ℕ)} (hc : Coverage X T M Z B L G Q a W S E R)
    (he : 0 ≤ E) (f : ℝ → (ℕ × ℕ) → ℂ) (y : ℝ)
    (hL : 0 < L) (hp : ∀ p ∈ P, L ≤ p.1 ∧ p.1 ≤ 4*L ∧ L ≤ p.2 ∧ p.2 ≤ 4*L)
    (hA : 0 < A) (ha : (A:ℝ) = a) (ht : Allowance (X^5) T)
    (hs : 1 ≤ S)
    (hh : ∀ ξ, ∀ p ∈ P, ‖f ξ p‖ ≤
      basic T (invCost*T) K M Z B L G Q (width X W) (height X W Z) *
        common A p.1 p.2 * (1+|ξ|)^2) :
    E * ‖∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y : ℝ → ℂ) ξ * crossCuspExp (ξ*Real.log 4) *
        (∑ p ∈ P, f ξ p)‖ ≤ multiplierInt * K^2 * R := by
  have hA' := (hc.fit (s:=1) ha (by simpa using hs)).first
  have h := aggregate f y hL hp hA hA' ht hh
  refine (mul_le_mul_of_nonneg_left h he).trans ?_
  rw [mul_left_comm E]
  exact mul_le_mul_of_nonneg_left hc.price (mul_nonneg multInt_pos.le (sq_nonneg _))

lemma deriv_zero_norm (W : ℝ → ℂ)
    (h : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ K * B ^ (-(k:ℤ))) (x : ℝ) :
    ‖W x‖ ≤ K := by
  simpa only [iteratedDeriv_zero,Nat.cast_zero,neg_zero,zpow_zero,mul_one] using h 0 (by decide) x

end MovingPlane.Dispersion
end

/-! ### DispFirst -/

/-! Geometric estimate in the first range with a product on the left. -/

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

lemma first_case {P : Finset (ℕ × ℕ)} {J : ℝ}
    (hc : Coverage X T (4*F*J) (z*L*Real.sqrt w) B L (↑(d*w:ℕ)) (↑(d*w:ℕ)*L^2) a W d E R)
    (ht : Allowance (X^5) T) (he : 0 ≤ E) (hd : 0 < d) (hw : 0 < w)
    (hL : 0 < L) (hy : 0 < Y) (hD : 0 < D) (ha : (↑(Y*D:ℕ):ℝ) = a)
    (hz : 0 < z) (hf : 0 < F) (hj : 0 < J) (hb : 0 < B)
    (hp : ∀ p ∈ P, L ≤ p.1 ∧ p.1 ≤ 4*L ∧ L ≤ p.2 ∧ p.2 ≤ 4*L ∧ p.1.Coprime p.2)
    (sign : ℕ × ℕ → ℤ) (hs : ∀ p ∈ P, |sign p| = 1)
    (α : ℕ × ℕ → ℂ) (hα : ∀ p ∈ P, ‖α p‖ ≤ 1)
    (h₁ : ∀ x, ‖W₁ x‖ ≤ K) (h₂ : ∀ x, ‖W₂ x‖ ≤ K)
    (k : ℕ) (N₀ y : ℝ) :
    E * ‖∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y : ℝ → ℂ) ξ * crossCuspExp (ξ*Real.log 4) *
        (∑ p ∈ P, α p * firstSum d F J k W₁ W₂ B N₀ D p.1 p.2 (w*p.1*p.2) d
          (sign p) (z/d) ξ Y)‖ ≤ multiplierInt * K^2 * R := by
  refine basic_cost (P:=P) hc he (fun ξ p => α p * firstSum d F J k W₁ W₂ B N₀ D p.1 p.2
    (w*p.1*p.2) d (sign p) (z/d) ξ Y) y hL ?_ (mul_pos hy hD) ha ht (by exact_mod_cast hd) ?_
  · intro p h
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hp p h
    exact ⟨h₁,h₂,h₃,h₄⟩
  intro ξ p h
  obtain ⟨hu,hu',hv,hv',hcop⟩ := hp p h
  have hbound := range1 hd hw hL hz hu hu' hv hv'
  have hr := Nat.mul_pos (Nat.mul_pos hw (hL.trans_le hu)) (hL.trans_le hv)
  have H := slot_of hc hr hd (Nat.mul_pos hd hw) hL hy hD ha le_rfl
    (by positivity) hb (by positivity) (div_pos hz (Nat.cast_pos.mpr hd)) hu hu' hv hcop
    (by ring) hbound.1 hbound.2
  exact firstSum_le hd hf hj le_rfl k h₁ h₂ H ht (hs p h) ξ N₀ (hα p h)

end MovingPlane.Dispersion
end

/-! ### DispLog1 -/

/-! Rational verification of the power savings in dispersion case 1. -/

noncomputable section
namespace MovingPlane.Dispersion
open Real Filter
open scoped Classical
set_option maxHeartbeats 2800000 in
theorem log_case1 {h x τ m n d r g t w y v a L z F b J ε : ℝ}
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
    (e14 : 0 ≤ v)
    (e17 : 0 ≤ F)
    (e20 : a ≤ (1001/1000)*x)
    (e21 : (1-ε/40)*x ≤ (m+n))
    (e23 : d ≤ (n-(ε/10)*x))
    (e24 : r ≤ ((4*h+(14/25-ε+ε/10)*x)-n))
    (e25 : (1/2-ε/5)*x ≤ (d+r))
    (e29 : b ≤ ((4*h+((d+(2)*r)-(g+m)))+(ε/200)*x))
    (e30 : (1/3-ε/40)*x ≤ n)
    (e31 : n ≤ (11/25)*x)
    (e32 : (r-((h+g)+w)) ≤ L)
    (e33 : L ≤ ((h+r)-(g+w)))
    (e34 : ((n+r)-((2*h+g)+t)) ≤ z)
    (e35 : z ≤ (((2*h+n)+r)-(g+t)))
    (e36 : y ≤ (h+F))
    (e37 : (v+F) ≤ ((2*h+n)-((d+g)+t)))
    (e38 : J ≤ ((3*h+(z-n))+(ε/200)*x)) :
    logFit h x (((2*h+F)+J)) (((z+L)+(w)/2)) b L ((a+v)) (v) (y) ∧
    ((n+((w+(2)*(2*h+L)))/2)) + account h τ (((2*h+F)+J)) (((z+L)+(w)/2)) b L ((y+w)) (((y+w)+(2)*L))
      (low x v) (high h x v (((z+L)+(w)/2))) ≤ (((((2)*n+(3)*r)-((((2)*g+t)+w)+y))+(-(ε/2))*x)) := by
  constructor
  · unfold logFit low high
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · linarith only [e5]
    · linarith only [e20]
    · linarith only [e1, e4, e6, e7, e21, e29, e32, e34, e37, e38]
    · linarith only [e1, e5, e8, e10, e11, e17, e31, e37]
    · linarith only [e1, e3, e5, e7, e10, e11, e12, e14, e24, e33, e35]
    · linarith only [e1, e5, e8, e10, e11, e17, e20, e31, e37]
    · linarith only [e1, e3, e5, e7, e10, e11, e12, e14, e21, e24, e29, e33, e35, e37, e38]
    · linarith only [e1, e3, e5, e7, e10, e11, e12, e17, e20, e21, e24, e29, e33, e37]
    · linarith only [e1, e5, e8, e10, e11, e14, e31, e36, e37]
    · linarith only [e1, e3, e5, e8, e10, e11, e14, e24, e35, e37, e38]
  unfold account
  rcases max_choice 0 (h+b-L) with h₁ | h₁ <;> rw [h₁] <;>
    rcases max_choice 0 ((((y+w))+low x v)/2-(((y+w)+(2)*L))) with h₂ | h₂ <;> rw [h₂] <;>
    rcases max_choice 0 (high h x v (((z+L)+(w)/2))-(((y+w)+(2)*L))) with h₃ | h₃ <;> rw [h₃] <;>
    unfold low high
  · linarith only [e1, e2, e3, e8, e10, e11, e12, e14, e21, e24, e25, e29, e30, e33, e35, e36, e37, e38]
  · linarith only [e1, e2, e3, e7, e10, e11, e12, e14, e21, e24, e29, e30, e33, e35, e36, e37, e38]
  · linarith only [e1, e2, e3, e8, e10, e11, e12, e14, e21, e24, e25, e29, e30, e33, e35, e36, e37, e38]
  · linarith only [e1, e2, e3, e7, e10, e11, e12, e14, e21, e23, e24, e29, e30, e33, e35, e36, e37, e38]
  · linarith only [e1, e2, e3, e7, e10, e11, e12, e14, e21, e24, e29, e30, e33, e35, e36, e37, e38]
  · linarith only [e1, e2, e3, e7, e10, e11, e12, e14, e21, e23, e24, e29, e30, e33, e35, e36, e37, e38]
  · linarith only [e1, e2, e3, e5, e10, e11, e12, e14, e21, e23, e24, e29, e33, e35, e36, e37, e38]
  · linarith only [e1, e2, e3, e5, e10, e11, e12, e14, e21, e23, e24, e29, e33, e35, e36, e37, e38]

end MovingPlane.Dispersion
end

/-! ### DispPowers1 -/

noncomputable section
namespace MovingPlane.Dispersion
open Real Filter
open scoped Classical
set_option maxHeartbeats 1500000 in
theorem powers1 {X T m n d r g t w y v a L z F b J ε : ℝ}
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
    (h25 : X^(1/2-ε/5) ≤ d*r)
    (_h26 : d*g*t ≤ n)
    (_h27 : t ≤ 2*r/g)
    (_h28 : w ≤ 2*r/g)
    (h29 : b ≤ 16*(d*r^2/(g*m))*X^(ε/200))
    (h30 : X^(1/3-ε/40) ≤ n)
    (h31 : n ≤ X^((11:ℝ)/25))
    (h32 : r/(2*g*w) ≤ L)
    (h33 : L ≤ 2*r/(g*w))
    (h34 : n*r/(4*g*t) ≤ z)
    (h35 : z ≤ 4*n*r/(g*t))
    (h36 : y ≤ 2*F)
    (h37 : v*F ≤ 4*n/(d*g*t))
    (h38 : J ≤ 8*(z/n)*X^(ε/200))
    (hz : 0 < z) :
    Coverage X T (4*F*J) (z*L*Real.sqrt (w)) b L (y*w) (y*w*L^2) (a*v) v (y) (n*Real.sqrt (w*(4*L)^2)) (n^2*r^3/(g^2*t*w*y)*X^(-(ε/2))) := by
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
  have e14 := log_nonneg h14
  have e17 := log_nonneg h17
  have e20 := log_le_log (by positivity) h20
  have e21 := log_le_log (by positivity) h21
  have e23 := log_le_log (by positivity) h23
  have e24 := log_le_log (by positivity) h24
  have e25 := log_le_log (by positivity) h25
  have e29 := log_le_log (by positivity) h29
  have e30 := log_le_log (by positivity) h30
  have e31 := log_le_log (by positivity) h31
  have e32 := log_le_log (by positivity) h32
  have e33 := log_le_log (by positivity) h33
  have e34 := log_le_log (by positivity) h34
  have e35 := log_le_log (by positivity) h35
  have e36 := log_le_log (by positivity) h36
  have e37 := log_le_log (by positivity) h37
  have e38 := log_le_log (by positivity) h38
  simp (disch:=positivity) only [log_one,log_mul,log_div,log_pow,log_rpow,log_sqrt,log_four,log_eight,log_sixteen,log_128,Nat.cast_ofNat] at e20 e21 e23 e24 e25 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38
  have hc := log_case1 e1 e2 e3 e4 e5 e6 e7 e8 e10 e11 e12 e14 e17 e20 e21 e23 e24 e25 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38
  refine covers h5 ht (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    ?_ ?_
  · simpa (disch:=positivity) only [log_one,log_mul,log_div,log_pow,log_rpow,log_sqrt,log_four,log_eight,log_sixteen,log_128,Nat.cast_ofNat] using hc.1
  simpa (disch:=positivity) only [log_one,log_mul,log_div,log_pow,log_rpow,log_sqrt,log_four,log_eight,log_sixteen,log_128,Nat.cast_ofNat] using hc.2

end MovingPlane.Dispersion
end

/-! ### UniformCore1 -/

/- Adapted from BfiS1Case1Core (statement only) in the BFI 1986 formalization
   of the Goldbach-Proofs contributors (Apache-2.0). -/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Bfi47Spec.Exc Bfi47Spec.Weighted Bfi47Spec.Watt Bfi47Spec.Sparse Bfi47Spec.Bilinear

noncomputable section

open MovingPlane.Dispersion

set_option maxHeartbeats 700000 in
theorem motion_case1_kuz_shell_bound {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) :
    ∃ (C_c1 X₀ : ℝ), 0 < C_c1 ∧ Real.exp 2000 ≤ X₀ ∧
      ∀ (X : ℕ), X₀ ≤ (X : ℝ) →
        ∀ (a : ℤ), a ≠ 0 → (a.natAbs : ℝ) ≤ (X:ℝ)^((1001:ℝ)/1000) →
        ∀ (M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ : ℕ),
          1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
          1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 2 * K₁ →
          (X : ℝ) ^ ((1 : ℝ) / 3 - ε / 40) ≤ (K₁ : ℝ) →
          (K₁ : ℝ) ≤ (X : ℝ) ^ ((11 : ℝ) / 25) →
          (X : ℝ) ^ (1 - ε / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
          M₂ * K₂ ≤ X →
          1 ≤ D₁ → D₁ ≤ D₂ → D₂ ≤ 2 * D₁ →
          1 ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
          (D₂ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) →
          (R₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((14 : ℝ) / 25 - ε + ε / 10) / (K₁ : ℝ) →
          (X : ℝ) ^ ((1 : ℝ) / 2 - ε / 5) ≤ ((D₁ * R₁ : ℕ) : ℝ) →
          ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((14 : ℝ) / 25 - ε) →
        ∀ (g d₀ g₁ d_f v_a v_f a_odd U₀ k_j : ℕ),
          1 ≤ g → g ≤ R₂ → D₁ * g ≤ K₁ →
          1 ≤ d₀ → d₀ ≤ K₁ / (D₁ * g) → (d₀ : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) →
          1 ≤ g₁ → Odd g₁ → (g₁ : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) →
          1 ≤ d_f → Odd d_f → g₁.Coprime d_f →
          1 ≤ a_odd → a_odd ≤ a.natAbs → (2 : ℕ) ^ v_a * a_odd = a.natAbs →
          1 ≤ U₀ → (R₁ : ℝ) / (2 * (g : ℝ) * (g₁ : ℝ)) ≤ (U₀ : ℝ) →
          (U₀ : ℝ) ≤ 2 * (R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ)) →
        ∀ (C_s F' B N₀ y_j Kw : ℝ),
          (K₁ : ℝ) * (R₁ : ℝ) / (4 * (g : ℝ) * (d₀ : ℝ)) ≤ C_s →
          C_s ≤ 4 * (K₁ : ℝ) * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) →
          1 ≤ F' → (d_f : ℝ) ≤ 2 * F' →
          (2 : ℝ) ^ v_f * F' ≤ 4 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) →
          1 ≤ B → B ≤ 16 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) * (M₁ : ℝ))) * (X : ℝ) ^ (ε / 200) →
          ((2 : ℝ) ^ k_j) ≤ 8 * (C_s / (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200) →
          1 ≤ N₀ → N₀ ≤ 16 * (a_odd : ℝ) * B * (U₀ : ℝ) → 0 ≤ Kw →
        ∀ (Pairs : Finset (ℕ × ℕ)),
          (∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧
            Odd p.1 ∧ Odd p.2 ∧ p.1.Coprime p.2 ∧ (p.1 * p.2).Coprime d_f) →
        ∀ (εp : (ℕ × ℕ) → ℤ), (∀ p ∈ Pairs, |εp p| = 1) →
        ∀ (w_p : (ℕ × ℕ) → ℂ), (∀ p ∈ Pairs, ‖w_p p‖ ≤ 1) →
        ∀ (W₁ W₂ : ℝ → ℂ),
          ContDiff ℝ 4 W₁ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0) →
          (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
          ContDiff ℝ 4 W₂ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0) →
          (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        let M_j : ℝ := (2 : ℝ) ^ k_j
        let C_arg : ℝ := C_s / (d_f : ℝ)
        ((K₁ : ℝ) * Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2)) *
          ‖∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
            (∑ p ∈ Pairs, w_p p *
              ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
              ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
              ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
                dispPhiTightS (((d_f * f : ℕ) : ℝ) / F') *
                (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
                bilDiffCoeff dyadBumpC W₁ W₂ B N₀ 0 0 a_odd p.1 p.2 n *
                geomDisp (g₁ * p.1 * p.2) d_f (εp p) C_arg (-ξ) (d_f * f * j) (2 ^ (v_a + v_f) * n))‖ ≤
          C_c1 * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (d_f : ℝ))) *
            (X : ℝ) ^ (-(ε / 2)) := by
  obtain ⟨H,hH,h⟩ := exists_threshold
  refine ⟨multiplierInt,H,multInt_pos,hH,?_⟩
  intro X hX a ha ha_bound M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo hMK_hi
    hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi hDR_lo hDR_hi
    g d₀ g₁ d_f v_a v_f a_odd U₀ k_j hg1 hg2 hDg hd01 hd0F hd0R hg1_1 hg1_odd hg1R
    hdf1 hdf_odd hcop_gd haodd1 haodd_le hva_eq hU1 hU_lo hU_hi
    C_s F' B N₀ y_j Kw hCs_lo hCs_hi hF' hdf_F hvF hB1 hB_hi hMj_hi hN1 hN2 hKw
    Pairs hPairs εp hεp w_p hwp W₁ W₂ hW₁_sm hW₁_supp hW₁_bd hW₂_sm hW₂_supp hW₂_bd M_j C_arg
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
  have hyp : (1:ℝ) ≤ d_f := by exact_mod_cast hdf1
  have hcp : 0 < C_s := lt_of_lt_of_le (by positivity) hCs_lo
  have hc := powers1 ht.pos hlog htlog hε hε_le hx hmp hnp hdp hrp hgp htp hwpos hyp hvp hap
    hlp hF' hB1 hjp ha_bound hMK_lo hmn hdh hrh hDR_lo hdt hd0R hg1R hB_hi hK_lo hK_hi
    hU_lo hU_hi hCs_lo hCs_hi hdf_F hvF hMj_hi hcp
  rw [←Nat.cast_mul d_f g₁] at hc
  have hp : ∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4*U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4*U₀ ∧ p.1.Coprime p.2 := by
    intro p h
    obtain ⟨h₁,h₂,h₃,h₄,_,_,h₅,_⟩ := hPairs p h
    exact ⟨h₁,h₂,h₃,h₄,h₅⟩
  have hb := first_case hc ht (by positivity) hdf1 hg1_1 hU1 hY haodd1 hprod hcp
    (one_pos.trans_le hF') (one_pos.trans_le hjp) (one_pos.trans_le hB1)
    hp εp hεp w_p hwp h₁ h₂ k_j N₀ y_j
  rw [←mul_assoc (multiplierInt*Kw^2)] at hb
  exact hb

end
end Bfi47
