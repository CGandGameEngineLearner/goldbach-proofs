import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.Pillar.Passage
import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.Pillar.PositiveGap
-- SPDX-License-Identifier: Apache-2.0

/-! ### BoostPower -/

/-! Scaling the two independent heights. In the secondary term the new factor
is the coefficient length in place of the square root of level plus length. -/

noncomputable section
namespace WattMean
open WattSpec

variable {q M L r s : ℕ} {Q H X A B : ℝ}

def boostPower (δ X Q : ℝ) (q M L : ℕ) :=
  loss (1/X) (elevation Q M) (boost q L) * size δ q M * size δ q L

lemma boostPower_nn (δ X Q : ℝ) (q M L : ℕ) : 0 ≤ boostPower δ X Q q M L :=
  mul_nonneg (mul_nonneg (zero_le_one.trans (loss_one ..)) (size_nn ..)) (size_nn ..)

lemma boostPower_sq (δ X Q : ℝ) (hq : 0 < q) (M L : ℕ) :
    boostPower δ X Q q M L ^ 2 =
      (((M:ℝ)*q)^δ*((L:ℝ)*q)^δ) * ((M:ℝ)*L/q^2) *
      (area q M L * loss (1/X) (elevation Q M) (boost q L)^2) := by
  rw [boostPower,mul_pow,mul_pow,size_sq δ hq,size_sq δ hq,area]
  field_simp

def boostProfile (δ X Q : ℝ) (q M L : ℕ) :=
  front X * boostPower δ X Q q M L

lemma boostProfile_nn (δ X Q : ℝ) (q M L : ℕ) : 0 ≤ boostProfile δ X Q q M L :=
  mul_nonneg (front_nn _) (boostPower_nn ..)

end WattMean

namespace WattSum.Box
open WattSpec
open WattMean (elevation elevation_pos loss boost boost_pos)

variable (p : Box)
def boostArea := max p.rectangle (p.S*p.C*Real.sqrt (p.R*p.N^2))
def shortExtra := p.C^2*p.D*p.S*Real.sqrt (p.R*p.N^2)
def boostPrice := max (p.width*(p.Q+p.N)) p.shortExtra

lemma boostArea_pos : 0 < p.boostArea := p.rectangle_pos.trans_le (le_max_left ..)
lemma boostPrice_pos : 0 < p.boostPrice :=
  (mul_pos p.width_pos (add_pos p.Q_pos p.np)).trans_le (le_max_left ..)

lemma boost_price_eq :
    p.D^2*p.R*p.Q * (p.H*p.N/p.Q^2) * p.boostArea = p.N*p.boostPrice := by
  have := p.dp
  have := p.rp
  have := p.sp
  have := p.np
  have := p.Q_pos
  have := p.H_pos
  rw [boostArea,boostPrice,mul_max_of_nonneg _ _ (by positivity),mul_max_of_nonneg _ _ p.np.le]
  congr 1
  · simpa only [p.expense_zero, mul_zero,Real.rpow_zero,mul_one] using p.xeq 0
  · unfold shortExtra H Q
    field_simp

namespace Dyad
variable {p : Box} {r s M L : ℕ} {η : ℝ} (h : p.Dyad η r s M L)

include h


lemma boost_size :
    ((↑(r*s:ℕ):ℝ)+L)^2 ≤ 36*((L:ℝ)*boost (r*s) L)*p.N^2 := by
  let q := r*s
  let B := boost q L
  have hl := Nat.cast_pos (α:=ℝ) |>.mpr h.ll
  have hb : 0 < B := boost_pos q L
  have ho : 1 ≤ B := WattMean.boost_one .. 
  have he : (q:ℝ)^2 ≤ B * (L:ℝ)^3 := (div_le_iff₀ (by positivity)).mp (le_max_right ..)
  have hj : (L:ℝ)^2 ≤ B * (L:ℝ)^3 :=
    (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L from h.ll) : (1:ℝ) ≤ L)
      (by decide : 2 ≤ 3)).trans (le_mul_of_one_le_left (by positivity) ho)
  have hk : ((q:ℝ)+L)^2 ≤ 4*(B * (L:ℝ)^3) := by
    nlinarith only [he,hj,sq_nonneg ((q:ℝ)-L)]
  calc
    _ ≤ 4*(B*(L:ℝ)^3) := hk
    _ = (4*(L*B)) * (L:ℝ)^2 := by ring
    _ ≤ (4*(L*B)) * (3*p.N)^2 := by gcongr; exact h.lu
    _ = _ := by unfold B q; ring

set_option maxHeartbeats 700000 in
lemma boosted_height_cost :
    area (r*s) M L ^ 2 * (1/scale r s p.C M L)^2 ≤
      (1024*p.X^η*p.boostArea)^2 * (elevation p.Q M * boost (r*s) L) := by
  let q := r*s
  let A := elevation p.Q M
  let B := boost q L
  let x := (1/scale r s p.C M L)^2
  have hx : 0 ≤ x := sq_nonneg _
  have ha : 0 < A := elevation_pos p.Q h.ml
  have hb : 0 < B := boost_pos q L
  have hu := p.Q_pos
  have hn := p.np
  have hR := p.rp
  have hS := p.sp
  have hC := p.cp
  have ht := p.boostArea_pos
  have hz := h.Z_pos
  have he : (p.S*p.C*Real.sqrt (p.R*p.N^2))^2 ≤ p.boostArea^2 :=
    pow_le_pow_left₀ (by positivity) (le_max_right ..) _
  rw [mul_pow,Real.sq_sqrt (by positivity)] at he
  have h₁ := WattMean.elevated_height h.qu h.ml

  have h₂ := h.boost_size
  rw [area,mul_pow]
  calc
    _ ≤ 2600*(M*A) * (36*((L:ℝ)*B)*p.N^2) * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity)) hx
    _ = 93600*p.N^2 * (x * ((M:ℝ)*L)) * (A*B) := by ring
    _ ≤ 93600*p.N^2 * (8*(p.S^2*p.C^2*p.R)) * (A*B) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.averaged_scale
        (by positivity)) (by positivity)
    _ = 748800 * ((p.S*p.C)^2 * (p.R*p.N^2)) * (A*B) := by ring
    _ ≤ (1024*p.X^η)^2 * p.boostArea^2 * (A*B) := by
      have hh : 748800 ≤ (1024*p.X^η)^2 := by
        exact (show (748800:ℝ) ≤ 1024^2 by norm_num).trans
          (pow_le_pow_left₀ (by norm_num) (le_mul_of_one_le_right (by norm_num) h.Z_one) _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul hh he (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [←mul_pow]

lemma boosted_area :
    area (r*s) M L * WattMean.loss (1/scale r s p.C M L) (elevation p.Q M) (boost (r*s) L)^2 ≤
      1024*p.X^η*p.boostArea := by
  have := h.Z_pos
  have := p.boostArea_pos
  have := p.rectangle_pos
  have ha := elevation_pos p.Q h.ml
  have hb := boost_pos (r*s) L
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,WattMean.loss_pow,mul_max_of_nonneg _ _ (sq_nonneg _),mul_one]
  refine max_le (pow_le_pow_left₀ (area_pos _ h.ml h.ll).le (h.area_bound.trans ?_) _)
    (by rw [←mul_div_assoc]; exact (div_le_iff₀ (by positivity)).mpr h.boosted_height_cost)
  gcongr
  · norm_num
  · exact le_max_left ..

end Dyad
end WattSum.Box
end

/-! ### BoostScale -/

/-! The trace cost on the original scales. -/

noncomputable section
namespace WattSum.Box.Dyad
open WattSpec
variable {p : Box} {η T : ℝ} {r s M L : ℕ}
variable (h : p.Dyad η r s M L)

include h
lemma boost_power_le :
    p.D * Real.sqrt r * Real.sqrt p.Q * WattMean.boostPower η (scale r s p.C M L) p.Q (r*s) M L ≤
      64000 * (p.X^η)^4 * Real.sqrt p.N * Real.sqrt (p.boostPrice) := by
  have hx := h.Z_pos
  have hr := p.rp
  have hq := p.Q_pos
  have hn := p.np
  have he := p.boostPrice_pos
  have ha := area_pos (r*s) h.ml h.ll
  have hb := one_pos.trans_le (WattMean.loss_one (1/scale r s p.C M L) (WattMean.elevation p.Q M) (WattMean.boost (r*s) L))
  have ht := p.H_pos
  have hu := p.rectangle_pos
  have hv := p.boostArea_pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt hq.le,
    WattMean.boostPower_sq _ _ _ h.qp,mul_pow,mul_pow,Real.sq_sqrt hn.le,Real.sq_sqrt he.le]
  calc
    _ ≤ p.D^2 * (2*p.R) * p.Q *
        ((24*(p.X^η)^3 * (24*(p.X^η)^3)) * (1458*p.X^η*(p.H*p.N/p.Q^2)) *
          (1024*p.X^η*p.boostArea)) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.rr (sq_nonneg _)) hq.le)
        (mul_le_mul (mul_le_mul (mul_le_mul h.M_loss h.L_loss (by positivity) (by positivity))
          h.ML_q (by positivity) (by positivity)) h.boosted_area (by positivity)
          (by positivity)) (by positivity) (by positivity)
    _ = (2*24^2*1458*1024) * (p.X^η)^8 * (p.N*p.boostPrice) := by
      rw [←p.boost_price_eq]
      ring
    _ ≤ 64000^2 * (p.X^η)^8 * (p.N*p.boostPrice) := by gcongr; norm_num
    _ = _ := by ring

def boostFactor : ℝ := 401*401^4*64000
omit h in
lemma boostFactor_pos : 0 < boostFactor := by unfold boostFactor; positivity

lemma boost_profile_le (ht : WattEnergy.Allowance (27*p.X) T) :
    p.D * Real.sqrt r * Real.sqrt p.Q * WattMean.boostProfile η (scale r s p.C M L) p.Q (r*s) M L ≤
      boostFactor * T * (p.X^η)^8 * Real.sqrt p.N * Real.sqrt (p.boostPrice) := by
  let Y := scale r s p.C M L
  have hy : 0 < Y := h.scale_pos
  have hw : 1+Y ≤ 401*p.X^η := by linarith only [h.Z_one,show Y ≤ _ from h.scale_hi]
  have := p.dp
  have := h.Z_pos
  have := ht.pos
  have hp := WattMean.boostPower_nn η Y p.Q (r*s) M L
  calc
    _ = (1 + |Real.log Y|)*(1+Y)^4 *
        (p.D * Real.sqrt r * Real.sqrt p.Q * WattMean.boostPower η Y p.Q (r*s) M L) := by
      unfold WattMean.boostProfile WattMean.front Y
      ring
    _ ≤ 401*T*(401*p.X^η)^4 * (64000*(p.X^η)^4*Real.sqrt p.N * Real.sqrt (p.boostPrice)) := by
      exact mul_le_mul (mul_le_mul (h.scale_log ht) (pow_le_pow_left₀ (by positivity) hw 4)
        (by positivity) (by positivity)) h.boost_power_le (by positivity) (by positivity)
    _ = _ := by unfold boostFactor; ring

end WattSum.Box.Dyad
end

/-! ### BoostPass -/

/-! Applying the improved right-hand height to the Fourier integral. -/

noncomputable section
namespace WattSpec
open Finset Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open WattMean (piece piece_slot elevation debit phase)
open scoped ComplexConjugate FourierTransform

variable {δ R C K L U V H A Q : ℝ} {r s M N m n k : ℕ} {T : Finset ℕ} {ε : ℤ}

set_option maxHeartbeats 800000 in
lemma boost_trace (hR : 0 < R) (h : WattMean.BoostUniform δ R)
    (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s) (he : |ε| = 1)
    (hQ : 0 < Q) (hq : (↑(r*s:ℕ):ℝ) ≤ 4*Q)
    {X : ℝ} (hx : 0 < X) (hM : 1 ≤ M) (hl : k ≤ M) (hT : Slot T N)
    {d : ℕ → ℂ} (hv : 0 ≤ V) (hd : coeffSq T d ≤ N*V^2)
    (ξ : ℝ) {φ : ℝ → ℂ} (ht : WattMean.Test6 φ K) :
    ‖trace r s ε X φ (WattMean.piece M k) T (WattMean.phase M ξ) d‖ ≤
      K * R * (6*(1+|ξ|)) * V * Real.sqrt (debit hM Q k (r*s)) *
        WattMean.boostProfile δ X Q (r*s) M N := by
  have h₀ := Nat.mul_pos hr hs
  have he' := WattMean.elevation_pos Q hM
  have ht' := h hr hs hrs he hx he' (piece_slot hM hl) hT (WattMean.phase M ξ) d ht
  have h₁ := WattMean.debit_sqrt hM hQ hl h₀ hq ε ξ δ
  have h₂ := pay_sq hv hd δ (r*s)
  have hf := WattMean.front_nn X
  have hg := one_pos.trans_le (WattMean.loss_one (1/X) (elevation Q M) (WattMean.boost (r*s) N))
  have hk := ht.nn
  have hn := size_nn δ (r*s) M
  have hb := mul_nonneg hf hg.le
  refine ht'.trans ?_
  unfold WattMean.boostWeight
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hb) h₂
    (Real.sqrt_nonneg _) (by positivity)) (by positivity : 0 ≤ K*R)).trans_eq ?_
  unfold WattMean.boostProfile WattMean.boostPower
  ring

set_option maxHeartbeats 900000 in
theorem boost_bound (hR : 0 < R) (h : WattMean.BoostUniform δ R)
    (hH : 0 < H) (ht : ∀ ξ, WattMean.Test6 (linear ξ) (H*(1+|ξ|)^6))
    (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s) (he : |ε| = 1) (hC : 0 < C)
    (hQ : 0 < Q) (hq : (↑(r*s:ℕ):ℝ) ≤ 4*Q)
    (hM : 1 ≤ M) (hl : k ≤ M) (hT : Slot T N) (F : ℕ → ℝ → ℂ) (G : ℝ → ℂ) (d : ℕ → ℂ)
    (hf : ∀ n ∈ T, ∀ u, F n u ≠ 0 → |u| ≤ 2)
    (hk : 0 ≤ K) (hF : ∀ n ∈ T, Envelope₁₀ (F n) K) (hG : Envelope₁₀ G L)
    (hv : 0 ≤ V) (hd : coeffSq T d ≤ N*V^2) :
    ‖logPiece r s M k C ε T d F G‖ ≤
      H * R * 6 * V * Real.sqrt (debit hM Q k (r*s)) *
        WattMean.boostProfile δ (scale r s C M N) Q (r*s) M N * tax₁₀ L * tax₁₀ K := by
  rw [logPiece_eq hM hl hT F G d hf]
  refine separate_piece _ _ _ _ _ _ F G hF hG ?_
  intro ξ η
  rw [trace_piece hr hs hC hM hl hT,norm_mul]
  have hv' := mul_nonneg hv (major₁₀_nn hk ξ)
  have hx := scale_pos hr hs hC hM hT.one
  have hp := WattMean.boostProfile_nn δ (scale r s C M N) Q (r*s) M N
  have h₁ := major₁₀_nn hk ξ
  have h₂ := major₁₀_nn hG.nn η
  have h₃ := boost_trace hR h hr hs hrs he hQ hq hx hM hl hT hv'
    (right10 hF hd ξ η) (-(ξ+η)) (ht (-(ξ-η)))
  refine (mul_le_mul (hG.hat η) h₃ (norm_nonneg _) h₂).trans ?_
  let P := WattMean.boostProfile δ (scale r s C M N) Q (r*s) M N
  let D := Real.sqrt (debit hM Q k (r*s))
  have hP : 0 ≤ P := hp
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  calc
    _ = H*R*6*V*D*P*major₁₀ K ξ*major₁₀ L η * ((1+|-(ξ-η)|)^6*(1+|-(ξ+η)|)) := by
      unfold P D; ring
    _ ≤ H*R*6*V*D*P*major₁₀ K ξ*major₁₀ L η * (cap₈ ξ * cap₈ η) :=
      mul_le_mul_of_nonneg_left (modulation₁₀ ξ η) (by positivity)
    _ = _ := by unfold P D; ring

end WattSpec
end

/-! ### BoostBlock -/

/-! The short right interval and the sharp left interval. -/

noncomputable section
namespace WattSum
open Finset MeasureTheory WattEnergy WattSpec
open WattMean (debit piece piece_slot)
open Goldbach.Dyadic2k.HighModulus.BilateralLocal

variable {B : ℕ → ℝ} {M N m n r s k : ℕ} {S T : Finset ℕ} {σ : ℤ}
variable {δ V L R A K H J η : ℝ}

namespace Box
variable (p : Box)

lemma boost_slot_bound (a : Data B)
    (hR : 0 < R) (h : WattMean.BoostUniform δ R)
    (hH : 0 < H) (ht : ∀ ξ, WattMean.Test6 (linear ξ) (H*(1+|ξ|)^6))
    (hK : 0 < K) (hf : ∀ (r s : ℕ) (x y : ℝ), Envelope₁₀ (a.zLog r s x y) K)
    (hg : ∀ L ξ, |ξ| ≤ L → Envelope₁₀ (twist ξ) (A*(1+L)^10))
    (hr : 0 < r) (hs : s ∈ band p.S) (hrs : r.Coprime s) (hσ : |σ| = 1)
    (hq : (↑(r*s:ℕ):ℝ) ≤ 4*p.Q)
    (hM : 1 ≤ M) (hl : k ≤ M) (hT : Slot T N) (hw : (M:ℝ) ≤ p.window η)
    {d : ℕ → ℂ} (hv : 0 ≤ V) (hd : coeffSq T d ≤ N*V^2) :
    ‖p.block a σ r s (WattMean.piece M k) T d‖ ≤ p.D * Real.sqrt r *
      (H * R * 6 * V * Real.sqrt (debit hM p.Q k (r*s)) *
        WattMean.boostProfile δ (scale r s p.C M N) p.Q (r*s) M N *
        tax₁₀ (A*(1+45*p.X^η)^10) * tax₁₀ K * 2) := by
  have hs' : 0 < s := (mem_Icc.mp (band_sub _ hs)).1
  have he : |σ*a.sign| = 1 := by rw [abs_mul,hσ,one_mul]; rcases a.hs with h'|h' <;> simp [h']
  rw [p.block_eq a hr hσ,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg p.dp.le (Real.sqrt_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg p.dp.le (Real.sqrt_nonneg _))
  rw [show (2:ℝ) = volume.real ys by rw [ys,Real.volume_real_Icc]; norm_num]
  refine norm_setIntegral_le_of_norm_le_const (by rw [ys,Real.volume_Icc]; exact ENNReal.ofReal_lt_top) ?_
  intro y hy
  rw [p.piece_eq a hM hl]
  exact boost_bound hR h hH ht hr hs' hrs he p.cp p.Q_pos hq hM hl hT _ _ _
    (fun _ _ _ hh => a.zLog_active _ _ _ _ hh) hK.le
    (fun n _ => hf _ _ _ _) (hg _ _ (p.tone_le hs hσ hw hy)) hv hd

end Box

def BoostBound (B : ℕ → ℝ) (η K : ℝ) : Prop :=
  ∀ {p : Box} {r s M N : ℕ} (hp : p.Dyad η r s M N), r.Coprime s →
    ∀ {k : ℕ}, k ≤ M → ∀ {U : Finset ℕ}, Slot U N →
      ∀ {T : ℝ}, Allowance (27*p.X) T → ∀ (a : Data B) {σ : ℤ}, |σ| = 1 →
      ∀ {d : ℕ → ℂ} {V : ℝ}, 0 ≤ V → coeffSq U d ≤ N*V^2 →
      ‖p.block a σ r s (WattMean.piece M k) U d‖ ≤
        K * V * T * (p.X^η)^18 * Real.sqrt p.N * Real.sqrt p.boostPrice *
          Real.sqrt (debit hp.ml p.Q k (r*s)) / Real.sqrt p.Q

set_option maxHeartbeats 700000 in
lemma boost_blocks (hB : ∀ i, 0 < B i) (hR : 0 < R) (h : WattMean.BoostUniform η R) :
    ∃ K : ℝ, 0 < K ∧ BoostBound B η K := by
  obtain ⟨H,hH,ht⟩ := WattMean.linear6
  obtain ⟨A,hA,hg⟩ := twist_ten
  obtain ⟨K,hK,hf⟩ := Data.zLog_ten hB
  have h₁ := Box.Dyad.boostFactor_pos
  let J := H * R * 6 * Box.Dyad.boostFactor * tax₁₀ (A*46^10) * tax₁₀ K * 2
  refine ⟨J,by unfold J tax₁₀; positivity,?_⟩
  intro p r s M N hp hrs k hl U hU T hT a σ hσ d V hv hd
  have h₂ := hT.pos
  have h₃ := hp.Z_pos
  have h₄ := p.dp
  have h₅ := p.Q_pos
  have h₆ := WattMean.boostProfile_nn η (WattSpec.scale r s p.C M N) p.Q (r*s) M N
  have h₇ : 0 < tax₁₀ K := by unfold tax₁₀; positivity
  have h₈ : tax₁₀ (A*(1+45*p.X^η)^10) ≤ tax₁₀ (A*46^10) * (p.X^η)^10 := by
    have hx : 1+45*p.X^η ≤ 46*p.X^η := by linarith only [hp.Z_one]
    refine le_trans (b:=tax₁₀ (A*(46*p.X^η)^10)) ?_ ?_
    · unfold tax₁₀
      gcongr
    · exact le_of_eq (by unfold tax₁₀; ring)
  rw [le_div_iff₀ (by positivity)]
  have hb := p.boost_slot_bound a hR h hH ht hK (hf a) hg hp.rp hp.col hrs hσ hp.qu
    hp.ml hl hU hp.mu hv hd
  have ht' := tax₁₀_nn (by positivity : 0 ≤ A*(1+45*p.X^η)^10)
  refine (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)).trans ?_
  let P := WattMean.boostProfile η (WattSpec.scale r s p.C M N) p.Q (r*s) M N
  let W := Real.sqrt (debit hp.ml p.Q k (r*s))
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  calc
    _ = (H*R*6*V*W*tax₁₀ K*2) *
        ((p.D*Real.sqrt r*Real.sqrt p.Q*P) * tax₁₀ (A*(1+45*p.X^η)^10)) := by unfold P W; ring
    _ ≤ (H*R*6*V*W*tax₁₀ K*2) *
        ((Box.Dyad.boostFactor*T*(p.X^η)^8*Real.sqrt p.N*Real.sqrt p.boostPrice) *
        (tax₁₀ (A*46^10) * (p.X^η)^10)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hp.boost_profile_le hT) h₈ ht' (by positivity))
        (by positivity)
    _ = _ := by unfold J W; ring

end WattSum
end

/-! ### BoostForm -/

/-! Summation over levels and the full original expression. -/

noncomputable section
namespace WattSum
open Finset WattEnergy WattSpec
open WattMean (debit piece levelC)
variable {p : Box} {M k L : ℕ} {η K T C Y ε : ℝ} {B : ℕ → ℝ}

namespace Box

lemma boost_half (hp : p.core η) (hη : 0 < η) (hη' : η ≤ 1)
    (ht : Allowance (27*p.X) T) (hc : 0 < C) (h : WattMean.Standard η C)
    (hk : 0 < K) (hb : BoostBound B η K)
    (a : Data B) (w : Table) {σ : ℤ} (hσ : |σ| = 1) :
    ‖p.portion η a w σ‖ ≤ 256*K*(B 0)^2*Real.sqrt (64*levelC C)*(T^5*(p.X^η)^19) *
      Real.sqrt (p.mass w) * Real.sqrt p.N * Real.sqrt p.boostPrice := by
  have hx := p.xp
  have hz := ht.pos
  have hn : 1 ≤ p.nLen := by rw [nLen_eq]; linarith [p.hN]
  have hn' : p.nLen ≤ 6*p.X^2 := by
    rw [nLen_eq]
    exact mul_le_mul (by norm_num) (p.N_le_X.trans (le_self_pow₀ p.hX (by decide)))
      p.np.le (by norm_num)
  let f := fun (x : ℕ × ℕ) (m n : ℕ) =>
    w x.1 x.2 * (p.gamma a n * p.column a (σ*m) n x.1 x.2)
  let K' := K * (T*(B 0)^2) * T * (p.X^η)^18 * Real.sqrt p.N * Real.sqrt p.boostPrice
  have hK' : 0 ≤ K' := by unfold K'; positivity
  have hb' {M k L : ℕ} {U : Finset ℕ}
      (hM : 0 < M) (hl : k ≤ M) (hm : (M:ℝ) ≤ p.window η)
      (hU : Slot U L) (hlu : (L:ℝ) ≤ p.nLen) (hu : U ⊆ small p.nLen) :
      ‖∑ x ∈ p.levels, ∑ m ∈ WattMean.piece M k, ∑ n ∈ U, f x m n‖ ≤
      K' * Real.sqrt (p.mass w) * Real.sqrt (64*levelC C) * T * p.X^η := by
    rw [←p.levels_mass]
    refine levels_mean hc h hη hη' ht hM hl hm (fun x => ‖w x.1 x.2‖) _ hK' ?_
    intro x hxx
    obtain ⟨hx',hrs⟩ := mem_filter.mp hxx
    obtain ⟨hr,hs⟩ := mem_product.mp hx'
    have hd : p.Dyad η x.1 x.2 M L :=
      ⟨hη,hη',hp.1.1.small_turn,hr,hs,hM,hm,hU.one,hlu.trans_eq p.nLen_eq⟩
    have he := hb hd hrs hl hU ht a hσ (by positivity : 0 ≤ T*(B 0)^2)
      (sq_of_sup hU fun n hh => p.gamma_bound a ht n (hu hh))
    simp only [f,←mul_sum]
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left he (norm_nonneg (w x.1 x.2))).trans_eq
      (by unfold K' level; ring)
  have he : p.portion η a w σ =
      ∑ x ∈ p.levels, ∑ m ∈ small (p.window η), ∑ n ∈ small p.nLen, f x m n := by
    simp only [portion,half,block,f,mul_sum]
  rw [he]
  refine (piece_pair ht hη' hp.2 hn hn' f (by positivity) hb').trans_eq ?_
  unfold K'
  ring

lemma trunc_boost (hp : p.core η) (hη : 0 < η) (hη' : η ≤ 1)
    (ht : Allowance (27*p.X) T) (hc : 0 < C) (h : WattMean.Standard η C)
    (hk : 0 < K) (hb : BoostBound B η K)
    (a : Data B) (w : Table) :
    ‖p.trunc η a w‖ ≤ 512*K*(B 0)^2*Real.sqrt (64*levelC C)*(T^5*(p.X^η)^19) *
      Real.sqrt (p.mass w) * Real.sqrt p.N * Real.sqrt p.boostPrice := by
  have hi := fun {σ : ℤ} (hσ : |σ| = 1) =>
    boost_half hp hη hη' ht hc h hk hb a w hσ
  rw [p.trunc_eq]
  refine (norm_add_le ..).trans ((add_le_add (hi (σ:=1) (by norm_num))
    (hi (σ:=-1) (by norm_num))).trans_eq ?_)
  ring

end Box

theorem boost_modes (he : 0 < ε) (hη : 0 < η) (hη' : η ≤ 1) (hη'' : η ≤ ε/38)
    (hb : ∀ j, 0 < B j) :
    ∃ L : ℝ, 0 < L ∧ ∀ p : Box, p.core η → ∀ (a : Data B) w,
      ‖p.trunc η a w‖ ≤ L * p.quoted p.boostPrice ε w := by
  obtain ⟨R,hR,h⟩ := WattMean.uniform_boost hη hη'
  obtain ⟨K,hK,hb'⟩ := boost_blocks hb hR h
  obtain ⟨C,hC,hc⟩ := WattMean.uniform hη
  obtain ⟨H,hH,hH'⟩ := admissible (by positivity : 0 < ε/2)
  have := hb 0
  have := WattMean.levelC_pos hC
  refine ⟨512*K*(B 0)^2*Real.sqrt (64*levelC C)*H,by positivity,fun p hp a w => ?_⟩
  obtain ⟨T,ht,hT⟩ := hH' p
  refine (Box.trunc_boost hp hη hη' ht hC hc hK hb' a w).trans ?_
  calc
    _ ≤ 512*K*(B 0)^2*Real.sqrt (64*levelC C)*(H*p.X^ε) * Real.sqrt (p.mass w) *
        Real.sqrt p.N * Real.sqrt p.boostPrice := by
      gcongr (_*?_)*_*_*_
      exact power_mean p.hX hH hT hη''
    _ = _ := by unfold Box.quoted; ring

end WattSum
end

noncomputable section
namespace WattSum

theorem boost_form : BoundAt (fun p => max p.budget p.shortExtra) := by
  intro ε he B hb
  let η := min 1 (ε/38)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K,hK,hk⟩ := boost_modes he hη (min_le_left ..) (min_le_right ..) hb
  obtain ⟨L,hL,hl⟩ := (zero_valid (P:=fun _ => True) he).add (remainder_valid he hη) B hb
  obtain ⟨J,hJ,hj⟩ := (estimate_iff.mp complementary ε he) B hb
  refine ⟨K+L+J,by positivity,fun p a w => ?_⟩
  let Y := max p.budget p.shortExtra
  have hz : 0 ≤ p.quoted Y ε w := p.quoted_nn ..
  have h₀ : p.normal ε w ≤ p.quoted Y ε w := p.quoted_mono (le_max_left ..) ε w
  by_cases hh : p.Tight
  · have hi : ‖p.trunc η a w‖ ≤ K * p.quoted Y ε w := by
      rcases le_or_gt 1 (p.window η) with hw|hw
      · exact (hk p ⟨hh,hw⟩ a w).trans
          (mul_le_mul_of_nonneg_left (p.quoted_mono (max_le (p.base_le.trans (le_max_left ..)) (le_max_right ..)) ε w) hK.le)
      · have ht : p.top η = 0 := 
          Nat.lt_one_iff.mp ((Nat.floor_lt (p.window_pos η).le).mpr (by simpa using hw))
        have hzero : p.trunc η a w = 0 := by simp [Box.trunc,Box.inFreq,ht]
        rw [hzero,norm_zero]
        positivity
    have hd : ‖p.dual a w 0 + p.distant η a w‖ ≤ L * p.quoted Y ε w :=
      (hl p trivial a w).trans (mul_le_mul_of_nonneg_left h₀ hL.le)
    rw [p.split_trunc,add_right_comm,add_comm]
    refine (norm_add_le ..).trans ((add_le_add hi hd).trans ?_)
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hJ.le) hz
  · refine (hj p hh a w).trans ?_
    exact mul_le_mul (le_add_of_nonneg_left (add_pos hK hL).le) h₀ (p.normal_nn ..) (by positivity)

theorem boost_range : Estimate (fun p => p.shortExtra ≤ p.budget) :=
  boost_form.on fun _ h => max_le le_rfl h


end WattSum
end

/-! ### BoostResidual -/

/-! A bound in the original variables, with a minimum of two secondary terms. -/

noncomputable section
namespace WattSum

lemma BoundAt.min {F G : Box → ℝ} (h : BoundAt F) (g : BoundAt G) :
    BoundAt (fun p => min (F p) (G p)) := by
  intro ε he B hb
  obtain ⟨K,hk,hK⟩ := h ε he B hb
  obtain ⟨L,hl,hL⟩ := g ε he B hb
  refine ⟨max K L,hk.trans_le (le_max_left ..),fun p a w => ?_⟩
  dsimp only
  rcases le_total (F p) (G p) with h'|h'
  · rw [min_eq_left h']
    exact (hK p a w).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (p.quoted_nn ..))
  rw [min_eq_right h']
  exact (hL p a w).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (p.quoted_nn ..))

theorem combined :
    BoundAt (fun p => max p.budget (min p.extra p.shortExtra)) := by
  simp_rw [max_min_distrib_left]
  exact mean_form.min boost_form

namespace Box
variable {p : Box}

lemma shortExtra_narrow (h : p.C^2*p.N^2 ≤ p.R*(p.Q+p.N)^2) :
    p.shortExtra ≤ p.budget := by
  have hr := p.rp
  have hs := p.sp
  have hd := p.dp
  have hc := p.cp
  have hq := p.Q_pos
  have hn := p.np
  have h₀ : p.C * Real.sqrt (p.R*p.N^2) ≤ p.R*(p.Q+p.N) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow]
    exact le_trans (by ring_nf; exact le_rfl :
      p.C^2 * (p.R*p.N^2) ≤ p.R*(p.C^2*p.N^2))
      ((mul_le_mul_of_nonneg_left h hr.le).trans_eq (by ring))
  refine le_trans ?_ p.base_le
  calc
    _ = p.C*p.S*(p.D*(p.C*Real.sqrt (p.R*p.N^2))) := by unfold shortExtra; ring
    _ ≤ p.C*p.S*(p.D*(p.R*(p.Q+p.N))) := by gcongr
    _ = p.C*p.S*(p.D*p.R)*(p.Q+p.N) := by ring
    _ ≤ _ := by unfold width; gcongr; exact le_add_of_nonneg_left hc.le

lemma shortExtra_low (h : p.D^2*p.R*p.N^2 ≤ (p.Q+p.N)^2) :
    p.shortExtra ≤ p.budget := by
  have hr := p.rp
  have hs := p.sp
  have hd := p.dp
  have hc := p.cp
  have hq := p.Q_pos
  have hn := p.np
  have h₀ : p.D*Real.sqrt (p.R*p.N^2) ≤ p.Q+p.N := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),←mul_assoc]
    exact h
  refine le_trans ?_ p.base_le
  calc
    _ = p.C*p.S*p.C*(p.D*Real.sqrt (p.R*p.N^2)) := by unfold shortExtra; ring
    _ ≤ p.C*p.S*p.C*(p.Q+p.N) := by gcongr
    _ ≤ _ := by unfold width; gcongr; exact le_add_of_nonneg_right (by positivity)

def apex (p : Box) := p.peak ∧ p.budget < p.shortExtra

lemma apex.wide (h : p.apex) : p.R*(p.Q+p.N)^2 < p.C^2*p.N^2 :=
  lt_of_not_ge fun hh => h.2.not_ge (shortExtra_narrow hh)

lemma apex.tall (h : p.apex) : (p.Q+p.N)^2 < p.D^2*p.R*p.N^2 :=
  lt_of_not_ge fun hh => h.2.not_ge (shortExtra_low hh)

end Box

theorem further :
    Estimate (fun p => p.C^2*p.N^2 ≤ p.R*(p.Q+p.N)^2 ∨
      p.D^2*p.R*p.N^2 ≤ (p.Q+p.N)^2) :=
  boost_range.weaken fun _ h => h.elim Box.shortExtra_narrow Box.shortExtra_low

theorem outside_apex : Estimate (fun p => ¬p.apex) := by
  refine (outside_peak.union boost_range).weaken fun p hp => ?_
  by_cases h : p.peak
  · exact .inr (le_of_not_gt fun hh => hp ⟨h,hh⟩)
  exact .inl h

theorem apex_iff : Issued ↔ Estimate Box.apex := by
  rw [restate]
  exact ⟨fun h => h.weaken (fun _ _ => trivial),fun h =>
    (h.union outside_apex).weaken (fun p _ => Classical.em p.apex)⟩

def BoostResidual := ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  Valid ε (fun p => p.apex ∧ 1 ≤ p.window δ) (modes δ)

theorem boost_residual_iff : Issued ↔ BoostResidual := by
  rw [apex_iff,estimate_iff]
  constructor
  · exact fun h ε he => ⟨1,one_pos,((valid_iff_finite he one_pos).mp
      (h ε he)).weaken (fun _ h => h.1)⟩
  intro h ε he
  obtain ⟨η,hη,hh⟩ := h ε he
  refine (valid_iff_finite he hη).mpr ?_
  exact (hh.union (empty_valid ε η)).weaken fun p hp =>
      (le_or_gt 1 (p.window η)).imp_left (fun hw => ⟨hp,hw⟩)

end WattSum
end

/-! ### GapTrace -/

/-! Using a variable spectral exponent in the improved matrix bound. -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI DIBilinear BesselTransform Finset WattSpec
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ComplexConjugate

variable {q r s M N : ℕ} {I J : Finset ℕ} {X K A B C δ : ℝ} {φ : ℝ → ℂ}
  {ε : ℤ} {c d : ℕ → ℂ}



structure IndexBound where
  θ : ℝ
  lo : 0 ≤ θ
  hi : θ ≤ 1/4
  gap : WattSum.SurfaceGap θ

namespace IndexBound
variable (β : IndexBound)

def lossAt (Y A B : ℝ) := (max 1 (Y^2 / (A*B))) ^ β.θ

lemma lossAt_one (Y A B : ℝ) : 1 ≤ β.lossAt Y A B :=
  Real.one_le_rpow (le_max_left _ _) β.lo

lemma lossAt_eq (Y A B : ℝ) : β.lossAt Y A B = loss Y A B ^ (4*β.θ) := by
  unfold lossAt loss
  rw [←Real.rpow_mul (zero_le_one.trans (le_max_left ..)), show (1:ℝ)/4*(4*β.θ)=β.θ by ring]

lemma reweight {Y : ℝ} (ha : 0 < A) (hb : 0 < B) :
    loss Y (max 1 (Y^2 / (A*B)) * A) B = 1 := by
  rw [loss,mul_assoc,max_eq_left,Real.one_rpow]
  have hg : 0 < max 1 (Y^2/(A*B)) := one_pos.trans_le (le_max_left ..)
  rw [div_le_one (by positivity)]
  exact (div_le_iff₀ (by positivity)).mp (le_max_right ..)

def billAt (δ : ℝ) (hq : 0 < q) (A X : ℝ) (hI : Slot I M) (hJ : Slot J N)
    (ε : ℤ) (c d : ℕ → ℂ) :=
  front X * β.lossAt (1/X) A (boost q N) * Real.sqrt (bill δ hq A hI ε c) *
    Real.sqrt (WattSpec.cost δ q N J d)

lemma billAt_nn (δ : ℝ) (hq : 0 < q) (A X : ℝ) (hI : Slot I M) (hJ : Slot J N)
    (ε : ℤ) (c d : ℕ → ℂ) :
    0 ≤ β.billAt δ hq A X hI hJ ε c d :=
  mul_nonneg (mul_nonneg (mul_nonneg (front_nn _) (zero_le_one.trans (β.lossAt_one ..)))
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

set_option maxHeartbeats 800000 in
theorem small_at {U : ℝ} (hu0 : 0 < U) (hu1 : Boosted δ U) (hd : 0 ≤ δ) (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s)
    (he : |ε| = 1) (hx : 0 < X) (hx' : Small X) (ha : 0 < A)
    (hI : Slot I M) (hJ : Slot J N) (c d : ℕ → ℂ) (ht : Test6 φ K) :
    ‖trace r s ε X φ I J c d‖ ≤ K * (testC * Real.sqrt U) *
      β.billAt δ (Nat.mul_pos hr hs) A X hI hJ ε c d := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hI.one
  have hn : 0 < (N:ℝ) := by exact_mod_cast hJ.one
  have hq := Nat.mul_pos hr hs
  let g := ht.shifted hx hx'
  have hb := boost_pos (r*s) N
  let D := max 1 ((1/X)^2 / (A*boost (r*s) N))
  have hd1 : 1 ≤ D := le_max_left ..
  have hdp := one_pos.trans_le hd1
  have hh := raw_bound hr hs hrs he hm hn (mul_pos hdp ha) hb c d hI.pos hJ.pos
    (slot_bound hI) (slot_bound hJ) g (hx'.one hx)
  have eq : trace r s ε X φ I J c d = raw r s ε g.physical I J c d := by
    apply sum_congr rfl
    intro m hm'
    apply sum_congr rfl
    intro n hn'
    rw [show g = ht.shifted hx hx' from rfl,ht.phys hx hx' hr hs (hI.pos _ hm') (hJ.pos _ hn')]
  rw [eq]
  have hleft : price hq M A I (face ε c) hI.pos ≤ bill δ hq A hI ε c :=
    le_mul_of_one_le_left (price_nn hq hm ha _ _ _) (fee_one hq hI.one hd)
  have hb' := barrier_le ht hx hx' (D*A) (boost (r*s) N)
  rw [show loss (1/X) (D*A) (boost (r*s) N) = 1 from reweight ha hb,mul_one] at hb'
  have hu := barrier_nn g (hx'.one hx) (D*A) (boost (r*s) N)
  have hv := boost_sqrt hu0 hu1 hq hJ d
  have ht' := WattSum.SurfaceGap.sqrt_price β.gap β.lo hq hm ha hd1 I (face ε c) hI.pos
  have hl' := ht'.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hleft)
    (Real.rpow_nonneg hdp.le β.θ))
  refine hh.trans (le_trans (mul_le_mul (mul_le_mul hb' hl'
    (Real.sqrt_nonneg _) (hu.trans hb')) hv (Real.sqrt_nonneg _)
    (mul_nonneg (hu.trans hb') ((Real.sqrt_nonneg _).trans hl'))) ?_)
  unfold billAt lossAt D
  exact le_of_eq (by ring)

def UniformAt (δ C : ℝ) : Prop :=
  ∀ {r s : ℕ} (hr : 0 < r) (hs : 0 < s), r.Coprime s →
    ∀ {ε : ℤ}, |ε| = 1 → ∀ {X A : ℝ}, 0 < X → 0 < A →
    ∀ {M N : ℕ} {I J : Finset ℕ} (hI : Slot I M) (hJ : Slot J N),
    ∀ (c d : ℕ → ℂ) {φ : ℝ → ℂ} {K : ℝ}, Test6 φ K →
    ‖trace r s ε X φ I J c d‖ ≤ K * C * β.billAt δ (Nat.mul_pos hr hs) A X hI hJ ε c d

theorem uniform_at (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ β.UniformAt δ C := by
  obtain ⟨C,hC,h⟩ := WattSpec.selberg.matrix_bound (by norm_num) hd hd'
  obtain ⟨U,hu0,hu1⟩ := boost_sieve hd
  let K₀ := testC * Real.sqrt U
  have hk₀ : 0 < K₀ := mul_pos testC_pos (Real.sqrt_pos.mpr hu0)
  refine ⟨max K₀ (C*threshold),hk₀.trans_le (le_max_left ..),?_⟩
  intro r s hr hs hrs ε he X A hx ha M N I J hI hJ c d φ K ht
  have hq := Nat.mul_pos hr hs
  have hw := β.billAt_nn δ hq A X hI hJ ε c d
  by_cases hx' : Small X
  · exact (β.small_at hu0 hu1 hd.le hr hs hrs he hx hx' ha hI hJ c d ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) ht.nn) hw)
  refine (h hr hs hrs he hx hI hJ c d ht.toTest).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.nn) hw))
  have hk := ht.nn
  have hf := front_nn X
  have hl := β.lossAt_one (1/X) A (boost (r*s) N)
  have hb := fee_lower hq hI ha ε c δ
  have ho := one_pos.trans_le threshold_one
  calc
    _ ≤ K*C*front X*threshold*Real.sqrt (bill δ hq A hI ε c) *
        Real.sqrt (WattSpec.cost δ (r*s) N J d) := by
      have hb' : WattSpec.cost δ (r*s) M I c ≤ bill δ hq A hI ε c := hb
      have he' := excess_le hx hx' (r*s) M N
      gcongr
    _ ≤ _ := (le_mul_of_one_le_right (by positivity) hl).trans_eq (by unfold billAt; ring)

end IndexBound
end WattMean
end

/-! ### GapPower -/

/-! Interpolation of height costs with the explicit exponent. -/

noncomputable section
namespace WattMean.IndexBound
variable (β : IndexBound)
open WattSpec

variable {q M L r s : ℕ} {Q H X A B : ℝ}

def powerAt (δ X Q : ℝ) (q M L : ℕ) :=
  β.lossAt (1/X) (elevation Q M) (boost q L) * size δ q M * size δ q L

lemma powerAt_nn (δ X Q : ℝ) (q M L : ℕ) : 0 ≤ β.powerAt δ X Q q M L :=
  mul_nonneg (mul_nonneg (zero_le_one.trans (β.lossAt_one ..)) (size_nn ..)) (size_nn ..)

lemma powerAt_sq (δ X Q : ℝ) (hq : 0 < q) (M L : ℕ) :
    β.powerAt δ X Q q M L ^ 2 =
      (((M:ℝ)*q)^δ*((L:ℝ)*q)^δ) * ((M:ℝ)*L/q^2) *
      (area q M L * β.lossAt (1/X) (elevation Q M) (boost q L)^2) := by
  rw [powerAt,mul_pow,mul_pow,size_sq δ hq,size_sq δ hq,area]
  field_simp

def profileAt (δ X Q : ℝ) (q M L : ℕ) :=
  front X * β.powerAt δ X Q q M L

lemma profileAt_nn (δ X Q : ℝ) (q M L : ℕ) : 0 ≤ β.profileAt δ X Q q M L :=
  mul_nonneg (front_nn _) (β.powerAt_nn ..)

end WattMean.IndexBound

namespace WattSum.Box
open WattSpec
open WattMean (elevation elevation_pos loss boost boost_pos)

variable (p : Box)

variable (β : WattMean.IndexBound)

def compression := min p.meanArea p.boostArea / p.rectangle
def gapArea (θ : ℝ) := p.rectangle * p.compression^(4*θ)
def gapPrice (θ : ℝ) := p.width * (p.Q+p.N) * p.compression^(4*θ)

lemma compression_one : 1 ≤ p.compression :=
  (one_le_div p.rectangle_pos).mpr (le_min (le_max_left ..) (le_max_left ..))

lemma compression_pos : 0 < p.compression := one_pos.trans_le p.compression_one

lemma gapArea_pos (θ : ℝ) : 0 < p.gapArea θ :=
  mul_pos p.rectangle_pos (Real.rpow_pos_of_pos p.compression_pos _)
lemma gapPrice_pos (θ : ℝ) : 0 < p.gapPrice θ :=
  mul_pos (mul_pos p.width_pos (add_pos p.Q_pos p.np)) (Real.rpow_pos_of_pos p.compression_pos _)

lemma gap_price_eq (θ : ℝ) :
    p.D^2*p.R*p.Q * (p.H*p.N/p.Q^2) * p.gapArea θ = p.N*p.gapPrice θ := by
  have hx := p.xeq 0
  rw [p.expense_zero,mul_zero,Real.rpow_zero,mul_one] at hx
  rw [gapArea,gapPrice,←mul_assoc,hx,mul_assoc p.N]

private lemma interpolate {F A B t : ℝ} (_hF : 0 ≤ F) (hB : 0 < B)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hc : 0 < A) {V : ℝ} (hv : 0 < V)
    (h : F ≤ V) (hb : F*B ≤ V*A) : F*B^t ≤ V*A^t := by
  rcases le_total B A with ha|ha
  · exact mul_le_mul h (Real.rpow_le_rpow hB.le ha ht) (by positivity) hv.le
  have hr := Real.rpow_le_rpow_of_nonpos hc ha (sub_nonpos.mpr ht')
  have hj := mul_le_mul hb hr (Real.rpow_nonneg hB.le _) (by positivity)
  rwa [mul_assoc F,mul_comm B,←Real.rpow_add_one (ne_of_gt hB),sub_add_cancel,
    mul_assoc V,mul_comm A,←Real.rpow_add_one (ne_of_gt hc),sub_add_cancel] at hj

lemma loss_boost_le (Y A : ℝ) (hA : 0 < A) (q L : ℕ) :
    WattMean.loss Y A (boost q L) ≤ WattMean.loss Y A (height q L) := by
  have h := WattSpec.height_pos q L
  apply Real.rpow_le_rpow (zero_le_one.trans (le_max_left _ _)) _ (by norm_num)
  refine max_le_max le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_)
  exact mul_le_mul_of_nonneg_left (le_max_left ..) hA.le

namespace Dyad
variable {p : Box} {r s M L : ℕ} {η : ℝ} (h : p.Dyad η r s M L)

include h
lemma compact_area :
    area (r*s) M L * WattMean.loss (1/scale r s p.C M L) (elevation p.Q M) (boost (r*s) L)^2 ≤
      (1024*p.X^η*p.rectangle)*p.compression := by
  have hz := h.Z_pos
  have hp := p.rectangle_pos
  rw [compression,mul_assoc,mul_div_cancel₀ _ hp.ne',mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ h.boosted_area
  have ha := loss_boost_le (1/scale r s p.C M L) _ (elevation_pos p.Q h.ml) (r*s) L
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (WattMean.loss_one ..)) ha 2)
    (area_pos _ h.ml h.ll).le) (h.averaged_area.trans ?_)
  have := p.meanArea_pos
  gcongr
  norm_num

lemma gap_area :
    area (r*s) M L * β.lossAt (1/scale r s p.C M L) (elevation p.Q M) (boost (r*s) L)^2 ≤
      1024*p.X^η*p.gapArea β.θ := by
  have hz := h.Z_pos
  have hp := p.rectangle_pos
  rw [β.lossAt_eq,←Real.rpow_mul_natCast (zero_le_one.trans (WattMean.loss_one ..)),
    mul_comm (4*β.θ),Real.rpow_natCast_mul (zero_le_one.trans (WattMean.loss_one ..)),
    gapArea,←mul_assoc]
  have hθ := β.lo
  refine interpolate (area_pos _ h.ml h.ll).le (pow_pos
    (one_pos.trans_le (WattMean.loss_one ..)) 2) (by positivity)
    (by linarith only [β.hi]) p.compression_pos (by positivity) (h.area_bound.trans ?_) h.compact_area
  gcongr
  norm_num

end Dyad
end WattSum.Box
end

/-! ### GapScale -/

/-! The exponent-dependent estimate in physical parameters. -/

noncomputable section
namespace WattSum.Box.Dyad
open WattSpec
variable {p : Box} {η T : ℝ} {r s M L : ℕ}
variable (β : WattMean.IndexBound) (h : p.Dyad η r s M L)

include h
lemma gap_power_le :
    p.D * Real.sqrt r * Real.sqrt p.Q * β.powerAt η (scale r s p.C M L) p.Q (r*s) M L ≤
      64000 * (p.X^η)^4 * Real.sqrt p.N * Real.sqrt ((p.gapPrice β.θ)) := by
  have hx := h.Z_pos
  have hr := p.rp
  have hq := p.Q_pos
  have hn := p.np
  have he := p.gapPrice_pos β.θ
  have ha := area_pos (r*s) h.ml h.ll
  have hb := one_pos.trans_le (β.lossAt_one (1/scale r s p.C M L) (WattMean.elevation p.Q M) (WattMean.boost (r*s) L))
  have ht := p.H_pos
  have hu := p.rectangle_pos
  have hv := p.gapArea_pos β.θ
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt hq.le,
    β.powerAt_sq _ _ _ h.qp,mul_pow,mul_pow,Real.sq_sqrt hn.le,Real.sq_sqrt he.le]
  calc
    _ ≤ p.D^2 * (2*p.R) * p.Q *
        ((24*(p.X^η)^3 * (24*(p.X^η)^3)) * (1458*p.X^η*(p.H*p.N/p.Q^2)) *
          (1024*p.X^η*(p.gapArea β.θ))) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.rr (sq_nonneg _)) hq.le)
        (mul_le_mul (mul_le_mul (mul_le_mul h.M_loss h.L_loss (by positivity) (by positivity))
          h.ML_q (by positivity) (by positivity)) (h.gap_area β) (by positivity)
          (by positivity)) (by positivity) (by positivity)
    _ = (2*24^2*1458*1024) * (p.X^η)^8 * (p.N*(p.gapPrice β.θ)) := by
      rw [←p.gap_price_eq β.θ]
      ring
    _ ≤ 64000^2 * (p.X^η)^8 * (p.N*(p.gapPrice β.θ)) := by gcongr; norm_num
    _ = _ := by ring

lemma gap_profile_le (ht : WattEnergy.Allowance (27*p.X) T) :
    p.D * Real.sqrt r * Real.sqrt p.Q * β.profileAt η (scale r s p.C M L) p.Q (r*s) M L ≤
      boostFactor * T * (p.X^η)^8 * Real.sqrt p.N * Real.sqrt ((p.gapPrice β.θ)) := by
  let Y := scale r s p.C M L
  have hy : 0 < Y := h.scale_pos
  have hw : 1+Y ≤ 401*p.X^η := by linarith only [h.Z_one,show Y ≤ _ from h.scale_hi]
  have := p.dp
  have := h.Z_pos
  have := ht.pos
  have hp := β.powerAt_nn η Y p.Q (r*s) M L
  calc
    _ = (1 + |Real.log Y|)*(1+Y)^4 *
        (p.D * Real.sqrt r * Real.sqrt p.Q * β.powerAt η Y p.Q (r*s) M L) := by
      unfold WattMean.IndexBound.profileAt WattMean.front Y
      ring
    _ ≤ 401*T*(401*p.X^η)^4 * (64000*(p.X^η)^4*Real.sqrt p.N * Real.sqrt ((p.gapPrice β.θ))) := by
      exact mul_le_mul (mul_le_mul (h.scale_log ht) (pow_le_pow_left₀ (by positivity) hw 4)
        (by positivity) (by positivity)) (h.gap_power_le β) (by positivity) (by positivity)
    _ = _ := by unfold boostFactor; ring

end WattSum.Box.Dyad
end

/-! ### GapPass -/

/-! Applying the two-sided estimate to the Mellin integral. -/

noncomputable section
namespace WattSpec
open Finset Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open WattMean (piece piece_slot elevation debit phase)
open scoped ComplexConjugate FourierTransform

variable (β : WattMean.IndexBound)
variable {δ R C K L U V H A Q : ℝ} {r s M N m n k : ℕ} {T : Finset ℕ} {ε : ℤ}

set_option maxHeartbeats 800000 in
lemma gap_trace (hR : 0 < R) (h : β.UniformAt δ R)
    (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s) (he : |ε| = 1)
    (hQ : 0 < Q) (hq : (↑(r*s:ℕ):ℝ) ≤ 4*Q)
    {X : ℝ} (hx : 0 < X) (hM : 1 ≤ M) (hl : k ≤ M) (hT : Slot T N)
    {d : ℕ → ℂ} (hv : 0 ≤ V) (hd : coeffSq T d ≤ N*V^2)
    (ξ : ℝ) {φ : ℝ → ℂ} (ht : WattMean.Test6 φ K) :
    ‖trace r s ε X φ (WattMean.piece M k) T (WattMean.phase M ξ) d‖ ≤
      K * R * (6*(1+|ξ|)) * V * Real.sqrt (debit hM Q k (r*s)) *
        β.profileAt δ X Q (r*s) M N := by
  have h₀ := Nat.mul_pos hr hs
  have he' := WattMean.elevation_pos Q hM
  have ht' := h hr hs hrs he hx he' (piece_slot hM hl) hT (WattMean.phase M ξ) d ht
  have h₁ := WattMean.debit_sqrt hM hQ hl h₀ hq ε ξ δ
  have h₂ := pay_sq hv hd δ (r*s)
  have hf := WattMean.front_nn X
  have hg := one_pos.trans_le (β.lossAt_one (1/X) (elevation Q M) (WattMean.boost (r*s) N))
  have hk := ht.nn
  have hn := size_nn δ (r*s) M
  have hb := mul_nonneg hf hg.le
  refine ht'.trans ?_
  unfold WattMean.IndexBound.billAt
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hb) h₂
    (Real.sqrt_nonneg _) (by positivity)) (by positivity : 0 ≤ K*R)).trans_eq ?_
  unfold WattMean.IndexBound.profileAt WattMean.IndexBound.powerAt
  ring

set_option maxHeartbeats 900000 in
theorem gap_bound (hR : 0 < R) (h : β.UniformAt δ R)
    (hH : 0 < H) (ht : ∀ ξ, WattMean.Test6 (linear ξ) (H*(1+|ξ|)^6))
    (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s) (he : |ε| = 1) (hC : 0 < C)
    (hQ : 0 < Q) (hq : (↑(r*s:ℕ):ℝ) ≤ 4*Q)
    (hM : 1 ≤ M) (hl : k ≤ M) (hT : Slot T N) (F : ℕ → ℝ → ℂ) (G : ℝ → ℂ) (d : ℕ → ℂ)
    (hf : ∀ n ∈ T, ∀ u, F n u ≠ 0 → |u| ≤ 2)
    (hk : 0 ≤ K) (hF : ∀ n ∈ T, Envelope₁₀ (F n) K) (hG : Envelope₁₀ G L)
    (hv : 0 ≤ V) (hd : coeffSq T d ≤ N*V^2) :
    ‖logPiece r s M k C ε T d F G‖ ≤
      H * R * 6 * V * Real.sqrt (debit hM Q k (r*s)) *
        β.profileAt δ (scale r s C M N) Q (r*s) M N * tax₁₀ L * tax₁₀ K := by
  rw [logPiece_eq hM hl hT F G d hf]
  refine separate_piece _ _ _ _ _ _ F G hF hG ?_
  intro ξ η
  rw [trace_piece hr hs hC hM hl hT,norm_mul]
  have hv' := mul_nonneg hv (major₁₀_nn hk ξ)
  have hx := scale_pos hr hs hC hM hT.one
  have hp := β.profileAt_nn δ (scale r s C M N) Q (r*s) M N
  have h₁ := major₁₀_nn hk ξ
  have h₂ := major₁₀_nn hG.nn η
  have h₃ := gap_trace β hR h hr hs hrs he hQ hq hx hM hl hT hv'
    (right10 hF hd ξ η) (-(ξ+η)) (ht (-(ξ-η)))
  refine (mul_le_mul (hG.hat η) h₃ (norm_nonneg _) h₂).trans ?_
  let P := β.profileAt δ (scale r s C M N) Q (r*s) M N
  let D := Real.sqrt (debit hM Q k (r*s))
  have hP : 0 ≤ P := hp
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  calc
    _ = H*R*6*V*D*P*major₁₀ K ξ*major₁₀ L η * ((1+|-(ξ-η)|)^6*(1+|-(ξ+η)|)) := by
      unfold P D; ring
    _ ≤ H*R*6*V*D*P*major₁₀ K ξ*major₁₀ L η * (cap₈ ξ * cap₈ η) :=
      mul_le_mul_of_nonneg_left (modulation₁₀ ξ η) (by positivity)
    _ = _ := by unfold P D; ring

end WattSpec
end

/-! ### GapBlock -/

/-! The exponent-dependent bound on a single block. -/

noncomputable section
namespace WattSum
open Finset MeasureTheory WattEnergy WattSpec
open WattMean (debit piece piece_slot)
open Goldbach.Dyadic2k.HighModulus.BilateralLocal

variable (β : WattMean.IndexBound)
variable {B : ℕ → ℝ} {M N m n r s k : ℕ} {S T : Finset ℕ} {σ : ℤ}
variable {δ V L R A K H J η : ℝ}

namespace Box
variable (p : Box)

lemma gap_slot_bound (a : Data B)
    (hR : 0 < R) (h : β.UniformAt δ R)
    (hH : 0 < H) (ht : ∀ ξ, WattMean.Test6 (linear ξ) (H*(1+|ξ|)^6))
    (hK : 0 < K) (hf : ∀ (r s : ℕ) (x y : ℝ), Envelope₁₀ (a.zLog r s x y) K)
    (hg : ∀ L ξ, |ξ| ≤ L → Envelope₁₀ (twist ξ) (A*(1+L)^10))
    (hr : 0 < r) (hs : s ∈ band p.S) (hrs : r.Coprime s) (hσ : |σ| = 1)
    (hq : (↑(r*s:ℕ):ℝ) ≤ 4*p.Q)
    (hM : 1 ≤ M) (hl : k ≤ M) (hT : Slot T N) (hw : (M:ℝ) ≤ p.window η)
    {d : ℕ → ℂ} (hv : 0 ≤ V) (hd : coeffSq T d ≤ N*V^2) :
    ‖p.block a σ r s (WattMean.piece M k) T d‖ ≤ p.D * Real.sqrt r *
      (H * R * 6 * V * Real.sqrt (debit hM p.Q k (r*s)) *
        β.profileAt δ (scale r s p.C M N) p.Q (r*s) M N *
        tax₁₀ (A*(1+45*p.X^η)^10) * tax₁₀ K * 2) := by
  have hs' : 0 < s := (mem_Icc.mp (band_sub _ hs)).1
  have he : |σ*a.sign| = 1 := by rw [abs_mul,hσ,one_mul]; rcases a.hs with h'|h' <;> simp [h']
  rw [p.block_eq a hr hσ,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg p.dp.le (Real.sqrt_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg p.dp.le (Real.sqrt_nonneg _))
  rw [show (2:ℝ) = volume.real ys by rw [ys,Real.volume_real_Icc]; norm_num]
  refine norm_setIntegral_le_of_norm_le_const (by rw [ys,Real.volume_Icc]; exact ENNReal.ofReal_lt_top) ?_
  intro y hy
  rw [p.piece_eq a hM hl]
  exact gap_bound β hR h hH ht hr hs' hrs he p.cp p.Q_pos hq hM hl hT _ _ _
    (fun _ _ _ hh => a.zLog_active _ _ _ _ hh) hK.le
    (fun n _ => hf _ _ _ _) (hg _ _ (p.tone_le hs hσ hw hy)) hv hd

end Box

def GapBound (B : ℕ → ℝ) (η K : ℝ) : Prop :=
  ∀ {p : Box} {r s M N : ℕ} (hp : p.Dyad η r s M N), r.Coprime s →
    ∀ {k : ℕ}, k ≤ M → ∀ {U : Finset ℕ}, Slot U N →
      ∀ {T : ℝ}, Allowance (27*p.X) T → ∀ (a : Data B) {σ : ℤ}, |σ| = 1 →
      ∀ {d : ℕ → ℂ} {V : ℝ}, 0 ≤ V → coeffSq U d ≤ N*V^2 →
      ‖p.block a σ r s (WattMean.piece M k) U d‖ ≤
        K * V * T * (p.X^η)^18 * Real.sqrt p.N * Real.sqrt (p.gapPrice β.θ) *
          Real.sqrt (debit hp.ml p.Q k (r*s)) / Real.sqrt p.Q

set_option maxHeartbeats 700000 in
lemma gap_blocks (hB : ∀ i, 0 < B i) (hR : 0 < R) (h : β.UniformAt η R) :
    ∃ K : ℝ, 0 < K ∧ GapBound β B η K := by
  obtain ⟨H,hH,ht⟩ := WattMean.linear6
  obtain ⟨A,hA,hg⟩ := twist_ten
  obtain ⟨K,hK,hf⟩ := Data.zLog_ten hB
  have h₁ := Box.Dyad.boostFactor_pos
  let J := H * R * 6 * Box.Dyad.boostFactor * tax₁₀ (A*46^10) * tax₁₀ K * 2
  refine ⟨J,by unfold J tax₁₀; positivity,?_⟩
  intro p r s M N hp hrs k hl U hU T hT a σ hσ d V hv hd
  have h₂ := hT.pos
  have h₃ := hp.Z_pos
  have h₄ := p.dp
  have h₅ := p.Q_pos
  have h₆ := β.profileAt_nn η (WattSpec.scale r s p.C M N) p.Q (r*s) M N
  have h₇ : 0 < tax₁₀ K := by unfold tax₁₀; positivity
  have h₈ : tax₁₀ (A*(1+45*p.X^η)^10) ≤ tax₁₀ (A*46^10) * (p.X^η)^10 := by
    have hx : 1+45*p.X^η ≤ 46*p.X^η := by linarith only [hp.Z_one]
    refine le_trans (b:=tax₁₀ (A*(46*p.X^η)^10)) ?_ ?_
    · unfold tax₁₀
      gcongr
    · exact le_of_eq (by unfold tax₁₀; ring)
  rw [le_div_iff₀ (by positivity)]
  have hb := p.gap_slot_bound β a hR h hH ht hK (hf a) hg hp.rp hp.col hrs hσ hp.qu
    hp.ml hl hU hp.mu hv hd
  have ht' := tax₁₀_nn (by positivity : 0 ≤ A*(1+45*p.X^η)^10)
  refine (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)).trans ?_
  let P := β.profileAt η (WattSpec.scale r s p.C M N) p.Q (r*s) M N
  let W := Real.sqrt (debit hp.ml p.Q k (r*s))
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  calc
    _ = (H*R*6*V*W*tax₁₀ K*2) *
        ((p.D*Real.sqrt r*Real.sqrt p.Q*P) * tax₁₀ (A*(1+45*p.X^η)^10)) := by unfold P W; ring
    _ ≤ (H*R*6*V*W*tax₁₀ K*2) *
        ((Box.Dyad.boostFactor*T*(p.X^η)^8*Real.sqrt p.N*Real.sqrt (p.gapPrice β.θ)) *
        (tax₁₀ (A*46^10) * (p.X^η)^10)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hp.gap_profile_le β hT) h₈ ht' (by positivity))
        (by positivity)
    _ = _ := by unfold J W; ring

end WattSum
end

/-! ### GapForm -/

/-! Summation for a general spectral gap in the concrete surface model. -/

noncomputable section
namespace WattSum
variable (β : WattMean.IndexBound)
open Finset WattEnergy WattSpec
open WattMean (debit piece levelC)
variable {p : Box} {M k L : ℕ} {η K T C Y ε : ℝ} {B : ℕ → ℝ}

namespace Box

lemma gap_half (hp : p.core η) (hη : 0 < η) (hη' : η ≤ 1)
    (ht : Allowance (27*p.X) T) (hc : 0 < C) (h : WattMean.Standard η C)
    (hk : 0 < K) (hb : GapBound β B η K)
    (a : Data B) (w : Table) {σ : ℤ} (hσ : |σ| = 1) :
    ‖p.portion η a w σ‖ ≤ 256*K*(B 0)^2*Real.sqrt (64*levelC C)*(T^5*(p.X^η)^19) *
      Real.sqrt (p.mass w) * Real.sqrt p.N * Real.sqrt (p.gapPrice β.θ) := by
  have hx := p.xp
  have hz := ht.pos
  have hn : 1 ≤ p.nLen := by rw [nLen_eq]; linarith [p.hN]
  have hn' : p.nLen ≤ 6*p.X^2 := by
    rw [nLen_eq]
    exact mul_le_mul (by norm_num) (p.N_le_X.trans (le_self_pow₀ p.hX (by decide)))
      p.np.le (by norm_num)
  let f := fun (x : ℕ × ℕ) (m n : ℕ) =>
    w x.1 x.2 * (p.gamma a n * p.column a (σ*m) n x.1 x.2)
  let K' := K * (T*(B 0)^2) * T * (p.X^η)^18 * Real.sqrt p.N * Real.sqrt (p.gapPrice β.θ)
  have hK' : 0 ≤ K' := by unfold K'; positivity
  have hb' {M k L : ℕ} {U : Finset ℕ}
      (hM : 0 < M) (hl : k ≤ M) (hm : (M:ℝ) ≤ p.window η)
      (hU : Slot U L) (hlu : (L:ℝ) ≤ p.nLen) (hu : U ⊆ small p.nLen) :
      ‖∑ x ∈ p.levels, ∑ m ∈ WattMean.piece M k, ∑ n ∈ U, f x m n‖ ≤
      K' * Real.sqrt (p.mass w) * Real.sqrt (64*levelC C) * T * p.X^η := by
    rw [←p.levels_mass]
    refine levels_mean hc h hη hη' ht hM hl hm (fun x => ‖w x.1 x.2‖) _ hK' ?_
    intro x hxx
    obtain ⟨hx',hrs⟩ := mem_filter.mp hxx
    obtain ⟨hr,hs⟩ := mem_product.mp hx'
    have hd : p.Dyad η x.1 x.2 M L :=
      ⟨hη,hη',hp.1.1.small_turn,hr,hs,hM,hm,hU.one,hlu.trans_eq p.nLen_eq⟩
    have he := hb hd hrs hl hU ht a hσ (by positivity : 0 ≤ T*(B 0)^2)
      (sq_of_sup hU fun n hh => p.gamma_bound a ht n (hu hh))
    simp only [f,←mul_sum]
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left he (norm_nonneg (w x.1 x.2))).trans_eq
      (by unfold K' level; ring)
  have he : p.portion η a w σ =
      ∑ x ∈ p.levels, ∑ m ∈ small (p.window η), ∑ n ∈ small p.nLen, f x m n := by
    simp only [portion,half,block,f,mul_sum]
  rw [he]
  refine (piece_pair ht hη' hp.2 hn hn' f (by positivity) hb').trans_eq ?_
  unfold K'
  ring

lemma trunc_gap (hp : p.core η) (hη : 0 < η) (hη' : η ≤ 1)
    (ht : Allowance (27*p.X) T) (hc : 0 < C) (h : WattMean.Standard η C)
    (hk : 0 < K) (hb : GapBound β B η K)
    (a : Data B) (w : Table) :
    ‖p.trunc η a w‖ ≤ 512*K*(B 0)^2*Real.sqrt (64*levelC C)*(T^5*(p.X^η)^19) *
      Real.sqrt (p.mass w) * Real.sqrt p.N * Real.sqrt (p.gapPrice β.θ) := by
  have hi := fun {σ : ℤ} (hσ : |σ| = 1) =>
    gap_half β hp hη hη' ht hc h hk hb a w hσ
  rw [p.trunc_eq]
  refine (norm_add_le ..).trans ((add_le_add (hi (σ:=1) (by norm_num))
    (hi (σ:=-1) (by norm_num))).trans_eq ?_)
  ring

end Box

theorem gap_modes (he : 0 < ε) (hη : 0 < η) (hη' : η ≤ 1) (hη'' : η ≤ ε/38)
    (hb : ∀ j, 0 < B j) :
    ∃ L : ℝ, 0 < L ∧ ∀ p : Box, p.core η → ∀ (a : Data B) w,
      ‖p.trunc η a w‖ ≤ L * p.quoted (p.gapPrice β.θ) ε w := by
  obtain ⟨R,hR,h⟩ := β.uniform_at hη hη'
  obtain ⟨K,hK,hb'⟩ := gap_blocks β hb hR h
  obtain ⟨C,hC,hc⟩ := WattMean.uniform hη
  obtain ⟨H,hH,hH'⟩ := admissible (by positivity : 0 < ε/2)
  have := hb 0
  have := WattMean.levelC_pos hC
  refine ⟨512*K*(B 0)^2*Real.sqrt (64*levelC C)*H,by positivity,fun p hp a w => ?_⟩
  obtain ⟨T,ht,hT⟩ := hH' p
  refine (Box.trunc_gap β hp hη hη' ht hC hc hK hb' a w).trans ?_
  calc
    _ ≤ 512*K*(B 0)^2*Real.sqrt (64*levelC C)*(H*p.X^ε) * Real.sqrt (p.mass w) *
        Real.sqrt p.N * Real.sqrt (p.gapPrice β.θ) := by
      gcongr (_*?_)*_*_*_
      exact power_mean p.hX hH hT hη''
    _ = _ := by unfold Box.quoted; ring

end WattSum
end

noncomputable section
namespace WattSum
variable (β : WattMean.IndexBound)

theorem gap_form : BoundAt (fun p => max p.budget (p.gapPrice β.θ)) := by
  intro ε he B hb
  let η := min 1 (ε/38)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K,hK,hk⟩ := gap_modes β he hη (min_le_left ..) (min_le_right ..) hb
  obtain ⟨L,hL,hl⟩ := (zero_valid (P:=fun _ => True) he).add (remainder_valid he hη) B hb
  obtain ⟨J,hJ,hj⟩ := (estimate_iff.mp complementary ε he) B hb
  refine ⟨K+L+J,by positivity,fun p a w => ?_⟩
  let Y := max p.budget (p.gapPrice β.θ)
  have hz : 0 ≤ p.quoted Y ε w := p.quoted_nn ..
  have h₀ : p.normal ε w ≤ p.quoted Y ε w := p.quoted_mono (le_max_left ..) ε w
  by_cases hh : p.Tight
  · have hi : ‖p.trunc η a w‖ ≤ K * p.quoted Y ε w := by
      rcases le_or_gt 1 (p.window η) with hw|hw
      · exact (hk p ⟨hh,hw⟩ a w).trans
          (mul_le_mul_of_nonneg_left (p.quoted_mono (le_max_right ..) ε w) hK.le)
      · have ht : p.top η = 0 := 
          Nat.lt_one_iff.mp ((Nat.floor_lt (p.window_pos η).le).mpr (by simpa using hw))
        have hzero : p.trunc η a w = 0 := by simp [Box.trunc,Box.inFreq,ht]
        rw [hzero,norm_zero]
        positivity
    have hd : ‖p.dual a w 0 + p.distant η a w‖ ≤ L * p.quoted Y ε w :=
      (hl p trivial a w).trans (mul_le_mul_of_nonneg_left h₀ hL.le)
    rw [p.split_trunc,add_right_comm,add_comm]
    refine (norm_add_le ..).trans ((add_le_add hi hd).trans ?_)
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hJ.le) hz
  · refine (hj p hh a w).trans ?_
    exact mul_le_mul (le_add_of_nonneg_left (add_pos hK hL).le) h₀ (p.normal_nn ..) (by positivity)

theorem gap_range : Estimate (fun p => (p.gapPrice β.θ) ≤ p.budget) :=
  (gap_form β).on fun _ h => max_le le_rfl h


end WattSum
end

/-! ### GapRange -/

/-! The conditional estimate at the forced exponent, with an explicit range. -/

noncomputable section
namespace WattSum

theorem surface_tempered (h : SurfaceGap 0) : Issued := by
  rw [restate]
  exact (gap_range ⟨0,le_rfl,by norm_num,h⟩).weaken fun p _ => by
    simpa only [Box.gapPrice,mul_zero,Real.rpow_zero,mul_one] using p.base_le

theorem necessary_price (h : SurfaceGap (7/64)) :
    BoundAt (fun p => max p.budget (p.gapPrice (7/64))) :=
  gap_form ⟨7/64,by norm_num,by norm_num,h⟩

namespace Box
variable (p : Box)

lemma compression_sq :
    p.compression^2 =
      max 1 (p.C^2*p.S^2*p.R*min (p.Q+p.N) (p.N^2)/p.rectangle^2) := by
  have hr := p.rp
  have hn := p.np
  have hq := p.Q_pos
  have hs := p.sp
  have hc := p.cp
  have hj := p.rectangle_pos
  have eq (x : ℝ) (hx : 0 ≤ x) :
      (max p.rectangle (p.S*p.C*Real.sqrt (p.R*x))/p.rectangle)^2 =
        max 1 (p.C^2*p.S^2*p.R*x/p.rectangle^2) := by
    have hh : p.C^2*p.S^2*p.R*x = (p.S*p.C*Real.sqrt (p.R*x))^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
      ring
    rw [hh,div_pow]
    rcases le_total p.rectangle (p.S*p.C*Real.sqrt (p.R*x)) with h|h
    · rw [max_eq_right h,max_eq_right ((one_le_div (by positivity)).mpr
        (pow_le_pow_left₀ hj.le h _))]
    rw [max_eq_left h,max_eq_left ((div_le_one (by positivity)).mpr
      (pow_le_pow_left₀ (by positivity) h _)),div_self (by positivity)]
  unfold compression meanArea boostArea
  rcases le_total (p.Q+p.N) (p.N^2) with h|h
  · have h' : p.S*p.C*Real.sqrt (p.R*(p.Q+p.N)) ≤ p.S*p.C*Real.sqrt (p.R*p.N^2) := by gcongr
    rw [min_eq_left h,min_eq_left (max_le_max le_rfl h')]
    exact eq _ (by positivity)
  have h' : p.S*p.C*Real.sqrt (p.R*p.N^2) ≤ p.S*p.C*Real.sqrt (p.R*(p.Q+p.N)) := by gcongr
  rw [min_eq_right h,min_eq_right (max_le_max le_rfl h')]
  exact eq _ (by positivity)

def aligned := p.Q^3 * p.Y * min (p.Q+p.N) (p.N^2) ≤ p.rectangle^2

lemma aligned_Y (hy : p.Y = 1) : p.aligned := by
  have hn := p.np
  have hq := p.Q_pos
  have hh := p.H_pos
  rw [aligned,hy,mul_one,rectangle,mul_pow]
  calc
    _ ≤ p.Q^3 * (p.Q+p.N) := by gcongr; exact min_le_left ..
    _ = p.Q^2 * (p.Q*(p.Q+p.N)) := by ring
    _ ≤ _ := by rw [sq (p.Q+p.N)]; gcongr <;> linarith

lemma aligned_long (h : p.Q^2 ≤ p.N^((3:ℝ)/2)) : p.aligned := by
  have := p.np
  exact p.aligned_Y (max_eq_left ((div_le_one (by positivity)).mpr h))

lemma aligned_price (h : p.aligned) : p.gapPrice (7/64) ≤ p.budget := by
  have hn := p.np
  have hq := p.Q_pos
  have hr := p.rp
  have hs := p.sp
  have hj := p.rectangle_pos
  have hy := one_pos.trans_le p.oneY
  have h₀ : p.compression^2 ≤ 1+p.C^2/(p.R^2*p.S*p.Y) := by
    rw [compression_sq]
    refine max_le (le_add_of_nonneg_right (by positivity))
      (le_trans ?_ (le_add_of_nonneg_left (by norm_num)))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ht := mul_le_mul_of_nonneg_left (show _ ≤ _ from h) (sq_nonneg p.C)
    unfold Q at ht ⊢
    linear_combination ht
  have h₁ : p.compression^(4*((7:ℝ)/64)) ≤ p.penalty := by
    have he := Real.rpow_le_rpow (sq_nonneg _) h₀ (show (0:ℝ) ≤ 7/32 by norm_num)
    rw [←Real.rpow_natCast_mul p.compression_pos.le,
      show ((2:ℕ):ℝ)*(7/32)=4*((7:ℝ)/64) by norm_num] at he
    exact he
  have hw := p.width_pos
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ p.width*(p.Q+p.N))).trans
    ((le_of_eq (by unfold length Q; ring)).trans p.off_le)

end Box
end WattSum
end
