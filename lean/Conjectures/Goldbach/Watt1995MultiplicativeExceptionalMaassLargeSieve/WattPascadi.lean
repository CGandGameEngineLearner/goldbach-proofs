import Mathlib
import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.WattCompletion

/- Bound the short dual sums, prove the exponent-zero estimate and specialize it to Watt’s weights. -/
set_option maxRecDepth 2000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000

noncomputable section

-- ShortBox
section
open Finset
noncomputable section
namespace WattLocal

structure ShortBox (R S N C D : ℝ) (r s : ℕ) : Prop where
  hR : 1 ≤ R
  hS : 1 ≤ S
  hN : 1 ≤ N
  hC : 1 ≤ C
  hD : 1 ≤ D
  short : N < R*S*C*D
  rmem : r ∈ rBox R
  smem : s ∈ sBox S r

def ratio (D C : ℝ) (s M : ℕ) : ℝ := D*M/(s*C)

namespace ShortBox
variable {R S N C D : ℝ} {r s M J : ℕ} (h : ShortBox R S N C D r s)

include h

lemma pos : 0 < R ∧ 0 < S ∧ 0 < N ∧ 0 < C ∧ 0 < D :=
  ⟨zero_lt_one.trans_le h.hR,zero_lt_one.trans_le h.hS,zero_lt_one.trans_le h.hN,
    zero_lt_one.trans_le h.hC,zero_lt_one.trans_le h.hD⟩

lemma rpos : 0 < r := ((Nat.one_le_floor_iff R).mpr h.hR).trans (mem_Icc.mp h.rmem).1
lemma spos : 0 < s := sBox_pos h.hS h.smem
lemma coprime : r.Coprime s := (mem_filter.mp h.smem).2

lemma rbound : R ≤ 2 * (r : ℝ) ∧ (r : ℝ) ≤ 2 * R := by
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp h.rmem
  have hlo' : (⌊R⌋₊ : ℝ) ≤ r := Nat.cast_le.mpr hlo
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast h.rpos
  exact ⟨by linarith [Nat.lt_floor_add_one R],
    (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by linarith [h.hR]))⟩

lemma sbound : S ≤ 2 * (s : ℝ) ∧ (s : ℝ) ≤ 2 * S := sBox_bounds h.hS h.smem

lemma level : R*S ≤ 4 * (r:ℝ)*s := by
  have := mul_le_mul h.rbound.1 h.sbound.1 h.pos.2.1.le (by positivity)
  linarith

lemma scale_one : 1 ≤ scale R S N C D :=
  h.hN.trans (scale_ge h.hR h.hS h.hN h.hC h.hD)

lemma sc_le : S*C ≤ scale R S N C D := by
  have hb : 1 ≤ R*N*D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h.hR h.hN) h.hD
  have := le_mul_of_one_le_right (mul_nonneg h.pos.2.1.le h.pos.2.2.2.1.le) hb
  unfold scale
  linarith

lemma ratio_pos (hM : 0 < M) : 0 < ratio D C s M := by
  obtain ⟨_,_,_,hC,hD⟩ := h.pos
  have := h.spos
  unfold ratio
  positivity

lemma msize (hM : 0 < M) : (M:ℝ) ≤ (2 * scale R S N C D) * (1 + ratio D C s M) := by
  obtain ⟨_,_,_,hC,hD⟩ := h.pos
  have hs := h.spos
  have ht := h.ratio_pos hM
  calc
    _ ≤ D*M := le_mul_of_one_le_left (by positivity) h.hD
    _ = ((s:ℝ)*C) * ratio D C s M := by unfold ratio; field_simp
    _ ≤ _ := mul_le_mul (by nlinarith [h.sc_le, mul_le_mul_of_nonneg_right h.sbound.2 hC.le])
      (by linarith) ht.le (by have := h.scale_one; linarith)

lemma jsize (hJ : (J:ℝ) ≤ 3*N) : (J:ℝ) ≤ 3 * scale R S N C D :=
  hJ.trans (mul_le_mul_of_nonneg_left (scale_ge h.hR h.hS h.hN h.hC h.hD) (by norm_num))

end ShortBox
end WattLocal
end
end

-- BandX
section
namespace WattLocal.ShortBox

variable {R S N C D : ℝ} {r s M J : ℕ} (h : ShortBox R S N C D r s)

include h

lemma xLower (hM : 0 < M) (hJ : 0 < J) :
    1 / (4 * scale R S N C D) ≤ geoX r s C M J := by
  obtain ⟨hR,hS,hN,hC,hD⟩ := h.pos
  have hr := h.rpos
  have hs := h.spos
  have hP := zero_lt_one.trans_le h.scale_one
  have hr₁ : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have huk : Real.sqrt (r:ℝ) ≤ r := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have h₁ : (s:ℝ) * C * Real.sqrt r ≤ 4 * scale R S N C D := by
    calc
      _ ≤ 2*S*C*(2*R) := by gcongr; exact h.sbound.2; exact huk.trans h.rbound.2
      _ ≤ _ := by
        have hh := le_mul_of_one_le_right (by positivity : 0 ≤ R*S*C)
          (one_le_mul_of_one_le_of_one_le h.hN h.hD)
        unfold scale
        linarith
  have h₂ : 1 ≤ Real.sqrt ((M:ℝ)*J) := Real.one_le_sqrt.mpr (by
    exact_mod_cast Nat.mul_pos hM hJ)
  exact div_le_div₀ (by positivity) (one_le_mul_of_one_le_of_one_le
    (by linarith [Real.pi_gt_three]) h₂) (by positivity) h₁

lemma xUpper (hM : 0 < M) (hJ : (J:ℝ) ≤ 3*N) :
    geoX r s C M J ^ 2 ≤ 3072 * ratio D C s M := by
  obtain ⟨hR,hS,hN,hC,hD⟩ := h.pos
  have hr := h.rpos
  have hs := h.spos
  have h₁ : (J:ℝ) ≤ 12 * r * s * C * D := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.level hC.le) hD.le
    linarith [h.short]
  have hpi : (4*Real.pi)^2 ≤ 256 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  unfold geoX ratio
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow ((s:ℝ)*C),
    Real.sq_sqrt (by positivity)]
  calc
    _ ≤ 256 * ((M:ℝ) * (12 * r * s * C * D)) / (((s:ℝ)*C)^2*r) := by
      gcongr
    _ = _ := by field_simp; ring

lemma xPow (hM : 0 < M) (hJ : (J:ℝ) ≤ 3*N) :
    (1 + geoX r s C M J)^4 ≤ (6144:ℝ)^2 * (1 + ratio D C s M)^2 := by
  rw [← mul_pow, show 4 = 2*2 from rfl, pow_mul]
  apply pow_le_pow_left₀ (sq_nonneg _)
  nlinarith [h.xUpper hM hJ, sq_nonneg (1 - geoX r s C M J)]

end WattLocal.ShortBox
end

-- BandLog
section
namespace WattLocal

noncomputable def logLoss (z : ℝ) := 3074 + 4/z
lemma logLoss_pos {z : ℝ} (hz : 0 < z) : 0 < logLoss z := by unfold logLoss; positivity

namespace ShortBox
variable {R S N C D z : ℝ} {r s M J : ℕ} (h : ShortBox R S N C D r s)

include h

theorem xLog (hM : 0 < M) (hj : 0 < J) (hJ : (J:ℝ) ≤ 3*N)
    (hz : 0 < z) (hz' : z ≤ 1) :
    1 + |Real.log (geoX r s C M J)| ≤
      logLoss z * scale R S N C D ^ z * (1 + ratio D C s M) := by
  let P := scale R S N C D
  let X := geoX r s C M J
  let t := ratio D C s M
  have hX : 0 < X := geoX_pos h.rpos h.spos h.pos.2.2.2.1 hM hj
  have ht : 0 < t := h.ratio_pos hM
  have hP : 1 ≤ P := h.scale_one
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have hpow : 1 ≤ P ^ z := Real.one_le_rpow hP hz.le
  have h1 : -Real.log X ≤ (4/z)*P^z := by
    rw [← Real.log_inv]
    have hl : X⁻¹ ≤ 4*P := by
      rw [inv_le_iff_one_le_mul₀ hX]
      have hlow : 1/(4*P) ≤ X := h.xLower hM hj
      rw [div_le_iff₀ (by positivity)] at hlow
      linarith
    calc
      _ ≤ Real.log (4*P) := Real.log_le_log (by positivity) hl
      _ ≤ (4*P)^z /z := Real.log_le_rpow_div (by positivity) hz
      _ ≤ 4*P^z/z := by
        rw [Real.mul_rpow (by norm_num) hP₀.le]
        gcongr
        exact Real.rpow_le_self_of_one_le (by norm_num) hz'
      _ = _ := by ring
  have h2 : Real.log X ≤ 3072 * (1+t) := by
    have hX₂ : X^2 ≤ 3072*t := h.xUpper hM hJ
    nlinarith [Real.log_le_sub_one_of_pos hX, sq_nonneg (X-1)]
  have h3 : |Real.log X| ≤ (4/z)*P^z + 3072*(1+t) := by
    rw [abs_le]; constructor <;> linarith [show 0 ≤ (4/z)*P^z by positivity]
  change 1 + |Real.log X| ≤ logLoss z * P ^ z * (1+t)
  unfold logLoss
  have h4 := mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ 1+t)
  have h5 := le_mul_of_one_le_right (by positivity : 0 ≤ (4/z)*P^z)
    (by linarith : 1 ≤ 1+t)
  linarith

end ShortBox
end WattLocal
end

-- ScaledFourier
section
open MeasureTheory
open scoped FourierTransform
noncomputable section
namespace WattLocal

set_option maxHeartbeats 320000 in
lemma phase_scale {a : ℝ} (ha : 0 < a) (u x : ℝ) :
    phaseE (u*a) (x/a) = phaseE u x := by
  unfold phaseE
  congr 1
  push_cast
  have hn : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp

set_option maxHeartbeats 320000 in
lemma fourier_scale (g : ℝ → ℂ) {q : ℕ} (hq : 0 < q) {D : ℝ} (hD : 0 < D) (m : ℤ) :
    fourierWeight g q D m = (D/(q:ℝ):ℝ) * 𝓕 g ((m:ℝ) * (D/q)) := by
  have ha : 0 < D/(q:ℝ) := by positivity
  rw [fourierWeight, fourier_phase, fourier_phase, ← Complex.real_smul,
    ← abs_of_pos ha, ← Measure.integral_comp_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [abs_of_pos ha, phase_scale ha]
  simp only [profile, div_div_eq_mul_div, mul_comm x]

def ampSeq {B : ℕ → ℝ} {Φ : Box} (hp : Supported Φ) (hb : SmoothBounds B Φ)
    (N : ℝ) (r s n : ℕ) := amplitude hp hb r s (n/N)

def dualScale (η : ℤ) (D C : ℝ) (s M : ℕ) : ℝ :=
  η * (D*M/(s*C))

set_option maxHeartbeats 320000 in
lemma fourierWeight_slice {B : ℕ → ℝ} {Φ : Box} (hp : Supported Φ) (hb : SmoothBounds B Φ)
    {s M c : ℕ} {C D : ℝ} (hs : 0 < s) (hc : 0 < c) (hC : 0 < C) (hD : 0 < D)
    (hM : 0 < M) (N : ℝ) (r n m : ℕ) (η : ℤ) :
    fourierWeight (fun y => Φ r s (n/N) y (c/C)) (s*c) D (η*m) =
      (D/((s*c:ℕ):ℝ):ℝ) * (ampSeq hp hb N r s n).slice
        (dualScale η D C s M * ((m:ℝ)/M)) (Real.log (c/C)) := by
  rw [fourier_scale _ (Nat.mul_pos hs hc) hD, Amplitude.slice, Real.exp_neg,
    Real.exp_log (by positivity)]
  simp only [ampSeq, amplitude_eval]
  have he : ((η * (m:ℤ) : ℤ) : ℝ) * (D / ((s*c:ℕ):ℝ)) =
      dualScale η D C s M * ((m:ℝ)/M) * ((c:ℝ)/C)⁻¹ := by
    unfold dualScale
    push_cast
    field_simp
    <;> ring
  rw [he]

end WattLocal
end
end

-- SignedKl
section
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Finset
noncomputable section
namespace WattLocal

set_option maxHeartbeats 450000 in
lemma kl_sign (q : ℕ) [NeZero q] (m n : ZMod q) {η : ℤ} (hη : η = 1 ∨ η = -1) :
    kloostermanSum q ((η:ZMod q)*m) n = kloostermanSum q m ((η:ZMod q)*n) := by
  rcases hη with h|h
  · simp only [h, Int.cast_one, one_mul]
  · rw [h, Int.cast_neg, Int.cast_one]
    simpa only [Units.val_neg, Units.val_one] using (kloostermanSum_transfer_unit q m n (-1)).symm

set_option maxHeartbeats 450000 in
theorem geoFactor_signed {r s c : ℕ} (hs : 0 < s) (hc : 0 < c) (m n : ℕ) (σ : ℤ)
    {η : ℤ} (hη : η = 1 ∨ η = -1) :
    geoFactor r s c (η*σ) m n =
      completeSum (s*c) r (σ*n) (η*m) / (((s*c:ℕ):ℂ) * Real.sqrt r) := by
  have hsc : s*c ≠ 0 := (Nat.mul_pos hs hc).ne'
  haveI : NeZero (s*c) := ⟨hsc⟩
  unfold geoFactor geomTerm
  by_cases hr : r.Coprime (s*c)
  · rw [dif_pos ⟨hr,hsc⟩, completeSum_kloosterman hr]
    simp only [Int.cast_mul, Int.cast_natCast]
    rw [kl_sign _ _ _ hη]
    simp only [one_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Int.cast_mul, Int.cast_natCast,
      ← ZMod.coe_unitOfCoprime r hr, ZMod.inv_coe_unit]
    congr 2
    ring
  · rw [dif_neg (fun h => hr h.1), completeSum_zero_of_not_coprime hr, zero_div]

def dualCoeff (N C D : ℝ) (σ : ℤ) (Φ : Box) (r s n : ℕ) (m : ℤ) : ℂ :=
  ∑ c ∈ cRange C, fourierWeight (fun y => Φ r s (n/N) y (c/C)) (s*c) D m *
    completeSum (s*c) r (σ*n) m

set_option maxHeartbeats 450000 in
theorem dualCoeff_signed {B : ℕ → ℝ} {Φ : Box} (hp : Supported Φ) (hb : SmoothBounds B Φ)
    {r s M : ℕ} {C D : ℝ} (hr : 0 < r) (hs : 0 < s) (hC : 0 < C) (hD : 0 < D)
    (hM : 0 < M) (N : ℝ) (n m : ℕ) (σ : ℤ) {η : ℤ} (hη : η = 1 ∨ η = -1) :
    dualCoeff N C D σ Φ r s n (η*m) =
      (D*Real.sqrt r:ℝ) * geomPacket r s C (η*σ) m n (ampSeq hp hb N r s n)
        (dualScale η D C s M * ((m:ℝ)/M)) := by
  rw [dualCoeff, geomPacket, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  have hc' : 0 < c := (mem_Icc.mp hc).1
  have hne : (Real.sqrt r:ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < Real.sqrt r).ne'
  have hsc : ((s*c:ℕ):ℂ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hs hc').ne'
  rw [fourierWeight_slice hp hb hs hc' hC hD hM, geoFactor_signed hs hc' _ _ _ hη,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  field_simp
  <;> ring

end WattLocal
end
end

-- DualBand
section
open Finset
noncomputable section
namespace WattLocal

def dualPanel (N C D : ℝ) (σ η : ℤ) (Φ : Box) (r s : ℕ) (a : ℕ → ℂ) (T U : Finset ℕ) :=
  ∑ m ∈ T, ∑ n ∈ U, a n * dualCoeff N C D σ Φ r s n (η*m)

namespace ShortBox
variable {R S N C D F : ℝ} {r s M J : ℕ} (h : ShortBox R S N C D r s)
include h

set_option maxHeartbeats 450000 in
lemma dualBand {B : ℕ → ℝ} (hf : BandBound B F) {Φ : Box} (hp : Supported Φ) (hb : SmoothBounds B Φ)
    {σ η : ℤ} (hσ : σ = 1 ∨ σ = -1) (hη : η = 1 ∨ η = -1)
    {T U : Finset ℕ} (hT : Dyad M T) (hU : Dyad J U) (a : ℕ → ℂ) :
    (1 + ratio D C s M ^ 8) * ‖dualPanel N C D σ η Φ r s a T U‖ ≤
    D * Real.sqrt r * (F * traceScale (r*s) M J U a (geoX r s C M J)) := by
  have hr := h.rpos
  have hs := h.spos
  obtain ⟨_,_,_,hc,hd⟩ := h.pos
  have he : |η*σ| = (1:ℤ) := by rcases hσ with rfl|rfl <;> rcases hη with rfl|rfl <;> norm_num
  let t := dualScale η D C s M
  have ht : |t| = ratio D C s M := by
    have hj : |(η:ℝ)| = 1 := by rcases hη with rfl|rfl <;> norm_num
    change |(η:ℝ) * ratio D C s M| = _
    rw [abs_mul, hj, one_mul, abs_of_pos (h.ratio_pos hT.1)]
  have hh := hf hr hs h.coprime he hc hT hU a (ampSeq hp hb N r s) t
  have eq : dualPanel N C D σ η Φ r s a T U =
      (D * Real.sqrt r:ℝ) * ∑ m ∈ T, ∑ n ∈ U, a n *
        geomPacket r s C (η*σ) m n (ampSeq hp hb N r s n) (t * (m/M)) := by
    unfold dualPanel
    rw [mul_sum]
    apply sum_congr rfl
    intro m hm
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    rw [dualCoeff_signed hp hb hr hs hc hd hT.1 N n m σ hη, mul_left_comm]
  rw [eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < D * Real.sqrt r),
    mul_left_comm]
  unfold decayDen at hh
  rw [ht] at hh
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end ShortBox
end WattLocal
end
end

-- PanelCost
section
noncomputable section
namespace WattLocal

def panelSize (r s M J : ℕ) (D : ℝ) : ℝ :=
  D * Real.sqrt r * Real.sqrt ((1+(M:ℝ)/(r*s:ℕ))*M) * Real.sqrt (1+(J:ℝ)/(r*s:ℕ))

namespace ShortBox
variable {R S N C D : ℝ} {r s M J : ℕ} (h : ShortBox R S N C D r s)
include h

set_option maxHeartbeats 600000 in
lemma size_square (M J : ℕ) :
    (Real.sqrt (R*S) * panelSize r s M J D)^2 =
    C*s*(D*r*ratio D C s M+C*ratio D C s M^2)*(R*S+R*S*J/(r*s:ℕ)) := by
  obtain ⟨hR,hS,_,hC,hD⟩ := h.pos
  have hr := h.rpos
  have hs := h.spos
  unfold panelSize ratio
  simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ R*S),
    Real.sq_sqrt (by positivity : 0 ≤ (r:ℝ)),
    Real.sq_sqrt (by positivity : 0 ≤ (1+(M:ℝ)/(r*s:ℕ))*M),
    Real.sq_sqrt (by positivity : 0 ≤ 1+(J:ℝ)/(r*s:ℕ))]
  rw [Nat.cast_mul]
  field_simp
  <;> ring

set_option maxHeartbeats 600000 in
lemma level_j (hJ : (J:ℝ) ≤ 3*N) :
    R*S+R*S*J/(r*s:ℕ) ≤ 12*(R*S+N) := by
  have hr := h.rpos
  have hs := h.spos
  have h' : R*S*J/(r*s:ℕ) ≤ 12*N := by
    rw [div_le_iff₀ (by positivity : 0 < ((r*s:ℕ):ℝ)), Nat.cast_mul]
    have hp := mul_le_mul h.level hJ (by positivity) (by positivity)
    linarith
  have := mul_pos h.pos.1 h.pos.2.1
  linarith

set_option maxHeartbeats 600000 in
lemma cost_m {t : ℝ} (ht : 0 ≤ t) :
    D*r*t+C*t^2 ≤ 2*(C+D*R)*(1+t)^2 := by
  obtain ⟨hR,_,_,hC,hD⟩ := h.pos
  calc
    _ ≤ D*(2*R)*(1+t)^2 + C*(1+t)^2 := by
      have hr := h.rbound.2
      have htt : t ≤ (1+t)^2 := by nlinarith
      have htt' : t^2 ≤ (1+t)^2 := by nlinarith
      exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hr hD.le) htt ht (by positivity))
        (mul_le_mul_of_nonneg_left htt' hC.le)
    _ = (D*(2*R)+C)*(1+t)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

set_option maxHeartbeats 600000 in
lemma panel_cost (hM : 0 < M) (hJ : (J:ℝ) ≤ 3*N) :
    Real.sqrt (R*S) * panelSize r s M J D ≤ 8*(1+ratio D C s M)*cost R S N C D 1 := by
  obtain ⟨hR,hS,hN,hC,hD⟩ := h.pos
  let t := ratio D C s M
  have ht : 0 < t := h.ratio_pos hM
  have ht' := h.ratio_pos hM
  apply le_of_sq_le_sq _ (by unfold cost; positivity)
  rw [h.size_square, mul_pow, cost, Real.sq_sqrt (by positivity), one_mul]
  calc
    _ ≤ C*(2*S)*(2*(C+D*R)*(1+t)^2)*(12*(R*S+N)) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h.sbound.2 hC.le)
        (h.cost_m ht.le) (by positivity) (by positivity)) (h.level_j hJ) (by positivity) (by positivity)
    _ = (48*(1+t)^2) * (C*S*(C+D*R)*(R*S+N)) := by ring
    _ ≤ (8*(1+t))^2 * (D^2*N*R+C*S*(C+D*R)*(R*S+N)) :=
      mul_le_mul (by nlinarith [sq_nonneg (1+t)]) (le_add_of_nonneg_left (by positivity))
        (by positivity) (by positivity)

end ShortBox
end WattLocal
end
end

-- PanelRaw
section
open Finset
noncomputable section
namespace WattLocal

lemma sub_energy {U : Finset ℕ} {N : ℝ} (hu : U ⊆ nBox N) (Q J : ℕ) (a : ℕ → ℂ) :
    Real.sqrt (bandEnergy Q J U a) ≤ Real.sqrt (1 + (J:ℝ)/Q) * energy N a := by
  unfold energy bandEnergy
  rw [Real.sqrt_mul (by positivity : 0 ≤ 1 + (J:ℝ)/Q)]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _)

def panelFactor (F z : ℝ) : ℝ := F * logLoss z * 6144^2 * 8
lemma panelFactor_pos {F z : ℝ} (hf : 0 < F) (hz : 0 < z) : 0 < panelFactor F z := by
  have := logLoss_pos hz
  unfold panelFactor
  positivity

namespace ShortBox
variable {R S N C D z F : ℝ} {r s M J : ℕ} (h : ShortBox R S N C D r s)
include h

set_option maxHeartbeats 500000 in
lemma panel_raw {U : Finset ℕ} (hM : 0 < M) (hj : 0 < J) (hJ : (J:ℝ) ≤ 3*N)
    (hu : U ⊆ nBox N) (hz : 0 < z) (hz' : z ≤ 1) (hF : 0 < F) (a : ℕ → ℂ) :
    Real.sqrt (R*S) * (D*Real.sqrt r * (F*traceScale (r*s) M J U a (geoX r s C M J))) ≤
    panelFactor F z * scale R S N C D ^ z * energy N a * cost R S N C D 1 *
      (1 + ratio D C s M)^4 := by
  have ht := h.ratio_pos hM
  have hP := zero_lt_one.trans_le h.scale_one
  have hX := geoX_pos h.rpos h.spos h.pos.2.2.2.1 hM hj
  have hl := logLoss_pos hz
  have hd := h.pos.2.2.2.2
  have he : 0 ≤ energy N a := Real.sqrt_nonneg _
  let t := ratio D C s M
  let u := logLoss z * scale R S N C D ^ z * (1+t)
  let v := 6144^2 * (1+t)^2
  have hx : 0 < t := ht
  have hu' : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  unfold traceScale
  calc
    _ ≤ Real.sqrt (R*S) * (D*Real.sqrt r * (F*(u*v*Real.sqrt ((1+(M:ℝ)/(r*s:ℕ))*M)*
        (Real.sqrt (1+(J:ℝ)/(r*s:ℕ))*energy N a)))) := by
      have ha := h.xLog hM hj hJ hz hz'
      have hb := h.xPow hM hJ
      have hc := sub_energy hu (r*s) J a
      gcongr
    _ = (F*u*v*energy N a)*(Real.sqrt (R*S)*panelSize r s M J D) := by unfold panelSize; ring
    _ ≤ (F*u*v*energy N a)*(8*(1+t)*cost R S N C D 1) :=
      mul_le_mul_of_nonneg_left (h.panel_cost hM hJ) (by positivity)
    _ = _ := by unfold u v t panelFactor; ring

end ShortBox
end WattLocal
end
end

-- PanelLoss
section
noncomputable section
namespace WattLocal

lemma fifth_decay {t : ℝ} (ht : 0 ≤ t) : (1+t)^5 ≤ 32*(1+t^8) := by
  rcases le_total t 1 with h|h
  · exact (pow_le_pow_left₀ (by positivity) (show 1+t ≤ 2 by linarith) 5).trans
      (by linarith [show 0 ≤ t^8 by positivity])
  calc
    _ ≤ (2*t)^5 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = 32*t^5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ h (by decide : 5 ≤ 8)).trans (le_add_of_nonneg_left zero_le_one))
      (by norm_num)

lemma panel_loss {P t z δ : ℝ} (hp : 1 ≤ P) (ht : 0 ≤ t) (hz : 0 < z) (hz' : z ≤ 1)
    (hd : 3*z ≤ δ) {M J : ℕ} (hm : (M:ℝ) ≤ 2*P*(1+t)) (hj : (J:ℝ) ≤ 3*P) :
    P^z * (1+t)^4 * ((M:ℝ)^z*(J:ℝ)^z) ≤ 192*P^δ*(1+t^8) := by
  have hp' := zero_lt_one.trans_le hp
  have ha : (M:ℝ)^z ≤ 2 * P^z * (1+t) := by
    refine (Real.rpow_le_rpow (by positivity) hm hz.le).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hp'.le]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) hz') (by positivity))
        (Real.rpow_le_self_of_one_le (by linarith) hz') (by positivity) (by positivity)
  have hb : (J:ℝ)^z ≤ 3 * P^z := by
    refine (Real.rpow_le_rpow (by positivity) hj hz.le).trans ?_
    rw [Real.mul_rpow (by norm_num) hp'.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) hz') (by positivity)
  calc
    _ ≤ P^z*(1+t)^4*((2 * P^z * (1+t))*(3*P^z)) := by gcongr
    _ = 6*(P^z*P^z*P^z)*(1+t)^5 := by ring
    _ = 6*P^(3*z)*(1+t)^5 := by
      rw [← Real.rpow_add hp', ← Real.rpow_add hp', show z+z+z = 3*z by ring]
    _ ≤ 6*P^δ*(32*(1+t^8)) := mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp hd) (by norm_num))
      (fifth_decay ht) (by positivity) (by positivity)
    _ = _ := by ring

lemma absorb_panel {x t P A E z δ : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E) (hp : 1 ≤ P)
    (ht : 0 ≤ t) (hz : 0 < z) (hz' : z ≤ 1) (hd : 3*z ≤ δ)
    {M J : ℕ} (hM : 0 < M) (hJ : 0 < J) (hm : (M:ℝ) ≤ 2*P*(1+t)) (hj : (J:ℝ) ≤ 3*P)
    (hx : (1+t^8)*x ≤ A*P^z*E*(1+t)^4) :
    x ≤ 192*A*P^δ*E * (1/(M:ℝ)^z) * (1/(J:ℝ)^z) := by
  rw [mul_assoc (192*A*P^δ*E), div_mul_div_comm, one_mul,
    ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  have h' := panel_loss hp ht hz hz' hd hm hj
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 1+t^8)).mp
  rw [← mul_assoc]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (M:ℝ)^z*(J:ℝ)^z)
    _ = A*E*(P^z*(1+t)^4*((M:ℝ)^z*(J:ℝ)^z)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ A*E)
    _ = _ := by ring

end WattLocal
end
end

-- PanelBound
section
open Finset
noncomputable section
namespace WattLocal

def panelBudget (F z δ R S N C D : ℝ) (a : ℕ → ℂ) :=
  192 * panelFactor F z * scale R S N C D ^ δ * (energy N a * cost R S N C D 1)

namespace ShortBox
variable {R S N C D F z δ : ℝ} {r s M J : ℕ} (h : ShortBox R S N C D r s)
include h

set_option maxHeartbeats 400000 in
theorem panel_bound {B : ℕ → ℝ} (hF : 0 < F) (hf : BandBound B F)
    {Φ : Box} (hp : Supported Φ) (hb : SmoothBounds B Φ)
    {σ η : ℤ} (hσ : σ = 1 ∨ σ = -1) (hη : η = 1 ∨ η = -1)
    {T U : Finset ℕ} (hT : Dyad M T) (hU : Dyad J U) (hu : U ⊆ nBox N)
    (hJ : (J:ℝ) ≤ 3*N) (hz : 0 < z) (hz' : z ≤ 1) (hd : 3*z ≤ δ) (a : ℕ → ℂ) :
    Real.sqrt (R*S) * ‖dualPanel N C D σ η Φ r s a T U‖ ≤
    panelBudget F z δ R S N C D a * (1/(M:ℝ)^z) * (1/(J:ℝ)^z) := by
  have hE : 0 ≤ energy N a * cost R S N C D 1 :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine absorb_panel (panelFactor_pos hF hz).le hE h.scale_one (h.ratio_pos hT.1).le
    hz hz' hd hT.1 hU.1 (h.msize hT.1) (h.jsize hJ) ?_
  rw [mul_left_comm, ← mul_assoc (panelFactor F z * scale R S N C D ^ z)]
  exact (mul_le_mul_of_nonneg_left (h.dualBand hf hp hb hσ hη hT hU a)
    (Real.sqrt_nonneg _)).trans (h.panel_raw hT.1 hU.1 hJ hu hz hz' hF a)

end ShortBox
end WattLocal
end
end

-- DyadIndex
section
open Finset
noncomputable section
namespace WattLocal

def indices (T : Finset ℕ) := T.image (Nat.log 2)
def dyadic (T : Finset ℕ) (i : ℕ) := T.filter (fun m => Nat.log 2 m = i)

lemma dyadic_sub (T : Finset ℕ) (i : ℕ) : dyadic T i ⊆ T := filter_subset _ _

lemma dyadic_dyad {T : Finset ℕ} (ht : ∀ m ∈ T, 0 < m) (i : ℕ) :
    Dyad (2^i) (dyadic T i) := by
  refine ⟨Nat.one_le_two_pow, ?_⟩
  intro m hm
  obtain ⟨hm',rfl⟩ := mem_filter.mp hm
  refine ⟨Nat.pow_log_le_self _ (ht m hm').ne', ?_⟩
  simpa only [pow_succ', Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) m

lemma n_dyad (N : ℝ) (j : ℕ) : Dyad (2^j) (dyadic (nBox N) j) :=
  dyadic_dyad (fun _ h => (mem_Icc.mp h).1) _

lemma n_dyad_bound {N : ℝ} {j : ℕ} (hj : j ∈ indices (nBox N)) : ((2^j:ℕ):ℝ) ≤ 3*N := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
  have hn' := mem_Icc.mp hn
  have hpos : 0 < n := hn'.1
  exact (Nat.le_floor_iff (by
    have := (Nat.one_le_floor_iff (3*N)).mp (hpos.trans_le hn'.2); linarith)).mp
      ((Nat.pow_log_le_self 2 hpos.ne').trans hn'.2)

theorem split_dyad (T : Finset ℕ) (a : ℕ → ℂ) :
    (∑ i ∈ indices T, ∑ m ∈ dyadic T i, a m) = ∑ m ∈ T, a m :=
  sum_fiberwise_of_maps_to (g := Nat.log 2) (s := T) (t := indices T)
    (fun m hm => mem_image_of_mem _ hm) a

theorem split_panel (N C D : ℝ) (σ η : ℤ) (Φ : Box) (r s : ℕ) (a : ℕ → ℂ) (T U : Finset ℕ) :
    (∑ i ∈ indices T, ∑ j ∈ indices U,
      dualPanel N C D σ η Φ r s a (dyadic T i) (dyadic U j)) =
    dualPanel N C D σ η Φ r s a T U := by
  unfold dualPanel
  refine Eq.trans ?_ (split_dyad T (fun m => ∑ n ∈ U, a n * dualCoeff N C D σ Φ r s n (η*m)))
  refine sum_congr rfl ?_
  intro i hi
  rw [sum_comm]
  exact sum_congr rfl fun m _ => split_dyad U (fun n => a n * dualCoeff N C D σ Φ r s n (η*m))

def dyadWt (z : ℝ) (i : ℕ) := 1 / (((2^i:ℕ):ℝ)^z)
def dyadK (z : ℝ) := 1 + ∑' i, dyadWt z i

lemma dyadWt_pos (z : ℝ) (i : ℕ) : 0 < dyadWt z i := by unfold dyadWt; positivity
lemma dyadK_pos (z : ℝ) : 0 < dyadK z :=
  add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg fun i => (dyadWt_pos z i).le)

lemma dyadWt_summable {z : ℝ} (hz : 0 < z) : Summable (dyadWt z) := by
  have h : 1 < (2:ℝ)^z := Real.one_lt_rpow (by norm_num) hz
  refine (summable_geometric_of_lt_one (by positivity : 0 ≤ ((2:ℝ)^z)⁻¹)
    (inv_lt_one_of_one_lt₀ h)).congr ?_
  intro i
  unfold dyadWt
  rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow, ← Real.rpow_mul_natCast (by norm_num),
    ← Real.rpow_natCast_mul (by norm_num), mul_comm z]

lemma dyadWt_le {z : ℝ} (hz : 0 < z) (I : Finset ℕ) : ∑ i ∈ I, dyadWt z i ≤ dyadK z :=
  ((dyadWt_summable hz).sum_le_tsum I (fun i _ => (dyadWt_pos z i).le)).trans
    (le_add_of_nonneg_left zero_le_one)

end WattLocal
end
end

-- DyadPanel
section
open Finset
noncomputable section
namespace WattLocal

lemma weighted_dyads {z Q L : ℝ} (hz : 0 < z) (hQ : 0 ≤ Q) (hL : 0 ≤ L)
    (I J : Finset ℕ) (u : ℕ → ℕ → ℂ)
    (hu : ∀ i ∈ I, ∀ j ∈ J, L * ‖u i j‖ ≤ Q * dyadWt z i * dyadWt z j) :
    L * ‖∑ i ∈ I, ∑ j ∈ J, u i j‖ ≤ Q * dyadK z ^ 2 := by
  calc
    _ ≤ L * ∑ i ∈ I, ∑ j ∈ J, ‖u i j‖ := mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)) hL
    _ = ∑ i ∈ I, ∑ j ∈ J, L * ‖u i j‖ := by simp only [mul_sum]
    _ ≤ ∑ i ∈ I, ∑ j ∈ J, Q * dyadWt z i * dyadWt z j :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => hu i hi j hj
    _ = Q * ((∑ i ∈ I, dyadWt z i) * ∑ j ∈ J, dyadWt z j) := by
      simp_rw [← mul_sum]
      rw [← sum_mul, ← mul_sum, mul_assoc]
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (dyadWt_le hz I) (dyadWt_le hz J)
          (sum_nonneg fun i _ => (dyadWt_pos z i).le) (dyadK_pos z).le) hQ

namespace ShortBox

variable {R S N C D F z δ : ℝ} {r s : ℕ} (h : ShortBox R S N C D r s)
include h

lemma budget_nn (hF : 0 < F) (hz : 0 < z) (a : ℕ → ℂ) (δ : ℝ) :
    0 ≤ panelBudget F z δ R S N C D a := by
  have hP := zero_lt_one.trans_le h.scale_one
  have ha := panelFactor_pos hF hz
  unfold panelBudget energy cost
  positivity

theorem all_panels {B : ℕ → ℝ} (hF : 0 < F) (hf : BandBound B F)
    {Φ : Box} (hp : Supported Φ) (hb : SmoothBounds B Φ)
    {σ η : ℤ} (hσ : σ = 1 ∨ σ = -1) (hη : η = 1 ∨ η = -1)
    (hz : 0 < z) (hz' : z ≤ 1) (hd : 3*z ≤ δ) (a : ℕ → ℂ)
    (T : Finset ℕ) (ht : ∀ m ∈ T, 0 < m) :
    Real.sqrt (R*S) * ‖dualPanel N C D σ η Φ r s a T (nBox N)‖ ≤
    panelBudget F z δ R S N C D a * dyadK z ^ 2 := by
  rw [← split_panel]
  apply weighted_dyads hz (h.budget_nn hF hz a δ) (Real.sqrt_nonneg _)
  intro i _ j hj
  exact h.panel_bound hF hf hp hb hσ hη (dyadic_dyad ht i) (n_dyad N j)
    (dyadic_sub _ _) (n_dyad_bound hj) hz hz' hd a

end ShortBox
end WattLocal
end
end

-- HasDual
section
open Finset
noncomputable section
namespace WattLocal

def dualRow (N C D : ℝ) (σ : ℤ) (Φ : Box) (r s : ℕ) (a : ℕ → ℂ) (m : ℤ) : ℂ :=
  ∑ n ∈ nBox N, a n * dualCoeff N C D σ Φ r s n m

lemma hasSum_cut {f : ℤ → ℂ} (h : Summable f) :
    HasSum (fun m => if m = 0 then 0 else f m) (∑' m, if m = 0 then 0 else f m) := by
  apply Summable.hasSum
  refine (h.sub (hasSum_ite_eq (0 : ℤ) (f 0)).summable).congr ?_
  intro m
  by_cases hm : m = 0 <;> simp [hm]

lemma hasSum_offTerm {B : ℕ → ℝ} {Φ : Box} (hp : Supported Φ) (hb : SmoothBounds B Φ)
    {s : ℕ} (hs : 0 < s) {D : ℝ} (hD : 0 < D)
    (N C : ℝ) (σ : ℤ) (r n : ℕ) :
    HasSum (fun m : ℤ => if m = 0 then 0 else dualCoeff N C D σ Φ r s n m)
      (offTerm N C D σ Φ r s n) := by
  have h (c : ℕ) (hc : c ∈ cRange C) :=
    hasSum_cut (complete_summable (Nat.mul_pos hs (mem_Icc.mp hc).1) hD
      (slice_support_of_supported hp r s (n/N) (c/C))
      (slice_smooth_of_bounds hb r s (n/N) (c/C)) r (σ*n))
  refine (hasSum_sum (s := cRange C) h).congr_fun ?_
  intro m
  by_cases hm : m = 0 <;> simp [hm,dualCoeff]

theorem hasSum_dualRow {B : ℕ → ℝ} {Φ : Box} (hp : Supported Φ) (hb : SmoothBounds B Φ)
    {s : ℕ} (hs : 0 < s) {D : ℝ} (hD : 0 < D)
    (N C : ℝ) (σ : ℤ) (r : ℕ) (a : ℕ → ℂ) :
    HasSum (fun m : ℤ => if m = 0 then 0 else dualRow N C D σ Φ r s a m)
      (∑ n ∈ nBox N, a n * offTerm N C D σ Φ r s n) := by
  have h (n : ℕ) (_ : n ∈ nBox N) :=
    (hasSum_offTerm hp hb hs hD N C σ r n).mul_left (a n)
  refine (hasSum_sum (s := nBox N) h).congr_fun ?_
  intro m
  by_cases hm : m = 0 <;> simp [hm,dualRow]

end WattLocal
end
end

-- IntSum
section
open Finset Filter Topology
noncomputable section
namespace WattLocal

theorem signed_sum (f : ℤ → ℂ) (η : ℤ) (S : Finset ℤ)
    (h : ∀ m ∈ S, η * (m.natAbs : ℤ) = m) :
    (∑ m ∈ S, f m) = ∑ n ∈ S.image Int.natAbs, f (η*n) := by
  rw [sum_image]
  · exact sum_congr rfl fun m hm => congrArg f (h m hm).symm
  · intro m hm n hn he
    rw [← h m hm, ← h n hn, he]

theorem signed_positive (T : Finset ℤ) (p : ℤ → Prop) [DecidablePred p]
    (hp : ∀ m, p m → m ≠ 0) : ∀ n ∈ (T.filter p).image Int.natAbs, 0 < n := by
  intro n hn
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
  exact Int.natAbs_pos.mpr (hp m (mem_filter.mp hm).2)

lemma int_partial_sum (f : ℤ → ℂ) {L K : ℝ} (hL : 0 ≤ L)
    (h : ∀ η : ℤ, (η = 1 ∨ η = -1) → ∀ T : Finset ℕ, (∀ n ∈ T, 0 < n) →
      L * ‖∑ n ∈ T, f (η*n)‖ ≤ K) (S : Finset ℤ) :
    L * ‖∑ m ∈ S, if m = 0 then 0 else f m‖ ≤ 2*K := by
  let P := S.filter (fun m => 0 < m)
  let Q := S.filter (fun m => m < 0)
  have he : (∑ m ∈ S, if m = 0 then 0 else f m) =
      (∑ m ∈ P, f m) + (∑ m ∈ Q, f m) := by
    unfold P Q
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro m hm
    rcases lt_trichotomy m 0 with hn|hn|hn
    · simp [hn,hn.ne,not_lt.mpr hn.le]
    · simp [hn]
    · simp [hn,hn.ne',not_lt.mpr hn.le]
  have hP : ∀ m ∈ P, (1:ℤ) * (m.natAbs : ℤ) = m := by
    intro m hm
    rw [one_mul, Int.natCast_natAbs, abs_of_pos (mem_filter.mp hm).2]
  have hQ : ∀ m ∈ Q, (-1:ℤ) * (m.natAbs : ℤ) = m := by
    intro m hm
    rw [neg_one_mul, Int.natCast_natAbs, abs_of_neg (mem_filter.mp hm).2, neg_neg]
  rw [he, signed_sum f 1 P hP, signed_sum f (-1) Q hQ, two_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hL).trans ?_
  rw [mul_add]
  exact add_le_add
    (h 1 (Or.inl rfl) _ (signed_positive S (fun m => 0 < m) (fun _ e => e.ne')))
    (h (-1) (Or.inr rfl) _ (signed_positive S (fun m => m < 0) (fun _ e => e.ne)))

lemma int_sum_bound (f : ℤ → ℂ) {L K : ℝ} (hL : 0 ≤ L)
    (h : ∀ η : ℤ, (η = 1 ∨ η = -1) → ∀ T : Finset ℕ, (∀ n ∈ T, 0 < n) →
      L * ‖∑ n ∈ T, f (η*n)‖ ≤ K) {v : ℂ}
    (hs : HasSum (fun m => if m = 0 then 0 else f m) v) :
    L * ‖v‖ ≤ 2*K := by
  have ht : Tendsto (fun S : Finset ℤ => ∑ m ∈ S, if m = 0 then 0 else f m)
      atTop (𝓝 v) := hs
  exact le_of_tendsto (ht.norm.const_mul L) (Eventually.of_forall (int_partial_sum f hL h))

end WattLocal
end
end

-- RowSquare
section
open Finset
noncomputable section
namespace WattLocal

theorem row_square {R S A : ℝ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    (hA : 0 ≤ A) (v : ℕ → ℕ → ℂ)
    (hv : ∀ r ∈ rBox R, ∀ s ∈ sBox S r, Real.sqrt (R*S) * ‖v r s‖ ≤ A) :
    Real.sqrt (∑ r ∈ rBox R, ∑ s ∈ sBox S r, ‖v r s‖^2) ≤ 2*A := by
  have hr := zero_lt_one.trans_le hR
  have hs := zero_lt_one.trans_le hS
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  apply (mul_le_mul_iff_right₀ (mul_pos hr hs)).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ _ ∈ rBox R, (2*S)*A^2 := by
      apply sum_le_sum
      intro r hr'
      rw [mul_sum]
      calc
        _ ≤ ∑ _ ∈ sBox S r, A^2 := by
          apply sum_le_sum
          intro s hs'
          have h := pow_le_pow_left₀ (by positivity) (hv r hr' s hs') 2
          rwa [mul_pow, Real.sq_sqrt (mul_pos hr hs).le] at h
        _ = ((sBox S r).card:ℝ) * A^2 := by rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (sBox_card_le hS r) (sq_nonneg _)
    _ = ((rBox R).card:ℝ) * (2*S*A^2) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2*R)*(2*S*A^2) := mul_le_mul_of_nonneg_right (rBox_card_le hR) (by positivity)
    _ = _ := by ring

theorem row_bound {R S N A : ℝ} (hR : 1 ≤ R) (hS : 1 ≤ S) (hA : 0 ≤ A)
    (w : ℕ → ℕ → ℂ) (a : ℕ → ℂ) (v : ℕ → ℕ → ℕ → ℂ)
    (hv : ∀ r ∈ rBox R, ∀ s ∈ sBox S r,
      Real.sqrt (R*S) * ‖∑ n ∈ nBox N, a n * v r s n‖ ≤ A) :
    ‖block R S N w a v‖ ≤ weights R S w * (2*A) := by
  let u := fun r s => ∑ n ∈ nBox N, a n * v r s n
  have he := linear_norm_le ((rBox R).sigma (sBox S)) (fun p => w p.1 p.2)
    (fun p => u p.1 p.2)
  simp only [sum_sigma] at he
  exact he.trans (mul_le_mul_of_nonneg_left (row_square hR hS hA u hv) (Real.sqrt_nonneg _))

end WattLocal
end
end

-- PascadiZero
section
open Finset
noncomputable section
namespace WattLocal

theorem short_of_flat {K : ℝ} (hK : 0 < K) (hf : FlatTrace K) : ShortDualBound := by
  intro δ hδ B hB
  obtain ⟨F,hF,hf'⟩ := packet_sieve hB hK hf
  let z := min 1 (δ/3)
  have hz : 0 < z := lt_min zero_lt_one (by positivity)
  have hz' : z ≤ 1 := min_le_left _ _
  have hd : 3*z ≤ δ := by linarith [show z ≤ δ/3 from min_le_right _ _]
  have hw := dyadK_pos z
  have hpF := panelFactor_pos hF hz
  refine ⟨4 * 192 * panelFactor F z * dyadK z ^ 2, by positivity, ?_⟩
  intro R S N C D hR hS hN hC hD hshort σ hσ w a Φ hp hb
  let Q := panelBudget F z δ R S N C D a * dyadK z ^ 2
  have hP : 0 < scale R S N C D :=
    (zero_lt_one.trans_le hN).trans_le (scale_ge hR hS hN hC hD)
  have hQ : 0 ≤ Q := by unfold Q panelBudget energy cost; positivity
  have hrow : ∀ r ∈ rBox R, ∀ s ∈ sBox S r,
      Real.sqrt (R*S) * ‖∑ n ∈ nBox N, a n * offTerm N C D σ Φ r s n‖ ≤ 2*Q := by
    intro r hr s hs
    have box : ShortBox R S N C D r s := ⟨hR,hS,hN,hC,hD,hshort,hr,hs⟩
    refine int_sum_bound (dualRow N C D σ Φ r s a) (Real.sqrt_nonneg _)
      ?_ (hasSum_dualRow hp hb box.spos box.pos.2.2.2.2 N C σ r a)
    intro η hη T ht
    exact box.all_panels hF hf' hp hb hσ hη hz hz' hd a T ht
  refine (row_bound hR hS (by positivity : 0 ≤ 2*Q) w a (offTerm N C D σ Φ) hrow).trans ?_
  unfold Q panelBudget
  exact le_of_eq (by ring)

/-- General coefficients, explicit fixed support and no exceptional spectral loss. -/
theorem pascadi_zero (hs : MaassForm.Selberg) : IncompleteBound 0 := by
  obtain ⟨K,hK,hf⟩ := selberg_flat hs
  exact incomplete_of_short (short_of_flat hK hf)

theorem watt_of_selberg (hs : MaassForm.Selberg) : Target :=
  watt_of_zero_bound (pascadi_zero hs)

end WattLocal
end
end

-- Watt’s inequality with the exact parameter order and support conditions of the task.
section
namespace WattLocal
theorem watt1995_of_selberg (hs : MaassForm.Selberg) :
letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∀ (B : ℕ → ℝ), (∀ j : ℕ, 0 < B j) →
  ∃ C_bound : ℝ, 0 < C_bound ∧
    ∀ (R S N₁ N₂ C D : ℝ),
      1 ≤ R → 1 ≤ S → 1 ≤ N₁ → 1 ≤ N₂ → 1 ≤ C → 1 ≤ D →
      ∀ (sgn : ℤ), (sgn = 1 ∨ sgn = -1) →
      ∀ (w : ℕ → ℕ → ℂ) (ψ₁ ψ₂ : ℝ → ℂ) (Φ : ℕ → ℕ → ℝ → ℝ → ℝ → ℂ),
        (∀ t : ℝ, (t < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < t) → ψ₁ t = 0) →
        (∀ t : ℝ, (t < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < t) → ψ₂ t = 0) →
        (∀ j : ℕ, Differentiable ℝ (iteratedDeriv j ψ₁) ∧
          ∀ t : ℝ, ‖iteratedDeriv j ψ₁ t‖ ≤ B j) →
        (∀ j : ℕ, Differentiable ℝ (iteratedDeriv j ψ₂) ∧
          ∀ t : ℝ, ‖iteratedDeriv j ψ₂ t‖ ≤ B j) →
        (∀ r s : ℕ, ∀ x y z : ℝ,
          (x < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < x ∨
           y < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < y ∨
           z < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < z) → Φ r s x y z = 0) →
        (let Φ₃ : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℂ :=
           fun r s j₃ x y z => iteratedDeriv j₃ (fun z' => Φ r s x y z') z;
         let Φ₂ : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℂ :=
           fun r s j₂ j₃ x y z => iteratedDeriv j₂ (fun y' => Φ₃ r s j₃ x y' z) y;
         let Φ₁ : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℂ :=
           fun r s j₁ j₂ j₃ x y z => iteratedDeriv j₁ (fun x' => Φ₂ r s j₂ j₃ x' y z) x;
         (∀ r s j₃ x y, Differentiable ℝ (fun z => Φ₃ r s j₃ x y z)) ∧
         (∀ r s j₂ j₃ x z, Differentiable ℝ (fun y => Φ₂ r s j₂ j₃ x y z)) ∧
         (∀ r s j₁ j₂ j₃ y z, Differentiable ℝ (fun x => Φ₁ r s j₁ j₂ j₃ x y z)) ∧
         (∀ r s j₁ j₂ j₃,
           Continuous (fun p : ℝ × ℝ × ℝ => Φ₁ r s j₁ j₂ j₃ p.1 p.2.1 p.2.2) ∧
           ∀ x y z : ℝ, ‖Φ₁ r s j₁ j₂ j₃ x y z‖ ≤ B (j₁ + j₂ + j₃))) →
        (let γ : ℕ → ℂ := fun n =>
           ∑ u ∈ n.divisors, ψ₁ ((u : ℝ) / N₁) * ψ₂ (((n / u : ℕ) : ℝ) / N₂);
         ‖∑ r ∈ Finset.Icc ⌊R⌋₊ ⌊2 * R⌋₊,
           ∑ s ∈ (Finset.Icc ⌊S⌋₊ ⌊2 * S⌋₊).filter (fun s : ℕ => Nat.Coprime r s),
             w r s *
               ∑ n ∈ Finset.Icc 1 ⌊3 * N₁ * N₂⌋₊,
                 γ n *
                   ∑ c ∈ Finset.Icc 1 ⌊3 * C⌋₊,
                     ∑ d ∈ (Finset.Icc 1 ⌊3 * D⌋₊).filter
                       (fun d : ℕ => Nat.Coprime (r * d) (s * c)),
                       (let m_sc : ℕ := s * c;
                        let rd_val : ℕ := r * d;
                        Φ r s ((n : ℝ) / (N₁ * N₂)) ((d : ℝ) / D) ((c : ℝ) / C) *
                          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                            (((sgn * (n : ℤ) * ((ZMod.val ((rd_val : ZMod m_sc)⁻¹) : ℕ) : ℤ) : ℤ) : ℂ) /
                              (m_sc : ℂ))))‖ ≤
         C_bound * ((R * S * N₁ * N₂ * C * D) ^ ε) *
           Real.sqrt (∑ r ∈ Finset.Icc ⌊R⌋₊ ⌊2 * R⌋₊,
             ∑ s ∈ (Finset.Icc ⌊S⌋₊ ⌊2 * S⌋₊).filter (fun s : ℕ => Nat.Coprime r s),
               ‖w r s‖ ^ 2) *
           Real.sqrt (N₁ * N₂) *
           Real.sqrt (D ^ 2 * (N₁ * N₂) * R +
             ((1 + (C ^ 2) / (R ^ 2 * S *
               max (1 : ℝ) (((R * S) ^ 2) / ((N₁ * N₂) ^ ((3 : ℝ) / 2))))) ^ ((7 : ℝ) / 32)) *
               C * S * (C + D * R) * (R * S + N₁ * N₂))) :=
  watt_of_selberg hs

end WattLocal
end
