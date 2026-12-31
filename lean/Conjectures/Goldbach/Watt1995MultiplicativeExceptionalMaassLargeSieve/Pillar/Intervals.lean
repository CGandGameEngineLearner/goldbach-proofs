import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.Pillar.Dyads
-- SPDX-License-Identifier: Apache-2.0

/-! ### Cutoff -/

/-! The dual length can be truncated at a subpower multiple of SC/D. -/

noncomputable section
namespace WattSum
open Finset WattEnergy Goldbach.Dyadic2k.HighModulus MaynardPascadi.Smooth
open scoped Classical FourierTransform SchwartzMap

variable {B : ℕ → ℝ} {m n r s c k : ℕ} {j : ℤ} {η D : ℝ}

lemma trivial_kl [NeZero m] (v w : ZMod m) : ‖kloostermanSum m v w‖ ≤ (m : ℝ) := by
  have one (z : ZMod m) : ‖ZMod.stdAddChar z‖ ≤ 1 := by
    rw [←ZMod.natCast_zmod_val z,←Int.cast_natCast,stdAddChar_intCast_eq_e,crossCuspExp_norm]
  refine (norm_sum_le ..).trans ((sum_le_sum fun _ _ => one _).trans ?_)
  simpa [ZMod.card_units_eq_totient] using
    (show (Nat.totient m:ℝ) ≤ m by exact_mod_cast Nat.totient_le m)

lemma harmonic_bound (hD : 0 < D) (m r : ℕ) (u : ℤ) (f : 𝓢(ℝ,ℂ)) (j : ℤ) :
    ‖harmonic D m r u f j‖ ≤ D * ‖𝓕 (f : ℝ → ℂ) ((j : ℝ)*D/m)‖ := by
  by_cases h : r.Coprime m ∧ m ≠ 0
  · let : NeZero m := ⟨h.2⟩
    have hm : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.2)
    rw [harmonic_of_coprime h.1,norm_mul,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (trivial_kl ..)
      (norm_nonneg _)) (by positivity : 0 ≤ D/m)).trans_eq ?_
    field_simp
  · rw [harmonic,dite_eq_right h,norm_zero]
    positivity

def cutoffPower (η : ℝ) := ⌈4/η⌉₊
lemma cutoffPower_spec (hη : 0 < η) : 4 ≤ η*cutoffPower η := by
  rw [mul_comm]
  exact (div_le_iff₀ hη).mp (Nat.le_ceil _)

namespace Box
variable (p : Box)

def H := p.S*p.C/p.D
def window (η : ℝ) := 6*p.H*p.X^η
def top (η : ℝ) := ⌊p.window η⌋₊
def inFreq (η : ℝ) := (Icc (-(p.top η:ℤ)) (p.top η:ℤ)).erase 0

lemma H_pos : 0 < p.H := div_pos (mul_pos p.sp p.cp) p.dp

lemma window_pos (η : ℝ) : 0 < p.window η :=
  mul_pos (mul_pos (by norm_num) p.H_pos) (Real.rpow_pos_of_pos p.xp _)

lemma inFreq_iff : j ∈ p.inFreq η ↔ j ≠ 0 ∧ |(j:ℝ)| ≤ p.window η := by
  rw [inFreq,mem_erase,mem_Icc,←abs_le,←Int.natCast_natAbs,Int.ofNat_le,top,
    Nat.le_floor_iff (p.window_pos η).le,←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

lemma X_eq : p.X = p.N*p.R*p.S*p.C*p.D := by unfold X N; ring

lemma sc_le_X : p.S*p.C ≤ p.X := by
  have h := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le p.hN p.hr) p.hd
  rw [p.X_eq]
  refine (le_mul_of_one_le_right (mul_nonneg p.sp.le p.cp.le) h).trans_eq ?_
  ring

lemma sc_upper (hs : s ∈ band p.S) (hc : c ∈ Icc 1 ⌊3*p.C⌋₊) :
    (↑(s*c):ℝ) ≤ 6*(p.S*p.C) := by
  have hc' := (Nat.cast_le.mpr (mem_Icc.mp hc).2).trans
    (Nat.floor_le (mul_nonneg (by norm_num) p.cp.le))
  rw [Nat.cast_mul]
  refine (mul_le_mul (band_range p.sp hs).2 hc' (Nat.cast_nonneg _)
    (mul_nonneg (by norm_num) p.sp.le)).trans_eq ?_
  ring

lemma cutoff_scale (hη : 0 < η) (hj : p.window η < |(j:ℝ)|)
    (hm : 1 ≤ m) (hub : (m:ℝ) ≤ 6*(p.S*p.C)) :
    p.X^4 ≤ |(j:ℝ)*p.D/m|^(cutoffPower η) := by
  have h₁ := p.dp
  have h₂ : (0:ℝ) < m := by exact_mod_cast hm
  have h₃ := p.xp
  have h : p.X^η ≤ |(j:ℝ)*p.D/m| := by
    rw [abs_div,abs_mul,abs_of_pos h₁,abs_of_pos h₂,le_div_iff₀ h₂]
    calc
      _ ≤ p.X^η*(6*(p.S*p.C)) := by gcongr
      _ = p.window η * p.D := by unfold window H; field_simp
      _ ≤ _ := by gcongr
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h (cutoffPower η))
  rw [←Real.rpow_mul_natCast h₃.le,←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le p.hX (by push_cast; exact cutoffPower_spec hη)

lemma cutoff_each (a : Data B)
    (hη : 0 < η) (hj : p.window η < |(j:ℝ)|)
    (hs : s ∈ band p.S) (hc : c ∈ Icc 1 ⌊3*p.C⌋₊) (n r : ℕ) :
    ‖p.term a n r s c j‖ * (p.X^2 * (j:ℝ)^2) ≤ 36 * decayCost B (cutoffPower η + 2) := by
  have h₁ := p.dp
  have h₂ := p.xp
  have hm : 1 ≤ s*c := Nat.mul_pos (mem_Icc.mp (band_sub _ hs)).1 (mem_Icc.mp hc).1
  have hp : (0:ℝ) < ↑(s*c) := by exact_mod_cast hm
  have hsc := p.sc_upper hs hc
  let f := a.slice r s (n/p.N) (c/p.C)
  let u := (j:ℝ)*p.D/↑(s*c)
  let t := cutoffPower η
  have hz := p.cutoff_scale hη hj hm hsc
  have hh : |u|^(t+2) * ‖𝓕 (f:ℝ → ℂ) u‖ ≤ decayCost B (t+2) :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)).trans
      (a.hat_decay r s (n/p.N) (c/p.C) (t+2) u)
  have hml : (↑(s*c):ℝ)^2 ≤ 36*p.X^2*p.D := by
    have hl := hsc.trans (mul_le_mul_of_nonneg_left p.sc_le_X (by norm_num))
    refine (pow_le_pow_left₀ hp.le hl 2).trans ?_
    rw [mul_pow,show (6:ℝ)^2 = 36 by norm_num]
    exact le_mul_of_one_le_right (by positivity) p.hd
  have hgeom : p.D * (p.X^2*(j:ℝ)^2) ≤ 36 * (p.X^4 * |u|^2) := by
    rw [sq_abs]
    unfold u
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hml (sq_nonneg (j:ℝ))]
  calc
    _ ≤ (p.D * ‖𝓕 (f:ℝ → ℂ) u‖) * (p.X^2 * (j:ℝ)^2) :=
      mul_le_mul_of_nonneg_right (harmonic_bound p.dp _ _ _ _ _) (by positivity)
    _ = p.D * (p.X^2*(j:ℝ)^2) * ‖𝓕 (f:ℝ → ℂ) u‖ := by ring
    _ ≤ 36 * (|u|^t * |u|^2) * ‖𝓕 (f:ℝ → ℂ) u‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact hgeom.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hz (sq_nonneg _)) (by norm_num))
    _ ≤ 36 * decayCost B (t+2) := by
      rw [←pow_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (by norm_num)

end Box
end WattSum
end

/-! ### Block -/

/-! The geometric trace bound for one sign and one pair of dyadic intervals. -/

noncomputable section
namespace WattSum
open Finset MeasureTheory WattEnergy WattSpec
open scoped ContDiff

variable {B : ℕ → ℝ} {M N m n r s : ℕ} {S T : Finset ℕ} {σ : ℤ}
variable {δ θ V L R A K H η : ℝ}

namespace Box
variable (p : Box)

def block (a : Data B) (σ : ℤ) (r s : ℕ) (S T : Finset ℕ) (d : ℕ → ℂ) :=
  ∑ m ∈ S, ∑ n ∈ T, d n * p.column a (σ*m) n r s

lemma block_eq (a : Data B) (hr : 0 < r) (hσ : |σ| = 1) (s : ℕ)
    (S T : Finset ℕ) (d : ℕ → ℂ) :
    p.block a σ r s S T d = ((p.D*Real.sqrt r:ℝ):ℂ) *
      ∫ y in ys, logSum r s p.C (σ*a.sign) S T d (p.rightWave a r s y) (p.leftWave σ s y) := by
  let f := fun m n c y => d n * WattSpec.kernel r s c (σ*a.sign) m n *
    p.leftWave σ s y m (-coord p.C c) * p.rightWave a r s y n (coord p.C c)
  have hi (m n c : ℕ) : IntegrableOn (f m n c) ys := by
    have hh := p.wave_continuous a σ r s m n (coord p.C c)
    simp only [f,mul_assoc (d n * WattSpec.kernel r s c (σ*a.sign) m n)]
    exact (continuous_const.mul hh).integrableOn_Icc
  have h₁ (m n : ℕ) : IntegrableOn (fun y => ∑ c ∈ spanC p.C, f m n c y) ys :=
    integrable_finsetSum _ fun c _ => hi m n c
  have h₂ (m : ℕ) : IntegrableOn (fun y => ∑ n ∈ T, ∑ c ∈ spanC p.C, f m n c y) ys :=
    integrable_finsetSum _ fun n _ => h₁ m n
  change _ = _ * ∫ y in ys, ∑ m ∈ S, ∑ n ∈ T, ∑ c ∈ spanC p.C, f m n c y
  rw [integral_finsetSum S (fun m _ => h₂ m),mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum T (fun n _ => h₁ m n),mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [integral_finsetSum (spanC p.C) (fun c _ => hi m n c),mul_sum,p.col_span,mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [p.term_exact a hr (mem_Icc.mp hc).1 hσ]
  simp only [f,mul_assoc (d n * WattSpec.kernel r s c (σ*a.sign) m n),integral_const_mul]
  ring

lemma tone_le (hs : s ∈ band p.S) (hσ : |σ| = 1)
    (hm : (m:ℝ) ≤ p.window η) {y : ℝ} (hy : y ∈ ys) :
    |p.tone σ s m y| ≤ 45 * p.X ^ η := by
  have hs' := (band_range p.sp hs).1
  have hy' : |y| ≤ 5/2 := abs_le.mpr ⟨by linarith [hy.1],hy.2⟩
  have hc := p.cp
  have hd := p.dp
  have hsp : (0:ℝ) < s := by linarith [p.sp]
  have hwp := p.window_pos η
  have hx := p.xp
  have hs₁ := p.sp
  rw [tone,abs_div,abs_mul,abs_mul,abs_neg,abs_mul,abs_mul,←Int.cast_abs,hσ,Int.cast_one,
    one_mul,abs_of_pos hsp,abs_of_pos hc,abs_of_pos hd,abs_of_nonneg (Nat.cast_nonneg m)]
  calc
    _ ≤ p.window η * p.D * (5/2) / (p.S/3 * p.C) := by gcongr
    _ = _ := by unfold window H; field_simp; ring

lemma slot_bound (a : Data B)
    (hR : 0 < R) (h : TraceBound δ θ R)
    (hH : 0 < H) (ht : ∀ ξ, WattSpec.Test (linear ξ) (H*cap ξ))
    (hK : 0 < K) (hf : ∀ (r s : ℕ) (x y : ℝ), Envelope (a.zLog r s x y) K)
    (hA : 0 < A) (hg : ∀ L ξ, |ξ| ≤ L → Envelope (twist ξ) (A*(1+L)^6))
    (hr : 0 < r) (hs : s ∈ band p.S) (hrs : r.Coprime s) (hσ : |σ| = 1)
    (hS : Slot S M) (hT : Slot T N) (hw : ∀ m ∈ S, (m:ℝ) ≤ p.window η)
    {d : ℕ → ℂ} (hv : 0 ≤ V) (hd : ∀ n ∈ T, ‖d n‖ ≤ V) :
    ‖p.block a σ r s S T d‖ ≤ p.D * Real.sqrt r *
      (H * R * V * profile δ θ (scale r s p.C M N) (r*s) M N *
        tax (A*(1+45*p.X^η)^6) * tax K * 2) := by
  have hs' : 0 < s := (mem_Icc.mp (band_sub _ hs)).1
  have he : |σ*a.sign| = 1 := by rw [abs_mul,hσ,one_mul]; rcases a.hs with h'|h' <;> simp [h']
  rw [p.block_eq a hr hσ,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg p.dp.le (Real.sqrt_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg p.dp.le (Real.sqrt_nonneg _))
  rw [show (2:ℝ) = volume.real ys by rw [ys,Real.volume_real_Icc]; norm_num]
  refine norm_setIntegral_le_of_norm_le_const (by rw [ys,Real.volume_Icc]; exact ENNReal.ofReal_lt_top) ?_
  intro y hy
  exact log_bound hR h hH ht hr hs' hrs he p.cp hS hT _ _ _
    (fun _ _ _ hh => a.zLog_active _ _ _ _ hh) hK.le (by positivity)
    (fun n _ => hf _ _ _ _) (fun m hm => hg _ _ (p.tone_le hs hσ (hw m hm) hy)) hv hd

end Box
end WattSum
end

/-! ### Density -/

/-! Increasing the dyadic lengths while keeping track of the exceptional height. -/

noncomputable section
namespace WattSpec

variable {t u a χ x : ℝ} {q r s M N : ℕ} {C : ℝ}

lemma pay_excess (ht : 0 < t) (hu : t ≤ u) (hx : 1 ≤ x) (hc : 1 ≤ χ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (he : t*x ≤ u*χ) :
    t*x^a ≤ u*χ^a := by
  have h₀ := ht.trans_le hu
  have h₁ := one_pos.trans_le hx
  have h₂ := one_pos.trans_le hc
  have h₃ : t^(1-a) ≤ u^(1-a) := Real.rpow_le_rpow ht.le hu (sub_nonneg.mpr ha')
  have h₄ := Real.rpow_le_rpow (mul_nonneg ht.le h₁.le) he ha
  rw [Real.mul_rpow ht.le h₁.le,Real.mul_rpow h₀.le h₂.le] at h₄
  have h := mul_le_mul h₃ h₄ (by positivity) (by positivity)
  rwa [←mul_assoc,←Real.rpow_add ht,←mul_assoc,←Real.rpow_add h₀,sub_add_cancel,Real.rpow_one,
    Real.rpow_one] at h

lemma height_sum (q M : ℕ) (hM : 0 < M) :
    (q:ℝ)+M ≤ 2*(M*height q M) := by
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have hq : (q:ℝ) ≤ M*height q M :=
    (div_le_iff₀' hM').mp (le_max_right ..)
  linarith only [hq,le_mul_of_one_le_right hM'.le (height_one q M)]

lemma scale_inv_sq (hr : 0 < r) (hs : 0 < s) (hC : 0 < C) (hm : 0 < M) (hn : 0 < N) :
    ((4*Real.pi/scale r s C M N)^2) * ((M:ℝ)*N) = s^2*C^2*r := by
  unfold scale
  rw [div_div_eq_mul_div,mul_div_mul_left _ _ (by positivity : 4*Real.pi ≠ 0),div_pow,
    Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity),mul_pow,mul_pow,
    Real.sq_sqrt (by positivity)]

def area (q M N : ℕ) : ℝ := ((q:ℝ)+M)*(q+N)
lemma area_pos (q : ℕ) (hm : 0 < M) (hn : 0 < N) : 0 < area q M N := by
  unfold area
  positivity

lemma excess_area (hr : 0 < r) (hs : 0 < s) (hC : 0 < C) (hm : 0 < M) (hn : 0 < N)
    (hu : area q M N ≤ u) (hc : 1 ≤ χ) (he : 4*(s:ℝ)^2*C^2*r ≤ u*χ) :
    area q M N * excess q M N (scale r s C M N) ≤ u*χ := by
  have hp := area_pos q hm hn
  have hm' := height_pos q M
  have hn' := height_pos q N
  have htu : area q M N ≤ u*χ := hu.trans (le_mul_of_one_le_right (hp.le.trans hu) hc)
  let X := scale r s C M N
  have hd : 0 < (M:ℝ)*N := by positivity
  unfold excess
  rw [mul_max_of_nonneg _ _ hp.le,mul_one]
  apply max_le htu
  rw [←mul_div_assoc, div_le_iff₀ (by positivity),depth,mul_max_of_nonneg _ _ hp.le,mul_one]
  apply max_le (htu.trans (le_mul_of_one_le_right (hp.le.trans htu)
    (one_le_mul_of_one_le_of_one_le (height_one ..) (height_one ..))))
  calc
    _ ≤ (2*(M*height q M) * (2*(N*height q N))) * (4*Real.pi/X)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul (height_sum q M hm) (height_sum q N hn)
        (by positivity) (by positivity)) (sq_nonneg _)
    _ = 4*((4*Real.pi/X)^2 * ((M:ℝ)*N))*(height q M*height q N) := by ring
    _ = (4*s^2*C^2*r)*(height q M*height q N) := by
      rw [show (4*Real.pi/X)^2 * ((M:ℝ)*N) = s^2*C^2*r from scale_inv_sq hr hs hC hm hn]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)

lemma size_sq (δ : ℝ) {q : ℕ} (hq : 0 < q) (M : ℕ) :
    size δ q M ^ 2 = ((M:ℝ)*q)^δ * (M/q) * (q+M) := by
  unfold size
  rw [Real.sq_sqrt (by positivity)]
  field_simp

def power (δ θ X : ℝ) (q M N : ℕ) :=
  excess q M N X ^ θ * size δ q M * size δ q N

lemma power_nn (δ θ X : ℝ) (q M N : ℕ) : 0 ≤ power δ θ X q M N := by
  have := excess_pos q M N X
  unfold power size
  positivity

lemma power_sq (δ θ X : ℝ) {q : ℕ} (hq : 0 < q) (M N : ℕ) :
    power δ θ X q M N ^ 2 =
      (((M:ℝ)*q)^δ*((N:ℝ)*q)^δ) * ((M:ℝ)*N/q^2) *
      (area q M N * excess q M N X ^ (2*θ)) := by
  rw [power,mul_pow,mul_pow,size_sq δ hq,size_sq δ hq,
    two_mul,Real.rpow_add (excess_pos ..),area]
  field_simp

end WattSpec
end

/-! ### Dyad -/

/-! Parameter comparisons at a dyadic pair of frequencies. -/

noncomputable section
namespace WattSum
open WattEnergy WattSpec

namespace Box
variable (p : Box)

def Q := p.R*p.S
def rectangle := (p.Q+p.H)*(p.Q+p.N)
def excess := max 1 (p.S^2*p.C^2*p.R / p.rectangle)
def expense (θ : ℝ) := p.width*(p.Q+p.N)*p.excess^(2*θ)

lemma Q_one : 1 ≤ p.Q := one_le_mul_of_one_le_of_one_le p.hr p.hs
lemma Q_pos : 0 < p.Q := one_pos.trans_le p.Q_one
lemma rectangle_pos : 0 < p.rectangle :=
  mul_pos (add_pos p.Q_pos p.H_pos) (add_pos p.Q_pos p.np)
lemma excess_one : 1 ≤ p.excess := le_max_left ..
lemma excess_pos : 0 < p.excess := one_pos.trans_le p.excess_one
lemma expense_pos (θ : ℝ) : 0 < p.expense θ :=
  mul_pos (mul_pos p.width_pos (add_pos p.Q_pos p.np)) (Real.rpow_pos_of_pos p.excess_pos _)
lemma expense_zero : p.expense 0 = p.width*(p.Q+p.N) := by simp [expense]
lemma QCD : p.X = p.N*p.Q*p.C*p.D := by rw [p.X_eq,Q]; ring

lemma qcd_le_X : p.Q*p.C ≤ p.X := by
  rw [p.QCD]
  have := p.Q_pos
  have := p.cp
  refine (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le p.hN p.hd)).trans_eq ?_
  ring
lemma Q_le_X : p.Q ≤ p.X := (le_mul_of_one_le_right p.Q_pos.le p.hc).trans p.qcd_le_X
lemma H_le_X : p.H ≤ p.X := (div_le_self (mul_nonneg p.sp.le p.cp.le) p.hd).trans p.sc_le_X
lemma N_le_X : p.N ≤ p.X := by
  rw [p.QCD]
  exact ((le_mul_of_one_le_right p.np.le p.Q_one).trans
    (le_mul_of_one_le_right (mul_nonneg p.np.le p.Q_pos.le) p.hc)).trans
      (le_mul_of_one_le_right (mul_nonneg (mul_nonneg p.np.le p.Q_pos.le) p.cp.le) p.hd)

lemma xeq (θ : ℝ) :
    p.D^2*p.R*p.Q * (p.H*p.N/p.Q^2) * (p.rectangle*p.excess^(2*θ)) = p.N*p.expense θ := by
  have := p.rp
  have := p.sp
  have := p.dp
  unfold expense rectangle width Q H
  field_simp
  ring

structure Dyad (η : ℝ) (r s M L : ℕ) : Prop where
  lo : 0 < η
  hi : η ≤ 1
  turn : p.N ≤ p.C*p.D*p.R*p.S
  row : r ∈ band p.R
  col : s ∈ band p.S
  ml : 0 < M
  mu : (M:ℝ) ≤ p.window η
  ll : 0 < L
  lu : (L:ℝ) ≤ 3*p.N

variable {p : Box} {η θ : ℝ} {r s M L : ℕ}
namespace Dyad
variable (h : p.Dyad η r s M L)

include h
lemma rp : 0 < r := (Finset.mem_Icc.mp (band_sub _ h.row)).1
lemma sp : 0 < s := (Finset.mem_Icc.mp (band_sub _ h.col)).1
lemma qp : 0 < r*s := Nat.mul_pos h.rp h.sp
lemma rr : (r:ℝ) ≤ 2*p.R := (band_range p.rp h.row).2
lemma sr : (s:ℝ) ≤ 2*p.S := (band_range p.sp h.col).2
lemma rl : p.R/3 ≤ r := (band_range p.rp h.row).1.le
lemma sl : p.S/3 ≤ s := (band_range p.sp h.col).1.le
lemma ql : p.Q/9 ≤ (↑(r*s:ℕ):ℝ) := by
  rw [Nat.cast_mul]
  refine le_trans ?_ (mul_le_mul h.rl h.sl (by have := p.sp; positivity) (Nat.cast_nonneg _))
  unfold Q
  exact le_of_eq (by ring)
lemma qu : (↑(r*s:ℕ):ℝ) ≤ 4*p.Q := by
  rw [Nat.cast_mul]
  refine (mul_le_mul h.rr h.sr (Nat.cast_nonneg _) (by have := p.rp; positivity)).trans_eq ?_
  unfold Q
  ring

lemma Z_one : 1 ≤ p.X^η := Real.one_le_rpow p.hX h.lo.le
lemma Z_pos : 0 < p.X^η := one_pos.trans_le h.Z_one
lemma Z_le : p.X^η ≤ p.X := Real.rpow_le_self_of_one_le p.hX h.hi
lemma scale_pos : 0 < WattSpec.scale r s p.C M L := WattSpec.scale_pos h.rp h.sp p.cp h.ml h.ll

lemma area_bound : area (r*s) M L ≤ 32*p.X^η*p.rectangle := by
  have hq := p.Q_pos
  have ht := p.H_pos
  have hx := h.Z_pos
  have hn := p.np
  have h₁ : (↑(r*s:ℕ):ℝ)+M ≤ 8*p.X^η*(p.Q+p.H) := by
    have h' : (M:ℝ) ≤ 6*p.H*p.X^η := h.mu
    have hh := le_mul_of_one_le_right hq.le h.Z_one
    linarith only [h.qu,h',hh,mul_pos ht hx,hq]
  have h₂ : (↑(r*s:ℕ):ℝ)+L ≤ 4*(p.Q+p.N) := by linarith only [h.qu,h.lu,hn]
  refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq ?_
  unfold rectangle
  ring

lemma height_bound : 4*(s:ℝ)^2*p.C^2*r ≤ 32*p.X^η*p.rectangle*p.excess := by
  have h₀ := p.rectangle_pos
  have h₁ := p.excess_pos
  have h₂ := p.sp
  have h₃ := p.rp
  have h₄ : p.S^2*p.C^2*p.R ≤ p.rectangle*p.excess :=
    (div_le_iff₀' h₀).mp (le_max_right ..)
  calc
    _ ≤ 4*(2*p.S)^2*p.C^2*(2*p.R) := by gcongr; exact h.sr; exact h.rr
    _ = 32*(p.S^2*p.C^2*p.R) := by ring
    _ ≤ 32*(p.rectangle*p.excess) := by gcongr
    _ ≤ _ := by
      have := le_mul_of_one_le_left (mul_nonneg h₀.le h₁.le) h.Z_one
      linarith only [this]

lemma area_paid (hθ : 0 ≤ θ) (hθ' : 2*θ ≤ 1) :
    area (r*s) M L * WattSpec.excess (r*s) M L (WattSpec.scale r s p.C M L) ^ (2*θ) ≤
    32*p.X^η*p.rectangle*p.excess^(2*θ) :=
  pay_excess (area_pos _ h.ml h.ll) h.area_bound (WattSpec.excess_one ..) p.excess_one
    (by positivity) hθ' (excess_area h.rp h.sp p.cp h.ml h.ll h.area_bound p.excess_one h.height_bound)

end Dyad
end Box
end WattSum
end

/-! ### Power -/

/-! Scaling the product of the two spectral quadratic estimates. -/

noncomputable section
namespace WattSum.Box.Dyad
open WattSpec
variable {p : Box} {η θ : ℝ} {r s M L : ℕ}
variable (h : p.Dyad η r s M L)

include h
lemma ML : (M:ℝ)*L ≤ 18*p.X^η*(p.H*p.N) := by
  have := h.Z_pos
  have := p.H_pos
  refine (mul_le_mul h.mu h.lu (Nat.cast_nonneg _) (p.window_pos _).le).trans_eq ?_
  unfold window
  ring

lemma ML_q : (M:ℝ)*L/(↑(r*s:ℕ):ℝ)^2 ≤ 1458*p.X^η*(p.H*p.N/p.Q^2) := by
  have := p.Q_pos
  have := h.Z_pos
  have := p.H_pos
  have := p.np
  refine (div_le_div₀ (by positivity) h.ML (by positivity : 0 < (p.Q/9)^2)
    (pow_le_pow_left₀ (by positivity) h.ql 2)).trans_eq ?_
  field_simp <;> ring

lemma small_loss {j : ℕ} (hj : (j:ℝ) ≤ 6*p.X^2) :
    ((j:ℝ)*↑(r*s:ℕ))^η ≤ 24*(p.X^η)^3 := by
  have hx := p.xp
  calc
    _ ≤ (24*p.X^3)^η := by
      apply Real.rpow_le_rpow (by positivity) _ h.lo.le
      refine (mul_le_mul hj (h.qu.trans (mul_le_mul_of_nonneg_left p.Q_le_X (by norm_num)))
        (by positivity) (by positivity)).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_natCast_mul hx.le,
        mul_comm (↑(3:ℕ):ℝ) η,Real.rpow_mul_natCast hx.le]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ) ≤ 24) h.hi) (by positivity)

lemma M_loss : ((M:ℝ)*↑(r*s:ℕ))^η ≤ 24*(p.X^η)^3 := by
  have := p.xp
  have := h.Z_pos
  apply h.small_loss
  refine h.mu.trans ?_
  rw [window,sq]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left p.H_le_X (by norm_num)) h.Z_le
    h.Z_pos.le (by positivity)).trans_eq (mul_assoc ..)

lemma L_loss : ((L:ℝ)*↑(r*s:ℕ))^η ≤ 24*(p.X^η)^3 := by
  have := p.xp
  exact h.small_loss (h.lu.trans (mul_le_mul (by norm_num)
    (p.N_le_X.trans (le_self_pow₀ p.hX (by decide))) p.np.le (by norm_num)))

lemma power_le (hθ : 0 ≤ θ) (hθ' : 2*θ ≤ 1) :
    p.D * Real.sqrt r * Real.sqrt p.Q * power η θ (scale r s p.C M L) (r*s) M L ≤
      8000 * (p.X^η)^4 * Real.sqrt p.N * Real.sqrt (p.expense θ) := by
  have hx := h.Z_pos
  have hr := p.rp
  have hq := p.Q_pos
  have hn := p.np
  have he := p.expense_pos θ
  have ha := area_pos (r*s) h.ml h.ll
  have hb := WattSpec.excess_pos (r*s) M L (scale r s p.C M L)
  have ht := p.H_pos
  have hu := p.rectangle_pos
  have hv := p.excess_pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt hq.le,
    power_sq _ _ _ h.qp,mul_pow,mul_pow,Real.sq_sqrt hn.le,Real.sq_sqrt he.le]
  calc
    _ ≤ p.D^2 * (2*p.R) * p.Q *
        ((24*(p.X^η)^3 * (24*(p.X^η)^3)) * (1458*p.X^η*(p.H*p.N/p.Q^2)) *
          (32*p.X^η*p.rectangle*p.excess^(2*θ))) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.rr (sq_nonneg _)) hq.le)
        (mul_le_mul (mul_le_mul (mul_le_mul h.M_loss h.L_loss (by positivity) (by positivity))
          h.ML_q (by positivity) (by positivity)) (h.area_paid hθ hθ') (by positivity)
          (by positivity)) (by positivity) (by positivity)
    _ = (2*24^2*1458*32) * (p.X^η)^8 * (p.N*p.expense θ) := by
      rw [←p.xeq θ]
      ring
    _ ≤ 8000^2 * (p.X^η)^8 * (p.N*p.expense θ) := by gcongr; norm_num
    _ = _ := by ring

end WattSum.Box.Dyad
end

/-! ### Arch -/

/-! Bounding the logarithm and positive powers of the Bessel scale. -/

noncomputable section
namespace WattSum.Box
open WattSpec
variable {p : Box} {η θ T : ℝ} {r s M L : ℕ}

lemma log_allow (ht : WattEnergy.Allowance (27*p.X) T) :
    Real.log p.X + 1 ≤ T := by
  have hx := p.hX
  have he := Nat.le_ceil p.X
  have h₁ : 1 ≤ ⌈p.X⌉₊ := by exact_mod_cast (hx.trans he)
  have h₂ : (⌈p.X⌉₊:ℝ) ≤ 27*p.X := by linarith [Nat.ceil_lt_add_one p.xp.le]
  exact (add_le_add_left (Real.log_le_log p.xp he) _).trans (ht.logarithms _ h₁ h₂)

lemma log_small {x : ℝ} (ht : WattEnergy.Allowance (27*p.X) T) (hx : 0 < x)
    (h : x ≤ 400*p.X) : Real.log x ≤ 400*T := by
  have h' := Real.log_le_log hx h
  rw [Real.log_mul (by norm_num) p.xp.ne'] at h'
  linarith only [h',Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 400),log_allow ht,ht.one]

namespace Dyad
variable (h : p.Dyad η r s M L)

include h

lemma cross : p.H*p.N ≤ p.S^2*p.C^2*p.R := by
  have := p.dp
  refine (mul_le_mul_of_nonneg_left h.turn p.H_pos.le).trans_eq ?_
  unfold H
  field_simp

lemma convert_RS : p.S^2*p.C^2*p.R ≤ 27*((s:ℝ)^2*p.C^2*r) := by
  have := p.sp
  have h₁ : p.S ≤ 3*(s:ℝ) := by linarith only [h.sl]
  have h₂ : p.R ≤ 3*(r:ℝ) := by linarith only [h.rl]
  calc
    _ ≤ (3*(s:ℝ))^2*p.C^2*(3*(r:ℝ)) := by have := p.rp; gcongr
    _ = _ := by ring

lemma scale_hi : scale r s p.C M L ≤ 400*p.X^η := by
  have h₁ := p.cp
  have h₂ := h.rp
  have h₃ := h.sp
  have h₄ := h.Z_pos
  have h₅ : p.X^η ≤ (p.X^η)^2 := le_self_pow₀ h.Z_one (by decide)
  unfold scale
  rw [div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow (400*p.X^η),mul_pow ((s:ℝ)*p.C),
    Real.sq_sqrt (by positivity),mul_pow (s:ℝ)]
  have hh := h.cross.trans h.convert_RS
  calc
    _ ≤ 16^2 * (18*p.X^η*(p.H*p.N)) := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_four]) 2)
        h.ML (by positivity) (by positivity)
    _ ≤ 16^2 * (18*(p.X^η)^2*(27*((s:ℝ)^2*p.C^2*r))) := by
      have := p.H_pos
      have := p.np
      gcongr
    _ = (16^2*18*27)*(p.X^η)^2*((s:ℝ)^2*p.C^2*r) := by ring
    _ ≤ _ := by rw [mul_pow (400:ℝ)]; gcongr; norm_num

lemma scale_inv_le : (scale r s p.C M L)⁻¹ ≤ 400*p.X := by
  have hr := h.rp
  have hs := h.sp
  have hc := p.cp
  have hx := p.xp
  have hm : (1:ℝ) ≤ M := by exact_mod_cast h.ml
  have hl : (1:ℝ) ≤ L := by exact_mod_cast h.ll
  have h₁ : 1 ≤ Real.sqrt ((M:ℝ)*L) := by
    simpa using Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hm hl)
  have h₂ : 1 ≤ 4*Real.pi*Real.sqrt ((M:ℝ)*L) :=
    one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) h₁
  have h₃ : Real.sqrt r ≤ r := Real.sqrt_le_iff.mpr
    ⟨Nat.cast_nonneg _,le_self_pow₀ (by exact_mod_cast hr) (by decide)⟩
  have ht := p.sp
  unfold scale
  rw [inv_div]
  calc
    _ ≤ (s:ℝ)*p.C*Real.sqrt r := div_le_self (by positivity) h₂
    _ ≤ (2*p.S)*p.C*(2*p.R) := by gcongr; exact h.sr; exact h₃.trans h.rr
    _ = 4 * (p.Q*p.C) := by unfold Q; ring
    _ ≤ 400 * p.X := mul_le_mul (by norm_num) p.qcd_le_X (by have := p.Q_pos; positivity) (by norm_num)

lemma scale_log (ht : WattEnergy.Allowance (27*p.X) T) :
    1 + |Real.log (scale r s p.C M L)| ≤ 401*T := by
  have h₁ := log_small ht h.scale_pos (h.scale_hi.trans (mul_le_mul_of_nonneg_left h.Z_le (by norm_num)))
  have h₂ := log_small ht (inv_pos.mpr h.scale_pos) h.scale_inv_le
  rw [Real.log_inv] at h₂
  have h₃ := abs_le.mpr ⟨neg_le.mp h₂,h₁⟩
  linarith only [h₃,ht.one]

def factor : ℝ := 401*401^4*8000
omit h in
lemma factor_pos : 0 < factor := by unfold factor; positivity

lemma profile_le (ht : WattEnergy.Allowance (27*p.X) T) (hθ : 0 ≤ θ) (hθ' : 2*θ ≤ 1) :
    p.D * Real.sqrt r * Real.sqrt p.Q * profile η θ (scale r s p.C M L) (r*s) M L ≤
      factor * T * (p.X^η)^8 * Real.sqrt p.N * Real.sqrt (p.expense θ) := by
  let Y := scale r s p.C M L
  have hy : 0 < Y := h.scale_pos
  have hw : 1+Y ≤ 401*p.X^η := by linarith only [h.Z_one,show Y ≤ _ from h.scale_hi]
  have := p.dp
  have := h.Z_pos
  have := ht.pos
  have hp := power_nn η θ Y (r*s) M L
  calc
    _ = (1 + |Real.log Y|)*(1+Y)^4 *
        (p.D * Real.sqrt r * Real.sqrt p.Q * power η θ Y (r*s) M L) := by
      unfold profile power Y
      ring
    _ ≤ 401*T*(401*p.X^η)^4 * (8000*(p.X^η)^4*Real.sqrt p.N * Real.sqrt (p.expense θ)) := by
      exact mul_le_mul (mul_le_mul (h.scale_log ht) (pow_le_pow_left₀ (by positivity) hw 4)
        (by positivity) (by positivity)) (h.power_le hθ hθ') (by positivity) (by positivity)
    _ = _ := by unfold factor; ring

end Dyad
end WattSum.Box
end

/-! ### Intervals -/

/-! Partition into nonzero signs and dyadic intervals, at real cutoffs. -/

noncomputable section
namespace WattSum
open Finset WattEnergy WattSpec
variable {X T Y Z K : ℝ} {p : Box} {η : ℝ}

lemma log_two_lb : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  norm_num at h
  linarith

lemma log_count (ht : Allowance (27*p.X) T) (hy : 1 ≤ Y) (hy' : Y ≤ 6*p.X^2) :
    ((Nat.log 2 ⌊Y⌋₊:ℝ)+1) ≤ 16*T := by
  have h₁ : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hy)
  let i := Nat.log 2 ⌊Y⌋₊
  have h₂ : (2:ℝ)^i ≤ Y :=
    (show (2:ℝ)^i ≤ ⌊Y⌋₊ by exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt h₁)).trans
      (Nat.floor_le (zero_le_one.trans hy))
  have h₃ := Real.log_le_log (by positivity : 0 < (2:ℝ)^i) (h₂.trans hy')
  rw [Real.log_pow, Real.log_mul (by norm_num) (by have := p.xp; positivity), Real.log_pow] at h₃
  have h₄ := mul_le_mul_of_nonneg_left log_two_lb (Nat.cast_nonneg (α:=ℝ) i)
  change (i:ℝ)+1 ≤ _
  push_cast at h₃
  linarith only [h₃,h₄,ht.one,Box.log_allow ht,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]

theorem dyadic (ht : Allowance (27*p.X) T) (hy : 1 ≤ Y) (hy' : Y ≤ 6*p.X^2)
    (f : ℕ → ℂ) (hk : 0 ≤ K)
    (h : ∀ {M : ℕ} {S : Finset ℕ}, Slot S M → (M:ℝ) ≤ Y → S ⊆ small Y → ‖∑ i ∈ S, f i‖ ≤ K) :
    ‖∑ i ∈ small Y, f i‖ ≤ 16*T*K := by
  let I := range (Nat.log 2 ⌊Y⌋₊+1)
  have hi (i : ℕ) (hi : i ∈ small Y) : Nat.log 2 i ∈ I :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hi).2))
  rw [←sum_fiberwise_of_maps_to (g := Nat.log 2) (t:=I) hi]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ I, K := by
      refine sum_le_sum fun j hj => h (M:=2^j) ?_ ?_ (filter_subset _ _)
      · refine ⟨one_le_pow₀ (by decide),?_⟩
        intro i hi
        obtain ⟨hi',e⟩ := mem_filter.mp hi
        rw [←e]
        have hh : 0 < i := (mem_Icc.mp hi').1
        have hh' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) i
        rw [pow_succ'] at hh'
        exact mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hh.ne',hh'⟩
      · have hY : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hy)
        exact (Nat.cast_le.mpr (Nat.pow_le_of_le_log (Nat.ne_of_gt hY)
          (Nat.le_of_lt_succ (mem_range.mp hj)))).trans (Nat.floor_le (zero_le_one.trans hy))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, show I.card = _ from card_range _,Nat.cast_add,Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (log_count ht hy hy') hk

lemma dyadic₂ (ht : Allowance (27*p.X) T) (hy : 1 ≤ Y) (hy' : Y ≤ 6*p.X^2)
    (hz : 1 ≤ Z) (hz' : Z ≤ 6*p.X^2) (f : ℕ → ℕ → ℂ) (hk : 0 ≤ K)
    (h : ∀ {M L : ℕ} {S U : Finset ℕ}, Slot S M → Slot U L → (M:ℝ) ≤ Y → (L:ℝ) ≤ Z →
      S ⊆ small Y → U ⊆ small Z → ‖∑ i ∈ S, ∑ j ∈ U, f i j‖ ≤ K) :
    ‖∑ i ∈ small Y, ∑ j ∈ small Z, f i j‖ ≤ 16*T*(16*T*K) := by
  refine dyadic ht hy hy' _ (by have := ht.pos; positivity) ?_
  intro M S hS hm hs
  rw [sum_comm]
  refine dyadic ht hz hz' _ hk ?_
  intro L U hU hl hu
  rw [sum_comm]
  exact h hS hU hm hl hs hu

lemma signs (t : ℕ) (f : ℤ → ℂ) :
    ∑ j ∈ (Icc (-(t:ℤ)) t).erase 0, f j =
      (∑ m ∈ Icc 1 t, f (1 * (m:ℤ))) + ∑ m ∈ Icc 1 t, f (-1 * (m:ℤ)) := by
  let P := Icc (1:ℤ) t
  let N := Icc (-(t:ℤ)) (-1)
  have e : (Icc (-(t:ℤ)) t).erase 0 = P ∪ N := by
    ext j
    simp only [P,N,mem_erase,mem_Icc,mem_union]
    omega
  have hd : Disjoint P N := disjoint_left.mpr fun j hj hk => by
    have := (mem_Icc.mp hj).1
    have := (mem_Icc.mp hk).2
    omega
  rw [e,sum_union hd]
  congr 1
  · symm
    refine sum_bij' (fun m _ => (m:ℤ)) (fun j _ => j.toNat) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [P,mem_Icc,one_mul] <;> intros <;> first | omega | trivial
  · symm
    refine sum_bij' (fun m _ => -(m:ℤ)) (fun j _ => (-j).toNat) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [N,mem_Icc,neg_one_mul] <;> intros <;> first | omega | trivial

end WattSum
end

/-! ### Tail -/

/-! Uniform summation of the discarded frequencies. -/

noncomputable section
namespace WattSum
open Finset WattEnergy
open scoped Classical
variable {B : ℕ → ℝ} {n r s : ℕ} {j : ℤ} {T η : ℝ}

lemma scaled_sum {ι : Type} {I : Finset ι} {f : ι → ℂ} {J Y Z : ℝ} (hJ : 0 ≤ J)
    (hI : (I.card:ℝ) ≤ Y) (hZ : 0 ≤ Z) (hf : ∀ i ∈ I, ‖f i‖ * J ≤ Z) :
    ‖∑ i ∈ I, f i‖ * J ≤ Y * Z := by
  refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) hJ).trans ?_
  rw [sum_mul]
  exact (sum_le_sum hf).trans (by rw [sum_const,nsmul_eq_mul]; gcongr)

def tailLoss (B : ℕ → ℝ) (η : ℝ) := 1296 * (B 0)^2 * decayCost B (cutoffPower η + 2)

lemma tailLoss_pos (hb : ∀ j, 0 < B j) (η : ℝ) : 0 < tailLoss B η := by
  have := hb 0
  have := decay_pos hb (cutoffPower η + 2)
  unfold tailLoss
  positivity

def zeta₂ := ∑' j : ℤ, 1/(j:ℝ)^2

lemma zeta₂_sum : Summable (fun j : ℤ => 1/(j:ℝ)^2) :=
  Real.summable_one_div_int_pow.mpr (by decide)

lemma zeta₂_nn : 0 ≤ zeta₂ := tsum_nonneg fun _ => by positivity

namespace Box
variable (p : Box)

lemma w_le (w : Table) (hr : r ∈ band p.R) (hs : s ∈ band p.S) (h : r.Coprime s) :
    ‖w r s‖ ≤ Real.sqrt (p.mass w) := by
  apply Real.le_sqrt_of_sq_le
  unfold mass
  rw [p.rows_band]
  refine le_trans ?_ (single_le_sum (f:=fun r => ∑ s ∈ p.cols r, ‖w r s‖^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hr)
  rw [p.cols_band]
  exact single_le_sum (f:=fun s => ‖w r s‖^2) (fun _ _ => sq_nonneg _) (mem_filter.mpr ⟨hs,h⟩)

lemma coeff_bound (a : Data B) (w : Table) (ht : Allowance (27*p.X) T)
    (hn : n ∈ small p.nLen) (hr : r ∈ band p.R) (hs : s ∈ band p.S) :
    ‖p.coeff a w n r s‖ ≤ Real.sqrt (p.mass w) * (T*(B 0)^2) := by
  have h₁ := ht.pos
  unfold coeff
  split
  · rename_i hc
    rw [norm_mul]
    exact mul_le_mul (p.w_le w hr hs hc) (p.gamma_bound a ht n hn)
      (norm_nonneg _) (Real.sqrt_nonneg _)
  · rw [norm_zero]; positivity

lemma dual_tail (a : Data B) (w : Table) (hB : ∀ k, 0 < B k)
    (ht : Allowance (27*p.X) T) (hη : 0 < η) (hj : p.window η < |(j:ℝ)|) :
    ‖p.dual a w j‖ ≤ tailLoss B η * T * Real.sqrt (p.mass w) * (1/(j:ℝ)^2) := by
  have h₁ := p.cp
  have h₂ := p.dp
  have h₃ := p.sp
  have h₄ := p.rp
  have h₅ := p.np
  have h₆ := p.xp
  have hT := ht.pos
  let E := decayCost B (cutoffPower η + 2)
  have he : 0 < E := decay_pos hB _
  let L := Real.sqrt (p.mass w) * (T*(B 0)^2)
  have hl : 0 ≤ L := by unfold L; positivity
  let J := p.X^2*(j:ℝ)^2
  have hj' : 0 < |(j:ℝ)| := (p.window_pos η).trans hj
  have hj₂ := abs_pos.mp hj'
  have hJ : 0 < J := by unfold J; positivity
  have hc (n r s : ℕ) (hn : n ∈ small p.nLen) (hr : r ∈ band p.R) (hs : s ∈ band p.S) :
      ‖p.coeff a w n r s * p.column a j n r s‖ * J ≤ L * (3*p.C*(36*E)) := by
    rw [norm_mul,mul_assoc]
    exact mul_le_mul (p.coeff_bound a w ht hn hr hs)
      (scaled_sum hJ.le (range_card (by positivity) Subset.rfl)
        (by positivity) (fun _ hc => p.cutoff_each a hη hj hs hc n r)) (by positivity) hl
  have hn : ((small p.nLen).card:ℝ) ≤ 3*p.N := by
    rw [←p.nLen_eq]
    exact range_card (p.param a).basic.2.2.1.le Subset.rfl
  apply le_of_mul_le_mul_right _ hJ
  refine (scaled_sum hJ.le hn
    (show 0 ≤ 2*p.R*(2*p.S*(L*(3*p.C*(36*E)))) by positivity) ?_).trans ?_
  · intro n hn'
    refine scaled_sum hJ.le (range_card (by positivity) (band_sub p.R)) (by positivity) ?_
    intro r hr
    exact scaled_sum hJ.le (range_card (by positivity) (band_sub p.S))
      (by positivity) fun s hs => hc n r s hn' hr hs
  · have hx : p.N*p.R*p.S*p.C ≤ p.X^2 := by
      refine le_trans ?_ (le_self_pow₀ p.hX (by decide : (2:ℕ) ≠ 0))
      rw [p.X_eq]
      exact le_mul_of_one_le_right (by positivity) p.hd
    calc
      _ = (1296 * L * E) * (p.N*p.R*p.S*p.C) := by ring
      _ ≤ (1296 * L * E) * p.X^2 := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = _ := by unfold J L E tailLoss; field_simp

def fullBand (η : ℝ) := Icc (-(p.top η:ℤ)) (p.top η:ℤ)
def trunc (η : ℝ) (a : Data B) (w : Table) := ∑ j ∈ p.inFreq η, p.dual a w j

def distant (η : ℝ) (a : Data B) (w : Table) :=
  ∑' j : ↥((↑(p.fullBand η) : Set ℤ)ᶜ), p.dual a w j

lemma away (η : ℝ) (hj : j ∉ p.fullBand η) : p.window η < |(j:ℝ)| := by
  by_contra! h
  by_cases h0 : j = 0
  · subst j
    exact hj (mem_Icc.mpr ⟨by simp,by simp⟩)
  · exact hj (mem_of_mem_erase ((p.inFreq_iff).mpr ⟨h0,h⟩))

theorem distant_le (a : Data B) (w : Table) (hB : ∀ k, 0 < B k)
    (ht : Allowance (27*p.X) T) (hη : 0 < η) :
    ‖p.distant η a w‖ ≤ tailLoss B η * T * Real.sqrt (p.mass w) * zeta₂ := by
  let L := tailLoss B η * T * Real.sqrt (p.mass w)
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg (tailLoss_pos hB η).le ht.pos.le) (Real.sqrt_nonneg _)
  have hs := (p.dual_total a w).summable.subtype (fun j => j ∉ p.fullBand η)
  have hq := zeta₂_sum.mul_left L
  have hsub := hq.subtype (fun j => j ∉ p.fullBand η)
  refine (norm_tsum_le_tsum_norm hs.norm).trans
    ((hs.norm.tsum_le_tsum (fun j => p.dual_tail a w hB ht hη (p.away η j.property)) hsub).trans ?_)
  rw [zeta₂,←tsum_mul_left]
  have ht' := hq.sum_add_tsum_compl (s:=p.fullBand η)
  refine le_trans (le_add_of_nonneg_left ?_) (le_of_eq ht')
  exact sum_nonneg fun _ _ => by positivity

theorem split_trunc (η : ℝ) (a : Data B) (w : Table) :
    p.form a w = p.dual a w 0 + p.trunc η a w + p.distant η a w := by
  have h := p.dual_total a w
  rw [←h.tsum_eq,←h.summable.sum_add_tsum_compl (s:=p.fullBand η)]
  have hz : 0 ∈ p.fullBand η := mem_Icc.mpr ⟨by simp,by simp⟩
  rw [←add_sum_erase _ _ hz]
  rfl

end Box
end WattSum
end

/-! ### Scale -/

/-! Keeping track of constants in the dual formulation. -/

noncomputable section
namespace WattSum
open Finset WattEnergy

abbrev Family := (B : ℕ → ℝ) → Box → Data B → Table → ℂ

def Box.normal (p : Box) (ε : ℝ) (w : Table) :=
  p.X^ε * Real.sqrt (p.mass w) * Real.sqrt p.N * Real.sqrt p.budget

lemma Box.normal_nn (p : Box) (ε : ℝ) (w : Table) : 0 ≤ p.normal ε w := by
  have := p.xp
  unfold normal
  positivity

def Valid (ε : ℝ) (P : Box → Prop) (F : Family) : Prop :=
  ∀ B : ℕ → ℝ, (∀ j, 0 < B j) → ∃ K : ℝ, 0 < K ∧
  ∀ p : Box, P p → ∀ a : Data B, ∀ w : Table, ‖F B p a w‖ ≤ K * p.normal ε w

def original : Family := fun _ p a w => p.form a w
def modes (η : ℝ) : Family := fun _ p a w => p.trunc η a w
def zeroMode : Family := fun _ p a w => p.dual a w 0
def remainder (η : ℝ) : Family := fun _ p a w => p.distant η a w

variable {ε η : ℝ} {P Q : Box → Prop} {F G : Family}

lemma Valid.weaken (h : Valid ε P F) (hp : ∀ p, Q p → P p) : Valid ε Q F := by
  intro B hb
  obtain ⟨K,hK,h⟩ := h B hb
  exact ⟨K,hK,fun p hq => h p (hp p hq)⟩

lemma Valid.congr (h : Valid ε P F)
    (he : ∀ B p, P p → ∀ a w, F B p a w = G B p a w) : Valid ε P G := by
  intro B hb
  obtain ⟨K,hK,h⟩ := h B hb
  exact ⟨K,hK,fun p hp a w => by rw [←he B p hp]; exact h p hp a w⟩

lemma Valid.add (h : Valid ε P F) (g : Valid ε P G) : Valid ε P (F + G) := by
  intro B hb
  obtain ⟨K,hK,h⟩ := h B hb
  obtain ⟨L,hL,g⟩ := g B hb
  refine ⟨K+L,add_pos hK hL,fun p hp a w => ?_⟩
  rw [add_mul]
  exact (norm_add_le ..).trans (add_le_add (h p hp a w) (g p hp a w))

lemma Valid.sub (h : Valid ε P F) (g : Valid ε P G) : Valid ε P (F - G) := by
  intro B hb
  obtain ⟨K,hK,h⟩ := h B hb
  obtain ⟨L,hL,g⟩ := g B hb
  refine ⟨K+L,add_pos hK hL,fun p hp a w => ?_⟩
  rw [add_mul]
  exact (norm_sub_le ..).trans (add_le_add (h p hp a w) (g p hp a w))

lemma Valid.union (h : Valid ε P F) (g : Valid ε Q F) :
    Valid ε (fun p => P p ∨ Q p) F := by
  intro B hb
  obtain ⟨K,hK,h⟩ := h B hb
  obtain ⟨L,hL,g⟩ := g B hb
  refine ⟨max K L,lt_max_of_lt_left hK,fun p hp a w => ?_⟩
  rcases hp with hp|hp
  · exact (h p hp a w).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (p.normal_nn ..))
  · exact (g p hp a w).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (p.normal_nn ..))

lemma Valid.zero (hz : ∀ B p, P p → ∀ a w, F B p a w = 0) : Valid ε P F := by
  intro B _
  exact ⟨1,one_pos,fun p hp a w => by rw [hz B p hp,norm_zero,one_mul]; exact p.normal_nn ..⟩

lemma estimate_iff : Estimate P ↔ ∀ ε : ℝ, 0 < ε → Valid ε P original := by
  simp only [Estimate,Box.bound,Valid,original,Box.normal,mul_assoc]

variable {B : ℕ → ℝ} {T : ℝ}

namespace Box
variable (p : Box)

lemma oneBudget : 1 ≤ p.budget := by
  refine le_trans ?_ p.diag_le
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ p.hd) p.hN) p.hr

lemma low_normal (w : Table) (ε : ℝ) :
    p.X^ε * Real.sqrt (p.mass w) ≤ p.normal ε w := by
  have := p.xp
  have hn : 1 ≤ Real.sqrt p.N := by simpa using Real.sqrt_le_sqrt p.hN
  have hb : 1 ≤ Real.sqrt p.budget := by simpa using Real.sqrt_le_sqrt p.oneBudget
  exact (le_mul_of_one_le_right (by positivity) hn).trans (le_mul_of_one_le_right (by positivity) hb)

lemma pair_from_energy (a : Data B) (w : Table) (z : Coef) (hB : ∀ j, 0 < B j)
    (ht : Allowance (27*p.X) T)
    (hz : energy p.nLen p.R p.S z ≤ (loss B T)^2 * p.budget) :
    ‖p.pair a w z‖ ≤ cst B 1 * T^5 * Real.sqrt (p.mass w) *
      Real.sqrt p.N * Real.sqrt p.budget := by
  have hm := p.mass_nn w
  have hn := p.np
  have hbb := p.budget_pos
  have h₁ := cst_pos hB (show (0:ℝ) < 1 from one_pos)
  have h₂ := ht.pos
  have hs : ‖p.pair a w z‖^2 ≤
      3*p.N * (p.mass w * (T*(B 0)^2)^2) * ((loss B T)^2 * p.budget) :=
    (scalar_le ..).trans (mul_le_mul (p.coeff_sq a w ht) hz
      (energy_nn ..) ((energy_nn ..).trans (p.coeff_sq a w ht)))
  refine le_of_sq_le_sq (hs.trans_eq ?_) (by positivity)
  unfold loss cst
  simp only [mul_pow,Real.sq_sqrt hm,Real.sq_sqrt hn.le,Real.sq_sqrt hbb.le,
    Real.sq_sqrt (show 0 ≤ (3:ℝ)*1 by norm_num)]
  ring

end Box

theorem zero_valid (he : 0 < ε) : Valid ε P zeroMode := by
  intro B hb
  obtain ⟨H,hH,h⟩ := admissible he
  have hc := Box.cst_pos hb (show (0:ℝ) < 1 from one_pos)
  refine ⟨Box.cst B 1 * H,mul_pos hc hH,fun p _ a w => ?_⟩
  obtain ⟨T,ht,hT⟩ := h p
  have hz := (p.zero_energy a hb ht).trans (mul_le_mul_of_nonneg_left p.diag_le (sq_nonneg _))
  refine (p.pair_from_energy a w _ hb ht hz).trans ?_
  unfold Box.normal
  rw [←mul_assoc,←mul_assoc,←mul_assoc,mul_assoc (Box.cst B 1) H]
  gcongr

theorem remainder_valid (he : 0 < ε) (hη : 0 < η) :
    Valid ε P (remainder η) := by
  intro B hb
  obtain ⟨H,hH,h⟩ := admissible he
  let L := tailLoss B η
  have hl : 0 < L := tailLoss_pos hb η
  have hz := zeta₂_nn
  refine ⟨L * H * (zeta₂+1),by positivity,fun p _ a w => ?_⟩
  obtain ⟨T,ht,hT⟩ := h p
  have hT' : T ≤ H*p.X^ε :=
    (le_self_pow₀ ht.one (by decide : (5:ℕ) ≠ 0)).trans hT
  refine (p.distant_le a w hb ht hη).trans ?_
  change L * T * _ * _ ≤ _
  calc
    _ ≤ L * (H*p.X^ε) * Real.sqrt (p.mass w) * (zeta₂+1) := by
      have := ht.pos
      have := p.xp
      gcongr
      linarith
    _ = L * H * (zeta₂+1) * (p.X^ε * Real.sqrt (p.mass w)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (p.low_normal ..) (by positivity)

end WattSum
end

/-! ### Finite -/

/-! A finite formulation solely in terms of nonzero Kloosterman frequencies. -/
noncomputable section
namespace WattSum
open Finset
variable {ε η : ℝ} {P : Box → Prop}

theorem valid_iff_finite (he : 0 < ε) (hη : 0 < η) :
    Valid ε P original ↔ Valid ε P (modes η) := by
  constructor
  · intro h
    refine ((h.sub (zero_valid he)).sub (remainder_valid he hη)).congr ?_
    intro B p _ a w
    change p.form a w - p.dual a w 0 - p.distant η a w = p.trunc η a w
    rw [p.split_trunc η]
    ring
  · intro h
    refine (((zero_valid he).add h).add (remainder_valid he hη)).congr ?_
    exact fun _ p _ a w => (p.split_trunc η a w).symm

def Box.core (η : ℝ) (p : Box) := p.Tight ∧ 1 ≤ p.window η

theorem empty_valid (ε η : ℝ) :
    Valid ε (fun p => p.window η < 1) (modes η) := by
  apply Valid.zero
  intro B p hp a w
  have hz : p.top η = 0 := Nat.eq_zero_of_le_zero
    (Nat.lt_one_iff.mp ((Nat.floor_lt (p.window_pos η).le).mpr (by simpa using hp))).le
  simp [modes,Box.trunc,Box.inFreq,hz]

theorem no_high_D (hη : 0 < η) :
    Estimate (fun p => p.window η < 1) := by
  rw [estimate_iff]
  exact fun ε he => (valid_iff_finite he hη).mpr (empty_valid ε η)

theorem core_iff (he : 0 < ε) (hη : 0 < η) :
    Valid ε Box.Tight original ↔ Valid ε (Box.core η) (modes η) := by
  rw [valid_iff_finite he hη]
  exact ⟨fun h => h.weaken fun _ hp => hp.1,
    fun h => (h.union (empty_valid ε η)).weaken fun p hp =>
      (le_or_gt 1 (p.window η)).imp_left (fun hw => ⟨hp,hw⟩)⟩

def FiniteTarget : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ Valid ε (Box.core η) (modes η)

theorem finite_iff : Issued ↔ FiniteTarget := by
  rw [tight_iff,estimate_iff]
  constructor
  · exact fun h ε he => ⟨1,one_pos,(core_iff he one_pos).mp (h ε he)⟩
  · intro h ε he
    obtain ⟨η,hη,hh⟩ := h ε he
    exact (core_iff he hη).mpr hh

theorem fixed_cutoff_iff (hη : 0 < η) :
    Issued ↔ ∀ ε : ℝ, 0 < ε → Valid ε (Box.core η) (modes η) := by
  rw [tight_iff,estimate_iff]
  exact forall_congr' fun _ => forall_congr' fun he => core_iff he hη

end WattSum
end

/-! ### Level -/

/-! Reassembling both signs at one level. -/

noncomputable section
namespace WattSum
open Finset WattSpec WattEnergy

variable {η θ T R : ℝ} {B : ℕ → ℝ}

def BlockBound (B : ℕ → ℝ) (η θ K : ℝ) : Prop :=
  ∀ {p : Box} {r s M L : ℕ}, p.Dyad η r s M L → r.Coprime s →
    ∀ {S U : Finset ℕ}, Slot S M → Slot U L → S ⊆ small (p.window η) → U ⊆ small p.nLen →
      ∀ {T : ℝ}, Allowance (27*p.X) T → ∀ (a : Data B) {σ : ℤ}, |σ| = 1 →
      ‖p.block a σ r s S U (p.gamma a)‖ ≤
        K * T^2 * (p.X^η)^14 * Real.sqrt p.N * Real.sqrt (p.expense θ) / Real.sqrt p.Q

lemma blocks (hB : ∀ i, 0 < B i) (hR : 0 < R) (h : TraceBound η θ R)
    (hθ : 0 ≤ θ) (hθ' : 2*θ ≤ 1) : ∃ K : ℝ, 0 < K ∧ BlockBound B η θ K := by
  obtain ⟨H,hH,ht⟩ := linear_test
  obtain ⟨A,hA,hg⟩ := twist_envelope
  obtain ⟨K,hK,hf⟩ := Data.zLog_envelope hB
  have h₀ := hB 0
  have h₁ := Box.Dyad.factor_pos
  let J := H * R * (B 0)^2 * Box.Dyad.factor * tax (A*46^6) * tax K * 2
  refine ⟨J,by unfold J tax; positivity,?_⟩
  intro p r s M L hp hrs S U hS hU hs hu T hT a σ hσ
  have hw (m : ℕ) (hm : m ∈ S) : (m:ℝ) ≤ p.window η :=
    (Nat.cast_le.mpr (mem_Icc.mp (hs hm)).2).trans (Nat.floor_le (p.window_pos _).le)
  have h₂ := hT.pos
  have h₃ := hp.Z_pos
  have h₄ := p.dp
  have h₅ := p.Q_pos
  have h₆ := profile_nn η θ (WattSpec.scale r s p.C M L) (r*s) M L
  have h₇ : 0 < tax K := by unfold tax; positivity
  have h₈ : tax (A*(1+45*p.X^η)^6) ≤ tax (A*46^6) * (p.X^η)^6 := by
    have hx : 1+45*p.X^η ≤ 46*p.X^η := by linarith only [hp.Z_one]
    refine le_trans (b:=tax (A*(46*p.X^η)^6)) ?_ ?_
    · unfold tax
      gcongr
    · exact le_of_eq (by unfold tax; ring)
  rw [le_div_iff₀ (by positivity)]
  have hb := p.slot_bound a hR h hH ht hK (hf a) hA hg hp.rp hp.col hrs hσ hS hU hw
    (by positivity : 0 ≤ T*(B 0)^2) (fun n hn => p.gamma_bound a hT n (hu hn))
  have ht' := tax_nn (by positivity : 0 ≤ A*(1+45*p.X^η)^6)
  have ht'' := tax_nn (by positivity : 0 ≤ A*46^6)
  refine (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)).trans ?_
  let P := profile η θ (WattSpec.scale r s p.C M L) (r*s) M L
  calc
    _ = (H*R*(T*(B 0)^2)*tax K*2) *
        ((p.D*Real.sqrt r*Real.sqrt p.Q*P) * tax (A*(1+45*p.X^η)^6)) := by unfold P; ring
    _ ≤ (H*R*(T*(B 0)^2)*tax K*2) *
        ((Box.Dyad.factor*T*(p.X^η)^8*Real.sqrt p.N*Real.sqrt (p.expense θ)) *
        (tax (A*46^6) * (p.X^η)^6)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hp.profile_le hT hθ hθ') h₈ ht' (by positivity))
        (by positivity)
    _ = _ := by unfold J; ring

namespace Box
variable {p : Box} {r s : ℕ} {σ : ℤ}
def half (p : Box) (η : ℝ) (a : Data B) (σ : ℤ) (r s : ℕ) :=
  p.block a σ r s (small (p.window η)) (small p.nLen) (p.gamma a)

lemma half_bound (hp : p.core η) (hη : 0 < η) (hη' : η ≤ 1)
    (hr : r ∈ band p.R) (hs : s ∈ band p.S) (hrs : r.Coprime s)
    (ht : Allowance (27*p.X) T) {K : ℝ} (hk : 0 < K) (h : BlockBound B η θ K)
    (a : Data B) (hσ : |σ| = 1) :
    ‖p.half η a σ r s‖ ≤
      256*K*T^4*(p.X^η)^14*Real.sqrt p.N*Real.sqrt (p.expense θ) / Real.sqrt p.Q := by
  have hx := p.xp
  have hz := ht.pos
  have hw : p.window η ≤ 6*p.X^2 := by
    rw [window,sq,←mul_assoc 6]
    exact mul_le_mul (mul_le_mul_of_nonneg_left p.H_le_X (by norm_num))
      (Real.rpow_le_self_of_one_le p.hX hη') (by positivity) (by positivity)
  have hn : 1 ≤ p.nLen := by rw [nLen_eq]; linarith [p.hN]
  have hn' : p.nLen ≤ 6*p.X^2 := by
    rw [nLen_eq]
    exact mul_le_mul (by norm_num) (p.N_le_X.trans (le_self_pow₀ p.hX (by decide)))
      p.np.le (by norm_num)
  let f := fun (m n : ℕ) => p.gamma a n * p.column a (σ*m) n r s
  let K' := K*T^2*(p.X^η)^14*Real.sqrt p.N*Real.sqrt (p.expense θ) / Real.sqrt p.Q
  have hb {M L : ℕ} {S U : Finset ℕ} (hS : Slot S M) (hU : Slot U L)
      (hm : (M:ℝ) ≤ p.window η) (hl : (L:ℝ) ≤ p.nLen) (hi : S ⊆ small (p.window η))
      (hj : U ⊆ small p.nLen) : ‖∑ m ∈ S, ∑ n ∈ U, f m n‖ ≤ K' :=
    h ⟨hη,hη',hp.1.1.small_turn,hr,hs,hS.one,hm,hU.one,hl.trans_eq p.nLen_eq⟩ hrs hS hU hi hj ht a hσ
  refine (dyadic₂ ht hp.2 hw hn hn' f (by unfold K'; positivity : 0 ≤ K') hb).trans_eq ?_
  unfold K'
  ring

end Box
end WattSum
end

/-! ### Levels -/

/-! Cauchy in the level parameters and recombination of the two signs. -/

noncomputable section
namespace WattSum.Box
open Finset WattEnergy
open scoped Classical

variable {η θ T K : ℝ} {B : ℕ → ℝ} {σ : ℤ}
variable (p : Box)

def levels := (band p.R ×ˢ band p.S).filter (fun x => x.1.Coprime x.2)

lemma levels_sum (f : ℕ → ℕ → ℂ) :
    ∑ x ∈ p.levels, f x.1 x.2 =
    ∑ r ∈ band p.R, ∑ s ∈ band p.S, if r.Coprime s then f r s else 0 := by
  rw [levels,sum_filter,sum_product]

lemma levels_mass (w : Table) : ∑ x ∈ p.levels, ‖w x.1 x.2‖^2 = p.mass w := by
  rw [levels,sum_filter,sum_product,mass,p.rows_band]
  exact sum_congr rfl fun r _ => by rw [p.cols_band,sum_filter]

lemma levels_card : (p.levels.card:ℝ) ≤ 4*p.Q := by
  have h₁ := p.rp
  have h₂ := p.sp
  have h := Nat.cast_le (α:=ℝ) |>.mpr
    (show p.levels.card ≤ (band p.R ×ˢ band p.S).card from card_le_card (filter_subset _ _))
  rw [card_product,Nat.cast_mul] at h
  refine h.trans ((mul_le_mul (range_card (by positivity) (band_sub p.R))
    (range_card (by positivity) (band_sub p.S)) (by positivity) (by positivity)).trans_eq ?_)
  unfold Q
  ring

lemma levels_bound (w z : Table) (hk : 0 ≤ K) (h : ∀ r ∈ band p.R, ∀ s ∈ band p.S,
    r.Coprime s → ‖z r s‖ ≤ K / Real.sqrt p.Q) :
    ‖∑ x ∈ p.levels, w x.1 x.2 * z x.1 x.2‖ ≤ 2*K*Real.sqrt (p.mass w) := by
  have hq := p.Q_pos
  have hm := p.mass_nn w
  have hz : ∑ x ∈ p.levels, ‖z x.1 x.2‖^2 ≤ 4*K^2 := by
    calc
      _ ≤ ∑ _x ∈ p.levels, (K / Real.sqrt p.Q)^2 := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨hx',hc⟩ := mem_filter.mp hx
        obtain ⟨hr,hs⟩ := mem_product.mp hx'
        exact pow_le_pow_left₀ (norm_nonneg _) (h _ hr _ hs hc) _
      _ ≤ 4*p.Q * (K / Real.sqrt p.Q)^2 := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right p.levels_card (sq_nonneg _)
      _ = _ := by rw [div_pow,Real.sq_sqrt hq.le]; field_simp
  apply le_of_sq_le_sq _ (by positivity)
  refine (norm_sq_le p.levels (fun x => w x.1 x.2) (fun x => z x.1 x.2)).trans ?_
  rw [p.levels_mass,mul_pow,Real.sq_sqrt hm]
  exact (mul_le_mul_of_nonneg_left hz hm).trans_eq (by ring)

def portion (η : ℝ) (a : Data B) (w : Table) (σ : ℤ) :=
  ∑ x ∈ p.levels, w x.1 x.2 * p.half η a σ x.1 x.2

lemma portion_eq (η : ℝ) (a : Data B) (w : Table) (σ : ℤ) :
    p.portion η a w σ = ∑ m ∈ small (p.window η), p.dual a w (σ*m) := by
  let F := fun (x : ℕ × ℕ) (m n : ℕ) =>
    w x.1 x.2 * (p.gamma a n * p.column a (σ*m) n x.1 x.2)
  have h (m n : ℕ) : ∑ x ∈ p.levels, F x m n =
      ∑ r ∈ band p.R, ∑ s ∈ band p.S, p.coeff a w n r s * p.column a (σ*m) n r s := by
    rw [levels,sum_filter,sum_product]
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    by_cases hc : r.Coprime s
    · simp only [F,coeff,ite_eq_left hc,mul_assoc]
    · simp only [F,coeff,ite_eq_right hc,zero_mul]
  calc
    _ = ∑ x ∈ p.levels, ∑ m ∈ small (p.window η), ∑ n ∈ small p.nLen, F x m n := by
      simp only [portion,half,block,F,mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun n _ => h m n

lemma trunc_eq (η : ℝ) (a : Data B) (w : Table) :
    p.trunc η a w = p.portion η a w 1 + p.portion η a w (-1) := by
  rw [p.portion_eq,p.portion_eq]
  exact signs (p.top η) (p.dual a w)

variable {p}
lemma trunc_bound (hp : p.core η) (hη : 0 < η) (hη' : η ≤ 1)
    (ht : Allowance (27*p.X) T) (hk : 0 < K) (h : BlockBound B η θ K)
    (a : Data B) (w : Table) :
    ‖p.trunc η a w‖ ≤ 1024*K*T^4*(p.X^η)^14 * Real.sqrt (p.mass w) *
      Real.sqrt p.N * Real.sqrt (p.expense θ) := by
  have h' (σ : ℤ) (hσ : |σ| = 1) : ‖p.portion η a w σ‖ ≤
      2*(256*K*T^4*(p.X^η)^14*Real.sqrt p.N*Real.sqrt (p.expense θ))*Real.sqrt (p.mass w) :=
    p.levels_bound w (p.half η a σ) (by have := p.xp; positivity)
      (fun _ hr _ hs hrs => half_bound hp hη hη' hr hs hrs ht hk h a hσ)
  rw [p.trunc_eq]
  refine (norm_add_le ..).trans ((add_le_add (h' 1 (by norm_num)) (h' (-1) (by norm_num))).trans_eq ?_)
  ring

end WattSum.Box
end

/-! ### ProductLevels -/

/-! The exceptional cost summed with the multiplicity of each product rs. -/

noncomputable section
namespace WattSum.Box
open Finset WattEnergy
open WattMean (bottom bottom_one debit debit_nn levelC)
open scoped Classical

def level (x : ℕ × ℕ) := x.1*x.2
variable {p : Box} {x : ℕ × ℕ} {r s q M L : ℕ} {T η C K : ℝ}

lemma level_range (hr : r ∈ band p.R) (hs : s ∈ band p.S) :
    bottom p.Q ≤ (↑(r*s:ℕ):ℝ) ∧ (↑(r*s:ℕ):ℝ) ≤ 4*p.Q := by
  have hr' : 0 < r := (mem_Icc.mp (band_sub _ hr)).1
  have hs' : 0 < s := (mem_Icc.mp (band_sub _ hs)).1
  have := p.rp
  have := p.sp
  obtain ⟨hl,hu⟩ := band_range p.rp hr
  obtain ⟨hl',hu'⟩ := band_range p.sp hs
  refine ⟨max_le ?_ ?_,?_⟩
  · exact_mod_cast (show 1 ≤ r*s from Nat.mul_pos hr' hs')
  · rw [Nat.cast_mul]
    exact (le_of_eq (show p.Q/9 = (p.R/3)*(p.S/3) by unfold Q; ring)).trans
      (mul_le_mul hl.le hl'.le (by positivity) (by positivity))
  · rw [Nat.cast_mul]
    exact (mul_le_mul hu hu' (by positivity) (by positivity)).trans_eq (by unfold Q; ring)

lemma level_image (hx : q ∈ p.levels.image level) :
    bottom p.Q ≤ (q:ℝ) ∧ (q:ℝ) ≤ 4*p.Q := by
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp hx').1
  exact level_range hr hs

lemma fiber_size (p : Box) (hq : 0 < q) :
    (p.levels.filter (fun x => level x = q)).card ≤ q.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro x hx
    have hx' := (mem_filter.mp hx).2
    exact Nat.mem_divisors.mpr ⟨⟨x.2,hx'.symm⟩,hq.ne'⟩
  intro x hx y hy he
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  have hp : 0 < x.1 := (mem_Icc.mp (band_sub _
    (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1)).1
  apply Prod.ext he
  exact Nat.eq_of_mul_eq_mul_left hp (hx'.trans (by rw [he]; exact hy'.symm))

lemma sum_levels (ht : Allowance (27*p.X) T) (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q) :
    ∑ x ∈ p.levels, f (level x) ≤ T * ∑ q ∈ p.levels.image level, f q := by
  rw [←sum_fiberwise_of_maps_to' (s:=p.levels) (t:=p.levels.image level) (g:=level)
    (fun _ hx => mem_image_of_mem level hx),mul_sum]
  refine sum_le_sum fun q hq => ?_
  rw [sum_const,nsmul_eq_mul]
  obtain ⟨h₁,h₂⟩ := level_image hq
  have hp : 1 ≤ q := by exact_mod_cast (bottom_one p.Q).trans h₁
  refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (p.fiber_size hp)).trans
    (ht.divisors q hp ?_)) (hf q)
  linarith [p.Q_le_X,p.xp]

lemma window_le_X (p : Box) (he : η ≤ 1) : p.window η ≤ 6*p.X^2 := by
  have h := Real.rpow_le_rpow_of_exponent_le p.hX he
  rw [Real.rpow_one] at h
  rw [window,sq,←mul_assoc]
  have := p.H_pos
  have := p.H_le_X
  have := p.xp
  gcongr

lemma sum_level_debit (hc : 0 < C) (h : WattMean.Standard η C) (he : 0 < η)
    (he' : η ≤ 1) (ht : Allowance (27*p.X) T)
    (hm : 0 < M) (hl : L ≤ M) (hmu : (M:ℝ) ≤ p.window η) :
    ∑ x ∈ p.levels, debit hm p.Q L (level x) ≤ 64*levelC C * T * (p.X^η)^2 * p.Q := by
  have hx := p.xp
  have hw : 64*p.Q ≤ 64*p.X^2 := by
    gcongr
    exact p.Q_le_X.trans (le_self_pow₀ p.hX (by decide : (2:ℕ) ≠ 0))
  have hw' : (M:ℝ) ≤ 64*p.X^2 := (hmu.trans (p.window_le_X he')).trans (by gcongr; norm_num)
  have hb := WattMean.sum_debit hc h he.le hm hl p.Q_one hw hw'
    (p.levels.image level) (fun _ hq => level_image hq)
  have ht' := ht.pos
  have hc' := WattMean.levelC_pos hc
  have hq := p.Q_pos
  refine (sum_levels ht _ (debit_nn hm p.Q_pos L)).trans ((mul_le_mul_of_nonneg_left hb ht'.le).trans ?_)
  rw [Real.mul_rpow (by norm_num) (sq_nonneg _),←Real.rpow_natCast_mul hx.le,
    mul_comm (↑(2:ℕ):ℝ) η,Real.rpow_mul_natCast hx.le]
  exact (show T * (levelC C * (64^η * (p.X^η)^2) * p.Q) ≤
    T * (levelC C * (64 * (p.X^η)^2) * p.Q) by
      gcongr
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 64) he').trans_eq
        (Real.rpow_one _)).trans_eq (by ring)

end WattSum.Box
end
