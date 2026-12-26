import Conjectures.Erdos.P388.Part009
import Conjectures.Erdos.P388.Part075
import Conjectures.Erdos.P388.Part080
import Conjectures.Erdos.P388.Part093
import Conjectures.Erdos.P388.Part098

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

-- Runs.FinalRadix
section FileFinalRadix
section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

def digitsFor (ω H : ℝ) := ⌈H/ω⌉₊ + 2

def radix (ω M : ℝ) := ⌈exp (ω*M)⌉₊

def lengths {L J : ℕ} (ω wy d τ R : ℝ) : Entry L J → ℕ
  | .Y => digitsFor ω wy
  | .D => digitsFor ω d
  | .rem _ => digitsFor ω τ
  | _ => digitsFor ω R

def leadingScale (z : ℕ) := (z+1)*z+1

def firstCount (g : ℝ) (N z : ℕ) :=
  ⌈2 * (↑(N+1+z*z+z) : ℝ) / g⌉₊

def secondCount (g : ℝ) (z : ℕ) :=
  ⌈4 * (z : ℝ) / g⌉₊

def entryAllowance (L J l b : ℕ) : ℝ :=
  100 + 2*l + 2*b + L*(1+log ↑(L+2)) + 2*J

variable {g ω M H wy d τ R : ℝ} {k L J N z l b : ℕ}

theorem digitsFor_pos (ω H : ℝ) : 0 < digitsFor ω H := by unfold digitsFor; omega

theorem lengths_pos (e : Entry L J) : 0 < lengths ω wy d τ R e := by
  cases e <;> exact digitsFor_pos ..

theorem digitsFor_lower (hω : 0 < ω) (H : ℝ) :
    H + 2*ω ≤ digitsFor ω H * ω := by
  have h := (div_le_iff₀ hω).mp (Nat.le_ceil (H/ω))
  rw [digitsFor,Nat.cast_add,Nat.cast_ofNat,add_mul]
  exact add_le_add h le_rfl

theorem digitsFor_upper (hω : 0 < ω) (hH : 0 ≤ H) :
    digitsFor ω H * ω ≤ H + 3*ω := by
  have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hH hω.le)) hω
  rw [add_mul,div_mul_cancel₀ _ hω.ne'] at h
  rw [digitsFor,Nat.cast_add,Nat.cast_ofNat]
  linarith

theorem digitsFor_mono (hω : 0 < ω) : Monotone (digitsFor ω) := by
  intro x y hxy
  exact Nat.add_le_add_right (Nat.ceil_mono (div_le_div_of_nonneg_right hxy hω.le)) _

theorem radix_pos (ω M : ℝ) : 0 < radix ω M := Nat.ceil_pos.mpr (exp_pos _)

theorem radix_lower (ω M : ℝ) : ω*M ≤ log ↑(radix ω M) :=
  (le_log_iff_exp_le (Nat.cast_pos.mpr (radix_pos ω M))).mpr (Nat.le_ceil _)

theorem radix_upper (h : log 2 ≤ ω*M) : log ↑(radix ω M) ≤ 2*ω*M := by
  have h₁ := Nat.ceil_lt_add_one (exp_pos (ω*M)).le
  have h₂ : 1 ≤ exp (ω*M) :=
    one_le_exp (le_trans (log_nonneg (by norm_num : (1:ℝ) ≤ 2)) h)
  have h₃ : ↑(radix ω M) ≤ 2 * exp (ω*M) := by
    unfold radix
    linarith only [h₁,h₂]
  have h₄ := log_le_log (Nat.cast_pos.mpr (radix_pos _ _)) h₃
  rw [log_mul (by positivity) (by positivity), log_exp] at h₄
  linarith

theorem within_digits {θ n : ℕ} (hM : 0 < M) (hω : 0 < ω) (hθ : 0 < θ)
    (hlo : ω*M ≤ log θ) (hn : log n ≤ (H+ω)*M) : n < θ ^ digitsFor ω H := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact pow_pos hθ _
  have hv : log n < log ↑(θ ^ digitsFor ω H) := by
    rw [log_nat_pow]
    linarith only [hn,mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (digitsFor ω H)),
      mul_le_mul_of_nonneg_right (digitsFor_lower hω H) hM.le,mul_pos hω hM]
  exact lt_of_not_ge fun hle => hv.not_ge (log_mono_nat hle)

theorem allowance_100 (L J l b : ℕ) :
    100 + 2*l + 2*b + 2*J ≤ entryAllowance L J l b := by
  unfold entryAllowance
  linarith only [mul_nonneg (Nat.cast_nonneg L) (add_nonneg zero_le_one (log_nat_nonneg (L+2)))]

theorem allowance_big (L J l b : ℕ) : 100 ≤ entryAllowance L J l b := by
  linarith only [allowance_100 L J l b,Nat.cast_nonneg (α:=ℝ) l,Nat.cast_nonneg (α:=ℝ) b,
    Nat.cast_nonneg (α:=ℝ) J]

theorem first_coverage (hg : 0 < g) (hk : 2 ≤ g * k) (N z : ℕ) :
    N*k+k+z*(k*z)+k*z < (firstCount g N z+1)*⌊g*k⌋₊ := by
  let m := N+1+z*z+z
  have h₁ : 2*(m : ℝ)/g ≤ firstCount g N z := Nat.le_ceil _
  have h₂ : 2*(m : ℝ) < (firstCount g N z+1)*g :=
    (div_lt_iff₀ hg).mp (lt_of_le_of_lt h₁ (lt_add_one _))
  have h₃ : g*k ≤ 2 * ↑⌊g*k⌋₊ := by linarith only [Nat.lt_floor_add_one (g*k),hk]
  have h₄ : 0 < k := by
    by_contra! hk'
    rw [show k = 0 by omega, Nat.cast_zero, mul_zero] at hk
    norm_num at hk
  have h₅ := mul_lt_mul_of_pos_right h₂ (Nat.cast_pos.mpr h₄ : (0:ℝ) < k)
  have h₆ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (firstCount g N z : ℝ)+1 by positivity)
  rw [show N*k+k+z*(k*z)+k*z = m*k by unfold m; ring]
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add (firstCount g N z),Nat.cast_one]
  linarith only [h₅,h₆]

theorem second_coverage (hg : 0 < g) (hω : 0 < ω)
    (hsmall : 2*ω ≤ g) {ny : ℕ} (hy : ny*ω ≤ 1) (z : ℕ) :
    (z+z)*(ny-1) < (secondCount g z+1)*⌊g/ω⌋₊ := by
  have h₁ : 4*(z : ℝ)/g ≤ secondCount g z := Nat.le_ceil _
  have h₂ : 4*(z : ℝ) < (secondCount g z+1)*g :=
    (div_lt_iff₀ hg).mp (lt_of_le_of_lt h₁ (lt_add_one _))
  have h₃ : g ≤ 2 * ↑⌊g/ω⌋₊ * ω := by
    have h := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (g/ω)) hω
    rw [div_mul_cancel₀ _ hω.ne'] at h
    linarith only [h,hsmall]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (secondCount g z : ℝ)+1 by positivity)
  have h₅ := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg z)
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le ny 1)) ?_
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  exact lt_of_mul_lt_mul_right (by linarith only [h₂,h₄,h₅]) hω.le

theorem leading_eq (z k : ℕ) : (z+1)*(k*z)+k = leadingScale z * k := by
  unfold leadingScale
  ring

end Consecutive.Final.Fixed
end
end
end FileFinalRadix

-- Runs.FinalRegime
section FileFinalRegime
section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

def xWeight (p : Params) (M : ℝ) := (log p.x - log p.k)/M
def yWeight (p : Params) (M : ℝ) := log p.y/M
def dWeight (p : Params) (M : ℝ) := log p.D/M
def lead (p : Params) (M : ℝ) := p.n*xWeight p M + p.m*yWeight p M
def gain (p : Params) (M : ℝ) := p.b*dWeight p M
def residual (p : Params) (M ω : ℝ) := lead p M + 3*ω

structure Regime (p : Params) (N : ℕ) (ω g M : ℝ) : Prop where
  adm : Admissible p
  kpos : 0 < p.k
  ylarge : p.l ≤ p.y
  lpos : 0 < p.l
  logx : 1 ≤ log p.x
  mass : M = p.k * log p.x
  gpos : 0 < g
  gsmall : g ≤ 1/64
  ωpos : 0 < ω
  small : 2*ω ≤ g
  first : 2 ≤ g*p.k
  xwidth : p.Bx = ⌊g*p.k⌋₊
  twidth : p.Bθ = ⌊g/ω⌋₊
  positive : 0 < N
  degree : p.n = N*p.k
  radixLower : ω*M ≤ log p.θ
  radixUpper : log p.θ ≤ 2*ω*M
  clearing : log p.B₀ ≤ ω*M/4
  targetError : p.n*(log ↑(2*N+1)+1) ≤ ω*M/2
  coreError : p.n*(log N+14) ≤ g*M/2
  xsmall : xWeight p M ≤ ω
  xlower : 32*g ≤ p.k*xWeight p M
  ylower : 32*g ≤ yWeight p M
  yupper : yWeight p M + 3*ω ≤ 0.35
  dlower : 0.6 ≤ dWeight p M
  dupper : dWeight p M ≤ 2

variable {p : Params} {N : ℕ} {ω g M : ℝ}

namespace Regime

variable (h : Regime p N ω g M)
include h

theorem m_ge : (p.k : ℝ) ≤ M :=
  h.mass.symm ▸ le_mul_of_one_le_right (Nat.cast_nonneg _) h.logx

theorem m_pos : 0 < M := (Nat.cast_pos.mpr h.kpos).trans_le h.m_ge

theorem wsmall : ω ≤ 1 := by linarith only [h.small,h.gsmall]

theorem xge : p.k ≤ p.x := by have := h.adm.large; omega

theorem x_nonneg : 0 ≤ xWeight p M :=
  div_nonneg (sub_nonneg.mpr (log_mono_nat h.xge)) h.m_pos.le

theorem y_nonneg : 0 ≤ yWeight p M := div_nonneg (log_nat_nonneg _) h.m_pos.le

theorem d_nonneg : 0 ≤ dWeight p M := by linarith only [h.dlower]

theorem lead_nonneg : 0 ≤ lead p M := add_nonneg (mul_nonneg (Nat.cast_nonneg _) h.x_nonneg)
    (mul_nonneg (Nat.cast_nonneg _) h.y_nonneg)

theorem x_mass : xWeight p M * M = log p.x - log p.k := div_mul_cancel₀ _ h.m_pos.ne'

theorem y_mass : yWeight p M * M = log p.y := div_mul_cancel₀ _ h.m_pos.ne'

theorem d_mass : dWeight p M * M = log p.D := div_mul_cancel₀ _ h.m_pos.ne'

theorem lead_mass : lead p M * M = p.n*(log p.x-log p.k) + p.m*log p.y := by
  unfold lead
  rw [add_mul, mul_assoc,h.x_mass,mul_assoc,h.y_mass]

theorem gain_mass : gain p M * M = log ↑(p.D^p.b) := by
  unfold gain
  rw [mul_assoc,h.d_mass,log_nat_pow]

theorem x_upper : p.k*xWeight p M ≤ 1 := by
  unfold xWeight
  rw [← mul_div_assoc,div_le_iff₀ h.m_pos,one_mul,h.mass]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (log_nat_nonneg _)) (Nat.cast_nonneg _)

theorem bx_le : p.Bx ≤ p.k := by
  rw [h.xwidth]
  apply Nat.cast_le (α:=ℝ) |>.mp
  have hg := h.gpos
  exact (Nat.floor_le (by positivity : 0 ≤ g*p.k)).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith only [h.gsmall]))

theorem bx_cost : p.Bx*xWeight p M ≤ g := by
  have hg := h.gpos
  rw [h.xwidth]
  have h₁ := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ g*p.k)) h.x_nonneg
  linarith only [h₁,mul_le_mul_of_nonneg_left h.x_upper hg.le]

theorem bt_cost : p.Bθ*ω ≤ g := by
  rw [h.twidth]
  have h₁ := Nat.floor_le (div_nonneg h.gpos.le h.ωpos.le)
  exact (le_div_iff₀ h.ωpos).mp h₁

theorem logB : log p.B₀ ≤ M := by
  linarith only [h.clearing,mul_le_mul_of_nonneg_right h.wsmall h.m_pos.le,h.m_pos]

theorem logD : log p.D ≤ 2*M := by
  rw [← h.d_mass]
  exact mul_le_mul_of_nonneg_right h.dupper h.m_pos.le

theorem logY : log p.y ≤ M := by
  rw [← h.y_mass]
  exact mul_le_of_le_one_left h.m_pos.le (by linarith only [h.yupper,h.ωpos])

theorem log_unit : log (centerUnit p.k) ≤ 70*M := by
  have hl := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α:=ℝ) (4*p.k+1))
  rw [Chebyshev.psi_eq_log_lcmUpto] at hl
  have hr := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4))
    (Nat.cast_nonneg (α:=ℝ) (4*p.k+1))
  have hh : (↑(4*p.k+1) : ℝ) ≤ 5*p.k := by
    exact_mod_cast (show 4*p.k+1 ≤ 5*p.k by have := h.kpos; omega)
  rw [centerUnit,log_nat_pow,Nat.cast_ofNat]
  linarith only [hl,hr,hh,h.m_ge]

end Regime

end Consecutive.Final.Fixed
end
end
end FileFinalRegime

-- Runs.FinalEntries
section FileFinalEntries
section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

variable {p : Params} {N T L J : ℕ} {ω g M : ℝ} {u : ℤ}

namespace Regime

variable (h : Regime p N ω g M)
include h

theorem log_numerator {v j : ℕ} (hv : v ≤ p.x+p.k) (hj : j ≤ T*p.k) :
    log (binom v j) ≤ T*(1+log ↑(T+2))*M := by
  have h₁ : v+j ≤ (T+2)*p.x := by
    have h₂ := Nat.mul_le_mul_left T h.xge
    rw [Nat.add_mul]
    have := h.xge
    omega
  have hlog := log_mono_nat h₁
  rw [log_nat_mul (by omega) (by have := h.adm.large; omega)] at hlog
  have h₃ : (j : ℝ) ≤ T*(p.k : ℝ) := by exact_mod_cast hj
  have h₅ := mul_le_mul_of_nonneg_left h.m_ge (mul_nonneg (Nat.cast_nonneg T)
    (log_nat_nonneg (T+2)))
  have h₇ := congrArg (fun r : ℝ => T*r) h.mass
  have h₉ : log (binom v j) ≤ j * log ↑(v+j) := by
    rw [log_binom]
    linarith only [log_P_le v j, log_nat_nonneg j.factorial]
  exact h₉.trans ((mul_le_mul h₃ hlog (log_nat_nonneg _) (by positivity)).trans
    (by linarith only [h₅,h₇]))

theorem log_R (hu : |u| ≤ (p.k : ℤ)) :
    log (p.centers u (.five (.aux false))) ≤ 100*M := by
  have hk : 4*p.k+1 ≤ 5*p.k := by have := h.kpos; omega
  have hv : p.X₀ u - (2*p.k+1) ≤ p.x+p.k :=
    (Nat.sub_le _ _).trans (h.adm.offset_bounds hu).1
  have hl := h.log_numerator hv hk
  have hlog : log ↑(5+2:ℕ) < 4 := by
    have h₁ := log_mono_nat (show 5+2 ≤ 2^3 by decide)
    rw [log_nat_pow, Nat.cast_ofNat,Nat.cast_ofNat] at h₁
    linarith only [h₁, log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hunit : 0 < centerUnit p.k := Nat.pow_pos (Nat.lcmUpto_pos (4*p.k+1)) (n:=2)
  change log ↑(centerUnit p.k * (p.B₀ * binom (p.X₀ u - (2*p.k+1)) (4*p.k+1)) / p.D) ≤ _
  refine (log_mono_nat (Nat.div_le_self _ _)).trans ?_
  rw [log_nat_mul hunit (Nat.mul_pos h.adm.clearing (binom_pos _ _)),
    log_nat_mul h.adm.clearing (binom_pos _ _)]
  norm_num only [Nat.cast_ofNat] at hl hlog
  linarith only [hl,h.log_unit,h.logB,h.m_pos,mul_le_mul_of_nonneg_right hlog.le h.m_pos.le]

theorem log_S (u : ℤ) :
    log (p.centers u (.five (.aux true))) ≤ (70+2*p.l)*M := by
  change log ↑(centerUnit p.k * P p.y p.l / p.D) ≤ _
  refine (log_mono_nat (Nat.div_le_self _ _)).trans ?_
  have hu : 0 < centerUnit p.k := Nat.pow_pos (Nat.lcmUpto_pos _) (n:=2)
  rw [log_nat_mul hu (P_pos _ _)]
  have h₁ := log_add_le_max p.y p.l h.lpos
  rw [max_eq_left (log_mono_nat h.ylarge)] at h₁
  have h₂ : log ↑(p.y + p.l) ≤ 2*M := by
    have hk : (1:ℝ) ≤ p.k := Nat.one_le_cast.mpr h.kpos
    linarith only [h₁, h.logY, h.m_ge, hk, log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith only [h.log_unit, log_P_le p.y p.l,
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg p.l)]

theorem log_quotient (hu : |u| ≤ (p.k : ℤ)) (i : Cell L J) :
    log (p.entries u (.quo i)) ≤ entryAllowance L J p.l p.b * M := by
  have hi : i.1.val*p.Bx ≤ L*p.k := Nat.mul_le_mul (Nat.le_of_lt_succ i.1.isLt) h.bx_le
  have hv : p.X₀ u - 1 ≤ p.x+p.k := (Nat.sub_le _ _).trans (h.adm.offset_bounds hu).1
  have hp : p.part u i ≤ p.B₀ * binom (p.X₀ u - 1) (i.1.val*p.Bx) := by
    unfold Params.part
    split_ifs
    · exact Nat.mul_pos h.adm.clearing (binom_pos _ _)
    · exact le_rfl
  have h₁ : p.entries u (.quo i) ≤ p.D^p.b *
      (p.B₀ * binom (p.X₀ u - 1) (i.1.val*p.Bx) * p.θ^(i.2.val*p.Bθ)) := by
    refine (Nat.div_le_self (p.dividend u i) _).trans ?_
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp)
  have h₂ : (i.2.val * p.Bθ : ℕ) * log p.θ ≤ 2*J*M := by
    have ht : p.Bθ * ω ≤ 1 := by linarith only [h.bt_cost,h.gsmall]
    have ht' := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg i.2.val)
    have hu' : (i.2.val : ℝ) ≤ J := Nat.cast_le.mpr (Nat.le_of_lt_succ i.2.isLt)
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left h.radixUpper (show 0 ≤ (i.2.val : ℝ)*p.Bθ by positivity),
      mul_le_mul_of_nonneg_right ht' h.m_pos.le,
      mul_le_mul_of_nonneg_right hu' h.m_pos.le]
  refine (log_mono_nat h₁).trans ?_
  have hB := Nat.mul_pos h.adm.clearing (binom_pos (p.X₀ u - 1) (i.1.val*p.Bx))
  have ht := Nat.pow_pos h.adm.radix (n:=i.2.val*p.Bθ)
  rw [log_nat_mul (Nat.pow_pos p.D_pos) (Nat.mul_pos hB ht),
    log_nat_mul hB ht,log_nat_mul h.adm.clearing (binom_pos _ _),log_nat_pow,log_nat_pow]
  unfold entryAllowance
  linarith only [h.log_numerator hv hi,h₂,mul_le_mul_of_nonneg_left h.logD (Nat.cast_nonneg p.b),
    h.logB,h.m_pos,mul_nonneg (Nat.cast_nonneg p.l) h.m_pos.le]

theorem log_remainder (hu : |u| ≤ (p.k : ℤ)) (i : Cell L J) :
    log (p.entries u (.rem i)) ≤ (lead p M+ω)*M := by
  have hX := (h.adm.offset_bounds hu).1
  have hn : p.k ≤ p.n := h.degree.symm ▸ Nat.le_mul_of_pos_left _ h.positive
  have hr := log_mono_nat (h.adm.rem_lt u i).le
  have ht : log (p.t₀ u) ≤ (lead p M+ω)*M := by
    have hs := log_binom_target_upper h.kpos h.xge hn h.degree.le
      (show p.X₀ u ≤ p.x+p.n by omega)
    rw [Params.t₀, Params.tx,log_nat_mul (Nat.mul_pos h.adm.clearing (binom_pos _ _))
      (Nat.pow_pos h.adm.y),log_nat_mul h.adm.clearing (binom_pos _ _),
      log_nat_pow,add_mul,h.lead_mass]
    linarith only [hs,h.clearing,h.targetError,mul_pos h.ωpos h.m_pos]
  exact hr.trans ht

theorem fits (hu : |u| ≤ (p.k : ℤ)) (e : Entry L J) :
    p.entries u e < p.θ ^ lengths ω (yWeight p M) (dWeight p M)
      (lead p M) (entryAllowance L J p.l p.b) e := by
  cases e with
  | Y =>
    apply within_digits h.m_pos h.ωpos h.adm.radix h.radixLower
    change log p.y ≤ _
    rw [add_mul,h.y_mass]
    exact le_add_of_nonneg_right (mul_nonneg h.ωpos.le h.m_pos.le)
  | D =>
    apply within_digits h.m_pos h.ωpos h.adm.radix h.radixLower
    change log p.D ≤ _
    rw [add_mul,h.d_mass]
    exact le_add_of_nonneg_right (mul_nonneg h.ωpos.le h.m_pos.le)
  | R =>
    apply within_digits h.m_pos h.ωpos h.adm.radix h.radixLower
    exact (h.log_R hu).trans (mul_le_mul_of_nonneg_right
      ((allowance_big _ _ _ _).trans (le_add_of_nonneg_right h.ωpos.le)) h.m_pos.le)
  | S =>
    apply within_digits h.m_pos h.ωpos h.adm.radix h.radixLower
    refine (h.log_S u).trans (mul_le_mul_of_nonneg_right ?_ h.m_pos.le)
    linarith only [allowance_100 L J p.l p.b,h.ωpos, Nat.cast_nonneg (α:=ℝ) p.b,
      Nat.cast_nonneg (α:=ℝ) J]
  | rem i =>
    exact within_digits h.m_pos h.ωpos h.adm.radix h.radixLower (h.log_remainder hu i)
  | quo i =>
    exact within_digits h.m_pos h.ωpos h.adm.radix h.radixLower
      ((h.log_quotient hu i).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right h.ωpos.le) h.m_pos.le))

end Regime

end Consecutive.Final.Fixed
end
end
end FileFinalEntries

-- Runs.FinalSetup
section FileFinalSetup
section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

def code (p : Params) (ω M : ℝ) (L J : ℕ) : Entry L J → ℕ :=
  lengths ω (yWeight p M) (dWeight p M) (lead p M) (entryAllowance L J p.l p.b)

def allowance (p : Params) (L J : ℕ) := entryAllowance L J p.l p.b + 3

variable {p : Params} {N L J m A C W : ℕ} {ω g M : ℝ}

namespace Regime

variable (h : Regime p N ω g M)
include h

theorem code_y (L J : ℕ) :
    code p ω M L J .Y * ω ≤ yWeight p M + 3*ω :=
  digitsFor_upper h.ωpos h.y_nonneg

theorem code_d (L J : ℕ) :
    code p ω M L J .D * ω ≤ dWeight p M + 3*ω :=
  digitsFor_upper h.ωpos h.d_nonneg

theorem code_r (i : Cell L J) :
    code p ω M L J (.rem i) * ω ≤ residual p M ω :=
  digitsFor_upper h.ωpos h.lead_nonneg

theorem allowance_code (L J : ℕ) :
    digitsFor ω (entryAllowance L J p.l p.b) * ω ≤ allowance p L J := by
  have hu := allowance_big L J p.l p.b
  refine (digitsFor_upper h.ωpos (le_trans (by norm_num : (0 : ℝ) ≤ 100) hu)).trans ?_
  unfold allowance
  linarith only [h.wsmall]

theorem code_q (i : Cell L J) :
    code p ω M L J (.quo i) * ω ≤ allowance p L J := h.allowance_code L J

theorem budget (L J : ℕ) (hp : FixedParameters p.l m A p.b C W p.m)
    (hω : 6*((denExp m W : ℝ)+p.b+p.m+1)*ω ≤ g) :
    FixedBudget A p.b p.k p.l p.n N p.m m W p.Bx p.Bθ
      (rawWeight (code p ω M L J) (xWeight p M) ω) (xWeight p M) ω (yWeight p M) ω
      (gain p M) g (residual p M ω) (allowance p L J) (allowance p L J) := by
  have hr : 100 ≤ allowance p L J := (allowance_big L J p.l p.b).trans
    (le_add_of_nonneg_right (by norm_num))
  refine ⟨hp.size,h.kpos,h.degree.symm ▸ Nat.le_mul_of_pos_left _ h.positive,h.degree.le,
    hp.cap,h.gpos,h.gsmall,hω,rfl,h.xsmall,le_rfl,le_rfl,h.xlower,h.x_upper,
    h.ylower,by linarith only [h.yupper,h.ωpos],h.code_y L J,
    (h.code_y L J).trans h.yupper,?_,?_,?_,le_rfl,h.bx_cost,h.bt_cost,
    rawWeight_nonneg _ h.x_nonneg h.ωpos.le,by linarith only [hr],?_,
    h.allowance_code L J,h.allowance_code L J,le_rfl⟩
  · change p.b * (code p ω M L J .D * ω) ≤ _
    unfold gain
    linarith only [mul_le_mul_of_nonneg_left (h.code_d L J) (Nat.cast_nonneg p.b)]
  · have he : 10 * (p.b : ℝ) = 9 * (A : ℝ) := by exact_mod_cast hp.exponent
    unfold gain
    linarith only [he,mul_le_mul_of_nonneg_left h.dlower (Nat.cast_nonneg p.b),
      Nat.cast_nonneg (α:=ℝ) A]
  · unfold gain
    linarith only [mul_le_mul_of_nonneg_left h.dupper (Nat.cast_nonneg p.b)]
  · change code p ω M L J .D * ω ≤ _
    linarith only [h.code_d L J,h.dupper,h.wsmall,hr]

theorem setup (hp : FixedParameters p.l m A p.b C W p.m)
    (hω : 6*((denExp m W : ℝ)+p.b+p.m+1)*ω ≤ g)
    (hk : 51 ≤ p.k) (hz : p.m ≤ p.k) (hN : N = leadingScale p.m) :
    let L := firstCount g N p.m
    let J := secondCount g p.m
    FixedSetup p m A C W N (code p ω M L J)
      (xWeight p M) (yWeight p M) ω (gain p M) g (residual p M ω)
      (allowance p L J) (allowance p L J) := by
  intro L J
  refine ⟨hp,h.adm,hk,hz,?_,?_,?_,fun _ => h.code_r _,fun _ => h.code_q _,h.budget L J hp hω⟩
  · rw [leading_eq,h.degree,hN]
  · rw [h.degree,h.xwidth]
    exact first_coverage h.gpos h.first N p.m
  · rw [h.twidth]
    apply second_coverage h.gpos h.ωpos h.small
    linarith only [h.code_y L J,h.yupper]

theorem targets (L J : ℕ) :
    ∃ T : ℤ → Slot (code p ω M L J) → ℤ, ∀ u, |u| ≤ (p.k : ℤ) → Target p u (T u) := by
  have hsel (u : ℤ) : ∃ z : Slot (code p ω M L J) → ℤ,
      |u| ≤ (p.k : ℤ) → Target p u z := by
    by_cases hu : |u| ≤ (p.k : ℤ)
    · obtain ⟨z,hz⟩ := exists_target (p:=p) (u:=u) (len:=code p ω M L J) h.adm.radix
        (h.fits hu)
      exact ⟨z,fun _ => hz⟩
    · exact ⟨fun _ => 0,fun hh => (hu hh).elim⟩
  choose T hT using hsel
  exact ⟨T,hT⟩

end Regime

end Consecutive.Final.Fixed
end
end
end FileFinalSetup

-- Runs.FinalCore
section FileFinalCore
section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

def radius (g : ℝ) (k : ℕ) := ⌊g*k/8⌋₊

def shared (p : Params) (g : ℝ) :=
  p.D ^ p.b * (binomCore p.x p.n (radius g p.k) * p.y ^ p.m)

variable {p : Params} {N : ℕ} {ω g M : ℝ} {u : ℤ}

theorem radius_upper (hg : 0 < g) (k : ℕ) :
    (radius g k : ℝ) ≤ g*k/8 := Nat.floor_le (by positivity)

theorem radius_lower {k : ℕ} (hg : 16 ≤ g*k) :
    g*k/16 ≤ (radius g k : ℝ) := by
  unfold radius
  linarith only [hg,Nat.lt_floor_add_one (g*k/8)]

namespace Regime

variable (h : Regime p N ω g M)
include h

theorem radius_small : 2*radius g p.k ≤ p.k := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [radius_upper h.gpos p.k,
    mul_le_mul_of_nonneg_right h.gsmall (Nat.cast_nonneg p.k),Nat.cast_nonneg (α:=ℝ) p.k]

theorem radius_loss :
    2*radius g p.k*(log p.x-log p.k) ≤ g*M/4 := by
  have h₁ := mul_le_mul_of_nonneg_right (radius_upper h.gpos p.k)
    (sub_nonneg.mpr (log_mono_nat h.xge))
  rw [h.mass]
  linarith only [h₁,mul_nonneg (mul_nonneg h.gpos.le (Nat.cast_nonneg p.k))
    (log_nat_nonneg p.k)]

omit h in
theorem x_offset (hu : |u| ≤ (radius g p.k : ℤ)) :
    p.X₀ u ≤ p.x + radius g p.k ∧ p.x ≤ p.X₀ u + radius g p.k := by
  rw [abs_le] at hu
  unfold Params.X₀
  omega

theorem shared_pos : 0 < shared p g :=
  Nat.mul_pos (Nat.pow_pos p.D_pos) (Nat.mul_pos (binomCore_pos ..) (Nat.pow_pos h.adm.y))

theorem divisor (hu : |u| ≤ (radius g p.k : ℤ)) :
    shared p g ∣ p.D^p.b * p.t₀ u ∧
    log (p.t₀ u) ≤ (lead p M+ω)*M ∧
    (fixedΓ p (xWeight p M) (yWeight p M) (gain p M)-g)*M ≤ log (shared p g) := by
  have hn : p.k ≤ p.n := h.degree.symm ▸ Nat.le_mul_of_pos_left _ h.positive
  obtain ⟨h₁,h₂⟩ := x_offset hu
  obtain ⟨hd,_,_,ht,hc⟩ := normalized_target_and_core h.positive
    (Nat.pow_pos p.D_pos (n:=p.b)) h.adm.clearing h.adm.y h.kpos h.xge hn h.degree.le
    (h.radius_small.trans hn) h₁ h₂ (m:=p.m)
  refine ⟨hd,?_,?_⟩
  · rw [add_mul,h.lead_mass]
    unfold Params.t₀ Params.tx
    linarith only [ht,h.clearing,h.targetError,mul_pos h.ωpos h.m_pos]
  · change ((gain p M+lead p M)-g)*M ≤ log (shared p g)
    rw [sub_mul,add_mul,h.lead_mass,h.gain_mass]
    unfold shared
    linarith only [hc,h.coreError,h.radius_loss,mul_pos h.gpos h.m_pos]

end Regime

end Consecutive.Final.Fixed
end
end
end FileFinalCore

-- Runs.FinalSource
section FileFinalSource
section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

structure Source (b₀ l : ℕ) (x k y : ℕ → ℕ) : Prop where
  mult : 0 < b₀
  length : 2 < l
  grows : Tendsto k atTop atTop
  positive : ∀ᶠ i in atTop, 0 < x i ∧ 0 < y i
  lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, (l : ℝ)-ε < log (x i)/log (k i)
  size : Balanced (fun i => k i * log (x i)) (fun i => l * log (y i))
  divides : ∀ i, binom (x i) (k i) ∣ b₀ * P (y i) l

def gap (l : ℕ) : ℝ := 1/(64*l)

def mass (x k : ℕ) : ℝ := k * log x

def parameter (x k y l b₀ B b z : ℕ) (ω : ℝ) : Params :=
  ⟨x,y,k,l,b₀,B,b,leadingScale z*k,z,⌊gap l*k⌋₊,⌊gap l/ω⌋₊,radix ω (mass x k)⟩

theorem leadingScale_pos (z : ℕ) : 0 < leadingScale z := Nat.succ_pos _

theorem gap_pos {l : ℕ} (hl : 0 < l) : 0 < gap l := by unfold gap; positivity

theorem gap_mul {l : ℕ} (hl : 0 < l) : gap l * l = 1/64 := by
  have h : (0:ℝ) < l := by exact_mod_cast hl
  unfold gap
  field_simp

theorem gap_upper {l : ℕ} (hl : 2 < l) : gap l ≤ 1/192 := by
  have h : (3:ℝ) ≤ l := by exact_mod_cast (show 3 ≤ l by omega)
  unfold gap
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem xWeight_mass {x k : ℕ} (hM : 0 < mass x k) :
    (log x - log k)/mass x k * mass x k = log x - log k :=
  div_mul_cancel₀ _ hM.ne'

variable {b₀ l : ℕ} {x k y : ℕ → ℕ}

namespace Source

variable (h : Source b₀ l x k y)
include h

theorem large_x : ∀ᶠ i in atTop, 3*k i+1 ≤ x i ∧ 2 ≤ log (x i) ∧
    2.9 * log (k i) ≤ log (x i) := by
  have hl : (3:ℝ) ≤ l := by exact_mod_cast (show 3 ≤ l from h.length)
  filter_upwards [h.lower (1/10) (by norm_num),
    (log_k_tendsto.comp h.grows).eventually (eventually_ge_atTop 1),
    (log_k_tendsto.comp h.grows).eventually (eventually_ge_atTop (log ↑(4:ℕ))),
    h.grows.eventually (eventually_gt_atTop 0)] with i hlo hk hk' hk₀
  change 1 ≤ log (k i) at hk
  change log ↑(4:ℕ) ≤ log (k i) at hk'
  have h₁ := (lt_div_iff₀ (by linarith : 0 < log (k i))).mp hlo
  have h₂ : 2.9 * log (k i) ≤ log (x i) := by
    linarith only [h₁,mul_le_mul_of_nonneg_right hl (log_nat_nonneg (k i))]
  have h₃ : 4*k i < x i := by
    apply lt_of_not_ge
    intro hlt
    have h₄ := log_mono_nat hlt
    rw [log_nat_mul (by decide) hk₀] at h₄
    linarith only [h₂,hk,hk',h₄]
  exact ⟨by omega,by linarith only [hk,h₂],h₂⟩

theorem x_tendsto : Tendsto (fun i => log (x i)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro U
  filter_upwards [h.large_x, (log_k_tendsto.comp h.grows).eventually
    (eventually_ge_atTop U)] with i hi hk
  exact hk.trans (log_mono_nat (by have := hi.1; omega))

theorem mass_ge : ∀ᶠ i in atTop, (k i : ℝ) ≤ mass (x i) (k i) := by
  filter_upwards [h.large_x] with i hi
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [hi.2.1])

theorem mass_tendsto : Tendsto (fun i => mass (x i) (k i)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro U
  filter_upwards [h.mass_ge, (tendsto_natCast_atTop_atTop.comp h.grows).eventually
    (eventually_ge_atTop U)] with i hi hk
  exact hk.trans hi

theorem y_bounds :
    ∀ᶠ i in atTop, l ≤ y i ∧ 0.99*mass (x i) (k i) ≤ l*log (y i) ∧
      l*log (y i) ≤ 1.01*mass (x i) (k i) := by
  filter_upwards [h.size (1/100) (by norm_num), h.mass_tendsto.eventually
    (eventually_gt_atTop (2*l*log l))] with i hi hm
  obtain ⟨h₁,h₂⟩ := abs_le.mp hi
  have h₃ : (l:ℝ)*log l < l*log (y i) := by
    change 2*l*log l < mass (x i) (k i) at hm
    unfold mass at hm
    linarith only [h₁,h₂,hm,mul_nonneg (Nat.cast_nonneg l) (log_nat_nonneg l)]
  refine ⟨?_,?_,?_⟩
  · exact le_of_not_gt fun h' =>
      h₃.not_ge (mul_le_mul_of_nonneg_left (log_mono_nat h'.le) (Nat.cast_nonneg _))
  · unfold mass; linarith only [h₁,h₂]
  · unfold mass; linarith only [h₁,h₂]

theorem small_linear (U ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, U*k i ≤ ε*mass (x i) (k i) := by
  filter_upwards [h.x_tendsto.eventually (eventually_ge_atTop (U/ε))] with i hi
  have h₁ := (div_le_iff₀ hε).mp hi
  unfold mass
  linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (k i))]

end Source

end Consecutive.Final.Fixed
end
end
end FileFinalSource

-- Runs.FinalLimits
section FileFinalLimits
section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

variable {b₀ l x k y : ℕ}

theorem left_bounds (hk : 0 < k) (hb : 0 < b₀)
    (hx : k ≤ x) (hlarge : 2 ≤ log x) (hlo : 2.9 * log k ≤ log x)
    (herr : 20 * log b₀ ≤ mass x k) :
    let M := mass x k
    let wx := (log x-log k)/M
    let d := log (centerDiv x k b₀)/M
    0.65 ≤ k*wx ∧ k*wx ≤ 1 ∧ 0.6 ≤ d ∧ d ≤ 2 := by
  have hM : 0 < mass x k := mul_pos (Nat.cast_pos.mpr hk) (by linarith)
  have h₁ : k*(log x-log k) ≥ 0.65*mass x k := by
    unfold mass
    linarith only [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg k),
      mul_nonneg (Nat.cast_nonneg k) (log_nat_nonneg x)]
  have h₂ := log_D hk hx hb
  intro M wx d
  unfold wx d M
  rw [← mul_div_assoc, le_div_iff₀ hM, div_le_iff₀ hM, le_div_iff₀ hM, div_le_iff₀ hM]
  refine ⟨h₁,?_,?_,?_⟩
  · rw [one_mul]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (log_nat_nonneg k)) (Nat.cast_nonneg k)
  · unfold centerDiv
    linarith only [h₂.1,h₁,herr]
  · unfold mass centerDiv
    have h₃ := mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg k)
    linarith only [h₂.2,h₃,mul_nonneg (Nat.cast_nonneg k) (log_nat_nonneg k)]

theorem right_bounds {M ω : ℝ} (hl : 2 < l) (hM : 0 < M) (hω : 2*ω ≤ gap l)
    (hlo : 0.99*M ≤ l*log y) (hhi : l*log y ≤ 1.01*M) :
    32*gap l ≤ log y/M ∧ log y/M + 3*ω ≤ 0.35 := by
  have hl' : (3:ℝ) ≤ l := by exact_mod_cast (show 3 ≤ l from hl)
  have hl₀ : (0:ℝ) < l := by positivity
  have hgap := gap_mul (show 0 < l by omega)
  have he : 3*ω ≤ 1/100 := by linarith only [hω,gap_upper hl]
  constructor
  · rw [le_div_iff₀ hM]
    apply le_of_mul_le_mul_left _ hl₀
    linarith only [hlo,congrArg (fun z : ℝ => z*M) hgap,hM]
  · have h₁ := mul_le_mul_of_nonneg_right hl' (log_nat_nonneg y)
    have h₂ : log y/M ≤ 0.34 := by
      rw [div_le_iff₀ hM]
      linarith only [h₁,hhi,hM]
    linarith only [h₂,he]

theorem precision_small {ω : ℝ} {W m z b : ℕ}
    (hω : 0 < ω) (h : 6*((denExp m W : ℝ)+b+z+1)*ω ≤ gap l) : 2*ω ≤ gap l := by
  linarith only [h,hω,mul_nonneg (Nat.cast_nonneg (denExp m W)) hω.le,
    mul_nonneg (Nat.cast_nonneg b) hω.le,mul_nonneg (Nat.cast_nonneg z) hω.le]

theorem choose_precision {l m W b z : ℕ} (hl : 0 < l) (ε : ℝ) (hε : 0 < ε) :
    ∃ ω : ℝ, 0 < ω ∧ ω ≤ ε ∧ 6*((denExp m W : ℝ)+b+z+1)*ω ≤ gap l := by
  let U := 6*((denExp m W : ℝ)+b+z+1)
  have hu : 0 < U := by unfold U; positivity
  have hg := gap_pos hl
  exact ⟨min ε (gap l/U),by positivity,min_le_left _ _,
    (le_div_iff₀' hu).mp (min_le_right _ _)⟩

end Consecutive.Final.Fixed
end
end
end FileFinalLimits

-- Runs.FinalExtract
section FileFinalExtract
section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

variable {b₀ l : ℕ} {x k y : ℕ → ℕ} {ω : ℝ}

namespace Source

variable (h : Source b₀ l x k y)
include h

theorem eventually_regime (b z : ℕ) (hω : 0 < ω) (hs : 2*ω ≤ gap l) :
    ∀ᶠ i in atTop, ∀ B : ℕ, 0 < B → log B ≤ ω * mass (x i) (k i) / 4 →
      Regime (parameter (x i) (k i) (y i) l b₀ B b z ω)
        (leadingScale z) ω (gap l) (mass (x i) (k i)) := by
  let N := leadingScale z
  have hl : 0 < l := lt_trans (by decide) h.length
  have hg := gap_pos hl
  have hk := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp h.grows
  filter_upwards [h.large_x, h.y_bounds, h.positive, h.mass_ge,
    h.grows.eventually (eventually_gt_atTop 0),
    hk.eventually (eventually_ge_atTop (2 / gap l)),
    hk.eventually (eventually_ge_atTop (1 / ω)),
    h.mass_tendsto.eventually (eventually_ge_atTop (20*log b₀)),
    h.mass_tendsto.eventually (eventually_ge_atTop (log 2 / ω)),
    h.small_linear (N * (log ↑(2*N+1)+1)) (ω/2) (by positivity),
    h.small_linear (N * (log N+14)) (gap l/2) (by positivity)]
    with i hxl hy hp hm hk₀ hk₁ hk₂ herr hθ ht hc
  intro B hB hBc
  have hM : 0 < mass (x i) (k i) := (Nat.cast_pos.mpr hk₀).trans_le hm
  have hkx : k i ≤ x i := by have := hxl.1; omega
  have h₁ := left_bounds hk₀ h.mult hkx hxl.2.1 hxl.2.2 herr
  have h₂ := right_bounds h.length hM hs hy.2.1 hy.2.2
  have h₃ : 2 ≤ gap l * k i := (div_le_iff₀' hg).mp hk₁
  have h₄ : 1 ≤ ω * k i := (div_le_iff₀' hω).mp hk₂
  have h₅ : log 2 ≤ ω * mass (x i) (k i) := (div_le_iff₀' hω).mp hθ
  have h₆ : (log (x i)-log (k i))/mass (x i) (k i) ≤ ω := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hk₀ : (0:ℝ)<k i)
    exact h₁.2.1.trans (h₄.trans_eq (mul_comm ..))
  have hg' := gap_upper h.length
  constructor
  · exact ⟨hxl.1,h.divides i,hp.2,Nat.mul_pos (leadingScale_pos z) hk₀,hB,radix_pos _ _⟩
  · exact hk₀
  · exact hy.1
  · exact hl
  · exact (by norm_num : (1:ℝ) ≤ 2).trans hxl.2.1
  · exact rfl
  · exact hg
  · linarith only [hg']
  · exact hω
  · exact hs
  · exact h₃
  · exact rfl
  · exact rfl
  · exact leadingScale_pos z
  · exact rfl
  · exact radix_lower _ _
  · exact radix_upper h₅
  · exact hBc
  · change (↑(N*k i) : ℝ)*(log ↑(2*N+1)+1) ≤ _
    rw [Nat.cast_mul]
    linarith only [ht]
  · change (↑(N*k i) : ℝ)*(log N+14) ≤ _
    rw [Nat.cast_mul]
    linarith only [hc]
  · exact h₆
  · exact (by linarith only [hg'] : 32*gap l ≤ 0.65).trans h₁.1
  · exact h₂.1
  · exact h₂.2
  · exact h₁.2.2.1
  · exact h₁.2.2.2

end Source

end Consecutive.Final.Fixed
end
end
end FileFinalExtract

-- Runs.FinalDimension
section FileFinalDimension
section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

def limitLen (L J l b z N : ℕ) (ω : ℝ) : ℕ :=
  digitsFor ω (max (entryAllowance L J l b) (N+(z:ℝ)))

def dimCap (L J l b z N : ℕ) (ω : ℝ) : ℕ :=
  3 + (4 + 2 * ((L+1)*(J+1))) * limitLen L J l b z N ω

def offset {h : ℕ} (i : Fin (2*h+1)) : ℤ := i.val - (h : ℤ)

theorem offset_abs {h : ℕ} (i : Fin (2*h+1)) : |offset i| ≤ (h:ℤ) := by
  have hi := i.isLt
  unfold offset
  rw [abs_le]
  omega

theorem offset_inj (h : ℕ) : Function.Injective (offset (h:=h)) := by
  intro i j hij
  unfold offset at hij
  exact Fin.ext (by omega)

variable {p : Params} {N L J : ℕ} {ω g M : ℝ} {u : ℤ} {len : Entry L J → ℕ}
  {t : Slot len → ℤ}

namespace Regime

variable (h : Regime p N ω g M)
include h

theorem lead_le : lead p M ≤ N + (p.m:ℝ) := by
  have h₁ : yWeight p M ≤ 1 := by linarith only [h.yupper,h.ωpos]
  unfold lead
  rw [h.degree,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left h.x_upper (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg p.m)]

theorem code_bound (e : Entry L J) :
    code p ω M L J e ≤ limitLen L J p.l p.b p.m N ω := by
  have hr := allowance_big L J p.l p.b
  cases e <;> apply digitsFor_mono h.ωpos
  · exact le_max_of_le_left (by linarith only [hr,h.yupper,h.ωpos])
  · exact le_max_of_le_left (by linarith only [hr,h.dupper])
  · exact le_max_left _ _
  · exact le_max_left _ _
  · exact le_max_of_le_right h.lead_le
  · exact le_max_left _ _

theorem dim_bound (L J : ℕ) :
    Fintype.card (Slot (code p ω M L J)) ≤ dimCap L J p.l p.b p.m N ω :=
  slot_card_le h.code_bound

theorem unit_bound : log (centerUnit p.k) ≤ 70*p.k := by
  have hl := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α:=ℝ) (4*p.k+1))
  rw [Chebyshev.psi_eq_log_lcmUpto] at hl
  have hr := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4))
    (Nat.cast_nonneg (α:=ℝ) (4*p.k+1))
  have hh : (↑(4*p.k+1) : ℝ) ≤ 5*p.k := by
    exact_mod_cast (show 4*p.k+1 ≤ 5*p.k by have := h.kpos; omega)
  rw [centerUnit,log_nat_pow,Nat.cast_ofNat]
  linarith only [hl,hr,hh]

theorem actual_log (hh : 70*p.k ≤ ω*M) (hd : 1 ≤ ω*p.k)
    (hu : |u| ≤ (p.k : ℤ)) (ht : Target p u t) (j : Slot len) :
    log ((t j).natAbs) ≤ 2*ω*M := by
  cases j with
  | x =>
    rw [ht.x,Int.natAbs_natCast]
    have h₁ := log_mono_nat ((h.adm.offset_bounds hu).1.trans
      (show p.x+p.k ≤ 2*p.x by have := h.xge; omega))
    have hx : 0 < p.x := h.kpos.trans_le h.xge
    rw [log_nat_mul (by decide) hx,Nat.cast_ofNat] at h₁
    rw [h.mass]
    linarith only [h₁,log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num),
      h.logx,mul_le_mul_of_nonneg_right hd (log_nat_nonneg p.x)]
  | unit =>
    rw [ht.unit,Int.natAbs_natCast]
    linarith only [h.unit_bound,hh,mul_pos h.ωpos h.m_pos]
  | radix =>
    rw [ht.radix,Int.natAbs_natCast]
    exact h.radixUpper
  | digit e i =>
    exact (log_mono_nat (ht.small e i).le).trans h.radixUpper

theorem count_bound :
    (↑(2*radius g p.k+1):ℝ)* xWeight p M ≤ 2 := by
  have hs : (↑(2*radius g p.k+1):ℝ) ≤ 2*p.k := by
    exact_mod_cast (show 2*radius g p.k+1 ≤ 2*p.k by
      have := h.radius_small
      have := h.kpos
      omega)
  linarith only [mul_le_mul_of_nonneg_right hs h.x_nonneg,h.x_upper]

omit h in
theorem count_lower (hl : 16 ≤ g*p.k) :
    g/8*p.k ≤ (↑(2*radius g p.k+1):ℝ) := by
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  linarith only [radius_lower hl]

end Regime

end Consecutive.Final.Fixed
end
end
end FileFinalDimension

-- Runs.FinalFrame
section FileFinalFrame
section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

structure Frame (l : ℕ) where
  m : ℕ
  A : ℕ
  b : ℕ
  C₀ : ℕ
  W₀ : ℕ
  z : ℕ
  many : 10^6 ≤ m
  P : FixedParameters l m A b C₀ W₀ z

variable {l : ℕ}

theorem frame_exists (hl : 0 < l) : Nonempty (Frame l) := by
  obtain ⟨m,A,b,C,W,z,hm,hp⟩ := fixed_parameters_large hl
  exact ⟨⟨m,A,b,C,W,z,hm,hp⟩⟩

namespace Frame

variable (f : Frame l)

def g (_ : Frame l) : ℝ := gap l
def N := leadingScale f.z
def L := firstCount f.g f.N f.z
def J := secondCount f.g f.z
def R := entryAllowance f.L f.J l f.b + 3
def C := fixedCap f.A f.b l f.N f.z f.C₀ f.W₀ f.R
def U := cutoffScale f.N f.L f.C f.g
def dim (ω : ℝ) := dimCap f.L f.J l f.b f.z f.N ω
def digits (ω : ℝ) := limitLen f.L f.J l f.b f.z f.N ω
def prec (ω : ℝ) : Prop :=
  0 < ω ∧ 6*((denExp f.m f.W₀ : ℝ)+f.b+f.z+1)*ω ≤ f.g

def B (ε : ℝ) (k : ℕ) := Fibre.clearing (Fibre.fibreDegree ε k) (f.U*k)

def inst (ω ε : ℝ) (b₀ x k y : ℕ) : Params :=
  parameter x k y l b₀ (f.B ε k) f.b f.z ω

def len (p : Params) (ω M : ℝ) := code p ω M f.L f.J

theorem gpos (hl : 0 < l) : 0 < f.g := gap_pos hl

theorem Rge : 100 ≤ f.R :=
  (allowance_big _ _ _ _).trans (le_add_of_nonneg_right (by norm_num))

theorem cap_ge : 1 ≤ f.C := by
  have hR : 0 ≤ f.R := by linarith only [f.Rge]
  unfold C fixedCap cap
  have h₁ : (0:ℝ) ≤ 2*f.b + f.N + (f.z : ℝ) := by positivity
  have h₂ : (0:ℝ) ≤ 2*f.A + 42*f.W₀ + 2*f.W₀*l + 3*f.W₀*f.R + 1 := by positivity
  linarith only [h₁,h₂,hR,Nat.cast_nonneg (α:=ℝ) f.z,Nat.cast_nonneg (α:=ℝ) f.C₀,
    Nat.cast_nonneg (α:=ℝ) f.W₀]

theorem Cpos : 0 < f.C := zero_lt_one.trans_le f.cap_ge

theorem Upos : 0 < f.U := cutoffScale_pos ..

theorem Bpos (ε : ℝ) (k : ℕ) : 0 < f.B ε k := Fibre.clearing_pos _ _

theorem rho_pos (hl : 0 < l) : 0 < rhoLimit f.C f.g :=
  rhoLimit_pos f.Cpos.le (f.gpos hl)

theorem precision (hl : 0 < l) (η : ℝ) (hη : 0 < η) :
    ∃ ω : ℝ, f.prec ω ∧ ω ≤ η := by
  obtain ⟨ω,hω,hω',hs⟩ := choose_precision (m:=f.m) (W:=f.W₀) (b:=f.b) (z:=f.z) hl η hη
  exact ⟨ω,⟨hω,hs⟩,hω'⟩

theorem epsilon {ω : ℝ} (hp : f.prec ω) (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧ ε ≤ η ∧ f.U*ε ≤ ω/8 := by
  have hU : (0:ℝ) < f.U := Nat.cast_pos.mpr f.Upos
  have ho := hp.1
  let ε := min (1/4) (min η (ω/8/f.U))
  have he : 0 < ε := by unfold ε; positivity
  have h₁ : ε ≤ 1/4 := min_le_left _ _
  have h₂ : ε ≤ min η (ω/8/f.U) := min_le_right _ _
  exact ⟨ε,he,by linarith only [h₁],h₂.trans (min_le_left _ _),
    (le_div_iff₀' hU).mp (h₂.trans (min_le_right _ _))⟩

end Frame

end Consecutive.Final.Fixed
end
end
end FileFinalFrame

-- Runs.FinalReady
section FileFinalReady
section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

variable {l : ℕ}

abbrev Index (f : Frame l) (p : Params) := Fin (2 * radius f.g p.k + 1)

abbrev Label (f : Frame l) (p : Params) (ω M : ℝ) := Slot (f.len p ω M)

structure Ready (f : Frame l) (p : Params) (ω M : ℝ) : Prop where
  length : p.l = l
  power : p.b = f.b
  projected : p.m = f.z
  regime : Regime p f.N ω f.g M
  precision : f.prec ω
  large : 51 ≤ p.k
  degree : f.z ≤ p.k
  many : 16 ≤ f.g*p.k
  unit : 70*p.k ≤ ω*M
  small : 1 ≤ ω*p.k

namespace Ready

variable {f : Frame l} {p : Params} {ω M : ℝ}

variable (r : Ready f p ω M)
include r

theorem setup :
    FixedSetup p f.m f.A f.C₀ f.W₀ f.N (f.len p ω M)
      (xWeight p M) (yWeight p M) ω (gain p M) f.g (residual p M ω) f.R f.R := by
  have hpf : FixedParameters p.l f.m f.A p.b f.C₀ f.W₀ p.m := by
    rw [r.length,r.power,r.projected]
    exact f.P
  have hb : 6*((denExp f.m f.W₀:ℝ)+p.b+p.m+1)*ω ≤ f.g := by
    rw [r.power,r.projected]
    exact r.precision.2
  have hN : f.N = leadingScale p.m := by rw [r.projected]; rfl
  have h := r.regime.setup hpf hb r.large (r.projected.symm ▸ r.degree) hN
  dsimp only at h
  have hL : firstCount f.g f.N p.m = f.L := by rw [r.projected]; rfl
  have hJ : secondCount f.g p.m = f.J := by rw [r.projected]; rfl
  have hR : allowance p f.L f.J = f.R := by
    unfold allowance
    rw [r.length,r.power]
    rfl
  rw [hL,hJ,hR] at h
  exact h

theorem cap_eq : fixedC p f.A f.C₀ f.W₀ f.N f.R = f.C := by
  unfold fixedC
  rw [r.length,r.power,r.projected]
  rfl

theorem cutoff_eq : r.setup.cutoff = f.U*p.k := by
  rw [FixedSetup.cutoff,r.cap_eq]
  rfl

omit r in
theorem len_pos (e : Entry f.L f.J) : 0 < f.len p ω M e := lengths_pos _

theorem digits (e : Entry f.L f.J) : f.len p ω M e ≤ f.digits ω := by
  have h := r.regime.code_bound e
  rw [r.length,r.power,r.projected] at h
  exact h

theorem dim : Fintype.card (Label f p ω M) ≤ f.dim ω := slot_card_le r.digits

theorem count_lower : 4*f.g^2 ≤ Fintype.card (Index f p)*xWeight p M := by
  have hg := r.regime.gpos
  have hc := Regime.count_lower (p:=p) r.many
  rw [Fintype.card_fin]
  linarith only [mul_le_mul_of_nonneg_right hc r.regime.x_nonneg,
    mul_le_mul_of_nonneg_left r.regime.xlower hg.le]

theorem count_upper : Fintype.card (Index f p)*xWeight p M ≤ 2 := by
  rw [Fintype.card_fin]
  exact r.regime.count_bound

theorem offset_bound (i : Index f p) : |offset i| ≤ (p.k:ℤ) := by
  refine (offset_abs _).trans ?_
  have := r.regime.radius_small
  omega

theorem target :
    ∃ t : Index f p → Label f p ω M → ℤ, ∀ i, Realize.Target p (offset i) (t i) := by
  obtain ⟨T,hT⟩ := r.regime.targets f.L f.J
  exact ⟨fun i => T (offset i),fun i => hT _ (r.offset_bound i)⟩

theorem target_bound {i : Index f p} {t : Label f p ω M → ℤ}
    (ht : Realize.Target p (offset i) t) (j : Label f p ω M) :
    log ((t j).natAbs) ≤ 2*ω*M :=
  r.regime.actual_log r.unit r.small (r.offset_bound i) ht j

theorem common (i : Index f p) :
    shared p f.g ∣ p.D^p.b*p.t₀ (offset i) ∧
    log (p.t₀ (offset i)) ≤ (lead p M+ω)*M ∧
    (fixedΓ p (xWeight p M) (yWeight p M) (gain p M)-f.g)*M ≤ log (shared p f.g) :=
  r.regime.divisor (offset_abs i)

end Ready

end Consecutive.Final.Fixed
end
end
end FileFinalReady

-- Runs.FinalCalibrated
section FileFinalCalibrated
section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

variable {b₀ l : ℕ} {x k y : ℕ → ℕ} {ω ε : ℝ}

namespace Source

variable (h : Source b₀ l x k y) (f : Frame l)
include h

theorem eventually_clearing (hω : 0 < ω) (he : 0 < ε)
    (he' : ε < 1/2) (hs : f.U*ε ≤ ω/8) :
    ∀ᶠ i in atTop, log (f.B ε (k i)) ≤ ω * mass (x i) (k i) / 4 := by
  filter_upwards [h.grows.eventually (Fibre.eventually_log_clearing_le f.Upos he he'
    (show 0 < ω/8 by positivity)),h.large_x] with i hi hx
  have h₁ : log (k i) ≤ log (x i) := by
    exact log_mono_nat (by have := hx.1; omega)
  have h₂ : f.U*ε + ω/8 ≤ ω/4 := by linarith only [hs]
  unfold Frame.B mass
  linarith only [hi,mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (Nat.cast_nonneg (k i)) (log_nat_nonneg (k i))),
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ ω*k i by positivity)]

theorem eventually_ready (hp : f.prec ω) (he : 0 < ε)
    (he' : ε < 1/2) (hs : f.U*ε ≤ ω/8) :
    ∀ᶠ i in atTop,
      Ready f (f.inst ω ε b₀ (x i) (k i) (y i)) ω (mass (x i) (k i)) := by
  have hk := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp h.grows
  have hg := f.gpos (lt_trans (by decide) h.length)
  have hs' := precision_small hp.1 hp.2
  filter_upwards [h.grows.eventually (eventually_ge_atTop 51),
    h.grows.eventually (eventually_ge_atTop f.z),
    hk.eventually (eventually_ge_atTop (16/f.g)),
    hk.eventually (eventually_ge_atTop (1/ω)),
    h.small_linear 70 ω hp.1, h.eventually_regime f.b f.z hp.1 hs',
    h.eventually_clearing f hp.1 he he' hs] with i hi hz h₁ h₂ hu hr hb
  exact ⟨rfl,rfl,rfl,hr _ (f.Bpos ε (k i)) hb,hp,hi,hz,
    (div_le_iff₀' hg).mp h₁,hu,(div_le_iff₀' hp.1).mp h₂⟩

end Source

theorem fixedExclusion_of_source (hb : 0 < b₀)
    (h : ∀ l : ℕ, ∀ x k y, Source b₀ l x k y → False) :
    FixedExclusion b₀ := by
  intro l hl x k y hk hp hlow hbal hd
  refine h l x k y ⟨hb,hl,hk,hp,hlow,hbal,fun i => ?_⟩
  specialize hd i
  rwa [P_eq_factorial_binom,Nat.mul_div_cancel_left _ (Nat.factorial_pos _)] at hd

end Consecutive.Final.Fixed
end
end
end FileFinalCalibrated

-- Runs.FinalSize
section FileFinalSize
section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

variable {l : ℕ} {f : Frame l} {p : Params} {ω M : ℝ}

namespace Ready

variable (r : Ready f p ω M)
include r

theorem D_le : p.D ≤ (p.x+p.k)^p.k := by
  have hd : p.D ∣ P p.x p.k := by
    rw [P_eq_factorial_binom]
    exact (strip_dvd (binom p.x p.k) p.b₀).trans (dvd_mul_left _ _)
  have hx : 0 < p.x := by have := r.regime.adm.large; omega
  have hp := (pow_pos (lt_trans hx (Nat.lt_succ_self p.x)) p.k).trans_le (pow_le_P p.x p.k)
  exact (Nat.le_of_dvd hp hd).trans (P_le_pow p.x p.k)

theorem observer : M ≤ (3*f.C+4)*M :=
  le_mul_of_one_le_left r.regime.m_pos.le (by linarith only [f.cap_ge])

theorem precision_bound : 6*((p.b : ℝ)+p.m+1)*ω ≤ f.g := by
  rw [r.power,r.projected]
  linarith only [r.precision.2,mul_nonneg (Nat.cast_nonneg (denExp f.m f.W₀)) r.precision.1.le]

theorem log_mass : p.k * log p.k ≤ M := by
  rw [r.regime.mass]
  exact mul_le_mul_of_nonneg_left (log_mono_nat r.regime.xge) (Nat.cast_nonneg _)

theorem log_magnitude : p.k * log p.x ≤ (3*f.C+4)*M := by
  exact r.regime.mass.symm.trans_le r.observer

end Ready

end Consecutive.Final.Fixed
end
end
end FileFinalSize
