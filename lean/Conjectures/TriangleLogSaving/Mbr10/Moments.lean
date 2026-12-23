import Conjectures.TriangleLogSaving.Mbr10.Core
import Conjectures.TriangleLogSaving.Mbr10.Reservoir

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Filter Finset MBarLog AnalyticNumberTheory.RiemannZeta
open scoped Classical RealInnerProductSpace
noncomputable section
namespace MBR

abbrev Freq (K : ℕ) := ↥(grid K)
abbrev Axis (K : ℕ) := Freq K × Bool

theorem axis_size (K : ℕ) : (Fintype.card (Axis K) : ℝ) ≤ 2*K := by
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Nat.cast_mul,Nat.cast_ofNat]
  linarith [grid_size K]

def pairC {d : Type} (v : d → ℂ) : V (d × Bool) :=
  vec fun p => if p.2 then (v p.1).re else (v p.1).im

def polar {d : Type} (w : V (d × Bool)) (k : d) : ℂ :=
  (w (k,true) : ℂ) - (w (k,false) : ℂ)*Complex.I

theorem pairC_inner {d : Type} [Fintype d] (w : V (d × Bool)) (v : d → ℂ) :
    ⟪w,pairC v⟫ = ∑ k, (polar w k * v k).re := by
  rw [ip,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp [pairC,polar,Complex.mul_re,Complex.mul_im]

theorem pairC_norm {d : Type} [Fintype d] (v : d → ℂ) :
    ‖pairC v‖^2 = ∑ i, ‖v i‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [pairC,sq]

theorem pairC_add {d : Type} (v u : d → ℂ) :
    pairC (fun k => v k + u k) = pairC v + pairC u := by
  refine PiLp.ext (fun ⟨i,b⟩ => ?_)
  cases b <;> simp [pairC]

theorem pairC_smul {d : Type} (a : ℝ) (v : d → ℂ) :
    pairC (fun k => (a:ℂ) * v k) = a • pairC v := by
  refine PiLp.ext (fun ⟨i,b⟩ => ?_)
  cases b <;> simp [pairC]

theorem pairC_sub {d : Type} (v u : d → ℂ) :
    pairC v - pairC u = pairC (fun k => v k - u k) := by
  refine PiLp.ext (fun ⟨i,b⟩ => ?_)
  cases b <;> simp [pairC]

theorem pairC_sum {d ι : Type} [Fintype d] (s : Finset ι) (v : ι → d → ℂ) :
    (∑ j ∈ s, pairC (v j)) = pairC (fun k => ∑ j ∈ s, v j k) := by
  refine PiLp.ext (fun ⟨i,b⟩ => ?_)
  rw [v_sum]
  cases b <;> simp [pairC,Complex.re_sum,Complex.im_sum]

theorem pairC_inj {d : Type} {v u : d → ℂ} (h : pairC v = pairC u) :
    ∀ i, v i = u i := by
  intro i
  exact Complex.ext (congrArg (fun w : V (d × Bool) => w (i,true)) h)
    (congrArg (fun w : V (d × Bool) => w (i,false)) h)

theorem polar_norm {d : Type} [Fintype d] (w : V (d × Bool)) :
    (∑ k, ‖polar w k‖^2) = ‖w‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [polar,sq]

def freq {K : ℕ} (k : Freq K) := log k.val
def fracFreq {K : ℕ} (k : Freq K) := freq k / log (ht K)

theorem freq_range {K : ℕ} (k : Freq K) :
    0 < freq k ∧ freq k ≤ log K := by
  have h := grid_range k.property
  exact ⟨log_pos (by linarith [h.1]),log_le_log (by linarith [h.1]) h.2⟩

theorem fracFreq_range {K : ℕ} (hK : 2 ≤ K) (k : Freq K) :
    0 < fracFreq k ∧ fracFreq k ≤ 1 := by
  have hf := freq_range k
  have hl := log_pos (ht_gt hK)
  refine ⟨div_pos hf.1 hl,(div_le_iff₀ hl).mpr ?_⟩
  linarith [log_ht K,hf.2]

def moment (K : ℕ) (z : ℝ) : V (Axis K) :=
  pairC fun k => ((fracFreq k)⁻¹ : ℝ) * wave (freq k) z

def jac (K : ℕ) (z : ℝ) : V (Axis K) :=
  pairC fun k => Complex.I * wave (freq k) z

theorem jac_norm (K : ℕ) (z : ℝ) : ‖jac K z‖^2 ≤ (K:ℝ) := by
  rw [jac,pairC_norm]
  simp only [norm_mul,Complex.norm_I,wave_norm,one_pow,sum_const,card_univ,
    Fintype.card_coe,nsmul_eq_mul,mul_one]
  exact grid_size K

def dirCoef {K : ℕ} (w : V (Axis K)) (i : ℕ) : ℂ :=
  if h : i ∈ grid K then polar w ⟨i,h⟩ * Complex.I else 0

theorem jac_pair {K : ℕ} (w : V (Axis K)) (z : ℝ) :
    ⟪w,jac K z⟫ = dirpoly K (dirCoef w) z := by
  rw [jac,pairC_inner,dirpoly,Finset.sum_subtype (p:=fun i => i ∈ grid K) _ (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro i _
  rw [single,dirCoef,dite_eq_left i.property,mul_assoc]
  rfl

theorem dir_energy {K : ℕ} (w : V (Axis K)) :
    energy K (fun i => ‖dirCoef w i‖) = ‖w‖^2 := by
  rw [energy,Finset.sum_subtype (p:=fun i => i ∈ grid K) _ (fun _ => Iff.rfl),←polar_norm]
  apply sum_congr rfl
  intro i _
  rw [dirCoef,dite_eq_left i.property,norm_mul,Complex.norm_I,mul_one]

def Frame {ι d : Type} [Fintype d] (S : Finset ι) (f : ι → V d) (a : ℝ) :=
  ∀ w : V d, a*‖w‖^2 ≤ ∑ i ∈ S, ⟪w,f i⟫^2

theorem gram_frame (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∀ᶠ K : ℕ in atTop, screened K sieveLevel →
      Frame (coreSet Z (ht K)) (fun i => jac K (height Z i)) (1/100000*(ht K*log (ht K))) := by
  filter_upwards [gram_core Z rh] with K h
  intro hv w
  simp only [jac_pair,←dir_energy w]
  exact h hv (dirCoef w)

end MBR
end
