import Conjectures.TriangleLogSaving.Eg05.Site

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05
open EG05.Fourier EG05.Local EG05.Uniform

def countCost (B : ℕ) : ℝ := 4*(10000*B+2)
def rhoCost : ℝ := 128^2

namespace Site
variable {C B : ℕ} (s : Site C B)

lemma massMods : (s.K:ℝ) ≤ 2*s.mods.card*EG05.height s.M ∧
    (s.mods.card:ℝ)*EG05.height s.M ≤ countCost B*s.K := by
  have hh := s.supply.gap s.yK (show s.K ≤ 2*s.K by omega)
  rw [thetaGap] at hh
  change 99*(↑(2*s.K:ℕ):ℝ)-101*s.K ≤ 100*(∑ p ∈ s.mods, mass p) ∧
    100*(∑ p ∈ s.mods, mass p) ≤ 101*(↑(2*s.K:ℕ):ℝ) at hh
  push_cast at hh
  have ho : (2:ℝ) ≤ s.Y := by exact_mod_cast s.yt
  have hy := Real.log_le_log (by norm_num : (0:ℝ) < 2) ho
  have hl : 1 ≤ 2*Real.log s.Y := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  have hy' := s.yp
  have h₁ : EG05.height s.M ≤ (10000*(B:ℝ)+2)*Real.log s.Y := by
    rw [s.regime.height_eq,s.Spow,Nat.cast_pow,Real.log_pow]
    linarith only [hl]
  have hu : ∀ p ∈ s.mods, mass p ≤ EG05.height s.M := by
    intro p hp
    have ht := (s.mod_size hp).2.1.trans (s.kS.trans s.sM)
    have hv : 0 < (p:ℝ) := by exact_mod_cast (s.mod_size hp).2.2.pos
    exact (Real.log_le_log hv (Nat.cast_le.mpr ht)).trans (le_add_of_nonneg_left (by norm_num))
  have hd : ∀ p ∈ s.mods, Real.log s.Y ≤ mass p := by
    intro p hp
    exact Real.log_le_log (by positivity) (Nat.cast_le.mpr (s.yK.trans (s.mod_size hp).1.le))
  have hh₁ := sum_le_sum hu
  have hh₂ := sum_le_sum hd
  rw [sum_const,nsmul_eq_mul] at hh₁ hh₂
  constructor
  · linarith only [hh.1,hh₁,Nat.cast_nonneg (α:=ℝ) s.K]
  · apply (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans
    have ht : (s.mods.card:ℝ)*Real.log s.Y ≤ 4*s.K := by
      linarith only [hh.2,hh₂,Nat.cast_nonneg (α:=ℝ) s.K]
    unfold countCost
    exact le_trans (le_of_eq (by ring))
      ((mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 10000*(B:ℝ)+2)).trans_eq (by ring))

lemma budget {A : ℝ} (ha : AmpBudget A) :
    MomentBudget s.M s.W s.K s.mods (negative s.S s.T) (negative s.S s.T) A (countCost B) rhoCost := by
  refine ⟨s.moduli,ha,s.massMods.2,?_⟩
  rw [←sq,←mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (pos_height s.M).le (rho_nonneg _)) s.regime.price_rho 2

lemma volume_identity : s.K*s.T^16*s.Y^2 = s.M^4 := by
  rw [s.Kpow,show s.Y^94*s.T^16*s.Y^2 = (s.T*s.Y^6)^16 by ring,s.eqT,s.Mpow]
  ring

lemma loss : (s.M:ℝ)^8*EG05.height s.M^20 ≤ s.K*((s.K:ℝ)*s.T^16)^2 := by
  have hv : (s.K:ℝ)*s.T^16*s.Y^2 = (s.M:ℝ)^4 := by exact_mod_cast s.volume_identity
  have hw : (s.Y:ℝ)^24 ≤ s.K := by
    rw [s.Kpow,Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast s.yp) (by decide)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos_height _).le s.height 20)
    (by positivity : 0 ≤ (s.M:ℝ)^8)).trans
  rw [show (s.M:ℝ)^8 = ((s.M:ℝ)^4)^2 by ring,←hv]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hw (sq_nonneg _))

end Site
end EG05
end
