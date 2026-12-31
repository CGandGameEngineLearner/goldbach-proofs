import Conjectures.TriangleLogSaving.Eg05.ShortMass
import Conjectures.TriangleLogSaving.Eg05.First

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05
open EG05.Uniform EG05.Local

def firstConstant := localConstant * smallMass^12 / (8*100^2)

lemma firstConstant_pos : 0 < firstConstant :=
  div_pos (mul_pos localConstant_pos (pow_pos smallMass_pos _)) (by norm_num)

structure Site (C B : ℕ) where
  h : ℕ
  Y : ℕ
  S : ℕ
  Z : ℕ
  T : ℕ
  M : ℕ
  W : ℕ
  P : ℕ
  K : ℕ
  hp : 0 < h
  wide : 100 ≤ Y
  base : 1 ≤ C
  exponent : 100000000+1000*(C+1)^2 ≤ B
  Ypow : Y = 2^(10*h)
  Spow : S = Y^B
  Zpow : Z = Y^(100*(C+1))
  Wpow : W = Y^95
  Mpow : M = S^10000
  Ppow : P = S^100
  Kpow : K = Y^94
  eqT : T*Y^6 = S^2500
  level : Level M P W
  supply : Supply Y
  height : EG05.height M ≤ Y
  large : C ≤ Y
  cost : 1 ≤ (W:ℝ)*firstConstant

variable {C B : ℕ}
namespace Site

variable (s : Site C B)

include s in
lemma bp : 1 ≤ B := by have := s.exponent; omega
lemma yp : 0 < s.Y := by have := s.wide; omega
lemma yt : 2 ≤ s.Y := by have := s.wide; omega
lemma yS : s.Y ≤ s.S := by rw [s.Spow]; exact Nat.le_pow s.bp
lemma yZ : s.Y ≤ s.Z := by rw [s.Zpow]; exact Nat.le_pow (by omega)
lemma yK : s.Y ≤ s.K := by rw [s.Kpow]; exact Nat.le_pow (by decide)
lemma yW : s.Y ≤ s.W := by rw [s.Wpow]; exact Nat.le_pow (by decide)
lemma sp : 0 < s.S := s.yp.trans_le s.yS
lemma zp : 0 < s.Z := s.yp.trans_le s.yZ
lemma kp : 0 < s.K := s.yp.trans_le s.yK
lemma tp : 0 < s.T := Nat.pos_of_mul_pos_right (s.eqT.symm ▸ pow_pos s.sp 2500)
lemma y2 : s.Y^2 ≤ s.S := by
  rw [s.Spow]
  exact Nat.pow_le_pow_right s.yp (by have := s.exponent; omega)

lemma zy : s.Z^5 ≤ s.S ∧ (s.Z^5)^C ≤ s.S := by
  have h : (s.Z^5)^C ≤ s.S := by
    rw [s.Zpow,s.Spow,←pow_mul,←pow_mul]
    apply Nat.pow_le_pow_right s.yp
    nlinarith [s.exponent]
  exact ⟨(Nat.le_pow s.base).trans h,h⟩

lemma zS : s.Z ≤ s.S := (Nat.le_pow (by decide)).trans s.zy.1
lemma wz : s.W^C ≤ s.Z := by
  rw [s.Wpow,s.Zpow,←pow_mul]
  exact Nat.pow_le_pow_right s.yp (by omega)
lemma wZ : s.W ≤ s.Z := (Nat.le_pow s.base).trans s.wz
lemma kW : 2*s.K ≤ s.W := by
  rw [s.Kpow,s.Wpow,pow_succ' s.Y 94]
  exact Nat.mul_le_mul_right _ s.yt
lemma sM : s.S ≤ s.M := by rw [s.Mpow]; exact Nat.le_pow (by decide)
lemma wc : s.W^C ≤ s.M := s.wz.trans (s.zS.trans s.sM)
lemma cw : C ≤ s.W := s.large.trans s.yW
lemma yBig : s.M = s.Y^(10000*B) := by rw [s.Mpow,s.Spow,←pow_mul,mul_comm]
lemma wS : s.W ≤ s.S := s.wZ.trans s.zS
lemma kS : 2*s.K ≤ s.S := s.kW.trans s.wS

lemma regime : Regime s.S s.M s.T := by
  refine ⟨s.wide.trans s.yS,s.Mpow,?_,?_,?_,s.supply.mono s.yS⟩
  · apply Nat.le_of_mul_le_mul_right _ (pow_pos s.yp 6)
    rw [s.eqT,pow_succ s.S 2499]
    apply Nat.mul_le_mul_left
    rw [s.Spow]
    exact Nat.pow_le_pow_right s.yp (by have := s.exponent; omega)
  · exact (Nat.le_mul_of_pos_right _ (pow_pos s.yp 6)).trans_eq s.eqT
  · exact ⟨10*s.h*B,by rw [s.Spow,s.Ypow,←pow_mul]⟩

lemma powerZ : ∃ n, s.Z = 2^n :=
  ⟨10*s.h*(100*(C+1)),by rw [s.Zpow,s.Ypow,←pow_mul]⟩

def mods := primeRange s.K (2*s.K)

lemma moduli : Moduli s.mods s.K s.W := by
  refine ⟨s.kp,le_trans (by omega : s.K ≤ 2*s.K) s.kW,?_,fun _ h =>
    (mem_primeRange.mp h).2.2,fun _ h => (mem_primeRange.mp h).1.le,
    fun _ h => (mem_primeRange.mp h).2.1.trans s.kW⟩
  have he : s.mods ⊆ Icc 1 (2*s.K) := fun i h => mem_Icc.mpr
    ⟨(mem_primeRange.mp h).2.2.pos,(mem_primeRange.mp h).2.1⟩
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card he

lemma mod_size {k : ℕ} (hk : k ∈ s.mods) : s.K < k ∧ k ≤ 2*s.K ∧ k.Prime := mem_primeRange.mp hk

end Site
end EG05
end
