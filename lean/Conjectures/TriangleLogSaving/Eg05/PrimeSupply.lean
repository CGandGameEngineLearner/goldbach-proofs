import Conjectures.TriangleLogSaving.Eg05.Pick
import Mathlib.NumberTheory.LSeries.WeakPNT

open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace EG05
open EG05.Uniform

def primeRange (a b : ℕ) := (Ioc a b).filter Nat.Prime
def thetaGap (a b : ℕ) := ∑ p ∈ primeRange a b, mass p

def Supply (Y : ℕ) := ∀ a : ℕ, Y ≤ a →
  (99:ℝ)*a ≤ 100*Chebyshev.theta a ∧ 100*Chebyshev.theta a ≤ 101*a

theorem supply_eventually : ∀ᶠ Y : ℕ in atTop, Supply Y := by
  have he := (Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop).eventually
    ((eventually_gt_nhds (show (99:ℝ)/100 < 1 by norm_num)).and
      (eventually_lt_nhds (show (1:ℝ) < 101/100 by norm_num)))
  obtain ⟨N,hN⟩ := he.exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with Y hn hy
  intro a ha
  have hp : (0:ℝ) < a := by exact_mod_cast hy.trans ha
  obtain ⟨he₁,he₂⟩ := hN a (hn.trans ha)
  have hl := (lt_div_iff₀ hp).mp he₁
  have hu := (div_lt_iff₀ hp).mp he₂
  constructor <;> linarith

variable {Y a b c p : ℕ}

lemma Supply.mono (h : Supply Y) (ha : Y ≤ a) : Supply a := fun n hn => h n (ha.trans hn)

lemma mem_primeRange : p ∈ primeRange a b ↔ a < p ∧ p ≤ b ∧ p.Prime := by
  simp only [primeRange,mem_filter,mem_Ioc,and_assoc]

lemma theta_gap (h : a ≤ b) : thetaGap a b = Chebyshev.theta b - Chebyshev.theta a := by
  have hi : primeRange 0 a ⊆ primeRange 0 b := by
    intro p hp
    obtain ⟨hl,hu,hp⟩ := mem_primeRange.mp hp
    exact mem_primeRange.mpr ⟨hl,hu.trans h,hp⟩
  have he : primeRange a b = primeRange 0 b \ primeRange 0 a := by
    ext p
    rw [Finset.mem_sdiff]
    simp only [mem_primeRange]
    constructor
    · exact fun ⟨hl,hu,hp⟩ => ⟨⟨hp.pos,hu,hp⟩,fun h' => hl.not_ge h'.2.1⟩
    · exact fun ⟨⟨hl,hu,hp⟩,hn⟩ => ⟨lt_of_not_ge (fun hh => hn ⟨hl,hh,hp⟩),hu,hp⟩
  rw [thetaGap,he,sum_sdiff_eq_sub hi]
  simp only [primeRange,mass,Chebyshev.theta,Nat.floor_natCast]

lemma Supply.gap (h : Supply Y) (ha : Y ≤ a) (hab : a ≤ b) :
    99*(b:ℝ) - 101*a ≤ 100*thetaGap a b ∧ 100*thetaGap a b ≤ 101*b := by
  obtain ⟨ha₁,ha₂⟩ := h a ha
  obtain ⟨hb₁,hb₂⟩ := h b (ha.trans hab)
  rw [theta_gap hab]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) a]

lemma mass_split (h : a ≤ b) (g : b ≤ c) :
    harmonicMass (primeRange a c) = harmonicMass (primeRange a b) + harmonicMass (primeRange b c) := by
  have hd : Disjoint (primeRange a b) (primeRange b c) :=
    disjoint_left.mpr fun p hp hq => (mem_primeRange.mp hq).1.not_ge (mem_primeRange.mp hp).2.1
  have he : primeRange a c = primeRange a b ∪ primeRange b c := by
    rw [primeRange,←Ioc_union_Ioc_eq_Ioc h g,filter_union] <;> rfl
  exact he.symm ▸ sum_union hd

lemma theta_lower (a b : ℕ) :
    thetaGap a b ≤ (Real.log b*b)*harmonicMass (primeRange a b) := by
  rw [harmonicMass,mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨_,hu,hp⟩ := mem_primeRange.mp hp
  have hl := mass_nonneg p
  have hb : (p:ℝ) ≤ b := by exact_mod_cast hu
  have h₁ : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [←div_eq_mul_inv,le_div_iff₀ h₁]
  exact mul_le_mul (Real.log_le_log h₁ hb) hb h₁.le (hl.trans (Real.log_le_log h₁ hb))

lemma theta_upper (ha : 1 ≤ a) (b : ℕ) :
    (Real.log a*a)*harmonicMass (primeRange a b) ≤ thetaGap a b := by
  rw [harmonicMass,mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hl,_,hp⟩ := mem_primeRange.mp hp
  have hu : (a:ℝ) ≤ p := by exact_mod_cast hl.le
  have h₁ : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [←div_eq_mul_inv,div_le_iff₀ h₁]
  exact mul_le_mul (Real.log_le_log (by positivity) hu) hu (by positivity) (mass_nonneg p)

lemma Supply.window (h : Supply Y) (hy : 2 ≤ Y) (ha : Y ≤ a)
    (hl : 11*a ≤ 10*b) (hu : b ≤ 2*a) :
    1 ≤ 100*Real.log b*harmonicMass (primeRange a b) ∧
      Real.log a*harmonicMass (primeRange a b) ≤ 4 := by
  have hab : a ≤ b := by omega
  have ha₀ : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hb₀ : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have h₁ : 11*(a:ℝ) ≤ 10*b := by exact_mod_cast hl
  have h₂ : (b:ℝ) ≤ 2*a := by exact_mod_cast hu
  obtain ⟨h₃,h₄⟩ := h.gap ha hab
  constructor
  · apply le_of_mul_le_mul_left _ hb₀
    linarith only [h₁,h₃,theta_lower a b,ha₀]
  · apply le_of_mul_le_mul_left _ ha₀
    linarith only [h₂,h₄,theta_upper (show 1 ≤ a by omega) b,ha₀]

end EG05
end
