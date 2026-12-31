import Conjectures.TriangleLogSaving.Eg05.PrimeSupply

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05
open EG05.Uniform

def primeBand (Y a : ℕ) := primeRange (Y^a) (Y^(a+1))

variable {Y X n a p : ℕ}

lemma mem_primeBand : p ∈ primeBand Y a ↔ Y^a < p ∧ p ≤ Y^(a+1) ∧ p.Prime := mem_primeRange

lemma Supply.dyadic (h : Supply Y) (hy : 2 ≤ Y) (hx : Y ≤ X) (n : ℕ) :
    (n:ℝ) ≤ 100*Real.log (↑(X*2^n:ℕ))*harmonicMass (primeRange X (X*2^n)) ∧
    Real.log X*harmonicMass (primeRange X (X*2^n)) ≤ 4*(n:ℝ) := by
  induction n with
  | zero => simp [harmonicMass,primeRange]
  | succ n ih =>
    let a := X*2^n
    have ha : X ≤ a := Nat.le_mul_of_pos_right _ (by positivity)
    have hb : a ≤ 2*a := by omega
    have he : X*2^(n+1) = 2*a := by unfold a; ring
    rw [he,mass_split ha hb]
    obtain ⟨h₁,h₂⟩ := h.window hy (hx.trans ha) (by omega) (le_refl (2*a))
    have hx₀ : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
    have ha₀ : (X:ℝ) ≤ a := by exact_mod_cast ha
    have hb₀ : (a:ℝ) ≤ ↑(2*a:ℕ) := by exact_mod_cast hb
    have hl := mul_le_mul_of_nonneg_right (Real.log_le_log (hx₀.trans_le ha₀) hb₀)
      (mass_pos (primeRange X a))
    have hu := mul_le_mul_of_nonneg_right (Real.log_le_log hx₀ ha₀)
      (mass_pos (primeRange a (2*a)))
    rw [Nat.cast_succ]
    change (n:ℝ) ≤ 100*Real.log a*harmonicMass (primeRange X a) ∧
      Real.log X*harmonicMass (primeRange X a) ≤ 4*(n:ℝ) at ih
    constructor <;> linarith only [h₁,h₂,ih.1,ih.2,hl,hu]

lemma Supply.band (h : Supply Y) (hy : 2 ≤ Y) (hn : Y = 2^n) (ha : 1 ≤ a) :
    1 ≤ 100*((a:ℝ)+1)*harmonicMass (primeBand Y a) ∧
    (a:ℝ)*harmonicMass (primeBand Y a) ≤ 8 := by
  have hx : Y ≤ Y^a := Nat.le_pow ha
  have hv := h.dyadic hy hx n
  rw [←hn,←pow_succ,Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one,
    Nat.cast_pow,Real.log_pow] at hv
  have hp : 0 < n := Nat.pos_of_ne_zero (fun he => by simp [he] at hn; omega)
  have hl : Real.log Y ≤ n := by
    rw [hn,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have hu : (n:ℝ) ≤ 2*Real.log Y := by
    rw [hn,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    nlinarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2),Nat.cast_nonneg (α:=ℝ) n]
  have h₁ := mul_le_mul_of_nonneg_right hl (mul_nonneg
    (by positivity : 0 ≤ (a:ℝ)+1) (mass_pos (primeBand Y a)))
  have h₂ := mul_le_mul_of_nonneg_right hu (mul_nonneg
    (Nat.cast_nonneg (α:=ℝ) a) (mass_pos (primeBand Y a)))
  have hn₀ : 0 < (n:ℝ) := by positivity
  unfold primeBand at *
  constructor <;> apply le_of_mul_le_mul_left _ hn₀ <;>
    linarith only [h₁,h₂,hv.1,hv.2]

def smallMass := (3000000:ℝ)⁻¹
lemma smallMass_pos : 0 < smallMass := by unfold smallMass; positivity

lemma Supply.band_min (h : Supply Y) (hy : 2 ≤ Y) (hn : Y = 2^n) (ha : 1 ≤ a) (hb : a ≤ 29000) :
    smallMass ≤ harmonicMass (primeBand Y a) := by
  have h₀ : 100*((a:ℝ)+1) ≤ 3000000 := by
    linarith [show (a:ℝ) ≤ 29000 by exact_mod_cast hb]
  unfold smallMass
  rw [inv_le_iff_one_le_mul₀ (by norm_num),mul_comm]
  exact (h.band hy hn ha).1.trans (mul_le_mul_of_nonneg_right h₀ (mass_pos _))

end EG05
end
