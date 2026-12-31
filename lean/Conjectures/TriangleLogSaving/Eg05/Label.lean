import Conjectures.TriangleLogSaving.Eg05.Raise
import Conjectures.TriangleLogSaving.Eg05.Centered
import Mathlib.NumberTheory.Harmonic.Bounds

open Finset OGPLongProof.High
open scoped Classical BigOperators
noncomputable section
namespace EG05.Uniform
open Fourier

def harmonicMass (D : Finset ℕ) := ∑ b ∈ D, (b:ℝ)⁻¹
def hit (k n : ℕ) : ℝ := if 0 < n ∧ k ∣ n then 1 else 0
def actual (k : ℕ) (D : Finset ℕ) (n : ℕ) := ∑ b ∈ D, hit (k*b) n
def smoothMass (k : ℕ) (D : Finset ℕ) (n : ℕ) := hit k n * harmonicMass D
def spread (X : ℕ) (U : Finset ℕ) (F : ℕ → ℝ) (z : ℤ) : ℝ :=
  if z ∈ segment X then ∑ a ∈ U, if a ∣ z.toNat then F (z.toNat/a) else 0 else 0

def label (M k : ℕ) (U D : Finset ℕ) := spread (2*M^3) U (actual k D)
def model (M k : ℕ) (U D : Finset ℕ) := spread (2*M^3) U (smoothMass k D)
def err (M W k : ℕ) (U D : Finset ℕ) := shrink W (label M k U D) - shrink W (model M k U D)

variable {M W X N k n : ℕ} [NeZero N] {U D : Finset ℕ}

lemma mass_pos (D : Finset ℕ) : 0 ≤ harmonicMass D := sum_nonneg fun _ _ => by positivity

lemma mass_small (h : Span M W) (hd : ∀ b ∈ D, 0 < b ∧ b ≤ M^6) :
    harmonicMass D ≤ (W:ℝ)^2 := by
  have hh := harmonic_le_one_add_log (M^6)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum,Nat.cast_pow,Real.log_pow] at hh
  simp only [Rat.cast_inv,Rat.cast_natCast] at hh
  apply (sum_le_sum_of_subset_of_nonneg
    (show D ⊆ Icc 1 (M^6) from fun b hb => mem_Icc.mpr (hd _ hb))
    (fun _ _ _ => by positivity : ∀ b ∈ Icc 1 (M^6), b ∉ D → 0 ≤ (b:ℝ)⁻¹)).trans
  have hw : (100:ℝ) ≤ W := by exact_mod_cast h.wide
  norm_num at hh
  nlinarith [h.small_log]

lemma sizeX (h : Span M W) : 2*M^3 ≤ M^6 := by
  have hm := h.mpos
  have : 2 ≤ M^3 := (show 2 ≤ M by have := h.wide; have := h.wm; omega).trans (Nat.le_pow (by decide))
  exact (Nat.mul_le_mul_right (M^3) this).trans_eq (by ring)

lemma actual_hits (k : ℕ) (D : Finset ℕ) (hn : 0 < n) :
    actual k D n = ((D.filter (fun b => k*b ∣ n)).card:ℝ) := by
  simp only [actual,hit,hn,true_and,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma actual_nonneg (k : ℕ) (D : Finset ℕ) (n : ℕ) : 0 ≤ actual k D n :=
  sum_nonneg fun _ _ => by unfold hit; split_ifs <;> simp

lemma smooth_nonneg (k : ℕ) (D : Finset ℕ) (n : ℕ) : 0 ≤ smoothMass k D n :=
  mul_nonneg (by unfold hit; split_ifs <;> simp) (mass_pos _)

lemma actual_small (h : Span M W) (k : ℕ) (D : Finset ℕ) (hn : n ≤ 2*M^3) :
    actual k D n ≤ (W:ℝ)^2 := by
  by_cases hz : n = 0
  · simp [hz,actual,hit]
  have hp : 0 < n := Nat.pos_of_ne_zero hz
  rw [actual_hits k D hp]
  have hu : D.filter (fun b => k*b ∣ n) ⊆ n.divisors := fun b hb =>
    Nat.mem_divisors.mpr ⟨(dvd_mul_left b k).trans (mem_filter.mp hb).2,hz⟩
  exact_mod_cast (card_le_card hu).trans ((h.tau n hp (hn.trans (sizeX h))).trans
    (Nat.le_pow (show 0 < 2 by decide)))

lemma smooth_small (h : Span M W) (hd : ∀ b ∈ D, 0 < b ∧ b ≤ M^6)
    (k n : ℕ) : smoothMass k D n ≤ (W:ℝ)^2 := by
  unfold smoothMass hit
  split_ifs
  · rw [one_mul]; exact mass_small h hd
  · simp

lemma spread_nonneg {F : ℕ → ℝ} (h : ∀ n, 0 ≤ F n) (X : ℕ) (U : Finset ℕ) (z : ℤ) :
    0 ≤ spread X U F z := by
  unfold spread
  split_ifs
  · exact sum_nonneg fun i _ => by split_ifs; exact h _; exact le_rfl
  · exact le_rfl

lemma spread_cap (h : Span M W) (U : Finset ℕ) {F : ℕ → ℝ}
    (hf : ∀ n ≤ 2*M^3, F n ≤ (W:ℝ)^2) (z : ℤ) :
    spread (2*M^3) U F z ≤ (W:ℝ)^3 := by
  unfold spread
  split_ifs with hz
  · have h₀ := mem_Icc.mp hz
    have hp : 0 < z.toNat := by omega
    have hu : z.toNat ≤ 2*M^3 := by omega
    have hh : U.filter (fun a => a ∣ z.toNat) ⊆ z.toNat.divisors := fun _ ha =>
      Nat.mem_divisors.mpr ⟨(mem_filter.mp ha).2,hp.ne'⟩
    have hc := (card_le_card hh).trans (h.tau _ hp (hu.trans (sizeX h)))
    rw [←sum_filter]
    apply (sum_le_card_nsmul _ _ ((W:ℝ)^2) (fun a _ =>
      hf _ ((Nat.div_le_self _ _).trans hu))).trans
    rw [nsmul_eq_mul,pow_succ' _ 2]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  · positivity

lemma trim (h : Span M W) {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ (W:ℝ)^3)
    (hy : 0 ≤ y) (hy' : y ≤ (W:ℝ)^3) :
    |x/(W:ℝ)^5 - y/(W:ℝ)^5| ≤ 1 := by
  have hp : 1 ≤ (W:ℝ) := by exact_mod_cast h.pos
  have ht := pow_le_pow_right₀ hp (show 3 ≤ 5 by decide)
  rw [←sub_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ (W:ℝ)^5)]
  exact div_le_one_of_le₀ (abs_le.mpr (by constructor <;> linarith)) (by positivity)

lemma label_tame (h : Span M W) (k : ℕ) (U D : Finset ℕ) :
    Tame (shrink W (label M k U D)) := by
  intro z
  simpa only [zero_div,sub_zero,shrink,label,model] using trim h
    (spread_nonneg (actual_nonneg k D) _ _ _) (spread_cap h U (fun _ hn => actual_small h k D hn) z)
    le_rfl (by positivity)

lemma model_tame (h : Span M W) (hd : ∀ b ∈ D, 0 < b ∧ b ≤ M^6) (k : ℕ) (U : Finset ℕ) :
    Tame (shrink W (model M k U D)) := by
  intro z
  simpa only [zero_div,sub_zero,shrink,label,model] using trim h
    (spread_nonneg (smooth_nonneg k D) _ _ _) (spread_cap h U (fun n _ => smooth_small h hd k n) z)
    le_rfl (by positivity)

lemma err_small (h : Span M W) (hd : ∀ b ∈ D, 0 < b ∧ b ≤ M^6) (k : ℕ) (U : Finset ℕ) :
    Limited (2*M^3) (err M W k U D) where
  one z := trim h (spread_nonneg (actual_nonneg k D) _ _ _)
    (spread_cap h U (fun _ hn => actual_small h k D hn) z)
    (spread_nonneg (smooth_nonneg k D) _ _ _)
    (spread_cap h U (fun n _ => smooth_small h hd k n) z)
  gone z hz := by simp [err,shrink,label,model,spread,hz]

end EG05.Uniform
end
