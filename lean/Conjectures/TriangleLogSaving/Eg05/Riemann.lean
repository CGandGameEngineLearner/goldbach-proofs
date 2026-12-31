import Conjectures.TriangleLogSaving.Eg05.BilinearMinor

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05.Fourier

variable {L X R B Q : ℕ} [NeZero L]

def series (X : ℕ) (t : ZMod L) (b : ℕ) :=
  ∑ i ∈ range X, wave t ((b:ℤ)*(i+1))

lemma series_norm (X : ℕ) (t : ZMod L) (b : ℕ) :
    ‖series X t b‖ = ‖geom t X b‖ := by
  simp only [series,geom,mul_add,mul_one,wave_add,←sum_mul,norm_mul,norm_wave,mul_one]

lemma blocks_formula (F : ℕ → ℂ) (n b : ℕ) :
    ∑ i ∈ range (n*b), F i = ∑ j ∈ range n, ∑ i ∈ range b, F (j*b+i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

lemma wave_chord (t : ZMod L) (v : ℤ) (he : (v:ZMod L) = t)
    (hh : |v| * (Q:ℤ) ≤ L) {a c : ℤ} {b : ℕ} (hb : |a-c| ≤ b) :
    ‖wave t a - wave t c‖*(Q:ℝ) ≤ 8*b := by
  have he₁ : wave t a - wave t c = (wave t (a-c)-1)*wave t c := by
    rw [sub_mul,one_mul,←wave_add,sub_add_cancel]
  have he₂ : wave t (a-c) = ZMod.stdAddChar (((a-c)*v:ℤ):ZMod L) := by
    rw [wave,Int.cast_mul,he]
  rw [he₁,norm_mul,norm_wave,mul_one,he₂]
  apply (mul_le_mul_of_nonneg_right (Approx.chord_upper _) (Nat.cast_nonneg Q)).trans
  rw [Int.cast_mul,abs_mul,div_mul_eq_mul_div,div_le_iff₀
    (by exact_mod_cast NeZero.pos L : 0 < (L:ℝ))]
  have hh' : |(v:ℝ)| * Q ≤ (L:ℝ) := by exact_mod_cast hh
  have hb' : |((a-c:ℤ):ℝ)| ≤ b := by exact_mod_cast hb
  have h := mul_le_mul hb' hh' (by positivity) (by positivity)
  linarith

lemma series_blocks (t : ZMod L) (v : ℤ) (he : (v:ZMod L) = t)
    (hh : |v| * (Q:ℤ) ≤ L) (n b : ℕ) :
    ‖(b:ℂ)*series n t b - series (n*b) t 1‖*Q ≤
      ((n:ℝ)*b)*(8*b) := by
  simp only [series,blocks_formula (fun i => wave t ((i:ℤ)+1)) n b,
    Nat.cast_one,one_mul,mul_sum,←sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le ..) (Nat.cast_nonneg Q)).trans
  rw [sum_mul, mul_assoc (n:ℝ)]
  apply (sum_le_card_nsmul _ _ ((b:ℝ)*(8*b)) ?_).trans_eq (by rw [card_range,nsmul_eq_mul])
  intro j _
  rw [show (b:ℂ)*wave t (b*(j+1)) = ∑ _i ∈ range b, wave t (b*(j+1)) by simp,
    ←sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le ..) (Nat.cast_nonneg Q)).trans
  rw [sum_mul]
  apply (sum_le_card_nsmul _ _ (8*(b:ℝ)) ?_).trans_eq (by rw [card_range,nsmul_eq_mul])
  intro i hi
  apply wave_chord t v he hh
  have := mem_range.mp hi
  push_cast
  rw [mul_add,mul_one,mul_comm (b:ℤ),abs_le]
  omega

def fluct (X : ℕ) (t : ZMod L) (b : ℕ) :=
  series (X/b) t b - (b:ℂ)⁻¹ * series X t 1

lemma series_tail (t : ZMod L) (X : ℕ) {b : ℕ} (hb : 0 < b) :
    ‖series (X/b*b) t 1 - series X t 1‖ ≤ b := by
  rw [norm_sub_rev]
  have he : series X t 1 = series (X/b*b) t 1 +
      ∑ i ∈ range (X % b), wave t (↑(X/b*b+i:ℕ)+1) := by
    have h : X/b*b+X % b = X := by rw [Nat.mul_comm,Nat.div_add_mod]
    conv_lhs => rw [←h]
    unfold series
    rw [sum_range_add]
    simp
  rw [he,add_sub_cancel_left]
  exact (norm_sum_le ..).trans (by simp; exact (Nat.mod_lt _ hb).le)

lemma fluct_near (t : ZMod L) (v : ℤ) (he : (v:ZMod L) = t)
    (hh : |v| * (Q:ℤ) ≤ L) (X : ℕ) {b : ℕ} (hb : 0 < b) :
    ‖fluct X t b‖*Q ≤ 8*(X:ℝ)+Q := by
  have h := series_blocks t v he hh (X/b) b
  have hle : (↑(X/b:ℕ):ℝ)*b ≤ X := by exact_mod_cast Nat.div_mul_le_self X b
  have h₁ := h.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  have h₂ := mul_le_mul_of_nonneg_right (series_tail t X hb) (Nat.cast_nonneg (α:=ℝ) Q)
  have h₃ := norm_sub_le_norm_sub_add_norm_sub ((b:ℂ)*series (X/b) t b)
    (series (X/b*b) t 1) (series X t 1)
  have h₄ : (b:ℝ)*‖fluct X t b‖ = ‖(b:ℂ)*series (X/b) t b - series X t 1‖ := by
    rw [←Complex.norm_natCast,←norm_mul,fluct,mul_sub,←mul_assoc,mul_inv_cancel₀
      (by exact_mod_cast hb.ne_zero),one_mul]
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hb : 0 < (b:ℝ))
  rw [←mul_assoc,h₄]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg Q)]

end EG05.Fourier
end
