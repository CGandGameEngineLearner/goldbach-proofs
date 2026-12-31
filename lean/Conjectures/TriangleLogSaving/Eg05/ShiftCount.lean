import Conjectures.TriangleLogSaving.Eg05.TripleCut
import Conjectures.TriangleLogSaving.Eg05.Band

open Finset OGPLongProof.High
open scoped Classical BigOperators
noncomputable section
namespace EG05.Uniform

abbrev Shift := ℤ × ℕ × ℕ
def shifts (M : ℕ) : Finset Shift := (sym M).erase 0 ×ˢ Icc 1 M ×ˢ Icc 1 M
def offset (p : Shift) := p.1*(p.2.1:ℤ)*(p.2.2:ℤ)

variable {M W : ℕ} {p : Shift}

lemma shifts_card (M : ℕ) : (shifts M).card = 2*M^3 := by
  have hz : (0:ℤ) ∈ sym M := mem_Icc.mpr (by omega)
  rw [shifts,card_product,card_product,Nat.card_Icc,card_erase_of_mem hz,sym_card]
  simp; ring

lemma shifts_ne (h : Span M W) : (shifts M).Nonempty := by
  have := h.mpos
  rw [←card_pos,shifts_card]
  positivity

lemma shift_mem (hp : p ∈ shifts M) :
    p.1 ≠ 0 ∧ p.1 ∈ sym M ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ M ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ M := by
  simp only [shifts,mem_product,mem_erase,mem_Icc] at hp
  tauto

lemma offset_abs (p : Shift) :
    (offset p).natAbs = p.1.natAbs * p.2.1 * p.2.2 := by simp [offset,Int.natAbs_mul]

lemma offset_bound (hp : p ∈ shifts M) : 0 < (offset p).natAbs ∧ (offset p).natAbs ≤ M^3 := by
  obtain ⟨hn,ha,hb,hc,hd,he⟩ := shift_mem hp
  have h₁ : p.1.natAbs ≤ M := by have := mem_Icc.mp ha; omega
  rw [offset_abs]
  exact ⟨Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr hn) hb) hd,
    (Nat.mul_le_mul (Nat.mul_le_mul h₁ hc) he).trans_eq (by ring)⟩

lemma offset_range : ∀ p ∈ shifts M, offset p ∈ sym (M^3) := by
  intro i hi
  have := (offset_bound hi).2
  exact mem_Icc.mpr (by omega)

lemma offset_count (h : Span M W) (t : ℤ) :
    ((shifts M).filter (fun p => offset p = t)).card ≤ W^2 := by
  let S := (shifts M).filter (fun p => offset p = t)
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with he|⟨p,hp⟩
  · simp [he]
  obtain ⟨hm,es⟩ := mem_filter.mp hp
  have hu := offset_bound hm
  rw [es] at hu
  have hq := h.tau t.natAbs hu.1 (hu.2.trans (Nat.pow_le_pow_right h.mpos (by decide)))
  refine le_trans (b:= (t.natAbs.divisors ×ˢ t.natAbs.divisors).card) ?_
    (by rw [card_product,sq]; exact Nat.mul_le_mul hq hq)
  apply card_le_card_of_injOn Prod.snd
  · intro i hi
    have hi' := (mem_filter.mp hi).2
    have e := (congrArg Int.natAbs hi'.symm).trans (offset_abs i)
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr
      ⟨by rw [e]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _,hu.1.ne'⟩,
      Nat.mem_divisors.mpr ⟨by rw [e]; exact dvd_mul_left _ _,hu.1.ne'⟩⟩
  · rintro ⟨i,a,b⟩ hi ⟨j,c,d⟩ hj eq
    change (a,b) = (c,d) at eq
    have he := ((mem_filter.mp hi).2).trans ((mem_filter.mp hj).2.symm)
    obtain ⟨_,_,ha,_,hb,_⟩ := shift_mem (mem_filter.mp hi).1
    cases eq
    dsimp only [offset] at he
    dsimp only at ha hb
    have : i = j := mul_right_cancel₀ (by omega : (a:ℤ) ≠ 0)
      (mul_right_cancel₀ (by omega : (b:ℤ) ≠ 0) he)
    rw [this]

lemma shift_cost (h : Span M W) (f : ℤ → ℝ) :
    (∑ p ∈ shifts M, oct M f (offset p)) ≤
      (W:ℝ)^2 * ∑ u ∈ sym (M^3), oct M f u := by
  rw [←sum_fiberwise_of_maps_to offset_range,mul_sum]
  refine sum_le_sum fun t _ => ?_
  have he := offset_count h t
  refine (sum_le_card_nsmul _ _ (oct M f t)
    (fun i hi => le_of_eq (congrArg (oct M f) (mem_filter.mp hi).2))).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (oct_nonneg ..)

lemma shift_cut (h : Span M W) {f : ℤ → ℝ} {A B C : Shift → ℤ → ℤ → ℝ}
    (ha : ∀ p, Bdd (A p)) (hb : ∀ p, Bdd (B p)) (hc : ∀ p, Bdd (C p))
    (hg : (∑ u ∈ sym (M^3), oct M f u) ≤ (↑(8*M^3:ℕ):ℝ) * ((W:ℝ)^1000)⁻¹) :
    (∑ p ∈ shifts M, |cut M (offset p) f (A p) (B p) (C p)|) ≤
      2*(M:ℝ)^3*((W:ℝ)^100)⁻¹ := by
  let F : Shift → ℝ := fun p => |cut M (offset p) f (A p) (B p) (C p)|
  have hn := shifts_ne h
  have hE := (mean_pow hn (f:=F) (fun _ _ => abs_nonneg _) 8).trans
    (expect_le_expect fun p _ => cut_bound h.mpos (offset p) f (ha p) (hb p) (hc p))
  have h0 : 0 < (M:ℝ) := by exact_mod_cast h.mpos
  have hw : 100 ≤ (W:ℝ) := by exact_mod_cast h.wide
  have hw0 : 0 < (W:ℝ) := by linarith
  have hm := h.mpos
  have h' : (𝔼 p ∈ shifts M, F p) ≤ ((W:ℝ)^100)⁻¹ := by
    apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by positivity)
    apply hE.trans
    rw [expect_eq_sum_div_card,shifts_card,div_le_iff₀ (by positivity)]
    refine (shift_cost h f).trans ((mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_)
    push_cast
    rw [inv_pow,←pow_mul]
    have hi : (4:ℝ) * W^(100*8) ≤ (W:ℝ)^998 :=
      (mul_le_mul_of_nonneg_right (by linarith : (4:ℝ) ≤ W)
        (by positivity : 0 ≤ (W:ℝ)^(100*8))).trans ((pow_succ' _ _).symm.le.trans
          (pow_le_pow_right₀ (by linarith) (show 801 ≤ 998 by decide)))
    field_simp
    linarith only [hi]
  rw [expect_eq_sum_div_card,div_le_iff₀ (by exact_mod_cast card_pos.mpr hn),
    shifts_card] at h'
  push_cast at h'
  exact h'.trans_eq (by ring)

end EG05.Uniform
end
