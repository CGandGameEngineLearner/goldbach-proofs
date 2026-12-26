import Conjectures.Collatz.InverseSublinearBias.Horizon

noncomputable section
open Finset
namespace SubBias

def shadeC (r : ℕ) := 48*horizon r^2
def shade (p : ℝ) (r : ℕ) (D S : ℝ) (t : ℕ) :=
  6*D/S+shadeC r*D^2/(tau p t)^2

variable {r t n N i j m l s : ℕ} {p D S x y : ℝ}

lemma shadeC_ge (r : ℕ) : 9 ≤ shadeC r := by
  unfold shadeC horizon
  nlinarith [reach_one r]
lemma shadeC_pos (r : ℕ) : 0 < shadeC r := by linarith [shadeC_ge r]

lemma shade_nonneg (hd : 0 ≤ D) (hs : 0 ≤ S) (p : ℝ) (r t : ℕ) : 0 ≤ shade p r D S t := by
  have := shadeC_pos r
  unfold shade
  positivity

lemma weight_sum (hr : 0 < r) (hd : 0 ≤ D) (l : ℕ) :
    ((l:ℝ)+1)^2 ≤ 2*∑ j ∈ range (l+1), (r+D+r*j : ℝ) := by
  have h1 : ((l:ℝ)+1)^2 ≤ 2*∑ j ∈ range (l+1), ((j:ℝ)+1) := by
    induction l with
    | zero => norm_num
    | succ l ih =>
      rw [sum_range_succ,Nat.cast_succ]
      linarith only [ih]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply sum_le_sum
  intro j _
  nlinarith [show (1:ℝ) ≤ r by exact_mod_cast hr,Nat.cast_nonneg (α:=ℝ) j]

lemma head_large (hp : 0 ≤ p) (hq : p ≤ 1) (hd : 0 < D) (hS : D ≤ S)
    (h : V p r n l (r+D) x ≤ 6*D^2) :
    V p r n l S x ≤ 6*D*S := by
  have hS' := hd.le.trans hS
  apply le_of_mul_le_mul_left _ hd
  refine (V_scale hp hq hd hS r n l x).trans ?_
  exact (mul_le_mul_of_nonneg_left h hS').trans_eq (by ring)

lemma tail_average (hp : 0 ≤ p) (hq : p ≤ 1) (hr : 0 < r) (hd : 0 < D)
    (hs : Safe p D r n N) (hx : Level m x)
    (hl : r*l ≤ m) (hN : l ≤ N) (hh : V p r n l (r+D) x ≤ 6*D^2) :
    (V p r n N (m+D) x - 6*D*(m+D))*((l:ℝ)+1)^2 ≤
      48*((m:ℝ)+D)^2*D^2 := by
  let S := (m:ℝ)+D
  let a := V p r n N S x - 6*D*S
  have hd' : D ≤ S := le_add_of_nonneg_left (by positivity)
  have hs' := hd.le.trans hd'
  have h1 (i : ℕ) (hi : i ≤ l) : a ≤ (2*S)^2*U p r n i x := by
    have hi' : (r:ℝ)*i ≤ m := by exact_mod_cast (Nat.mul_le_mul_left r hi).trans hl
    have h2 := V_tail hp hq hd.le hs hx (hi.trans hN)
    have h3 := (V_mono hp hq hs' hi r n x).trans (head_large hp hq hd hd' hh)
    have h4 : (S+r*i)^2 * U p r n i x ≤ (2*S)^2 * U p r n i x :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (by unfold S; linarith) _) (U_nonneg hp hq ..)
    unfold a S at *
    linarith only [h2,h3,h4]
  change a*_ ≤ 48*S^2*D^2
  rcases le_total a 0 with ha|ha
  · exact (mul_nonpos_of_nonpos_of_nonneg ha (by positivity)).trans (by positivity)
  calc
    _ ≤ 2*(∑ i ∈ range (l+1), (r+D+r*i)*a) := by
      rw [← sum_mul,← mul_assoc,mul_comm a]
      exact mul_le_mul_of_nonneg_right (weight_sum hr hd.le l) ha
    _ ≤ 2*((2*S)^2 * V p r n l (r+D) x) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [V,mul_sum]
      apply sum_le_sum
      intro i hi
      rw [mul_left_comm ((2*S)^2)]
      exact mul_le_mul_of_nonneg_left (h1 i (Nat.le_of_lt_succ (mem_range.mp hi))) (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ (2*S)^2)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

lemma shade_covers (hp : 0 < p) (hd : 0 < D) (hs : 0 < S)
    (ht : tau p t ≤ horizon r*((l:ℝ)+1)) {X : ℝ}
    (hu : (X - 6*D*S)*((l:ℝ)+1)^2 ≤ 48*S^2*D^2) :
    X ≤ S^2 * shade p r D S t := by
  have ht' := tau_pos hp.le t
  have he : S^2 * shade p r D S t =
      6*D*S + (48*S^2*D^2)*(horizon r)^2/(tau p t)^2 := by
    unfold shade shadeC
    field_simp
  rw [he,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  rcases le_total (X-6*D*S) 0 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)).trans (by positivity)
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht'.le ht 2) h).trans ?_
    rw [mul_pow,mul_comm (horizon r^2),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu (by positivity)

theorem comparison (hp : 0 < p) (hq : p < 1) (hr : 0 < r) (hD : (r:ℝ) ≤ D)
    (hs : Safe p D r n N) (hx : Level m x) (hy : Level r y)
    (hc : Close s x y) (hs1 : s ≤ t) (hs2 : t ≤ 2*s) (ht : t ≤ 2*m) :
    V p r n N (m+D) x ≤ (m+D)^2 * shade p r D (m+D) t := by
  have hd : 0 < D := (by positivity : (0:ℝ)<r).trans_le hD
  obtain ⟨l,hl,hu,hg⟩ := scale_length hp hq.le hs1 hs2 r
  apply shade_covers hp hd (by positivity) hu
  rcases le_total l N with h|h
  · rw [Nat.mul_assoc] at hl
    exact tail_average hp.le hq.le hr hd hs hx (by omega) h
      (V_head hp hq hr hD hs hy hc hg le_rfl h)
  · have he := head_large hp.le hq.le hd (le_add_of_nonneg_left (Nat.cast_nonneg m))
      (V_head hp hq hr hD hs hy hc hg h le_rfl)
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he)
      (sq_nonneg _)).trans (by positivity)

end SubBias
