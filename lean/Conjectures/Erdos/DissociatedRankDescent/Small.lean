import Mathlib
import Conjectures.Erdos.DissociatedRankDescent.Parity
import Conjectures.Erdos.DissociatedRankDescent.Mirror
import Conjectures.Erdos.DissociatedRankDescent.OddMass
import Conjectures.Erdos.DissociatedRankDescent.Tiny

/-! Bounding the size of a one-dimensional fibre by its dissociation number.
The estimates are uniform in the underlying rational vector space. -/

namespace RankDescent
open Finset

/-- Sum the odd layers of consecutive primitive sets. -/
def layerCap : ℕ → ℕ
  | 0 => 0
  | n + 1 => layerCap n + (if n + 1 = 3 then 4 else oddCount (n+1) / 2)

private theorem positive_cap (r : ℕ) (P : Finset ℤ) (hp : ∀ a ∈ P, 0 < a)
    (hd : dim P ≤ r) : P.card ≤ layerCap r := by
  induction r generalizing P with
  | zero =>
    rcases P.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · exact Nat.zero_le _
    exact False.elim ((not_lt_of_ge hd) (dim_pos P ⟨a, ha, (hp a ha).ne'⟩))
  | succ r ih =>
    rcases P.eq_empty_or_nonempty with rfl|hne
    · exact Nat.zero_le _
    obtain ⟨O,E,ho,he,hc,hdo,hde⟩ := split_positive P hp hne
    have hl := ih E he (by omega)
    rw [← hc, add_comm, layerCap]
    refine Nat.add_le_add hl ?_
    split
    · apply odd_three O ho; omega
    · have hu := (odd_dim_count O ho).trans (oddCount_mono (hdo.trans hd))
      omega

theorem layer_bound {E : Type} [AddCommGroup E] [Module ℚ E] (A : Finset E)
    (hp : ∀ i ∈ A, ∀ j ∈ A, i ≠ -j) : A.card ≤ layerCap (dim A) := by
  classical
  obtain ⟨P,hP,hc,hd⟩ := positive_model A hp
  exact hc.trans (positive_cap _ P hP hd)

/-- The uniform ternary count suffices once p reaches eight. -/
private theorem large_discount (p : ℕ) (hp : 8 ≤ p) :
    2 * 3^p + 2^(p-1) ≤ (2^(p-1))^2 := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show n+1-1 = n-1+1 by omega, pow_succ 3, pow_succ 2]
    nlinarith

private lemma discount_small {m P : ℝ} (hm : 1 ≤ m) (h : (m+1)^2 ≤ 4*m*P)
    (x : ℝ) : (1+x*m)*(1-x) ≤ P := by
  apply le_of_mul_le_mul_left _ (show 0 < 4*m by linarith)
  linarith only [h, sq_nonneg (2*x*m+1-m)]

private lemma discount_mid {m P x W y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hw : m ≤ W) (hxy : x ≤ y) (hy : 1 + 2*y*W ≤ W) (hW : 0 ≤ W)
    (he : (1+y*W)*(1-y) ≤ P) : (1+x*m)*(1-x) ≤ P := by
  refine le_trans (b := (1+x*W)*(1-x)) ?_ ?_
  · gcongr
  have h0 : 0 ≤ W - 1 - (x+y)*W := by nlinarith
  linarith only [he, mul_nonneg (sub_nonneg.mpr hxy) h0]

private lemma disc_square {m P : ℝ} (hm : 1 ≤ m) (h : m+1 ≤ 2*P)
    (hp : 1 ≤ P) : (m+1)^2 ≤ 4*m*P := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hp)]

private lemma disc_interval {m M P D : ℝ} (hm : 1 ≤ m) (hM : m ≤ M)
    (hl : D ≤ P) (hu : (M+1)^2 ≤ 4*M*D) : (m+1)^2 ≤ 4*m*P := by
  have h0 : 0 < m := by linarith
  have h' : 1 ≤ m*M := hm.trans (le_mul_of_one_le_right h0.le (hm.trans hM))
  apply le_of_mul_le_mul_left _ (h0.trans_le hM)
  have hD : (M+1)^2 ≤ 4*M*P := hu.trans (mul_le_mul_of_nonneg_left hl (by linarith))
  linarith only [mul_le_mul_of_nonneg_left hD h0.le,
    mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr h')]

private lemma disc_low {p m : ℕ} (hp : 1 ≤ p) (hp' : p ≤ 3)
    (hm : 1 ≤ m) (hs : m ≤ layerCap p) :
    ((m : ℝ)+1)^2 ≤ 4*m*2^(p-1) := by
  interval_cases p <;> norm_num [layerCap,oddCount,pair] at hs ⊢ <;> interval_cases m <;> norm_num

/-- Below the large-reward threshold the affine cost is always available. -/
theorem affordable {p m t : ℕ} (ht : 5 ≤ t) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hs : m ≤ layerCap p) (hb : 2*m+1 ≤ 3^p)
    (hP : (2 : ℝ)^(p-1) < 2*((t : ℝ)-1)) :
    let x := 2 / ((t : ℝ)-1)
    (1+x*m)*(1-x) ≤ (2 : ℝ)^(p-1) := by
  intro x
  have ht' : (5 : ℝ) ≤ t := by exact_mod_cast ht
  have hd : 0 < (t : ℝ)-1 := by linarith
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1 := by unfold x; rw [div_le_iff₀ hd]; linarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  by_cases hl : p ≤ 3
  · exact discount_small hm' (disc_low hp hl hm hs) _
  by_cases hh : 8 ≤ p
  · have hlarge : (2 : ℝ)*3^p + 2^(p-1) ≤ ((2 : ℝ)^(p-1))^2 := by
      exact_mod_cast large_discount p hh
    have hb' : 2*(m : ℝ)+1 ≤ 3^p := by exact_mod_cast hb
    have hs' : x * 2^(p-1) ≤ 4 := by
      unfold x
      rw [div_mul_eq_mul_div, div_le_iff₀ hd]
      linarith
    refine le_trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ hx)) ?_
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2^(p-1) by positivity)
    linarith only [mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg m), hb', hlarge]
  have hℕ : (2 : ℕ)^(p-1) + 2 < 2*t := by
    have h : (2 : ℝ)^(p-1) + 2 < 2*t := by linarith
    exact_mod_cast h
  have hmin : 4 ≤ p := by omega
  have hmax : p ≤ 7 := by omega
  interval_cases p
  · norm_num [layerCap,oddCount,pair] at hs hℕ
    have ht0 : (5 : ℝ) ≤ (t : ℝ)-1 := by
      have hu : 6 ≤ t := by omega
      exact le_sub_iff_add_le.mpr (by exact_mod_cast hu)
    refine discount_mid hx hx' (W := 27) (y := 2/5) ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    · exact_mod_cast (show m ≤ 27 by omega)
    · unfold x; rw [div_le_iff₀ hd]; linarith
  · norm_num [layerCap,oddCount,pair] at hs hℕ
    have ht0 : (9 : ℝ) ≤ (t : ℝ)-1 := by
      have hu : 10 ≤ t := by omega
      exact le_sub_iff_add_le.mpr (by exact_mod_cast hu)
    refine discount_mid hx hx' (W := 88) (y := 2/9) ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    · exact_mod_cast (show m ≤ 88 by omega)
    · unfold x; rw [div_le_iff₀ hd]; linarith
  · norm_num [layerCap,oddCount,pair] at hs hℕ
    have ht0 : (17 : ℝ) ≤ (t : ℝ)-1 := by
      have hu : 18 ≤ t := by omega
      exact le_sub_iff_add_le.mpr (by exact_mod_cast hu)
    refine discount_mid hx hx' (W := 270) (y := 2/17) ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    · exact_mod_cast (show m ≤ 270 by omega)
    · unfold x; rw [div_le_iff₀ hd]; linarith
  · norm_num [layerCap,oddCount,pair] at hb hℕ
    have ht0 : (33 : ℝ) ≤ (t : ℝ)-1 := by
      have hu : 34 ≤ t := by omega
      exact le_sub_iff_add_le.mpr (by exact_mod_cast hu)
    refine discount_mid hx hx' (W := 1093) (y := 2/33) ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    · exact_mod_cast (show m ≤ 1093 by omega)
    · unfold x; rw [div_le_iff₀ hd]; linarith

/-- For the light directions, either the full price works or the tangent
construction has price at most one. -/
theorem light_options {p m t : ℕ} (ht : 5 ≤ t) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hs : m ≤ layerCap p)
    (hlight : let x := 2 / ((t : ℝ)-1)
              (1+x*m)*(1-x) ≤ 2*((t : ℝ)-1)) :
    let x := 2 / ((t : ℝ)-1)
    ((m : ℝ)+1)^2 ≤ 4*m*2^(p-1) ∨ 1+x*m ≤ m*(1-x) := by
  intro x
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  by_cases hl : p ≤ 3
  · exact Or.inl (disc_low hp hl hm hs)
  have hp' : 4 ≤ p := by omega
  have hd : (8 : ℝ) ≤ 2^(p-1) := by
    exact (show (8 : ℝ) ≤ 2^3 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (show 3 ≤ p-1 by omega))
  by_cases hw : m ≤ 27
  · exact Or.inl (disc_interval hm' (by exact_mod_cast hw : (m : ℝ) ≤ 27) hd (by norm_num))
  by_cases he : t = 5
  · subst t
    norm_num at hlight
    have hp5 : 5 ≤ p := by
      by_contra! h
      obtain rfl : p = 4 := by omega
      norm_num [layerCap,oddCount,pair] at hs
      omega
    have hd' := (show (16 : ℝ) ≤ 2^4 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (show 4 ≤ p-1 by omega))
    exact Or.inl (disc_interval hm' (M := 30) (by linarith) hd' (by norm_num))
  have ht' : (6 : ℝ) ≤ t := by exact_mod_cast (show 6 ≤ t by omega)
  have hx : x ≤ 2/5 := by
    unfold x
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < t - 1)]
    linarith
  have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
  right
  nlinarith

/-- Numerical conditions on the actual reward P for a fibre of weight m. -/
structure Admissible (x R m P : ℝ) : Prop where
  small : P < R → (1+x*m)*(1-x) ≤ P
  light : (1+x*m)*(1-x) ≤ R → (m+1)^2 ≤ 4*m*P ∨ 1+x*m ≤ m*(1-x)

theorem admissible_dim {E : Type} [AddCommGroup E] [Module ℚ E] {t : ℕ} (ht : 5 ≤ t)
    (A : Finset E) (hv : ∀ i ∈ A, i ≠ 0) (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ -j)
    (hm : 0 < A.card) :
    Admissible (2 / ((t : ℝ)-1)) (2*((t : ℝ)-1)) A.card (2^(dim A-1)) := by
  obtain ⟨i,hi⟩ := card_pos.mp hm
  have hp := dim_pos A ⟨i,hi,hv i hi⟩
  have hl := layer_bound A hs
  exact ⟨affordable ht hp hm hl (dim_ternary A hv hs), light_options ht hp hm hl⟩

end RankDescent
