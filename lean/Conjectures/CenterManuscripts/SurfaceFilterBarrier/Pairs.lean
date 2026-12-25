import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Base

namespace SFB
noncomputable section

open SurfaceCore SurfaceGrowthGap Finset
def box (n : ℕ) := Icc 1 n ×ˢ Icc 1 n
def pairs (n : ℕ) := (box n).filter fun p => Nat.Coprime p.1 p.2
def multiples (n k : ℕ) := (box (n/k)).image fun p => (k*p.1,k*p.2)
lemma box_card (n : ℕ) : (box n).card = n^2 := by simp [box,Nat.card_Icc,pow_two]

lemma cover (n : ℕ) : box n ⊆ pairs n ∪ (Ico 2 (n+1)).biUnion (multiples n) := by
  rintro ⟨a,b⟩ hab
  by_cases hc : a.Coprime b
  · exact mem_union_left _ (mem_filter.mpr ⟨hab,hc⟩)
  simp only [box,mem_product,mem_Icc] at hab
  let k := a.gcd b
  have ha : k ≤ a := Nat.gcd_le_left b hab.1.1
  have hb : k ≤ b := Nat.gcd_le_right a hab.2.1
  have hk : 0 < k := Nat.gcd_pos_of_pos_left _ hab.1.1
  change k ≠ 1 at hc
  refine mem_union_right _ (mem_biUnion.mpr ⟨k,mem_Ico.mpr (by omega),mem_image.mpr
    ⟨(a/k,b/k),mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos ha hk,Nat.div_le_div_right hab.1.2⟩,
      mem_Icc.mpr ⟨Nat.div_pos hb hk,Nat.div_le_div_right hab.2.2⟩⟩,?_⟩⟩)
  exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)) (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b))

lemma sigma (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Ico 2 (n+1), 1/(k:ℝ)^2 ≤ 3/4 - 1/(n:ℝ) := by
  induction n,hn using Nat.le_induction with
  | base => norm_num [sum_Ico_succ_top]
  | succ n hn ih =>
    rw [sum_Ico_succ_top (by omega),Nat.cast_succ]
    have hh : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hx : 1/((n:ℝ)+1)^2 ≤ 1/n - 1/((n:ℝ)+1) := by
      field_simp; linarith
    linarith

lemma many (n : ℕ) (hn : 2 ≤ n) : (n:ℝ)^2 / 4 ≤ (pairs n).card := by
  have h : n^2 ≤ (pairs n).card + ∑ k ∈ Ico 2 (n+1), (n/k)^2 := by
    rw [← box_card]
    refine (card_le_card (cover n)).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      (card_biUnion_le.trans (sum_le_sum fun k _ => ?_)) _))
    rw [← box_card];exact card_image_le
  have h' : (n:ℝ)^2 ≤ (pairs n).card + ∑ k ∈ Ico 2 (n+1), ((n/k:ℕ):ℝ)^2 := by exact_mod_cast h
  have hs : ∑ k ∈ Ico 2 (n+1), ((n/k:ℕ):ℝ)^2 ≤ (n:ℝ)^2 * (3/4) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((sigma n hn).trans (sub_le_self _ (by positivity))) (sq_nonneg _))
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    apply le_trans (pow_le_pow_left₀ (by positivity) Nat.cast_div_le 2)
    rw [div_pow,mul_one_div]
  linarith

lemma exp_pair {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (w : Word) :
    expVec (i::w) i + 1 = (expVec w j + 1) + (expVec w k + 1) := by
  rw [expVec_cons_self]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [othSum] at hij hik hjk ⊢ <;> omega

lemma word_of_pair {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    ∃ w : Word, Reduced (i::w) ∧ expVec w j+1 = a ∧ expVec w k+1 = b := by
  rcases lt_trichotomy a b with h|h|h
  · obtain ⟨w,hw,h1,h2⟩ := word_of_pair hik.symm hjk.symm hij (b-a) a (by omega) ha
      ((Nat.coprime_sub_self_right h.le).mpr hc).symm
    refine ⟨k::w,reduced_cons hw (by simp [hik]),?_,?_⟩
    · rw [expVec_cons_ne _ _ hjk];exact h2
    · rw [exp_pair hik.symm hjk.symm hij];omega
  · subst b
    have := Nat.coprime_self a |>.mp hc
    exact ⟨[],reduced_singleton _,by simp [expVec,this],by simp [expVec,this]⟩
  · obtain ⟨w,hw,h1,h2⟩ := word_of_pair hij.symm hjk hik (a-b) b (by omega) hb
      ((Nat.coprime_sub_self_left h.le).mpr hc)
    refine ⟨j::w,reduced_cons hw (by simp [hij]),?_,?_⟩
    · rw [exp_pair hij.symm hjk hik];omega
    · rw [expVec_cons_ne _ _ hjk.symm];exact h2
termination_by a+b

end
end SFB

