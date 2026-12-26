import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Sym

noncomputable section
namespace Quarter
open Finset BH04
open scoped Classical
variable {E : Type} [Fintype E]

def gapSum (S : Finset (Finset E)) (c : Finset E → ℝ) (x y : E → Bool) :=
  ∑ J ∈ S, c J * ∏ i ∈ J, gap x y i

def subCoeff (c : Finset E → ℝ) (x y : E → Bool) (J : Finset E) :=
  c J * ∏ i ∈ J, gap x y i

lemma gapSum_eq (S : Finset (Finset E)) (c : Finset E → ℝ)
    (f : Finset E → ℕ) (n : ℕ) (x y w : E → Bool) :
    gapSum (initial S f n) c (switched w x y) (switched w y x) =
    syn (initial (active S x y) f n) (subCoeff c x y) w := by
  rw [syn,gapSum]
  refine (sum_subset (s₁ := initial (active S x y) f n) (s₂ := initial S f n) ?_ ?_).symm.trans ?_
  · exact fun J h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  · intro J hJ hn
    obtain ⟨hJ,hf⟩ := mem_filter.mp hJ
    have ha : ¬∀ i ∈ J, x i ≠ y i := fun h => hn (mem_filter.mpr ⟨mem_filter.mpr ⟨hJ,h⟩,hf⟩)
    push Not at ha
    obtain ⟨i,hi,he⟩ := ha
    have hz : gap (switched w x y) (switched w y x) i = 0 := by
      rw [gap_swap]; simp [gap,he]
    rw [prod_eq_zero hi hz,mul_zero]
  · refine sum_congr rfl fun J _ => ?_
    simp only [gap_swap,prod_mul_distrib,subCoeff,mul_assoc]

lemma gap_selector {l : ℕ} (S : Finset (Finset E)) (c : Finset E → ℝ)
    (hS : ∀ J ∈ S, J.card = l) (hc : ∀ J ∈ S, |c J| ≤ 1)
    (f : Finset E → ℕ) (n : (E → Bool) → ℕ) (x y : E → Bool) :
    probE coin (fun w => gapSum (initial S f (n (switched w x y))) c
        (switched w x y) (switched w y x) ^ 2) ≤ 32 * 3^l * (active S x y).card := by
  simp_rw [gapSum_eq]
  apply signed_prefix (active S x y) (subCoeff c x y)
  · exact fun J h => hS _ (mem_filter.mp h).1
  · intro J hJ
    rw [subCoeff,abs_mul,abs_prod]
    refine le_trans (mul_le_of_le_one_right (abs_nonneg _) ?_) (hc J (mem_filter.mp hJ).1)
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => gap_abs x y i)

lemma gap_bound (q : E → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (l : ℕ)
    (c : Finset E → ℝ) (hc : ∀ J ∈ (univ : Finset E).powersetCard l, |c J| ≤ 1)
    (f : Finset E → ℕ) (n : (E → Bool) → ℕ) :
    pairAvg q (fun x y => gapSum (initial (univ.powersetCard l) f (n x)) c x y ^ 2) ≤
      32 * (6 * ∑ i, q i)^l := by
  let S := (univ : Finset E).powersetCard l
  rw [pair_signs]
  calc _ ≤ pairAvg q (fun x y => 32 * 3^l * (active S x y).card) := by
          exact probE_mono hq fun x => probE_mono hq fun y =>
            gap_selector S c (fun J h => (mem_powersetCard.mp h).2) hc f n x y
    _ = 32 * 3^l * pairAvg q (fun x y => ((active S x y).card : ℝ)) := by
      simp only [pairAvg,probE_const_mul]
    _ ≤ 32 * 3^l * (2 * ∑ i, q i)^l :=
      mul_le_mul_of_nonneg_left (active_card_mean q hq l) (by positivity)
    _ = _ := by rw [mul_assoc,←mul_pow]; ring

lemma bern_prefix (q : E → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (l : ℕ)
    (c : Finset E → ℝ) (hc : ∀ J ∈ (univ : Finset E).powersetCard l, |c J| ≤ 1)
    (f : Finset E → ℕ) (n : (E → Bool) → ℕ) :
    probE q (fun x => (∑ J ∈ initial (univ.powersetCard l) f (n x),
      c J * ∏ i ∈ J, etaE q i x)^2) ≤ 32 * (6 * ∑ i, q i)^l := by
  refine le_trans ?_ (gap_bound q hq l c hc f n)
  refine probE_mono hq fun x => ?_
  let T := initial (univ.powersetCard l) f (n x)
  have hs : probE q (gapSum T c x) = ∑ J ∈ T, c J * ∏ i ∈ J, etaE q i x := by
    unfold gapSum
    rw [probE_sum q T (fun J y => c J * ∏ i ∈ J, gap x y i)]
    exact sum_congr rfl fun J _ => by rw [probE_const_mul,gap_mean]
  have hu := average_cs hq (gapSum T c x) (fun _ => 1)
  simp only [mul_one,one_pow,probE_one] at hu
  rw [hs] at hu
  exact hu
end Quarter
