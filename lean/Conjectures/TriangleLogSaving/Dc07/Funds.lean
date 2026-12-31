import Conjectures.TriangleLogSaving.Dc07.Grid

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Lanes
open Wdg
variable {K Z N D : ℕ} {X V d δ : ℝ}

private def stake (K : ℕ) (δ : ℝ) := min (δ^2) (1/(K:ℝ)) / 10^10
private def multF (K i : ℕ) : ℕ := if i = 0 ∨ i = 2*K then K else 1

private theorem widthF (g : Grid K Z N D X V d δ) (i : ℕ) :
    stake K δ * multF K i ≤ K * (wide K i δ * wide K (i+1) δ) := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by have := g.k; omega)
  have kp : 0 < (K:ℝ) := by linarith
  have ha : stake K δ ≤ a δ * a δ := by
    unfold stake a
    linarith only [min_le_left (δ^2) (1/(K:ℝ)), sq_nonneg δ]
  by_cases he : i = 0 ∨ i = 2*K
  · have hi : i ≤ 1 ∨ 2*K ≤ i := by omega
    have hj : i+1 ≤ 1 ∨ 2*K ≤ i+1 := by omega
    simp only [multF, he, wide, hi, hj, ↓reduceIte]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ha kp.le
  have hh : stake K δ ≤ K * (h K * h K) := by
    unfold stake h
    refine le_trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)) ?_
    field_simp
    norm_num
  have hm : stake K δ ≤ K * (a δ * h K) := by
    unfold stake h a
    have hh : δ^2 ≤ δ := by nlinarith [g.pos,g.tiny]
    field_simp
    linarith only [min_le_left (δ^2) (1/(K:ℝ)), hh, g.pos]
  simp only [multF, he, ↓reduceIte, Nat.cast_one, mul_one, wide]
  split <;> split
  · exact ha.trans (le_mul_of_one_le_left (mul_self_nonneg _) hk)
  · exact hm
  · rwa [mul_comm (h K)]
  · exact hh

private def billF (K Z N : ℕ) (V δ : ℝ) (i : ℕ) (S T : Set ℕ) :=
  (net K Z N V δ i).filter fun e => e.1 ∈ S ∧ e.2 ∉ T

private theorem billsF (g : Grid K Z N D X V d δ) (i : ℕ) (hi : i ≤ 2*K) (S T : Set ℕ) :
    (∑ j ∈ range K, ((pipe K Z N V δ j i).filter fun e => e.1 ∈ S ∧ e.2 ∉ T).card) ≤
      multF K i * (billF K Z N V δ i S T).card := by
  let F := fun j => (pipe K Z N V δ j i).filter fun e => e.1 ∈ S ∧ e.2 ∉ T
  have sub (j) (hj : j ∈ range K) : F j ⊆ billF K Z N V δ i S T := by
    intro e he
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,hj,(mem_filter.mp he).1⟩,(mem_filter.mp he).2⟩
  unfold multF
  split
  · simpa using sum_le_sum (s := range K) (fun j hj => card_le_card (sub j hj))
  next he =>
    rw [one_mul, ← card_biUnion]
    · exact card_le_card (biUnion_subset.mpr sub)
    intro j hj l hl hjl
    rw [mem_coe,mem_range] at hj hl
    refine disjoint_left.mpr fun e h1 h2 => hjl ?_
    have m1 := mem_product.mp (mem_filter.mp (mem_filter.mp h1).1).1
    have m2 := mem_product.mp (mem_filter.mp (mem_filter.mp h2).1).1
    by_cases h : i = 1
    · exact (g.apart j hj (i+1) (by omega) l hl (i+1) (by omega) e.2 m1.2 m2.2).2
        (by omega) (by have := g.k; omega)
    · exact (g.apart j hj i (by omega) l hl i (by omega) e.1 m1.1 m2.1).2 (by omega) (by omega)

private def densityF (K Z : ℕ) (V δ : ℝ) (U : ℕ → Set ℕ) (j i : ℕ) :=
  freq Z (wide K i δ) (pos K V δ j i) (U i)

private theorem stepF (g : Grid K Z N D X V d δ) (i : ℕ) (hi : i ≤ 2*K)
    (U : ℕ → Set ℕ) :
    stake K δ * (sg N*X) * (∑ j ∈ range K,
      (densityF K Z V δ U j i - densityF K Z V δ U j (i+1) - 1/(log Z)^3)) ≤
      K * ((billF K Z N V δ i (U i) (U (i+1))).card:ℝ) * (32*(log Z)^3) := by
  let F := fun j => ((pipe K Z N V δ j i).filter fun e =>
    e.1 ∈ U i ∧ e.2 ∉ U (i+1)).card
  let R := (billF K Z N V δ i (U i) (U (i+1))).card
  let w := wide K i δ * wide K (i+1) δ
  have hl : 0 < log Z := by linarith [g.large]
  have hpos (r : ℕ) (hr : r ≤ 2*K+1) : 0 < wide K r δ := by
    have ht := (g.sizes 0 (by have := g.k; omega) r hr).2.2.1
    exact pos_of_mul_pos_left (zero_lt_one.trans_le ht) (by positivity)
  have wp : 0 < w := mul_pos (hpos i (by omega)) (hpos (i+1) (by omega))
  have cs : 0 ≤ stake K δ := by unfold stake; positivity
  have hF : (∑ j ∈ range K, (F j:ℝ)) ≤ (multF K i:ℝ)*R := by
    exact_mod_cast billsF g i hi (U i) (U (i+1))
  apply le_of_mul_le_mul_right _ wp
  rw [mul_assoc (stake K δ), mul_assoc (stake K δ), mul_sum, sum_mul]
  refine le_trans (b := stake K δ * (∑ j ∈ range K, ((F j:ℝ)*(32*(log Z)^3))))
    (mul_le_mul_of_nonneg_left (sum_le_sum ?_) cs) ?_
  · intro j hj
    rw [mem_range] at hj
    obtain ⟨hu,_,ha,ha'⟩ := g.sizes j hj i (by omega)
    obtain ⟨hv,_,hb,hb'⟩ := g.sizes j hj (i+1) (by omega)
    exact arcCost g.toSite ha ha' hb hb' hu hv (g.rect j hj i hi).1 (g.rect j hj i hi).2
      (U i) (U (i+1))
  · rw [← sum_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF
      (by positivity : 0 ≤ 32*(log Z)^3)) cs) ?_
    have ht : stake K δ * multF K i ≤ K * w := widthF g i
    change _ ≤ (K:ℝ)*R*(32*(log Z)^3)*w
    linarith only [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (R:ℝ)*(32*(log Z)^3))]

private theorem laneF (g : Grid K Z N D X V d δ) (U : ℕ → Set ℕ)
    (hu : U 0 = Set.univ) (hv : U (2*K+1) = ∅) (j : ℕ) (hj : j < K) :
    1/4 ≤ ∑ i ∈ range (2*K+1),
      (densityF K Z V δ U j i - densityF K Z V δ U j (i+1) - 1/(log Z)^3) := by
  obtain ⟨hs,_,ha,hb⟩ := g.sizes j hj 0 (by omega)
  have h0 : 1/2 ≤ densityF K Z V δ U j 0 := by
    rw [densityF, hu]
    exact freq_ge g.toSite ha hb hs
  have h1 : densityF K Z V δ U j (2*K+1) = 0 := by simp [densityF,hv,freq]
  rw [sum_sub_distrib,sum_range_sub',h1,sum_const,card_range,nsmul_eq_mul]
  have hp : 0 < log Z := by linarith [g.large]
  have ht : ((↑(2*K+1 : ℕ)):ℝ)*(1/(log Z)^3) ≤ 1/4 := by
    push_cast
    field_simp
    nlinarith [g.l,g.large, mul_le_mul_of_nonneg_right
      (show 10000 ≤ (log Z)^2 by nlinarith [g.large]) hp.le]
  linarith

theorem funds (g : Grid K Z N D X V d δ) (k : ℕ)
    (hk : (k:ℝ)*128*10^10*(log Z)^3 ≤ sg N*X*min (δ^2) (1/(K:ℝ)))
    (U : ℕ → Set ℕ) (hu : U 0 = Set.univ) (hv : U (2*K+1) = ∅) :
    k ≤ ∑ i ∈ range (2*K+1), ((net K Z N V δ i).filter
      fun e => e.1 ∈ U i ∧ e.2 ∉ U (i+1)).card := by
  have hs := sum_le_sum (s := range (2*K+1)) (fun i hi =>
    stepF g i (Nat.le_of_lt_succ (mem_range.mp hi)) U)
  rw [← mul_sum, sum_comm, ← sum_mul, ← mul_sum] at hs
  have hn : 0 ≤ stake K δ * (sg N*X) := by
    have hX : 0 ≤ X := by linarith [g.half, Nat.cast_nonneg (α := ℝ) N]
    have hsg : 0 ≤ sg N := by linarith [g.one]
    unfold stake
    positivity
  have ht := (mul_le_mul_of_nonneg_left (sum_le_sum (s := range K)
    (fun j hj => laneF g U hu hv j (mem_range.mp hj))) hn).trans hs
  rw [sum_const,card_range,nsmul_eq_mul] at ht
  have hp : 0 < log Z := by linarith [g.large]
  have kp : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by have := g.k; omega)
  change k ≤ ∑ i ∈ range (2*K+1), (billF K Z N V δ i (U i) (U (i+1))).card
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_sum]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (K:ℝ)*(32*(log Z)^3))
  unfold stake at ht
  linarith only [ht, mul_le_mul_of_nonneg_right hk kp.le]

end Lanes
