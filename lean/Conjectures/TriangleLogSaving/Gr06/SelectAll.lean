import Conjectures.TriangleLogSaving.Gr06.BCube

-- Adapted from our GQ05 SelectAll.
-- Adapted from our GL06 Many grid exchange and fiber counting proof.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace PairV
open EngineV

theorem selectAll {I : Type} [Fintype I] [DecidableEq I] {T M : ℕ}
    (v : Fin 7 → I) (s : I) (p : Fin 7 → (I → ℕ) → Prop)
    (b : Fin 7 → Bool → (I → ℕ) → Prop) (d : Fin 7 → Bool → ℝ) (h0 : ∀ i e, 0 < d i e)
    (G0 : ℝ) (hG : 0 < G0)
    (h : G0 * (grid I T M).card ≤ (((grid I T M).filter (fun z => ∀ i, p i z)).card:ℝ))
    (ht : 0 < (cells T M).card)
    (h1 : ∀ z ∈ grid I T M, ∀ (i j : Fin 7), i ≠ j → ∀ y ∈ cells T M, (p i (repl (v j) z y) ↔ p i z))
    (h2 : ∀ i e, d i e * ((grid I T M).filter (fun z => (∀ j, j ≠ i → p j z) ∧ b i e z)).card ≤
     (((grid I T M).filter (fun z => ∀ j, p j z)).card:ℝ)) :
    ∃ z ∈ grid I T M, ∃ S ⊆ cells T M, G0 / 2 * (cells T M).card ≤ (S.card:ℝ) ∧
      ∀ x ∈ S, let w := repl s z x
      (∀ i, p i w) ∧ ∀ i e,
                 d i e / 32 * ((cells T M).filter (fun y => b i e (repl (v i) w y))).card ≤
                  (((cells T M).filter (fun y => p i (repl (v i) w y))).card:ℝ) := by
  let G := (grid I T M).filter (fun z => ∀ i, p i z)
  let F (i : Fin 7) (z : I → ℕ) : ℝ :=
    ((cells T M).filter (fun y => p i (repl (v i) z y))).card
  let B (i : Fin 7) (e : Bool) (z : I → ℕ) : ℝ :=
    ((cells T M).filter (fun y => b i e (repl (v i) z y))).card
  let bad (a : Fin 7 × Bool) := G.filter fun z => F a.1 z < d a.1 a.2 / 32 * B a.1 a.2 z
  have ht' : (0:ℝ) < (cells T M).card := Nat.cast_pos.mpr ht
  have bound (a : Fin 7 × Bool) : ((bad a).card:ℝ) ≤ G.card / 32 := by
    obtain ⟨i,e⟩ := a
    let P (z : I → ℕ) := (∀ j, j ≠ i → p j z) ∧ b i e z
    let D (z : I → ℕ) := F i z < d i e / 32 * B i e z
    let Q (z : I → ℕ) := (∀ j, p j z) ∧ D z
    have hs := swap_grid (v i) T M (fun z => if Q z then 1 else 0)
    have hp := swap_grid (v i) T M (fun z => if P z then 1 else 0)
    simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hs hp
    have eq : (grid I T M).filter Q = bad (i,e) := by
      simp only [bad,G,filter_filter,Q,D]
    rw [eq] at hs
    have hu : ((cells T M).card:ℝ) * (bad (i,e)).card ≤
        d i e / 32 * ((cells T M).card * (((grid I T M).filter P).card:ℝ)) := by
      rw [← hs, ← hp, mul_sum]
      refine sum_le_sum fun z hz => ?_
      by_cases ex : ∃ y ∈ cells T M, Q (repl (v i) z y)
      · obtain ⟨y,hy,hq⟩ := ex
        have other : ∀ j, j ≠ i → p j z :=
          fun j hj => (h1 z hz j i hj y hy).mp (hq.1 j)
        have hd := hq.2
        unfold D F B at hd
        simp only [repl, Function.update_idem] at hd
        refine le_trans ?_ (le_trans hd.le ?_)
        · exact Nat.cast_le.mpr (card_le_card fun t ht0 =>
            mem_filter.mpr ⟨(mem_filter.mp ht0).1,(mem_filter.mp ht0).2.1 i⟩)
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (h0 i e).le (by norm_num))
        apply Nat.cast_le.mpr
        apply card_le_card
        intro t ht0
        obtain ⟨ht0,hb⟩ := mem_filter.mp ht0
        exact mem_filter.mpr ⟨ht0,fun j hj => (h1 z hz j i hj t ht0).mpr (other j hj),hb⟩
      rw [filter_eq_empty_iff.mpr (fun y hy hq => ex ⟨y,hy,hq⟩),card_empty,Nat.cast_zero]
      exact mul_nonneg (div_nonneg (h0 i e).le (by norm_num)) (by positivity)
    apply le_of_mul_le_mul_left _ ht'
    have hh : d i e * (((grid I T M).filter P).card:ℝ) ≤ G.card := h2 i e
    linarith only [hu,mul_le_mul_of_nonneg_right hh ht'.le]
  let R := G \ univ.biUnion bad
  have small : ((univ.biUnion bad).card:ℝ) ≤ 14 * (G.card / 32 : ℝ) := by
    have hh : ((univ.biUnion bad).card:ℝ) ≤ ∑ i, ((bad i).card:ℝ) := by
      exact_mod_cast card_biUnion_le
    exact hh.trans ((sum_le_sum fun i _ => bound i).trans (by simp))
  have big : G0 / 2 * (grid I T M).card ≤ (R.card:ℝ) := by
    have hh : (G.card:ℝ) ≤ R.card + ((univ.biUnion bad).card:ℝ) := by
      exact_mod_cast (show G.card ≤ R.card + (univ.biUnion bad).card from card_le_card_sdiff_add_card)
    change _ ≤ (G.card:ℝ) at h
    have posG := (mul_nonneg hG.le (Nat.cast_nonneg (α := ℝ) (grid I T M).card)).trans h
    linarith only [posG, h, hh, small]
  have hs := swap_grid s T M (fun z => if z ∈ R then 1 else 0)
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hs
  have eq : (grid I T M).filter (· ∈ R) = R := by
    ext z
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun hz => (mem_filter.mp (mem_sdiff.mp hz).1).1
  rw [eq] at hs
  have ex : ∃ z ∈ grid I T M, G0 / 2 * (cells T M).card ≤
      (((cells T M).filter fun x => repl s z x ∈ R).card:ℝ) := by
    by_contra! hn
    have hn0 : (grid I T M).Nonempty := card_pos.mp (by rw [card_grid]; positivity)
    have lt := sum_lt_sum_of_nonempty hn0 hn
    rw [hs, sum_const, nsmul_eq_mul] at lt
    linarith only [lt,mul_le_mul_of_nonneg_left big ht'.le]
  obtain ⟨z,hz,hz'⟩ := ex
  refine ⟨z,hz,_,filter_subset _ _,hz',fun x hx => ?_⟩
  obtain ⟨hg,hn⟩ := mem_sdiff.mp (mem_filter.mp hx).2
  exact ⟨(mem_filter.mp hg).2, fun i e => le_of_not_gt fun hi =>
    hn (mem_biUnion.mpr ⟨(i,e),mem_univ _,mem_filter.mpr ⟨hg,hi⟩⟩)⟩

end PairV
