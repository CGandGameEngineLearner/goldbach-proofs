import Conjectures.TriangleLogSaving.Gq10.BCut

-- Adapted from our GQ05 SelectAll and GL06 Many grid exchange and fiber counting proof.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace DenseQ
open EngineD

theorem selectAll {I : Type} [Fintype I] [DecidableEq I] {T M : ℕ}
    (v : Fin 7 → I) (hv : Function.Injective v) (p : Fin 7 → (I → ℕ) → Prop)
    (cost : Fin 7 → ℕ) (c : ℝ) (hc : 0 < c) (r : ℝ) (hr : 1 ≤ r)
    (gate : (I → ℕ) → Prop) (gs : ∀ i, Stable gate (v i))
    (h : 0 < ((grid I T M).filter (fun z => gate z ∧ ∀ i, p i z)).card)
    (h1 : ∀ z ∈ grid I T M, ∀ (i j : Fin 7), i ≠ j → ∀ y ∈ cells T M, (p i (repl (v j) z y) ↔ p i z))
    (h2 : ∀ i, c * ((grid I T M).filter (fun z => gate z ∧ ∀ j, j ≠ i → p j z)).card ≤
     (((grid I T M).filter (fun z => gate z ∧ ∀ j, p j z)).card:ℝ) * r^(cost i)) :
    ∃ z ∈ grid I T M, gate z ∧ (∀ i, p i z) ∧ ∀ i, c/8 * (cells T M).card ≤
     (((cells T M).filter (fun y => p i (repl (v i) z y))).card:ℝ) * r^(cost i) := by
  have _ := hv
  let G := (grid I T M).filter (fun z => gate z ∧ ∀ i, p i z)
  let F (i : Fin 7) (z : I → ℕ) : ℝ :=
    ((cells T M).filter (fun y => p i (repl (v i) z y))).card
  let bad (i : Fin 7) := G.filter fun z => F i z * r^(cost i) < c/8 * (cells T M).card
  obtain ⟨w,hw⟩ := card_pos.mp h
  have ht : (0:ℝ) < (cells T M).card := by
    apply Nat.cast_pos.mpr
    exact card_pos.mpr ⟨w (v 0), by simpa [cells] using inGrid.mp (mem_filter.mp hw).1 (v 0)⟩
  have bound (i : Fin 7) : ((bad i).card:ℝ) ≤ G.card / 8 := by
    let P (z : I → ℕ) := gate z ∧ ∀ j, j ≠ i → p j z
    let D (z : I → ℕ) := F i z * r^(cost i) < c/8 * (cells T M).card
    let Q (z : I → ℕ) := (gate z ∧ ∀ j, p j z) ∧ D z
    have hs := swap_grid (v i) T M (fun z => if Q z then 1 else 0)
    simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hs
    have eq : (grid I T M).filter Q = bad i := by
      simp only [bad,G,filter_filter,Q,D]
    rw [eq] at hs
    have hpow : 0 < r^(cost i) := pow_pos (by linarith) _
    have hu : ((cells T M).card:ℝ) * (bad i).card * r^(cost i) ≤
        (((grid I T M).filter P).card:ℝ) * (c/8 * (cells T M).card) := by
      rw [← hs, sum_mul, ← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_le_sum fun z hz => ?_
      have aux (y) (hy : y ∈ cells T M) (hq : Q (repl (v i) z y)) : P z ∧ D z := by
        refine ⟨⟨(gs i z y).mp hq.1.1, fun j hj => (h1 z hz j i hj y hy).mp (hq.1.2 j)⟩, ?_⟩
        have ee : F i (repl (v i) z y) = F i z := by
          unfold F
          congr 2
          exact filter_congr fun _ _ => by simp only [repl,Function.update_idem]
        have hd := hq.2
        unfold D at hd
        rwa [ee] at hd
      split_ifs with hp
      · by_cases hd : D z
        · refine le_trans ?_ (le_of_lt hd)
          apply mul_le_mul_of_nonneg_right _ hpow.le
          apply Nat.cast_le.mpr
          apply card_le_card
          intro y hy
          obtain ⟨hy,hq⟩ := mem_filter.mp hy
          exact mem_filter.mpr ⟨hy,hq.1.2 i⟩
        rw [filter_eq_empty_iff.mpr (fun y hy hq => hd (aux y hy hq).2), card_empty,
          Nat.cast_zero,zero_mul]
        positivity
      rw [filter_eq_empty_iff.mpr (fun y hy hq => hp (aux y hy hq).1), card_empty,
        Nat.cast_zero,zero_mul]
    apply le_of_mul_le_mul_left _ (mul_pos ht hpow)
    have hh : c * (((grid I T M).filter P).card:ℝ) ≤ G.card * r^(cost i) := h2 i
    linarith only [hu,mul_le_mul_of_nonneg_right hh ht.le]
  by_contra hn
  have sub : G ⊆ univ.biUnion bad := by
    intro z hz
    obtain ⟨hg,hp⟩ := mem_filter.mp hz
    by_contra he
    exact hn ⟨z,hg,hp.1,hp.2,fun i => le_of_not_gt fun hi =>
      he (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hz,hi⟩⟩)⟩
  have hh : (G.card:ℝ) ≤ ∑ i, ((bad i).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans card_biUnion_le
  have hh' := hh.trans (sum_le_sum fun i _ => bound i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh'
  have hg : (0:ℝ) < G.card := Nat.cast_pos.mpr h
  norm_num at hh'
  linarith

end DenseQ
