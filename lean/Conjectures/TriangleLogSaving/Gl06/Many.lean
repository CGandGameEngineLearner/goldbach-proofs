import Conjectures.TriangleLogSaving.Gl06.Setup
import Conjectures.TriangleLogSaving.Gl06.Cube

open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace SpanG

variable {I : Type} [Fintype I] [DecidableEq I] {T M : ℕ}

private def rowsAt (T M : ℕ) (ok : Fin 6 → (I → ℕ) → Prop) (S : Finset (Fin 6)) :=
  (grid I T M).filter fun z => ∀ i ∈ S, ok i z

private def fiberCount (T M : ℕ) (v : Fin 6 → I) (ok : Fin 6 → (I → ℕ) → Prop)
    (j : Fin 6) (z : I → ℕ) : ℝ :=
  ((cells T M).filter (fun y => ok j (repl (v j) z y))).card

private lemma insertRows (v : Fin 6 → I) (ok : Fin 6 → (I → ℕ) → Prop)
    (h1 : ∀ z ∈ grid I T M, ∀ (i j : Fin 6), i ≠ j → ∀ y ∈ cells T M, (ok i (repl (v j) z y) ↔ ok i z))
    (S : Finset (Fin 6)) (j : Fin 6) (hj : j ∉ S) :
    ((cells T M).card:ℝ) * (rowsAt T M ok (insert j S)).card =
      ∑ z ∈ rowsAt T M ok S, fiberCount T M v ok j z := by
  let P (z : I → ℕ) := ∀ i ∈ S, ok i z
  have he (z : I → ℕ) (hz : z ∈ grid I T M) (y : ℕ) (hy : y ∈ cells T M) :
      (∀ i ∈ insert j S, ok i (repl (v j) z y)) ↔ P z ∧ ok j (repl (v j) z y) := by
    rw [forall_mem_insert, and_comm]
    exact and_congr (forall_congr' fun i => forall_congr' fun hi =>
      h1 z hz i j (by rintro rfl; contradiction) y hy) Iff.rfl
  have hs := swap_grid (v j) T M (fun z => if ∀ i ∈ insert j S, ok i z then 1 else 0)
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hs
  refine hs.symm.trans ?_
  unfold rowsAt fiberCount
  rw [sum_filter]
  refine sum_congr rfl fun z hz => ?_
  by_cases h : P z
  · rw [ite_eq_left h]
    congr 2
    exact filter_congr fun y hy => (he z hz y hy).trans (and_iff_right h)
  rw [ite_eq_right h]
  have hem := filter_eq_empty_iff.mpr (fun y hy h' => h ((he z hz y hy).mp h').1)
  rw [hem,card_empty,Nat.cast_zero]

private lemma countOther (v : Fin 6 → I) (ok : Fin 6 → (I → ℕ) → Prop)
    (ht : 0 < (cells T M).card) (r K : ℝ) (hr : 1 ≤ r) (hk : 1 ≤ K)
    (h1 : ∀ z ∈ grid I T M, ∀ (i j : Fin 6), i ≠ j → ∀ y ∈ cells T M, (ok i (repl (v j) z y) ↔ ok i z))
    (h2 : ∀ z ∈ grid I T M, ∀ i, i ≠ 0 →
      fiberCount T M v ok i z * r^(charge i) ≤ K * (cells T M).card * r^(1/32:ℝ))
    (S : Finset (Fin 6)) (hs : 0 ∉ S) :
    ((rowsAt T M ok S).card:ℝ) * r^(∑ i ∈ S, charge i) ≤
      (grid I T M).card * (K*r^(1/32:ℝ))^S.card := by
  have hr' : 0 < r := by linarith
  have hk' : 0 < K := by linarith
  induction S using Finset.induction_on with
  | empty => simp [rowsAt]
  | @insert j S hj ih =>
    simp only [mem_insert,not_or] at hs
    have hi := ih hs.2
    have hh := sum_le_sum (s := rowsAt T M ok S) fun z hz =>
      h2 z (mem_filter.mp hz).1 j (Ne.symm hs.1)
    rw [← sum_mul,← insertRows v ok h1 S j hj,sum_const,nsmul_eq_mul] at hh
    rw [sum_insert hj,card_insert_of_notMem hj,pow_add,pow_succ]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (cells T M).card by positivity)
    refine le_trans (b := ((cells T M).card:ℝ) *
      (((rowsAt T M ok S).card:ℝ)*r^(∑ i ∈ S, charge i)*(K*r^(1/32:ℝ)))) ?_ ?_
    · linarith only [mul_le_mul_of_nonneg_right hh
        (show 0 ≤ r^(∑ i ∈ S, charge i) by positivity)]
    rw [← mul_assoc ((grid I T M).card:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi (by positivity)) (by positivity)

private lemma fiberLarge (v : Fin 6 → I) (ok : Fin 6 → (I → ℕ) → Prop)
    (h1 : ∀ z ∈ grid I T M, ∀ (i j : Fin 6), i ≠ j → ∀ y ∈ cells T M, (ok i (repl (v j) z y) ↔ ok i z))
    (z : I → ℕ) (hz : z ∈ rowsAt T M ok (univ.erase 0)) (u : ℝ)
    (ht : 0 < (cells T M).card)
    (hu : ((cells T M).card:ℝ) ≤ fiberCount T M v ok 0 z * u) :
    ∃ w ∈ grid I T M, (∀ i, ok i w) ∧ ((cells T M).card:ℝ) ≤ fiberCount T M v ok 0 w * u := by
  have hpos : 0 < fiberCount T M v ok 0 z := by
    by_contra! h
    have he := le_antisymm h (by unfold fiberCount; positivity)
    rw [he,zero_mul] at hu
    exact (not_lt_of_ge hu) (by exact_mod_cast ht)
  unfold fiberCount at hpos
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨hy,hok⟩ := mem_filter.mp hy
  obtain ⟨hg,hs⟩ := mem_filter.mp hz
  refine ⟨_,repl_grid hg (v 0) hy,?_,?_⟩
  · intro i
    by_cases hi : i = 0
    · rwa [hi]
    exact (h1 z hg i 0 hi y hy).mpr (hs i (mem_erase.mpr ⟨hi, mem_univ _⟩))
  have e : fiberCount T M v ok 0 (repl (v 0) z y) = fiberCount T M v ok 0 z := by
    unfold fiberCount
    congr 2
    exact filter_congr fun i _ => by simp only [repl,Function.update_idem]
  rwa [e]

private lemma countImpossible (c a b d A B G : ℝ) (hb : 0 < b) (hd : 0 ≤ d)
    (h : c*G ≤ A*(a*b)) (hl : A*(a*d) < B)
    (hu : B*b ≤ G*(c*d)) : False := by
  have hh := mul_lt_mul_of_pos_right hl hb
  linarith only [hu,hh,mul_le_mul_of_nonneg_right h hd]

theorem many {I : Type} [Fintype I] [DecidableEq I] (v : Fin 6 → I) (hv : Function.Injective v)
    {T M : ℕ} (ht : 0 < (cells T M).card)
    (ok : Fin 6 → (I → ℕ) → Prop) (c : ℝ) (hc : 0 < c) (r : ℝ) (hr : 1 ≤ r)
    (K : ℝ) (hk : 1 ≤ K) (large : K^6 ≤ c*r^(1/32:ℝ))
    (h : c*(grid I T M).card ≤ (((grid I T M).filter (fun z => ∀ j, ok j z)).card:ℝ) * r^140)
    (h1 : ∀ z ∈ grid I T M, ∀ (i j : Fin 6), i ≠ j → ∀ y ∈ cells T M, (ok i (repl (v j) z y) ↔ ok i z))
    (h2 : ∀ z ∈ grid I T M, ∀ (i : Fin 6), i ≠ 0 →
      (((cells T M).filter (fun y => ok i (repl (v i) z y))).card:ℝ) * r^(charge i) ≤
       K * (cells T M).card * r^(1/32:ℝ)) :
   ∃ z ∈ grid I T M, (∀ i, ok i z) ∧
     ((cells T M).card:ℝ) ≤ (((cells T M).filter (fun y => ok 0 (repl (v 0) z y))).card:ℝ) * (r^21*r^(1/4:ℝ)) := by
  have _ := hv
  have hr' : 0 < r := by linarith
  have hk' : 0 < K := by linarith
  have hg : 0 < ((grid I T M).card:ℝ) := by rw [card_grid]; positivity
  let S : Finset (Fin 6) := univ.erase 0
  have hs : 0 ∉ S := notMem_erase _ _
  have hb := countOther v ok ht r K hr hk h1 h2 S hs
  have hsum : ∑ i ∈ S, charge i = 119 := by decide
  have hcard : S.card = 5 := by decide
  rw [hsum,hcard] at hb
  have hk5 : (K*r^(1/32:ℝ))^5 ≤ c*r^(1/4:ℝ) := by
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hk (by decide : 5 ≤ 6)).trans large)
      (by positivity : 0 ≤ (r^(1/32:ℝ))^5)).trans ?_
    rw [mul_assoc, ← Real.rpow_mul_natCast hr'.le, ← Real.rpow_add hr']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (by norm_num)) hc.le
  have he : rowsAt T M ok (insert 0 S) = (grid I T M).filter (fun z => ∀ j, ok j z) := by
    simp [rowsAt,S]
  rw [← he] at h
  have hpos : 0 < (rowsAt T M ok (insert 0 S)).card := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero,zero_mul] at h
    exact (not_lt_of_ge h) (mul_pos hc hg)
  obtain ⟨x,hx⟩ := card_pos.mp hpos
  have hx' : x ∈ rowsAt T M ok S := by
    obtain ⟨hx,hf⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,fun i hi => hf i (mem_insert_of_mem hi)⟩
  by_contra hn
  let u := r^21*r^(1/4:ℝ)
  have strict (z) (hz : z ∈ rowsAt T M ok S) :
      fiberCount T M v ok 0 z * u < (cells T M).card :=
    lt_of_not_ge fun hu => hn (fiberLarge v ok h1 z hz u ht hu)
  have hlt := sum_lt_sum_of_nonempty (show (rowsAt T M ok S).Nonempty from ⟨_,hx'⟩) strict
  rw [← sum_mul, ← insertRows v ok h1 S 0 hs, sum_const,nsmul_eq_mul] at hlt
  have hlt' : ((rowsAt T M ok (insert 0 S)).card:ℝ)*u < (rowsAt T M ok S).card := by
    rw [mul_assoc,mul_comm _ ((cells T M).card:ℝ)] at hlt
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  have hpow : r^140 = r^21*r^119 := by rw [← pow_add]
  rw [hpow] at h
  exact countImpossible c (r^21) (r^119) (r^(1/4:ℝ)) _ _ _ (by positivity) (by positivity) h hlt'
    (hb.trans (mul_le_mul_of_nonneg_left hk5 hg.le))

end SpanG
