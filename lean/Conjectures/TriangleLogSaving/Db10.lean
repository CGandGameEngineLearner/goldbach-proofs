import Conjectures.TriangleLogSaving.Db10.Round
import Conjectures.TriangleLogSaving.Db10.Extract
import Conjectures.TriangleLogSaving.Db10.Flux
import Conjectures.TriangleLogSaving.Db10.Penalty

theorem Conjectures.TriangleLogSaving.Db10 : (open scoped Classical in
∀ (s : ℕ) (E V : Finset ℕ) (i a b r : ℕ → ℕ) (w : ℕ → ℝ), 1 ≤ s →
 (∀ e ∈ E, i e < s ∧ a e ∈ V ∧ b e ∈ V ∧ 0 ≤ w e) →
 (∀ t : ℕ, (∑ e ∈ E.filter (fun e => r e = t), w e) ≤ 1) →
let W := ∑ e ∈ E, w e
let M := ∑ e ∈ E.filter (fun e => i e = 0), w e
let B := ∑ j ∈ Finset.Ico 1 s, ∑ v ∈ V,
 |(∑ e ∈ E.filter (fun e => i e = j ∧ a e = v), w e) -
  (∑ e ∈ E.filter (fun e => i e+1 = j ∧ b e = v), w e)|
∃ (q : ℕ) (f : ℕ → ℕ → ℕ),
 (∀ t < q, ∀ j < s, f t j ∈ E ∧ i (f t j) = j) ∧
 (∀ t < q, ∀ j : ℕ, j+1 < s → b (f t j) = a (f t (j+1))) ∧
 (Set.InjOn (fun x : ℕ × ℕ => r (f x.1 x.2))
  (↑((Finset.range q) ×ˢ (Finset.range s)) : Set (ℕ × ℕ))) ∧
 M ≤ q+B+Real.sqrt (2*((s-1:ℕ):ℝ)*V.card*W)) := by
  classical
  intro s E V i a b r w hs he hr W M B
  have hw : ∀ e ∈ E, 0 ≤ w e := fun e h => (he e h).2.2.2
  by_cases hw' : 0 < W
  · let J := Finset.Ico 1 s ×ˢ V
    let d := PathB.incidence i a b
    have hj : (J.card : ℝ) = ((s-1:ℕ):ℝ) * V.card := by
      simp [J, Finset.card_product, Nat.card_Ico]
    obtain ⟨c, hc, hp⟩ := PathB.penalty J W hw'
    obtain ⟨S, hsE, hsr, hq⟩ := PathB.chooseRows E J r w (PathB.gain i) d c hc hw hr
    obtain ⟨q, f, ht, hi, hb⟩ := PathB.extract s S V i a b r hs
      (fun e h => ⟨(he e (hsE h)).1, (he e (hsE h)).2.1, (he e (hsE h)).2.2.1⟩) hsr
    refine ⟨q,f,fun t h j hj => ⟨hsE ((ht t h).1 j hj).1, ((ht t h).1 j hj).2⟩,
      fun t h => (ht t h).2, hi, ?_⟩
    let δ := fun z => (∑ e ∈ S, d e z) - ∑ e ∈ E, w e * d e z
    have ht' := hp δ
    rw [hj, ← mul_assoc] at ht'
    rw [PathB.start_eq, PathB.gain_eq] at hq
    have price := mul_le_mul_of_nonneg_left (PathB.price E J i a b w hw) hc
    have loss : PathB.loss s S V i a b ≤ B + ∑ z ∈ J, |δ z| :=
      PathB.loss_diff s S E V i a b w
    have hh : M - c * (2 * W) ≤ PathB.score S i - c * ∑ z ∈ J, (δ z)^2 :=
      le_trans (sub_le_sub_left price M) hq
    linarith only [ht',loss,hb,hh]
  · refine ⟨0, fun _ _ => 0, by simp, by simp, by simp, ?_⟩
    have hm : M ≤ W := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun e h _ => hw e h)
    have hb : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact (hm.trans (le_of_not_gt hw')).trans (by positivity)
