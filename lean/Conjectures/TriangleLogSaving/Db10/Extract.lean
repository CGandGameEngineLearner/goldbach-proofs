import Conjectures.TriangleLogSaving.Db10.Defs
import Conjectures.TriangleLogSaving.Db10.Cut

open Finset
namespace PathB

private lemma splitCard (E D : Finset ℕ) (hd : D ⊆ E) (p : ℕ → Prop) [DecidablePred p] :
    ((E.filter p).card : ℝ) = (((E \ D).filter p).card : ℝ) + ((D.filter p).card : ℝ) := by
  have h : Disjoint ((E \ D).filter p) (D.filter p) :=
    disjoint_left.mpr fun _ he hd' => (mem_sdiff.mp (mem_filter.mp he).1).2 (mem_filter.mp hd').1
  rw [← Nat.cast_add, ← card_union_of_disjoint h, ← filter_union, sdiff_union_of_subset hd]

private lemma remove (s : ℕ) (E V : Finset ℕ) (i a b g : ℕ → ℕ) (hs : 1 ≤ s)
    (hg : route s E i a b g) :
    let D := (range s).image g
    score E i = score (E \ D) i + 1 ∧ loss s E V i a b = loss s (E \ D) V i a b := by
  intro D
  have sub : D ⊆ E := by
    intro e h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact (hg.1 j (mem_range.mp hj)).1
  have atLayer (j : ℕ) (hj : j < s) (e : ℕ) :
      e ∈ D ∧ i e = j ↔ e = g j := by
    constructor
    · rintro ⟨h,hi⟩
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      rw [← ((hg.1 k (mem_range.mp hk)).2.symm.trans hi)]
    · rintro rfl
      exact ⟨mem_image_of_mem g (mem_range.mpr hj), (hg.1 j hj).2⟩
  constructor
  · have h0 : D.filter (fun e => i e = 0) = {g 0} := by
      ext e
      rw [mem_filter, mem_singleton, atLayer 0 hs]
    unfold score
    rw [splitCard E D sub, h0, card_singleton, Nat.cast_one]
  · unfold loss
    refine sum_congr rfl fun j hj => sum_congr rfl fun v _ => ?_
    obtain ⟨hj,hjs⟩ := mem_Ico.mp hj
    obtain _ | j := j
    · omega
    have hc : (D.filter fun e => i e = j+1 ∧ a e = v).card =
        (D.filter fun e => i e+1 = j+1 ∧ b e = v).card := by
      have eq : ∀ e, e ∈ D ∧ (i e = j+1 ∧ a e = v) ↔ e = g (j+1) ∧ a e = v := by
        intro e
        rw [← and_assoc, atLayer _ hjs]
      by_cases h : a (g (j+1)) = v
      · have h1 : D.filter (fun e => i e = j+1 ∧ a e = v) = {g (j+1)} := by
          ext e
          rw [mem_filter, eq, mem_singleton]
          exact and_iff_left_of_imp (fun he => he.symm ▸ h)
        have h2 : D.filter (fun e => i e+1 = j+1 ∧ b e = v) = {g j} := by
          ext e
          rw [mem_filter, Nat.add_right_cancel_iff, ← and_assoc, atLayer j (by omega), mem_singleton]
          exact and_iff_left_of_imp (fun he => by rw [he, hg.2 j hjs, h])
        rw [h1, h2, card_singleton, card_singleton]
      · have h1 : D.filter (fun e => i e = j+1 ∧ a e = v) = ∅ := by
          ext e
          rw [mem_filter, eq]
          simp
          rintro rfl
          exact h
        have h2 : D.filter (fun e => i e+1 = j+1 ∧ b e = v) = ∅ := by
          ext e
          rw [mem_filter, Nat.add_right_cancel_iff, ← and_assoc, atLayer j (by omega)]
          simp
          rintro rfl
          rwa [hg.2 j hjs]
        rw [h1, h2]
    unfold diff
    rw [splitCard E D sub, splitCard E D sub, hc, add_sub_add_right_eq_sub]

theorem extract (s : ℕ) (E V : Finset ℕ) (i a b r : ℕ → ℕ) (hs : 1 ≤ s)
    (he : ∀ e ∈ E, i e < s ∧ a e ∈ V ∧ b e ∈ V) (hr : Set.InjOn r (↑E : Set ℕ)) :
    ∃ (q : ℕ) (f : ℕ → ℕ → ℕ), (∀ t < q, route s E i a b (f t)) ∧
      Set.InjOn (fun x : ℕ × ℕ => r (f x.1 x.2)) (↑(range q ×ˢ range s) : Set (ℕ × ℕ)) ∧
      score E i ≤ q + loss s E V i a b := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases h : ∃ g, route s E i a b g
    · obtain ⟨g,hg⟩ := h
      let D := (range s).image g
      have gd (j) (hj : j < s) : g j ∈ D := mem_image_of_mem g (mem_range.mpr hj)
      have sub : E \ D ⊆ E := sdiff_subset
      have lt : E \ D ⊂ E :=
        ⟨sub, fun hh => (mem_sdiff.mp (hh (hg.1 0 hs).1)).2 (gd 0 hs)⟩
      obtain ⟨q,f,hf,hi,hq⟩ := ih _ lt (fun e h => he e (sub h))
        (hr.mono (show (↑(E \ D) : Set ℕ) ⊆ ↑E from fun _ h => sub h))
      let F := fun t => if t = q then g else f t
      have routes : ∀ t < q+1, route s E i a b (F t) := by
        intro t ht
        unfold F
        split
        · exact hg
        · have ht' := hf t (by omega)
          exact ⟨fun j hj => ⟨sub (ht'.1 j hj).1, (ht'.1 j hj).2⟩, ht'.2⟩
      refine ⟨q+1,F,routes,?_,?_⟩
      · rintro ⟨t,j⟩ hx ⟨u,k⟩ hy eq
        simp only [mem_coe, mem_product, mem_range] at hx hy
        change r (F t j) = r (F u k) at eq
        have ef := hr ((routes t hx.1).1 j hx.2).1 ((routes u hy.1).1 k hy.2).1 eq
        have jk : j = k := ((routes t hx.1).1 j hx.2).2.symm.trans
          ((congrArg i ef).trans ((routes u hy.1).1 k hy.2).2)
        subst k
        by_cases ht : t = q <;> by_cases hu : u = q
        · rw [ht, hu]
        · simp only [F, ite_eq_left ht, ite_eq_right hu] at ef
          exact ((mem_sdiff.mp ((hf u (by omega)).1 j hx.2).1).2 (ef ▸ gd j hx.2)).elim
        · simp only [F, ite_eq_right ht, ite_eq_left hu] at ef
          exact ((mem_sdiff.mp ((hf t (by omega)).1 j hx.2).1).2 (ef.symm ▸ gd j hx.2)).elim
        · apply hi
          · simp only [mem_coe, mem_product, mem_range]
            exact ⟨by omega, hx.2⟩
          · simp only [mem_coe, mem_product, mem_range]
            exact ⟨by omega, hx.2⟩
          · simpa only [F, ite_eq_right ht, ite_eq_right hu] using eq
      · obtain ⟨h1,h2⟩ := remove s E V i a b g hs hg
        rw [h1,h2,Nat.cast_add,Nat.cast_one]
        dsimp [D] at hq
        linarith
    · exact ⟨0, fun _ _ => 0, by simp, by simp, by simpa using cut s E V i a b hs he h⟩

end PathB
