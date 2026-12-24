import Conjectures.TriangleLogSaving.Nx02.X2triple

namespace X2
open XFour Finset

private lemma fourth_aux {w v z : ℕ → ℝ} (hv : pair w v) (hz : pair w z)
    {a b c : ℕ} (hsub : flip w z ⊆ {a,b,c}) (f : flip w v = {a,b})
    (htwo : 1 < (flip v z).card) (ha : a ∈ flip w z) : b ∉ flip w z := by
  intro hb
  have small : flip v z ⊆ {c} := by
    intro x hx
    by_contra hn
    have xc : x ≠ c := fun h => hn (mem_singleton.mpr h)
    obtain ⟨hi,hne⟩ := mem_filter.mp hx
    by_cases hvx : x ∈ flip w v
    · have hzx : x ∈ flip w z := by
        rw [f] at hvx
        rcases mem_insert.mp hvx with e|e
        · exact e.symm ▸ ha
        · exact (mem_singleton.mp e).symm ▸ hb
      have he := (sq_eq_sq_iff_eq_or_eq_neg.mp (hv.2.2.1 x hi)).resolve_left
        (mem_filter.mp hvx).2
      have he' := (sq_eq_sq_iff_eq_or_eq_neg.mp (hz.2.2.1 x hi)).resolve_left
        (mem_filter.mp hzx).2
      exact hne (neg_injective (he.symm.trans he'))
    · have ev : sc w (r x) = sc v (r x) := by_contra fun h => hvx (mem_filter.mpr ⟨hi,h⟩)
      have hzx : x ∈ flip w z := mem_filter.mpr ⟨hi, fun h => hne (ev.symm.trans h)⟩
      exact hvx (by rw [f]; simpa only [mem_insert,mem_singleton,xc,or_false] using hsub hzx)
  exact htwo.not_ge ((card_le_card small).trans (card_singleton c).le)

theorem fourth {w v u z : ℕ → ℝ} (h : tri w v u) (hz : pos z) (hwz : agree w z)
    (nz : ¬ (eqD z w ∨ eqD z v ∨ eqD z u)) {a b c : ℕ}
    (_ha : a ∈ I) (_hb : b ∈ I) (_hc : c ∈ I) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (f : flip w v = {a,b}) (g : flip w u = {a,c}) (_q : flip v u = {b,c}) :
    flip w z = {b,c} := by
  classical
  have pwz : pair w z :=
    ⟨h.1.1,hz,hwz, fun e => nz (.inl fun x hx => (e x hx).symm)⟩
  have pvz : pair v z :=
    ⟨h.1.2.1,hz,fun i hi => (h.1.2.2.1 i hi).symm.trans (hwz i hi),
      fun e => nz (.inr (.inl fun x hx => (e x hx).symm))⟩
  have puz : pair u z :=
    ⟨h.2.1.2.1,hz,fun i hi => (h.2.1.2.2.1 i hi).symm.trans (hwz i hi),
      fun e => nz (.inr (.inr fun x hx => (e x hx).symm))⟩
  let T := flip w v ∪ flip w u ∪ flip w z
  have ti : T ⊆ I := by
    unfold T flip
    exact union_subset (union_subset (filter_subset ..) (filter_subset ..)) (filter_subset ..)
  have abc : ({a,b,c} : Finset ℕ) ⊆ T := by
    simp only [T, f, g, insert_subset_iff, singleton_subset_iff, mem_union, mem_insert, mem_singleton]
    tauto
  have near : ∀ i ∈ T, ∀ j ∈ T, i < j →
      ¬ Disjoint (r i) (r j) ∧ ¬ r i ⊆ r j ∧ ¬ r j ⊆ r i := by
    intro i hi j hj ij
    by_contra hn
    have aux {x y : ℕ → ℝ} (p : pair x y) :
        sc x (r i) = sc y (r i) ∨ sc x (r j) = sc y (r j) := by
      by_contra! he
      exact hn (flip_close p (mem_filter.mpr ⟨ti hi,he.1⟩) (mem_filter.mpr ⟨ti hj,he.2⟩) ij)
    have e₁ := aux h.1
    have e₂ := aux h.2.1
    have e₃ := aux h.2.2
    have e₄ := aux pwz
    have e₅ := aux pvz
    have e₆ := aux puz
    simp only [T,mem_union,flip,mem_filter] at hi hj
    grind only
  obtain ⟨i,_,j,_,k,_,ij,jk,_,_,hT⟩ := XFour.extend ti
    ⟨a, abc (mem_insert_self ..)⟩ near
  have eT : ({a,b,c} : Finset ℕ) = T :=
    eq_of_subset_of_card_le abc ((card_le_card hT).trans
      (by simp [ab,ac,bc,ij.ne,jk.ne,(ij.trans jk).ne]))
  have sub : flip w z ⊆ {a,b,c} := by rw [eT]; exact subset_union_right
  have na : a ∉ flip w z := by
    intro haz
    have nb := fourth_aux h.1 pwz sub f (flip_two pvz) haz
    have sub' : flip w z ⊆ {a,c,b} := by rwa [Finset.pair_comm c b]
    have nc := fourth_aux h.2.1 pwz sub' g (flip_two puz) haz
    have one : flip w z ⊆ {a} := by
      intro x hx
      have hsub := sub hx
      simp only [mem_insert,mem_singleton] at hsub ⊢
      grind only
    exact (flip_two pwz).not_ge ((card_le_card one).trans (card_singleton a).le)
  refine eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    exact (mem_insert.mp (sub hx)).resolve_left (fun e => na (e ▸ hx))
  · simp [bc]
    exact flip_two pwz

end X2
