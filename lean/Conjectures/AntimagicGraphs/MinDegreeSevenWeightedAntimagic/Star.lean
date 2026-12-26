import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.StarOrder

/-! Star ordering, after Corollary 2.4 of Kecai Deng and Xiaowei Yu, arXiv:2612.08507. -/

namespace WAM

open StarRank StarGap StarOrder

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem star_order_all (f : Y → X) (m : X → Y) (h : ∀ x, f (m x) = x)
    (a : X → ℤ) (b : Y → ℤ) :
    ∃ l : Y → ℕ, Set.BijOn l Set.univ (Set.Icc 1 (Fintype.card Y)) ∧
      (Function.Injective fun x => a x + ∑ y with f y = x, (l y : ℤ)) ∧
      (∀ x y, y ∉ Set.range m → a x + (∑ z with f z = x, (l z : ℤ)) ≠ b y + (l y : ℤ)) ∧
      Set.InjOn (fun y => b y + (l y : ℤ)) (Set.range m)ᶜ := by
  let s := leaves m
  let p := pos s b
  let c := fun i => a i + ∑ y ∈ s with f y = i, (rank s b y : ℤ)
  obtain ⟨g, hg⟩ := gaps_exist (pos_inj s b) f c
  let l := label s p f g
  let v := score s p f g
  have hv : Function.Injective v := score_injective (pos_inj s b) f g
  have hord (y : Y) (hy : y ∉ Set.range m) : b y + (l y : ℤ) = v y := by
    have hys : y ∈ s := (mem_leaves _ _).mpr hy
    change _ = level s p (mark s p f g y) + (l y : ℤ)
    rw [mark, if_pos hys]
    exact congrArg (· + (l y : ℤ)) (level_pos s b hys).symm
  have hctr (i : X) : a i + (∑ y with f y = i, (l y : ℤ)) = v (m i) := by
    have hl : (∑ y ∈ s with f y = i, (l y : ℤ)) =
        (∑ y ∈ s with f y = i, (rank s b y : ℤ)) +
          ∑ j, afterCard (s.filter fun y => f y = i) p (g j) := by
      unfold afterCard
      rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y hy
      exact label_leaf f m h b g (Finset.mem_filter.mp hy).1
    change _ = level s p (mark s p f g (m i)) + (l (m i) : ℤ)
    have hm : m i ∉ s := anchor_not_leaf m i
    rw [mark, if_neg hm, h, sum_star f m h (fun y => (l y : ℤ)) i]
    change a i + ((∑ y ∈ s with f y = i, (l y : ℤ)) + _) = _
    rw [hl, hg i]
    unfold c
    abel
  refine ⟨l, rank_bijOn (code s p f g), ?_, ?_, ?_⟩
  · intro i j hij
    exact (Function.LeftInverse.injective h)
      (hv ((hctr i).symm.trans (hij.trans (hctr j))))
  · intro i y hy he
    exact hy ⟨i, hv ((hctr i).symm.trans (he.trans (hord y hy)))⟩
  · intro y hy z hz he
    exact hv ((hord y hy).symm.trans (he.trans (hord z hz)))

theorem star_order (f : Y → X) (m : X → Y) (h : ∀ x, f (m x) = x)
    (a : X → ℤ) (b : Y → ℤ) :
    ∃ l : Y → ℕ, Set.BijOn l Set.univ (Set.Icc 1 (Fintype.card Y)) ∧
      (Function.Injective fun x => a x + ∑ y with f y = x, (l y : ℤ)) ∧
      ∀ x y, y ∉ Set.range m → a x + (∑ z with f z = x, (l z : ℤ)) ≠ b y + (l y : ℤ) := by
  obtain ⟨l, hl, hi, hn, _⟩ := star_order_all f m h a b
  exact ⟨l, hl, hi, hn⟩

end WAM
