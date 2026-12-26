import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.StarPath
import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.StarRank

/-!
Gap indices and their levels, following Deng and Yu, Corollary 2.4.
The index of the gap immediately after a leaf is its offset plus its rank.
-/
namespace WAM.StarGap

open WAM.StarPath WAM.StarRank

variable {X Y : Type} [Fintype X] [DecidableEq X]

def level (s : Finset Y) (p : Y → ℤ) (t : ℤ) : ℤ :=
  t - ∑ y ∈ s, if p y ≤ t then 1 else 0

def afterCard (s : Finset Y) (p : Y → ℤ) (t : ℤ) : ℤ :=
  ∑ y ∈ s, if t < p y then 1 else 0

def crossing (s : Finset Y) (p : Y → ℤ) (t : ℤ) : ℤ :=
  ∑ y ∈ s, if p y = t + 1 then 1 else 0

lemma level_pos [Fintype Y] (s : Finset Y) (b : Y → ℤ) {y : Y} (hy : y ∈ s) :
    level s (pos s b) (pos s b y) = b y := by
  have he : s.filter (fun z => pos s b z ≤ pos s b y) =
      s.filter (fun z => key b z ≤ key b y) := by
    apply Finset.filter_congr
    intro z hz
    exact pos_le_iff hz
  rw [level, Finset.sum_boole, he, pos, rank, add_sub_cancel_right]

lemma level_step (s : Finset Y) (p : Y → ℤ) (t : ℤ) :
    level s p (t+1) = level s p t + 1 - crossing s p t := by
  have he : (∑ y ∈ s, if p y ≤ t+1 then (1 : ℤ) else 0) =
      (∑ y ∈ s, if p y ≤ t then (1 : ℤ) else 0) + crossing s p t := by
    rw [crossing, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> omega
  rw [level, level, he]
  abel

lemma after_step (s : Finset Y) (p : Y → ℤ) (t : ℤ) :
    afterCard s p (t+1) = afterCard s p t - crossing s p t := by
  rw [afterCard, afterCard, crossing, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  split_ifs <;> omega

lemma crossing_none {s : Finset Y} {p : Y → ℤ} {t : ℤ}
    (h : ¬ ∃ y ∈ s, p y = t+1) : crossing s p t = 0 := by
  apply Finset.sum_eq_zero
  intro y hy
  exact if_neg fun he => h ⟨y, hy, he⟩

lemma crossing_one {s : Finset Y} {p : Y → ℤ} {t : ℤ}
    (hp : Set.InjOn p ↑s) {y : Y} (hy : y ∈ s) (he : p y = t+1) :
    crossing s p t = 1 := by
  rw [crossing, Finset.sum_eq_single_of_mem y hy]
  · simp [he]
  · intro z hz hne
    exact if_neg fun e => hne (hp hz hy (e.trans he.symm))

lemma level_mono {s : Finset Y} {p : Y → ℤ} (hp : Set.InjOn p ↑s) :
    Monotone (level s p) := by
  apply monotone_int_of_le_succ
  intro t
  rw [level_step]
  by_cases h : ∃ y ∈ s, p y = t+1
  · obtain ⟨y, hy, he⟩ := h
    rw [crossing_one hp hy he]
    omega
  · rw [crossing_none h]
    omega

def path (s : Finset Y) (p : Y → ℤ) (f : Y → X) (j : X) (t : ℤ) (i : X) : ℤ :=
  (if i = j then level s p t else 0) - afterCard (s.filter fun y => f y = i) p t

lemma path_step {s : Finset Y} {p : Y → ℤ} (hp : Set.InjOn p ↑s)
    (f : Y → X) (j : X) (t : ℤ) :
    ∃ k : X, path s p f j (t+1) = path s p f j t + stepVec k ∧
      (t ∉ s.image (fun y => p y - 1) → k = j) := by
  by_cases h : ∃ y ∈ s, p y = t+1
  · obtain ⟨y, hy, he⟩ := h
    refine ⟨f y, ?_, fun hn => False.elim (hn (Finset.mem_image.mpr ⟨y, hy, by omega⟩))⟩
    ext i
    have hcross : crossing (s.filter fun z => f z = i) p t = if i = f y then 1 else 0 := by
      split
      next hi =>
        exact crossing_one (hp.mono (by exact fun _ h => (Finset.mem_filter.mp h).1))
          (Finset.mem_filter.mpr ⟨hy, hi.symm⟩) he
      next hi =>
        apply crossing_none
        rintro ⟨z, hz, hez⟩
        obtain ⟨hz, hzi⟩ := Finset.mem_filter.mp hz
        have hzy := hp hz hy (hez.trans he.symm)
        exact hi (hzi.symm.trans (congrArg f hzy))
    simp only [path, Pi.add_apply, level_step, after_step, crossing_one hp hy he, hcross,
      stepVec, Pi.single_apply]
    split_ifs <;> omega
  · refine ⟨j, ?_, fun _ => rfl⟩
    ext i
    have hcross : crossing (s.filter fun z => f z = i) p t = 0 := by
      apply crossing_none
      rintro ⟨z, hz, hez⟩
      exact h ⟨z, (Finset.mem_filter.mp hz).1, hez⟩
    simp only [path, Pi.add_apply, level_step, after_step, crossing_none h, hcross,
      stepVec, Pi.single_apply]
    split_ifs <;> omega

theorem gaps_exist {s : Finset Y} {p : Y → ℤ} (hp : Set.InjOn p ↑s)
    (f : Y → X) (c : X → ℤ) :
    ∃ g : X → ℤ, ∀ i : X, level s p (g i) =
      c i + ∑ j, afterCard (s.filter fun y => f y = i) p (g j) := by
  choose d hd using path_step hp f
  have hf (j : X) : {t | d j t ≠ j}.Finite := by
    apply (s.image (fun y => p y - 1)).finite_toSet.subset
    intro t ht
    exact by_contra fun hn => ht ((hd j t).2 hn)
  obtain ⟨g, hg⟩ := lattice_exists (path s p f) d (fun j t => (hd j t).1) hf c
  refine ⟨g, fun i => ?_⟩
  apply sub_eq_iff_eq_add.mp
  simpa [pathSum, Finset.sum_apply, path, Finset.sum_sub_distrib] using congrFun hg i

end WAM.StarGap
