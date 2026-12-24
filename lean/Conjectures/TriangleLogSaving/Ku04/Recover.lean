import Conjectures.TriangleLogSaving.Ku04.Structure
import Conjectures.TriangleLogSaving.Ku04.Join
import Conjectures.TriangleLogSaving.Ku04.Expand
import Conjectures.TriangleLogSaving.Ku04.Separate
import Conjectures.TriangleLogSaving.Ku04.Graph
import Conjectures.TriangleLogSaving.Ku04.Totals
import Conjectures.TriangleLogSaving.Ku04.Rank
import Mathlib.Tactic.FinCases

namespace KAO
open Finset

lemma mat (j : ℕ) (hj : j ∈ I) (x : ℕ) (hx : x ∈ D) :
    (∑ i ∈ I, adj j i) - 2 * (∑ i ∈ pts x, adj j i) =
      if j = x then denominator else 0 := by
  rw [totalOK j hj]
  exact colOK j hj ⟨x,mem_range.mp hx⟩

lemma ann (d : ℕ → ℝ) (o : Fin 7) (ho : extra o ∈ D → d (extra o) = 0) :
    ∀ l : Fin 5, (∑ i ∈ I, (vecAt o i l : ℝ) * sc d (r i)) = 0 := by
  have hs := expand_sum adj ptsOK mat d
  have hz (i : ℕ) (hi : i ∈ I) (ho : i ∉ D) :
      ∑ j ∈ I, (adj i j : ℝ) * sc d (r j) = 0 := by
    rw [hs i hi,ite_eq_right ho]
  intro l
  fin_cases l
  · refine Eq.trans (sum_congr rfl ?_) (hz 171 (by decide) (by decide))
    intro i hi
    rw [vecAt,vecOK i hi]
    rfl
  · refine Eq.trans (sum_congr rfl ?_) (hz 172 (by decide) (by decide))
    intro i hi
    rw [vecAt,vecOK i hi]
    rfl
  · refine Eq.trans (sum_congr rfl ?_) (hz 173 (by decide) (by decide))
    intro i hi
    rw [vecAt,vecOK i hi]
    rfl
  · refine Eq.trans (sum_congr rfl ?_) (hz 174 (by decide) (by decide))
    intro i hi
    rw [vecAt,vecOK i hi]
    rfl
  · have inI : ∀ a : Fin 7, extra a ∈ I := by decide +kernel
    change (∑ i ∈ I, (adj (extra o) i : ℝ) * sc d (r i)) = 0
    rw [hs _ (inI o)]
    split
    · next h => rw [ho h, mul_zero]
    · rfl

def coherent (d : ℕ → ℝ) (T : Finset ℕ) := ∀ i ∈ T, ∀ j ∈ T,
    ¬ Disjoint (r i) (r j) ∧ (r i ⊆ r j → sc d (r i) = sc d (r j) ∧
      ∀ x ∈ r j, x ∉ r i → d x = 0)

lemma project (root : ∀ i ∈ I, goodRoot i = true) (emp : valid [] = true)
    (d : ℕ → ℝ) (e : ℕ) (he : e ∈ I) (T : Finset ℕ) (ht : T ⊆ I) (en : e ∉ T)
    (sup : ∀ j ∈ I, j ≠ e → sc d (r j) ≠ 0 → j ∈ T) (h : coherent d T) :
    sc d (r e) = 0 := by
  apply forced T (fun i => sc d (r i)) e he en _ sup _ ht
  · by_cases non : T.Nonempty
    · refine groupRoot T ht non ?_ root
      intro i hi j hj lt
      exact (graphOK i (ht hi) j (ht hj) lt).resolve_right (h i hi j hj).1
    · rw [not_nonempty_iff_eq_empty.mp non]
      exact sound [] emp
  · intro j hj
    unfold rep
    split
    · next w =>
      exact ⟨w.2, ((h j hj _ w.2).2 (KBScene.ownerOK j (ht hj)).2).1⟩
    · exact ⟨hj,rfl⟩
  · apply ann
    unfold flag
    by_cases a0 : 9 ∈ T ∧ 129 ∈ T
    · rw [if_pos a0]
      intro _
      exact ((h 129 a0.2 9 a0.1).2 (by decide +kernel)).2 57 (by decide +kernel) (by decide +kernel)
    rw [if_neg a0]
    by_cases a1 : 17 ∈ T ∧ 57 ∈ T
    · rw [if_pos a1]
      intro _
      exact ((h 57 a1.2 17 a1.1).2 (by decide +kernel)).2 57 (by decide +kernel) (by decide +kernel)
    rw [if_neg a1]
    by_cases a2 : 17 ∈ T ∧ 149 ∈ T
    · rw [if_pos a2]
      intro _
      exact ((h 149 a2.2 17 a2.1).2 (by decide +kernel)).2 57 (by decide +kernel) (by decide +kernel)
    rw [if_neg a2]
    by_cases a3 : 7 ∈ T ∧ 82 ∈ T
    · rw [if_pos a3]
      intro _
      exact ((h 82 a3.2 7 a3.1).2 (by decide +kernel)).2 41 (by decide +kernel) (by decide +kernel)
    rw [if_neg a3]
    by_cases a4 : 10 ∈ T ∧ 36 ∈ T
    · rw [if_pos a4]
      intro _
      exact ((h 36 a4.2 10 a4.1).2 (by decide +kernel)).2 41 (by decide +kernel) (by decide +kernel)
    rw [if_neg a4]
    by_cases a5 : 5 ∈ T ∧ 118 ∈ T
    · rw [if_pos a5]
      intro _
      exact ((h 118 a5.2 5 a5.1).2 (by decide +kernel)).2 55 (by decide +kernel) (by decide +kernel)
    rw [if_neg a5]
    by_cases a6 : 18 ∈ T ∧ 150 ∈ T
    · rw [if_pos a6]
      intro _
      exact ((h 150 a6.2 18 a6.1).2 (by decide +kernel)).2 55 (by decide +kernel) (by decide +kernel)
    rw [if_neg a6]
    by_cases a7 : 12 ∈ T ∧ 136 ∈ T
    · rw [if_pos a7]
      intro _
      exact ((h 136 a7.2 12 a7.1).2 (by decide +kernel)).2 71 (by decide +kernel) (by decide +kernel)
    rw [if_neg a7]
    by_cases a8 : 26 ∈ T ∧ 172 ∈ T
    · rw [if_pos a8]
      intro _
      exact ((h 172 a8.2 26 a8.1).2 (by decide +kernel)).2 71 (by decide +kernel) (by decide +kernel)
    rw [if_neg a8]
    by_cases a9 : 15 ∈ T ∧ 61 ∈ T
    · rw [if_pos a9]
      intro _
      exact ((h 61 a9.2 15 a9.1).2 (by decide +kernel)).2 17 (by decide +kernel) (by decide +kernel)
    rw [if_neg a9]
    by_cases a10 : 13 ∈ T ∧ 42 ∈ T
    · rw [if_pos a10]
      intro _
      exact ((h 42 a10.2 13 a10.1).2 (by decide +kernel)).2 53 (by decide +kernel) (by decide +kernel)
    rw [if_neg a10]
    intro hD
    exact absurd hD (by decide +kernel : extra 0 ∉ D)

lemma recover (root : ∀ i ∈ I, goodRoot i = true) (emp : valid [] = true)
    (hp : pairOK) (hs : sweepOK) (e : ℕ) (he : e ∈ I) (w v : ℕ → ℝ) (hw : Good w) (hv : Good v)
    (hg : ∀ i ∈ I, i ≠ e → sc w (r i) ^ 2 = sc v (r i) ^ 2) :
    ∀ x ∈ D, w x = v x := by
  classical
  by_contra hn
  let d := w - v
  let s := fun i => sc d (r i)
  let T := (I.erase e).filter fun i => s i ≠ 0
  have ti : T ⊆ I := (filter_subset ..).trans (erase_subset ..)
  have te : e ∉ T := fun z => (mem_erase.mp (mem_filter.mp z).1).1 rfl
  have co : coherent d T := by
    have h := restrictActive e w v hw hv hg hn hp hs
    intro i hi j hj
    exact h i (ti hi) (mem_erase.mp (mem_filter.mp hi).1).1 (mem_filter.mp hi).2
      j (ti hj) (mem_erase.mp (mem_filter.mp hj).1).1 (mem_filter.mp hj).2
  have ez : s e = 0 := project root emp d e he T ti te
    (fun _ hj ne nz => mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hj⟩,nz⟩) co
  have all (i : ℕ) (hi : i ∈ I) : s i = 0 := by
    apply project root emp d i hi (T.erase i) ((erase_subset ..).trans ti) (by simp)
    · intro j hj nij n
      exact mem_erase.mpr ⟨nij,mem_filter.mpr ⟨mem_erase.mpr ⟨fun a => n (a ▸ ez),hj⟩,n⟩⟩
    · exact fun a ha b hb => co a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
  apply hn
  intro x hx
  have xi := mem_range.mpr (lt_trans (mem_range.mp hx) (by decide : 171 < 175))
  have f := expand_sum adj ptsOK mat d x xi
  rw [ite_eq_left hx, sum_eq_zero (fun i hi => by rw [show sc d (r i) = 0 from all i hi,mul_zero])] at f
  exact sub_eq_zero.mp ((mul_eq_zero.mp f.symm).resolve_left (by norm_num [denominator]))

lemma bridge (root : ∀ i ∈ I, goodRoot i = true) (emp : valid [] = true)
    (hp : pairOK) (hs : sweepOK) (E : Finset ℕ) (hE : E ∈ I.image r)
    (w v : ℕ → ℝ) (hw : Good w) (hv : Good v)
    (hg : ∀ U ∈ (I.image r).erase E, sc w U ^ 2 = sc v U ^ 2) :
    ∀ x ∈ D, w x = v x := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hE
  apply recover root emp hp hs e he w v hw hv
  intro i hi ne
  exact hg _ (mem_erase.mpr ⟨fun eq => ne (rowInjective hi he eq),mem_image_of_mem r hi⟩)

end KAO
