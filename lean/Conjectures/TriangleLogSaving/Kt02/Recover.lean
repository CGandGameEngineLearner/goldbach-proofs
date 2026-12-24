import Conjectures.TriangleLogSaving.Kt02.Structure
import Conjectures.TriangleLogSaving.Kt02.Join
import Conjectures.TriangleLogSaving.Kt02.Expand
import Conjectures.TriangleLogSaving.Kt02.Separate
import Conjectures.TriangleLogSaving.Kt02.Graph
import Conjectures.TriangleLogSaving.Kt02.Totals
import Conjectures.TriangleLogSaving.Kt02.Rank
import Mathlib.Tactic.FinCases

/- 本文件依据 Amaori 在哥德巴赫研究台的 KT04 证明修改，原作采用 Apache-2.0。
   原作校验值 5394c9a96cee7b92aa8119e86c703789545c412e83e8fc5b54ef4b7bbaf620f6。
   本题改用三组偶交的构造，重新计算见证及其有限证书，并调整模块及命名空间。 -/

namespace KTTwo
open Finset

lemma mat (j : ℕ) (hj : j ∈ I) (x : ℕ) (hx : x ∈ D) :
    (∑ i ∈ I, adj j i) - 2 * (∑ i ∈ pts x, adj j i) =
      if j = x then denominator else 0 := by
  rw [totalOK j hj]
  exact colOK j hj ⟨x,mem_range.mp hx⟩

lemma ann (d : ℕ → ℝ) (o : Fin 5) (ho : extra o ∈ D → d (extra o) = 0) :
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
  · have inI : ∀ a : Fin 5, extra a ∈ I := by decide +kernel
    change (∑ i ∈ I, (adj (extra o) i : ℝ) * sc d (r i)) = 0
    rw [hs _ (inI o)]
    split
    · next h => rw [ho h, mul_zero]
    · rfl

def coherent (d : ℕ → ℝ) (T : Finset ℕ) := ∀ i ∈ T, ∀ j ∈ T,
    ¬ Disjoint (r i) (r j) ∧ (r i ⊆ r j → sc d (r i) = sc d (r j) ∧
      ∀ x ∈ r j, x ∉ r i → d x = 0)

-- 用相交团的消去向量抵消所有未擦除的非零项，再由擦除行上的非零系数消去最后一项。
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
    by_cases a0 : 25 ∈ T ∧ 164 ∈ T
    · rw [ite_eq_left a0]
      intro _
      exact ((h 164 a0.2 25 a0.1).2 (by decide +kernel)).2 47 (by decide +kernel) (by decide +kernel)
    rw [ite_eq_right a0]
    by_cases a1 : 7 ∈ T ∧ 120 ∈ T
    · rw [ite_eq_left a1]
      intro _
      exact ((h 120 a1.2 7 a1.1).2 (by decide +kernel)).2 47 (by decide +kernel) (by decide +kernel)
    rw [ite_eq_right a1]
    by_cases a2 : 7 ∈ T ∧ 38 ∈ T
    · rw [ite_eq_left a2]
      intro _
      exact ((h 38 a2.2 7 a2.1).2 (by decide +kernel)).2 47 (by decide +kernel) (by decide +kernel)
    rw [ite_eq_right a2]
    by_cases a3 : 12 ∈ T ∧ 130 ∈ T
    · rw [ite_eq_left a3]
      intro _
      exact ((h 130 a3.2 12 a3.1).2 (by decide +kernel)).2 47 (by decide +kernel) (by decide +kernel)
    rw [ite_eq_right a3]
    by_cases a4 : 8 ∈ T ∧ 123 ∈ T
    · rw [ite_eq_left a4]
      intro _
      exact ((h 123 a4.2 8 a4.1).2 (by decide +kernel)).2 64 (by decide +kernel) (by decide +kernel)
    rw [ite_eq_right a4]
    by_cases a5 : 21 ∈ T ∧ 154 ∈ T
    · rw [ite_eq_left a5]
      intro _
      exact ((h 154 a5.2 21 a5.1).2 (by decide +kernel)).2 64 (by decide +kernel) (by decide +kernel)
    rw [ite_eq_right a5]
    by_cases a6 : 15 ∈ T ∧ 132 ∈ T
    · rw [ite_eq_left a6]
      intro _
      exact ((h 132 a6.2 15 a6.1).2 (by decide +kernel)).2 81 (by decide +kernel) (by decide +kernel)
    rw [ite_eq_right a6]
    by_cases a7 : 26 ∈ T ∧ 168 ∈ T
    · rw [ite_eq_left a7]
      intro _
      exact ((h 168 a7.2 26 a7.1).2 (by decide +kernel)).2 81 (by decide +kernel) (by decide +kernel)
    rw [ite_eq_right a7]
    by_cases a8 : 14 ∈ T ∧ 138 ∈ T
    · rw [ite_eq_left a8]
      intro _
      exact ((h 138 a8.2 14 a8.1).2 (by decide +kernel)).2 7 (by decide +kernel) (by decide +kernel)
    rw [ite_eq_right a8]
    intro hD
    exact absurd hD (by decide +kernel : extra 0 ∉ D)

-- 活跃行两两相交。父子包含时合并相同的测量值，最后用缩放左逆还原每个坐标。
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

end KTTwo
