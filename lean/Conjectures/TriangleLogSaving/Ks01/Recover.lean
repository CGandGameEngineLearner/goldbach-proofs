import Conjectures.TriangleLogSaving.Ks01.Ann
import Conjectures.TriangleLogSaving.Ks01.Single
import Conjectures.TriangleLogSaving.Ks01.Graph
namespace KAO
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
lemma below : ∀ i ∈ J, 28 ≤ i → i ∉ L → r i ⊆ r (i % 28) := by decide +kernel

lemma project (root : ∀ i ∈ I, goodRoot i = true) (emp : valid [] = true)
    (d : ℕ → ℝ) (e : ℕ) (he : e ∈ J) (T : Finset ℕ) (ht : T ⊆ J) (en : e ∉ T)
    (sup : ∀ i ∈ J, i ≠ e → sc d (r i) ≠ 0 → i ∈ T) (h : coherent d T)
    (k : Fin 3) (hs : sc d {point k.castSucc} = 0) :
    sc d (r e) = 0 := by
  have hp : picked T := by
    by_cases non : T.Nonempty
    · refine groupRoot T (fun _ hi => memBase (ht hi)) non ?_ root
      intro i hi j hj lt
      exact (graphOK i (memBase (ht hi)) j (memBase (ht hj)) lt).resolve_right (h i hi j hj).1
    · rw [not_nonempty_iff_eq_empty.mp non]
      exact sound [] emp
  have hr : ∀ j ∈ T, rep T j ∈ T ∧ sc d (r j) = sc d (r (rep T j)) := by
    intro j hj
    unfold rep
    split
    · next v => exact ⟨v.2.2,((h j hj _ v.2.2).2 (below j (ht hj) v.1 v.2.1)).1⟩
    · exact ⟨hj,rfl⟩
  rcases hp with ng|p|p
  · exact absurd (ht ng) (show 175 ∉ J by decide)
  · refine forced plain T (fun i => sc d (r i)) e he en hr sup (ann d _ ?_) ht p
    simp [plain,lastEntry]
  · exact forced (mode k T) T (fun i => sc d (r i)) e he en hr sup
      (ann d _ (special d k T h hs)) ht (p k)

lemma recover (root : ∀ i ∈ I, goodRoot i = true) (emp : valid [] = true)
    (hp : pairOK) (hs : sweepOK) (e : ℕ) (he : e ∈ J) (w v : ℕ → ℝ) (hw : Good w) (hv : Good v)
    (hg : ∀ i ∈ J, i ≠ e → sc w (r i) ^ 2 = sc v (r i) ^ 2)
    (k : Fin 3) (hk : sc w {point k.castSucc} ^ 2 = sc v {point k.castSucc} ^ 2) :
    ∀ x ∈ D, w x = v x := by
  classical
  by_contra hn
  let d := w - v
  let s := fun i => sc d (r i)
  let T := (J.erase e).filter fun i => s i ≠ 0
  have ti : T ⊆ J := (filter_subset ..).trans (erase_subset ..)
  have te : e ∉ T := fun z => (mem_erase.mp (mem_filter.mp z).1).1 rfl
  have hj := singleImpossible e he w v hw hv hg hn hp hs _ (spot k) hk
  have co : coherent d T := by
    have h := restrictActive e w v hw hv hg hn hp hs
    intro i hi j hj'
    exact h i (ti hi) (mem_erase.mp (mem_filter.mp hi).1).1 (mem_filter.mp hi).2
      j (ti hj') (mem_erase.mp (mem_filter.mp hj').1).1 (mem_filter.mp hj').2
  have ez : s e = 0 := project root emp d e he T ti te
    (fun _ hi ne nz => mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hi⟩,nz⟩) co k hj
  have all (i : ℕ) (hi : i ∈ J) : s i = 0 := by
    apply project root emp d i hi (T.erase i) ((erase_subset ..).trans ti) (by simp) _ _ k hj
    · intro j hj' nij n
      exact mem_erase.mpr ⟨nij,mem_filter.mpr ⟨mem_erase.mpr ⟨fun a => n (a ▸ ez),hj'⟩,n⟩⟩
    · exact fun a ha b hb => co a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
  apply hn
  intro x hx
  have f := KSD.baseD d x hx
  rw [← sumBase, sum_eq_zero (fun i hi => by rw [show sc d (r i) = 0 from all i hi,mul_zero])] at f
  exact sub_eq_zero.mp ((mul_eq_zero.mp f.symm).resolve_left (by norm_num [denominator]))
end KAO
