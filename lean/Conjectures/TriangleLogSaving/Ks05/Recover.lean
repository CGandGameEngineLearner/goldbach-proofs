import Conjectures.TriangleLogSaving.Ks05.Ann
import Conjectures.TriangleLogSaving.Ks05.Disjoint
import Conjectures.TriangleLogSaving.Ks05.Graph
namespace KAO
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
lemma below : ∀ i ∈ J, 28 ≤ i → i ∉ L → r i ⊆ r (i % 28) := by decide +kernel


def coherent (d : ℕ → ℝ) (T : Finset ℕ) := ∀ i ∈ T, ∀ j ∈ T,
    ¬ Disjoint (r i) (r j) ∧ (r i ⊆ r j → sc d (r i) = sc d (r j) ∧
      ∀ x ∈ r j, x ∉ r i → d x = 0)

lemma patchRead (d : ℕ → ℝ) (hd : sc d patch = 0) :
    ∑ i ∈ J, ((KSD.read 70 i - 2*adj 145 i : ℤ) : ℝ)*sc d (r i) = 0 := by
  have h : 145 ∈ D := by decide
  have h' : patch ⊆ D := by decide
  rw [KBScene.readSet d h',patch,sum_insert (by decide),sum_singleton] at hd
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  rw [sumBase,KSD.readOut d 70 (by decide),sumBase,KSD.baseD d 145 h,
    KSD.singletonRead d 70 (by decide)]
  linear_combination (denominator : ℝ) * hd

lemma enhanced (d : ℕ → ℝ) (T : Finset ℕ) (h : coherent d T) (hd : sc d patch = 0) :
    ∑ i ∈ J, (lastEntry (alt T) i : ℝ) * sc d (r i) = 0 := by
  by_cases hn : (18 ∈ T ∧ 102 ∈ T) ∨ (3 ∈ T ∧ 87 ∈ T)
  · have z : d 54 = 0 := by
      rcases hn with a|a
      · exact ((h 102 a.2 18 a.1).2 (by decide +kernel)).2 54 (by decide +kernel) (by decide +kernel)
      · exact ((h 87 a.2 3 a.1).2 (by decide +kernel)).2 54 (by decide +kernel) (by decide +kernel)
    refine Eq.trans ?_ ((congrArg₂ (fun a b : ℝ => a+b) (patchRead d hd)
      (anchor d 54 (by decide) z)).trans (add_zero _))
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [lastEntry,alt,ite_eq_left hn,ite_eq_right (by decide : (2 : Mode) ≠ plain),
      ite_eq_left rfl,Int.cast_add,add_mul]
  refine Eq.trans (sum_congr rfl ?_) (patchRead d hd)
  intro i hi
  rw [lastEntry,alt,ite_eq_right hn,ite_eq_right (by decide : (1 : Mode) ≠ plain),
    ite_eq_right (by decide : (1 : Mode) ≠ 2),add_zero]

lemma byRows (d : ℕ → ℝ) (e : ℕ) (he : e ∈ J) (T : Finset ℕ)
    (ht : T ⊆ J) (en : e ∉ T)
    (sup : ∀ i ∈ J, i ≠ e → sc d (r i) ≠ 0 → i ∈ T) (h : coherent d T)
    (o : Mode) (hp : found o T)
    (hl : o ≠ plain → ∑ i ∈ J, (lastEntry o i : ℝ) * sc d (r i) = 0) :
    sc d (r e) = 0 := by
  have hr : ∀ j ∈ T, rep T j ∈ T ∧ sc d (r j) = sc d (r (rep T j)) := by
    intro j hj
    unfold rep
    split
    · next v => exact ⟨v.2.2,((h j hj _ v.2.2).2 (below j (ht hj) v.1 v.2.1)).1⟩
    · exact ⟨hj,rfl⟩
  refine forced o T (fun i => sc d (r i)) e he en hr sup (ann d _ ?_) ht hp
  by_cases hz : o = plain
  · simp [hz,lastEntry]
  exact hl hz

lemma recover (root : ∀ i ∈ I, goodRoot i = true) (emp : valid [] = true)
    (hp : pairOK) (hs : sweepOK) (e : ℕ) (w v : ℕ → ℝ) (hw : Good w) (hv : Good v)
    (hg : ∀ i ∈ J, i ≠ e → sc w (r i) ^ 2 = sc v (r i) ^ 2)
    (hpair : e ∈ J → sc w patch ^ 2 = sc v patch ^ 2) :
    ∀ x ∈ D, w x = v x := by
  classical
  by_contra hn
  let d := w - v
  let s := fun i => sc d (r i)
  let T := (J.erase e).filter fun i => s i ≠ 0
  have ti : T ⊆ J := (filter_subset ..).trans (erase_subset ..)
  have te : e ∉ T := fun z => (mem_erase.mp (mem_filter.mp z).1).1 rfl
  have co : coherent d T := by
    have h := restrictActive e w v hw hv hg hn hp hs
    intro i hi j hj'
    exact h i (ti hi) (mem_erase.mp (mem_filter.mp hi).1).1 (mem_filter.mp hi).2
      j (ti hj') (mem_erase.mp (mem_filter.mp hj').1).1 (mem_filter.mp hj').2
  have hpick : picked T := by
    by_cases non : T.Nonempty
    · refine groupRoot T (fun _ hi => memBase (ti hi)) non ?_ root
      intro i hi j hj lt
      exact (graphOK i (memBase (ti hi)) j (memBase (ti hj)) lt).resolve_right (co i hi j hj).1
    · rw [not_nonempty_iff_eq_empty.mp non]
      exact sound [] emp
  have cert := hpick.resolve_left (fun h => absurd (ti h) (show 175 ∉ J by decide))
  have sup : ∀ i ∈ J, i ≠ e → s i ≠ 0 → i ∈ T :=
    fun _ hi ne n => mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hi⟩,n⟩
  have ez : e ∈ J → s e = 0 := by
    intro he
    rcases cert.1 with hp0|⟨⟨i,hi,dis⟩,hp1⟩
    · exact byRows d e he T ti te sup co plain hp0 (fun n => (n rfl).elim)
    · have hp2 := noGap e w v hw hv hg hn hp (hpair he) i (ti hi)
        (mem_erase.mp (mem_filter.mp hi).1).1 (mem_filter.mp hi).2 dis
      exact byRows d e he T ti te sup co (alt T) hp1 (fun _ => enhanced _ _ co hp2)
  have sub : ∀ i ∈ J, s i ≠ 0 → i ∈ T := by
    intro i hi n
    exact sup i hi (by intro a;subst i;exact n (ez hi)) n
  have all (i : ℕ) (hi : i ∈ J) : s i = 0 := by
    by_contra n
    rcases cert.2 with z|⟨j,hj,c⟩
    · exact notMem_empty i (z ▸ sub i hi n)
    have z : s j = 0 := by
      refine byRows d j (ti hj) (T.erase j) ((erase_subset ..).trans ti) (by simp) ?_ ?_ plain c
        (fun m => (m rfl).elim)
      · exact fun k hk ne nz => mem_erase.mpr ⟨ne,sub k hk nz⟩
      · exact fun a ha b hb => co a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
    exact (mem_filter.mp hj).2 z
  apply hn
  intro x hx
  have f := KSD.baseD d x hx
  rw [← sumBase, sum_eq_zero (fun i hi => by rw [show sc d (r i) = 0 from all i hi,mul_zero])] at f
  exact sub_eq_zero.mp ((mul_eq_zero.mp f.symm).resolve_left (by norm_num [denominator]))
end KAO
