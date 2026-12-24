import Mathlib.Algebra.BigOperators.Ring.Finset
import Conjectures.TriangleLogSaving.Ks05.Groups
namespace KAO
open Finset

def found (o : Mode) (T : Finset ℕ) : Prop :=
  ∃ a : GVec, (∀ j ∈ T, coeff o a T j = 0) ∧
   ∀ e ∈ J, e ∉ T → bil a (vecAt o e) ≠ 0

def picked (T : Finset ℕ) : Prop :=
  175 ∈ T ∨ ((found plain T ∨ ((∃ i ∈ T, Disjoint (r i) patch) ∧ found (alt T) T)) ∧
   (T = ∅ ∨ ∃ i ∈ T, found plain (T.erase i)))

lemma markSpec (j : ℕ) (l : List ℕ) :
    (marks l).testBit (pos j) = true ↔ j ∈ l.toFinset := by
  have inj : Function.Injective pos := by intro x y h; unfold pos at h;omega
  induction l with
  | nil => simp [marks]
  | cons i l ih =>
    change ((2^pos i) ||| marks l).testBit (pos j) = true ↔ _
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,
      inj.eq_iff,List.toFinset_cons,mem_insert]
    exact or_congr eq_comm Iff.rfl

lemma soundOne (o : Mode) (l : List ℕ) (h : checkMode o l = true) : found o l.toFinset := by
  unfold checkMode at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨_,h.2,?_⟩
  intro e he en hz
  have H := zero_bit he h.1.1 hz
  have b := congrArg (fun n : ℕ => n.testBit (pos e)) h.1.2
  simp only [Nat.testBit_or,H,Bool.true_or] at b
  exact en ((markSpec _ _).mp b.symm)

lemma sound (l : List ℕ) (h : valid l = true) : picked l.toFinset := by
  unfold valid at h
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h|⟨a,b⟩
  · exact Or.inl h
  right
  constructor
  · exact a.imp (soundOne _ _) (fun z => ⟨z.1,soundOne _ _ z.2⟩)
  · rcases b with h|⟨i,hi,h⟩
    · exact Or.inl h
    right
    refine ⟨i,hi,?_⟩
    have hm : l.toFinset.erase i = (l.filter (fun j => j ≠ i)).toFinset := by
      ext j
      simp [and_comm]
    rw [hm]
    exact soundOne _ _ h

lemma groupExtend (k : ℕ) (l : List ℕ) (S U : Finset ℕ)
    (hsub : S ⊆ U) (hg : ∀ x ∈ S, ∀ y ∈ S, x < y → y ∈ nbr x)
    (hc : testC k l U = true) : picked (l.toFinset ∪ S) := by
  induction k generalizing l S U with
  | zero =>
    rw [testC, Bool.and_eq_true] at hc
    have hu : U = ∅ := of_decide_eq_true hc.1
    have he : S = ∅ := eq_empty_of_forall_notMem fun x hx => notMem_empty x (hu ▸ hsub hx)
    rw [he, union_empty]
    exact sound l hc.2
  | succ k ih =>
    rw [testC, Bool.and_eq_true] at hc
    by_cases hn : S.Nonempty
    · let x := S.min' hn
      have hx : x ∈ S := min'_mem S hn
      have hnext : S.erase x ⊆ U ∩ nbr x := by
        intro y hy
        obtain ⟨hne,hyt⟩ := mem_erase.mp hy
        have hlt : x < y := lt_of_le_of_ne (min'_le S y hyt) hne.symm
        exact mem_inter.mpr ⟨hsub hyt,hg x hx y hyt hlt⟩
      have hg' : ∀ a ∈ S.erase x, ∀ b ∈ S.erase x, a < b → b ∈ nbr a :=
        fun a ha b hb => hg a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
      have hh := ih (x::l) (S.erase x) (U ∩ nbr x) hnext hg'
        ((of_decide_eq_true hc.2) x (hsub hx))
      rwa [List.toFinset_cons, insert_union, ← union_insert, insert_erase hx] at hh
    · rw [not_nonempty_iff_eq_empty.mp hn, union_empty]
      exact sound l hc.1

lemma groupRoot (T : Finset ℕ) (hi : T ⊆ I) (hne : T.Nonempty)
    (hg : ∀ i ∈ T, ∀ j ∈ T, i < j → j ∈ nbr i)
    (hc : ∀ i ∈ I, goodRoot i = true) :
    picked T := by
  let i := T.min' hne
  have hit : i ∈ T := min'_mem T hne
  have hsub : T.erase i ⊆ nbr i := by
    intro j hj
    obtain ⟨hji,hjt⟩ := mem_erase.mp hj
    exact hg i hit j hjt (lt_of_le_of_ne (min'_le T j hjt) hji.symm)
  have hg' : ∀ a ∈ T.erase i, ∀ b ∈ T.erase i, a < b → b ∈ nbr a :=
    fun a ha b hb => hg a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
  have step := groupExtend 6 [i] (T.erase i) (nbr i) hsub hg' (hc i (hi hit))
  simpa only [List.toFinset_cons,List.toFinset_nil,insert_union,empty_union,insert_erase hit] using step


lemma forced (o : Mode) (T : Finset ℕ) (s : ℕ → ℝ) (e : ℕ) (he : e ∈ J) (en : e ∉ T)
    (hs : ∀ j ∈ T, rep T j ∈ T ∧ s j = s (rep T j))
    (supp : ∀ j ∈ J, j ≠ e → s j ≠ 0 → j ∈ T)
    (hv : ∀ l : Fin 5, (∑ i ∈ J, (vecAt o i l : ℝ)*s i) = 0)
    (sub : T ⊆ J) (hp : found o T) : s e = 0 := by
  obtain ⟨a,ha,hn⟩ := hp
  let f := fun j => (bil a (vecAt o j) : ℝ)*s j
  have fall : ∑ i ∈ J, f i = 0 := by
    simp only [f,bil,Int.cast_add,Int.cast_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum,
      hv,mul_zero,add_zero]
  have hzero : ∑ i ∈ T, f i = 0 := by
    have hr := fun (j : ℕ) (hj : j ∈ T) => (hs j hj).1
    rw [← sum_fiberwise_of_maps_to hr f]
    apply sum_eq_zero
    intro k hk
    have z : (coeff o a T k : ℝ) * s k = 0 := by rw [ha k hk,Int.cast_zero,zero_mul]
    rw [coeff,Int.cast_sum,sum_mul] at z
    refine Eq.trans (sum_congr rfl ?_) z
    intro j hj
    unfold f
    rw [(hs j (mem_filter.mp hj).1).2,(mem_filter.mp hj).2]
  rw [← sum_subset (insert_subset he sub)] at fall
  · rw [sum_insert en,hzero,add_zero] at fall
    exact (mul_eq_zero.mp fall).resolve_left (by exact_mod_cast hn e he en)
  · intro j hj out
    have sj : s j = 0 := by
      by_contra n
      exact out (mem_insert_of_mem (supp j hj (fun h => out (mem_insert.mpr (.inl h))) n))
    simp [f,sj]
end KAO
