import Conjectures.Cuts.Refute6855f8a482f6571ad076abe0.Allocation
import Conjectures.Cuts.Refute6855f8a482f6571ad076abe0.Attach
import Conjectures.Cuts.Refute6855f8a482f6571ad076abe0.Thin

/-
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
namespace CylinderSpace

open Set
variable {A : Data} {j : Stage} {q : Req}

theorem idle (o : Old A j) (hn : ¬ ∃ q, Live A j q) :
    ∃ c, Ready A j c := by
  obtain ⟨r,h⟩ := choose_outside (o.small_used countable_empty)
  refine ⟨⟨r,fun _ => 0,0,fun _ => ∅⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    unused (fun h' => h (Or.inr h')),?_,?_⟩
  · exact monotone_const
  · exact fun _ => empty_subset _
  · exact fun _ => countable_empty
  · exact fun _ _ _ => ⟨0,fun _ h => h.elim⟩
  · exact fun _ _ _ => ⟨0,fun _ _ => Iff.rfl⟩
  · exact fun _ _ h => h.elim
  · exact fun _ _ h => h.elim
  · exact fun _ _ h => h.elim
  · exact fun _ _ h => h.elim
  · exact fun _ _ h => h.elim
  · exact fun q h => (hn ⟨q,h⟩).elim

theorem populate (o : Old A j) (h : Live A j q) : ∃ c, Ready A j c := by
  obtain ⟨r,f⟩ := allocate o h
  have get (n : ℕ) : ∃ m, Near n r (A (q.2 n m)).r ∧ n < (A (q.2 n m)).a q.1 := by
    obtain ⟨_,⟨m,rfl⟩,v⟩ := f.bad n
    exact ⟨m,v⟩
  choose d hd he using get
  let z (n : ℕ) := q.2 n (d n)
  have old (n) : z n ∈ Before j := h.earlier n _
  obtain ⟨k,θ,lθ,dθ,pθ⟩ := thin (fun n => (A (z n)).a)
    (fun n => (o.laws _ (old n)).inc) _ he
  obtain ⟨a,ma,agree,fail⟩ := diagonal (o.small_tests h) r f.exc
    (o.laws _ (old (θ 0))).inc k
  let x (n : ℕ) := z (θ n)
  let t (n : ℕ) := max n (k+1)
  let W (n : ℕ) := (A (x n)).B (t n)
  have hx (n) : x n ∈ Before j := old _
  have ht (n) : n ≤ t n := le_max_left _ _
  have ws (n) : W n ⊆ (A (x n)).B 0 := (o.laws _ (hx n)).dec (Nat.zero_le _)
  have wp (n) : W n ⊆ pool A q := fun _ hz =>
    mem_iUnion.mpr ⟨θ n,mem_iUnion.mpr ⟨d (θ n),ws n hz⟩⟩
  have wo (n) : W n ⊆ Before j := o.sub (hx n)
  have high (n) (y) (hy : y ∈ W n) : n < (A y).a k := by
    by_contra! le
    have e := (o.laws _ (hx n)).levels _ _ hy k
      (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _)) (le.trans (ht n))
    exact (dθ n).not_ge (e ▸ le)
  refine ⟨⟨r,a,k,W⟩,ma,wo,?_,?_,?_,?_,?_,high,?_,f.old,?_,?_⟩
  · exact fun n => (o.laws _ (hx n)).small.mono (ws n)
  · exact fun n => (o.laws _ (hx n)).far _
  · exact fun y hy n => o.control _ hy _ (hx n) (t n)
  · intro n y hy
    exact ((hd (θ n)).down (lθ n)).trans (((o.laws _ (hx n)).near _ _ hy).down (ht n))
  · intro n y hy i hi b
    change y ∈ W n at hy
    rcases lt_or_ge i k with lt|ge
    · have e := (o.laws _ (hx n)).levels _ y hy i (hi.trans_le (ht n)) (b.trans (ht n))
      exact e.trans ((pθ n i lt).trans (agree i lt).symm)
    · exact ((high n y hy).not_ge (((o.laws _ (wo n hy)).inc ge).trans b)).elim
  · exact fun n y hy => f.out y (wp n hy)
  · exact fun g n hg => fail g (wp n hg)
  · intro p hp n
    have eq : p = q := Option.some.inj (hp.reg.symm.trans h.reg)
    subst p
    exact ⟨θ n,lθ n,x n,mem_range_self _,(o.laws _ (hx n)).contains _⟩

theorem extend (o : Old A j) : ∃ v : Row, ∀ D : Data, EqOn A D (Before j) →
    D (Sum.inr j) = v → Step D j := by
  have : ∃ c, Ready A j c := by
    by_cases h : ∃ q, Live A j q
    · exact populate o h.choose_spec
    · exact idle o h
  obtain ⟨c,e⟩ := this
  exact ⟨c.row j,fun _ he eq => (e.step o).copy (eq_old.symm.trans he)
    (put_new.trans eq.symm)⟩

end CylinderSpace
