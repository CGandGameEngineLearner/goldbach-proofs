import Conjectures.TriangleLogSaving.Nx02.X2core

namespace X2
open XFour Finset

lemma scsub (w v : ℕ → ℝ) (i : ℕ) : sc (w-v) (r i) = sc w (r i) - sc v (r i) := by
  unfold sc
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [Pi.sub_apply]
  split <;> ring

lemma flip_two {w v : ℕ → ℝ} (h : pair w v) : 1 < (flip w v).card := by
  classical
  have ne : (flip w v).Nonempty := by
    by_contra he
    apply h.2.2.2
    have hz (i : ℕ) (hi : i ∈ I) : sc (w-v) (r i) = 0 := by
      rw [scsub]
      exact sub_eq_zero.mpr (by_contra fun hn => he ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩)
    exact fun x hx => sub_eq_zero.mp (inject (w-v) hz x hx)
  obtain ⟨i,hi⟩ := ne
  refine one_lt_card.mpr ⟨i,hi,?_⟩
  by_contra! he
  obtain ⟨hI,hne⟩ := mem_filter.mp hi
  have hn := nullrow (w-v)
  rw [sum_eq_single_of_mem i hI] at hn
  · rw [scsub] at hn
    exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left (rn i hI)))
  · intro j hj hji
    have e : sc w (r j) = sc v (r j) :=
      by_contra fun hn => hji (he j (mem_filter.mpr ⟨hj,hn⟩)).symm
    rw [scsub, e, sub_self, mul_zero]

lemma flip_close {w v : ℕ → ℝ} (h : pair w v) {i j : ℕ}
    (hi : i ∈ flip w v) (hj : j ∈ flip w v) (ij : i < j) :
    ¬ Disjoint (r i) (r j) ∧ ¬ r i ⊆ r j ∧ ¬ r j ⊆ r i := by
  have positive : ∀ x ∈ D, 0 < (w+v) x := fun x hx => add_pos (h.1 x hx) (h.2.1 x hx)
  obtain ⟨hi,ni⟩ := mem_filter.mp hi
  obtain ⟨hj,nj⟩ := mem_filter.mp hj
  exact closeRows _ positive hi hj ij
    (middle w v hi (h.2.2.1 i hi) (by rw [scsub]; exact sub_ne_zero.mpr ni))
    (middle w v hj (h.2.2.1 j hj) (by rw [scsub]; exact sub_ne_zero.mpr nj))

private lemma colors {w v u : ℕ → ℝ} {i : ℕ}
    (hi : i ∈ flip w v ∪ flip w u ∪ flip v u) :
    (i ∈ flip w v ∧ i ∈ flip w u) ∨ (i ∈ flip w v ∧ i ∈ flip v u) ∨
    (i ∈ flip w u ∧ i ∈ flip v u) := by
  simp only [flip, mem_filter, mem_union] at hi ⊢
  grind

private lemma meet {S A B : Finset ℕ} (hs : S.card ≤ 3)
    (ha : A ⊆ S) (hb : B ⊆ S) (ca : 1 < A.card) (cb : 1 < B.card) :
    ∃ i ∈ A, i ∈ B := by
  have h := card_le_card (union_subset ha hb)
  have e := card_union_add_card_inter A B
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  exact ⟨i,mem_inter.mp hi⟩

theorem classify {w v u : ℕ → ℝ} (h : tri w v u) :
    ∃ a ∈ I, ∃ b ∈ I, ∃ c ∈ I, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    flip w v = {a,b} ∧ flip w u = {a,c} ∧ flip v u = {b,c} := by
  obtain ⟨wf,wg,vh⟩ := h
  let S := flip w v ∪ flip w u ∪ flip v u
  have hs : S ⊆ I := union_subset (union_subset (filter_subset ..) (filter_subset ..)) (filter_subset ..)
  have hf : flip w v ⊆ S := fun _ ht => mem_union.mpr (.inl (mem_union.mpr (.inl ht)))
  have hg : flip w u ⊆ S := fun _ ht => mem_union.mpr (.inl (mem_union.mpr (.inr ht)))
  have hh : flip v u ⊆ S := fun _ ht => mem_union.mpr (.inr ht)
  have cf := flip_two wf
  have cg := flip_two wg
  have ch := flip_two vh
  have near (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) (ij : i < j) :
      ¬ Disjoint (r i) (r j) ∧ ¬ r i ⊆ r j ∧ ¬ r j ⊆ r i := by
    rcases colors hi with ⟨f,g⟩ | ⟨f,q⟩ | ⟨g,q⟩ <;>
      rcases colors hj with ⟨f',g'⟩ | ⟨f',q'⟩ | ⟨g',q'⟩
    all_goals first | exact flip_close wf f f' ij | exact flip_close wg g g' ij | exact flip_close vh q q' ij
  have bound : S.card ≤ 3 := by
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (flip w v).card by omega)
    obtain ⟨i,_,j,_,k,_,ij,jk,_,_,sub⟩ := extend hs ⟨t,hf ht⟩ near
    apply (card_le_card sub).trans
    simp [ij.ne,jk.ne,(ij.trans jk).ne]
  have none (i : ℕ) (f : i ∈ flip w v) (g : i ∈ flip w u) (q : i ∈ flip v u) : False := by
    have hi := hs (hf f)
    have fv := (sq_eq_sq_iff_eq_or_eq_neg.mp (wf.2.2.1 i hi)).resolve_left (mem_filter.mp f).2
    have fu := (sq_eq_sq_iff_eq_or_eq_neg.mp (wg.2.2.1 i hi)).resolve_left (mem_filter.mp g).2
    exact (mem_filter.mp q).2 (neg_inj.mp (fv.symm.trans fu))
  obtain ⟨a,af,ag⟩ := meet bound hf hg cf cg
  obtain ⟨b,bf,bq⟩ := meet bound hf hh cf ch
  obtain ⟨c,cg',cq⟩ := meet bound hg hh cg ch
  have aq : a ∉ flip v u := none a af ag
  have bg : b ∉ flip w u := fun g => none b bf g bq
  have fc : c ∉ flip w v := fun f => none c f cg' cq
  have ab : a ≠ b := fun e => bg (e ▸ ag)
  have ac : a ≠ c := fun e => fc (e ▸ af)
  have bc : b ≠ c := fun e => fc (e ▸ bf)
  have cov : ({a,b,c} : Finset ℕ) = S := by
    apply eq_of_subset_of_card_le (insert_subset (hf af)
      (insert_subset (hf bf) (singleton_subset_iff.mpr (hg cg'))))
    simpa [ab,ac,bc] using bound
  refine ⟨a,hs (hf af),b,hs (hf bf),c,hs (hg cg'),ab,ac,bc,?_,?_,?_⟩
  · refine Subset.antisymm ?_ (insert_subset af (singleton_subset_iff.mpr bf))
    intro i hi
    have p := hf hi
    rw [← cov] at p
    simp only [mem_insert, mem_singleton] at p ⊢
    exact p.imp_right (fun e => e.resolve_right fun h => fc (h ▸ hi))
  · refine Subset.antisymm ?_ (insert_subset ag (singleton_subset_iff.mpr cg'))
    intro i hi
    have p := hg hi
    rw [← cov] at p
    simp only [mem_insert, mem_singleton] at p ⊢
    exact p.imp_right (fun e => e.resolve_left fun h => bg (h ▸ hi))
  · refine Subset.antisymm ?_ (insert_subset bq (singleton_subset_iff.mpr cq))
    intro i hi
    have p := hh hi
    rw [← cov] at p
    simp only [mem_insert, mem_singleton] at p ⊢
    exact p.resolve_left fun h => aq (h ▸ hi)

end X2
