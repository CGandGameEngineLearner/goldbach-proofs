import Conjectures.TriangleLogSaving.Oj02.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace OJ.Cover
open Finset
open scoped Classical
noncomputable section
abbrev Row := ℕ × Finset ℕ
abbrev Rules := ℕ → Finset (Finset ℕ)

def Covers (E : Rules) (A V : Finset ℕ) (g : Finset Row) : Prop :=
  (∀ p ∈ g, p.1 ∈ A ∧ p.2 ⊆ V ∧ p.2 ∈ E p.1) ∧
  (∀ i ∈ A, ∃! p : Row, p ∈ g ∧ p.1 = i) ∧
  (∀ x ∈ V, ∃! p : Row, p ∈ g ∧ x ∈ p.2)

def fam (E : Rules) (A V : Finset ℕ) : Finset (Finset Row) :=
  (A ×ˢ V.powerset).powerset.filter (Covers E A V)

theorem fam_iff {E : Rules} {A V : Finset ℕ} {g : Finset Row} :
    g ∈ fam E A V ↔ Covers E A V g := by
  rw [fam,mem_filter]
  refine and_iff_right_of_imp ?_
  intro h
  apply mem_powerset.mpr
  intro p hp
  exact mem_product.mpr ⟨(h.1 p hp).1, mem_powerset.mpr (h.1 p hp).2.1⟩

variable {E : Rules} {A V : Finset ℕ} {g : Finset Row} {i : ℕ} {t : Finset ℕ}

private theorem remove (hg : Covers E A V g) (hi : i ∈ A) (ht : t ⊆ V) (hp : (i,t) ∈ g) :
    Covers E (A.erase i) (V \ t) (g.erase (i,t)) := by
  refine ⟨?_,?_,?_⟩
  · intro p h
    obtain ⟨hn,hg'⟩ := mem_erase.mp h
    obtain ⟨ha,hs,he⟩ := hg.1 p hg'
    refine ⟨mem_erase.mpr ⟨fun h' => hn ((hg.2.1 i hi).unique ⟨hg',h'⟩ ⟨hp,rfl⟩),ha⟩,?_,he⟩
    intro x hx
    exact mem_sdiff.mpr ⟨hs hx, fun h' => hn ((hg.2.2 x (ht h')).unique ⟨hg',hx⟩ ⟨hp,h'⟩)⟩
  · intro k hk
    obtain ⟨hn,ha⟩ := mem_erase.mp hk
    obtain ⟨p,⟨h,hk⟩,hu⟩ := hg.2.1 k ha
    refine ⟨p, ⟨mem_erase.mpr ⟨fun e => hn (hk.symm.trans (congrArg Prod.fst e)),h⟩,hk⟩,?_⟩
    exact fun q hq => hu q ⟨(mem_erase.mp hq.1).2,hq.2⟩
  · intro x hx
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hx
    obtain ⟨p,⟨h,hx⟩,hu⟩ := hg.2.2 x hv
    refine ⟨p, ⟨mem_erase.mpr ⟨?_,h⟩,hx⟩,?_⟩
    · rintro rfl; exact hn hx
    · exact fun q hq => hu q ⟨(mem_erase.mp hq.1).2,hq.2⟩

private theorem addBack (hg : Covers E (A.erase i) (V \ t) g) (hi : i ∈ A)
    (ht : t ⊆ V) (he : t ∈ E i) : Covers E A V (insert (i,t) g) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact ⟨hi,ht,he⟩
    · obtain ⟨ha,hs,hE⟩ := hg.1 p h
      exact ⟨(mem_erase.mp ha).2,hs.trans sdiff_subset,hE⟩
  · intro k hk
    by_cases e : k = i
    · subst k
      refine ⟨(i,t),⟨mem_insert_self _ _,rfl⟩,?_⟩
      intro q hq
      exact (mem_insert.mp hq.1).resolve_right (fun h => (mem_erase.mp (hg.1 q h).1).1 hq.2)
    · obtain ⟨p,⟨h,hk⟩,hu⟩ := hg.2.1 k (mem_erase.mpr ⟨e,hk⟩)
      refine ⟨p,⟨mem_insert_of_mem h,hk⟩,?_⟩
      intro q hq
      exact hu q ⟨(mem_insert.mp hq.1).resolve_left (fun h' => e (hq.2.symm.trans
        (congrArg Prod.fst h'))),hq.2⟩
  · intro x hx
    by_cases e : x ∈ t
    · refine ⟨(i,t),⟨mem_insert_self _ _,e⟩,?_⟩
      intro q hq
      exact (mem_insert.mp hq.1).resolve_right fun h => (mem_sdiff.mp ((hg.1 q h).2.1 hq.2)).2 e
    · obtain ⟨p,⟨h,hx⟩,hu⟩ := hg.2.2 x (mem_sdiff.mpr ⟨hx,e⟩)
      refine ⟨p,⟨mem_insert_of_mem h,hx⟩,?_⟩
      intro q hq
      refine hu q ⟨(mem_insert.mp hq.1).resolve_left ?_,hq.2⟩
      rintro rfl
      exact e hq.2

theorem fixed_card (hi : i ∈ A) (ht : t ⊆ V) (he : t ∈ E i) :
    ((fam E A V).filter fun g => (i,t) ∈ g).card = (fam E (A.erase i) (V \ t)).card := by
  refine card_nbij' (fun g => g.erase (i,t)) (insert (i,t)) ?_ ?_ ?_ ?_
  · intro g h
    obtain ⟨hg,hp⟩ := mem_filter.mp h
    exact fam_iff.mpr (remove (fam_iff.mp hg) hi ht hp)
  · intro g h
    exact mem_filter.mpr ⟨fam_iff.mpr (addBack (fam_iff.mp h) hi ht he), mem_insert_self _ _⟩
  · intro g h
    exact insert_erase (mem_filter.mp h).2
  · intro g h
    exact erase_insert (fun hp => (mem_erase.mp ((fam_iff.mp h).1 (i,t) hp).1).1 rfl)

theorem empty_card (E : Rules) (V : Finset ℕ) : (fam E ∅ V).card = if V = ∅ then 1 else 0 := by
  by_cases h : V = ∅
  · subst V
    have eq : fam E ∅ ∅ = {∅} := by
      ext g
      rw [fam_iff,mem_singleton]
      constructor
      · exact fun hg => eq_empty_of_forall_notMem (fun p hp => notMem_empty _ (hg.1 p hp).1)
      · rintro rfl; simp [Covers]
    rw [eq, card_singleton,ite_eq_left rfl]
  · rw [ite_eq_right h,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro g hg
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr h
    obtain ⟨p,hp,_⟩ := (fam_iff.mp hg).2.2 x hx
    exact notMem_empty _ ((fam_iff.mp hg).1 p hp.1).1

end
end OJ.Cover
