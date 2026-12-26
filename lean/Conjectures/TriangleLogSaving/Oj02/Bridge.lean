import Conjectures.TriangleLogSaving.Oj02.Cover
import Conjectures.TriangleLogSaving.Oj02.NecDisj

namespace OJ
open Finset
open scoped Classical

noncomputable def rules (b : Bool) (i : ℕ) : Finset (Finset ℕ) :=
  X.powerset.filter fun t =>
    t.card = 3 ∧ ok (src i ∪ t) ∧ (b = true → ∀ x ∈ t, ¬ban i x)

theorem rules_iff (b : Bool) (i : ℕ) (t : Finset ℕ) :
    t ∈ rules b i ↔ (t ⊆ X ∧ t.card = 3 ∧ ok (src i ∪ t)) ∧
      (b = true → ∀ x ∈ t, ¬ban i x) := by
  rw [rules,mem_filter,mem_powerset]
  simp only [and_assoc]

private theorem covers_graph {b : Bool} {f : ℕ → Finset ℕ} (hv : valid f)
    (ha : b = true → allowed f) : Cover.Covers (rules b) G X (graph f) := by
  have has : ∀ i ∈ G, (i, f i) ∈ graph f := fun i hi =>
    mem_image.mpr ⟨i,hi,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have hs : f i ⊆ X := by
      rw [← hv.1]
      exact fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩
    have ho : ok (src i ∪ f i) := by
      simpa only [row,ite_eq_left hi] using (hv.2 i hi).2
    exact ⟨hi,hs,(rules_iff b i _).mpr ⟨⟨hs,(hv.2 i hi).1,ho⟩,fun h => ha h i hi⟩⟩
  · intro i hi
    refine ⟨(i,f i),⟨has i hi,rfl⟩,?_⟩
    rintro p ⟨hp,h⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    change j = i at h
    subst j
    rfl
  · intro x hx
    rw [← hv.1] at hx
    obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
    refine ⟨(i,f i),⟨has i hi,hxi⟩,?_⟩
    rintro p ⟨hp,h⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    have e : j = i := vunique f hv hi hxi hj h
    subst j
    rfl

private theorem graph_of_covers {b : Bool} {g : Finset Cover.Row}
    (hg : Cover.Covers (rules b) G X g) :
    ∃ f, valid f ∧ g = graph f ∧ (b = true → allowed f) := by
  have select : ∀ i : ℕ, ∃ t : Finset ℕ, i ∈ G → (i,t) ∈ g := by
    intro i
    by_cases hi : i ∈ G
    · obtain ⟨⟨j,t⟩,⟨hp,hj⟩,_⟩ := hg.2.1 i hi
      change j = i at hj
      subst j
      exact ⟨t,fun _ => hp⟩
    · exact ⟨∅,fun h => (hi h).elim⟩
  choose f hf using select
  have rep : ∀ p ∈ g, p = (p.1,f p.1) := by
    intro p hp
    have hi := (hg.1 p hp).1
    exact (hg.2.1 p.1 hi).unique ⟨hp,rfl⟩ ⟨hf p.1 hi,rfl⟩
  have eq : g = graph f := by
    ext p
    rw [graph,mem_image]
    constructor
    · exact fun hp => ⟨p.1,(hg.1 p hp).1,(rep p hp).symm⟩
    · rintro ⟨i,hi,rfl⟩
      exact hf i hi
  have hu : G.biUnion f = X := by
    ext x
    rw [mem_biUnion]
    constructor
    · rintro ⟨i,hi,hx⟩
      exact (hg.1 _ (hf i hi)).2.1 hx
    · intro hx
      obtain ⟨p,⟨hp,hx'⟩,_⟩ := hg.2.2 x hx
      refine ⟨p.1,(hg.1 p hp).1,?_⟩
      have h : p.2 = f p.1 := congrArg Prod.snd (rep p hp)
      exact h ▸ hx'
  have he : ∀ i ∈ G, f i ∈ rules b i := fun i hi => (hg.1 _ (hf i hi)).2.2
  refine ⟨f,⟨hu,?_⟩,eq,?_⟩
  · intro i hi
    rw [row,ite_eq_left hi]
    exact ((rules_iff b i _).mp (he i hi)).1.2
  · intro h i hi
    exact ((rules_iff b i _).mp (he i hi)).2 h

theorem all_eq : allG = Cover.fam (rules false) G X := by
  ext g
  rw [allG,mem_filter,Cover.fam_iff]
  constructor
  · rintro ⟨_,f,hv,rfl⟩
    exact covers_graph hv (by simp)
  · intro hg
    obtain ⟨f,hv,he,_⟩ := graph_of_covers hg
    exact ⟨(mem_filter.mp (Cover.fam_iff.mpr hg)).1,f,hv,he⟩

theorem surv_eq (h : ∀ f, valid f → (passes N (row f) ↔ allowed f)) :
    survivors = Cover.fam (rules true) G X := by
  ext g
  rw [survivors,mem_filter,Cover.fam_iff]
  constructor
  · rintro ⟨_,f,hv,rfl,hp⟩
    exact covers_graph hv (fun _ => (h f hv).mp hp)
  · intro hg
    obtain ⟨f,hv,he,ha⟩ := graph_of_covers hg
    refine ⟨?_,f,hv,he,(h f hv).mpr (ha rfl)⟩
    rw [all_eq,he,Cover.fam_iff]
    exact covers_graph hv (by simp)

end OJ
