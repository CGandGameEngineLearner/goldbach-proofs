import Conjectures.TriangleLogSaving.Oh04.WideRule
namespace OI.Search
open Finset OE
open scoped Classical

def Fits (U : Finset ℕ) (s : State) : Prop := bits s.1 ⊆ U ∧ bits s.2 ⊆ D \ U

variable {U : Finset ℕ} {t : Triple} {u v : ℕ} {mode : Bool}

lemma beyond_good (hw : mode = true → U ∈ wide) (ha : bits u ⊆ U)
    (hb : beyond mode t u = true) :
    ¬U ⊆ bits (B t.1) ∧ ¬U ⊆ bits (B t.2.1) ∧ ¬U ⊆ bits (B t.2.2) := by
  simp only [beyond,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,miss_iff] at hb
  rcases hb with ⟨⟨⟨hm,hi⟩,hj⟩,hk⟩ | ⟨⟨hi,hj⟩,hk⟩
  · have hs : ∀ i ∈ P, ¬U ⊆ bits (B i) := by
      intro i h
      have hl : i < 26 := mem_range.mp h
      rw [←row_eq i (by omega)]
      exact (mem_filter.mp (hw hm)).2 _ h
    exact ⟨hs _ hi,hs _ hj,hs _ hk⟩
  · exact ⟨fun h => hi (ha.trans h),fun h => hj (ha.trans h),fun h => hk (ha.trans h)⟩

lemma pos_sound (rule : Implication) (hu : U ∈ pool) (hw : mode = true → U ∈ wide)
    (fit : Fits U (u,v)) (hne : posBranch mode t u v ≠ []) :
    ∃ p ∈ posBranch mode t u v, Fits U p := by
  rw [posBranch] at hne ⊢
  split at hne
  next he =>
    rw [if_pos he]
    simp only [Bool.and_eq_true,hit_iff,bits_inter] at he
    obtain ⟨⟨ht,x,hx⟩,hb⟩ := he
    have hx' : (U ∩ bits (source t)).Nonempty :=
      ⟨x,mem_inter.mpr ⟨fit.1 (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩⟩
    have hc := apply_rule rule hu ht (Or.inl rfl) hx' (outside hu ht hx')
    obtain ⟨h1,h2,h3⟩ := beyond_good hw fit.1 hb
    obtain ⟨n,hn,hs⟩ := choose_case hc h1 h2 h3
    refine ⟨(u ||| n,v),List.mem_map.mpr ⟨n,hn,rfl⟩,?_,fit.2⟩
    change bits (u ||| n) ⊆ U
    rw [bits_union]
    exact union_subset fit.1 hs
  exact (hne rfl).elim

lemma neg_sound (rule : Implication) (hu : U ∈ pool)
    (fit : Fits U (u,v)) (hne : negBranch t u v ≠ []) :
    ∃ p ∈ negBranch t u v, Fits U p := by
  rw [negBranch] at hne ⊢
  split at hne
  next he =>
    rw [if_pos he]
    simp only [Bool.and_eq_true,hit_iff,bits_inter] at he
    obtain ⟨⟨ht,x,hx⟩,y,hy⟩ := he
    have hx' : ((D \ U) ∩ bits (source t)).Nonempty :=
      ⟨x,mem_inter.mpr ⟨fit.2 (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩⟩
    have hy' : (bits (exterior t) \ (D \ U)).Nonempty :=
      ⟨y,mem_sdiff.mpr ⟨(mem_inter.mp hy).2,fun h =>
        (mem_sdiff.mp h).2 (fit.1 (mem_inter.mp hy).1)⟩⟩
    have hc := apply_rule rule hu ht (Or.inr rfl) hx' hy'
    have no : ∀ {a : ℕ}, (bits a).card ≤ 29 → ¬D \ U ⊆ bits a := by
      intro a ha hn
      have hl := card_le_card hn
      have hm := card_sdiff_add_card_eq_card (props hu).1
      have hs := (props hu).2
      have hd : D.card = 171 := card_range 171
      omega
    obtain ⟨h1,h2,h3⟩ := small_rows ht
    obtain ⟨n,hn,hs⟩ := choose_case hc (no h1) (no h2) (no h3)
    refine ⟨(u,v ||| n),List.mem_map.mpr ⟨n,hn,rfl⟩,fit.1,?_⟩
    change bits (v ||| n) ⊆ D \ U
    rw [bits_union]
    exact union_subset fit.2 hs
  exact (hne rfl).elim

lemma branches_sound (rule : Implication) (hu : U ∈ pool) (hw : mode = true → U ∈ wide)
    (fit : Fits U (u,v)) {R : Rules} {op : ℕ} (hop : op < 1195)
    (hne : branches mode R op u v ≠ []) :
    ∃ p ∈ branches mode R op u v, Fits U p := by
  rw [branches] at hne ⊢
  by_cases h0 : op < 512
  · rw [if_pos h0] at hne ⊢
    exact pos_sound rule hu hw fit hne
  rw [if_neg h0] at hne ⊢
  by_cases h1 : op < 1024
  · rw [if_pos h1] at hne ⊢
    exact neg_sound rule hu fit hne
  rw [if_neg h1]
  have h : op-1024 < 171 := by omega
  by_cases hm : op-1024 ∈ U
  · refine ⟨_,List.mem_cons_self,?_,fit.2⟩
    change bits (u ||| 2^(op-1024)) ⊆ U
    rw [bits_union,bits_unit h]
    exact union_subset fit.1 (singleton_subset_iff.mpr hm)
  · refine ⟨(u,v ||| 2^(op-1024)),by simp,fit.1,?_⟩
    change bits (v ||| 2^(op-1024)) ⊆ D \ U
    rw [bits_union,bits_unit h]
    exact union_subset fit.2 (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_range.mpr h,hm⟩))

end OI.Search

