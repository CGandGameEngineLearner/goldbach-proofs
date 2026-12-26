import Conjectures.Cuts.Refute49d428871f026481babf6370.Rule
namespace RH.Search
open Finset OE OI OI.Search
open scoped Classical


def Fits (U : Finset ℕ) (s : State) : Prop := bits s.1 ⊆ U ∧ bits s.2 ⊆ D \ U

variable {U : Finset ℕ} {t : Triple} {u v : ℕ}

lemma pos_sound (rule : Implication) (hu : U ∈ pool)
    (fit : Fits U (u,v)) (hne : posBranch t u v ≠ []) :
    ∃ p ∈ posBranch t u v, Fits U p := by
  rw [posBranch] at hne ⊢
  split at hne
  next he =>
    rw [ite_eq_left he]
    simp only [Bool.and_eq_true,hit_iff,bits_inter] at he
    obtain ⟨ht,x,hx⟩ := he
    have hx' : (U ∩ bits (source t)).Nonempty :=
      ⟨x,mem_inter.mpr ⟨fit.1 (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩⟩
    have hc := apply_rule rule hu ht (Or.inl rfl) hx' (outside hu ht hx')
    have hs (i : ℕ) (h : U ⊆ bits (B i)) : Fits U (u,v ||| (world ^^^ B i)) := by
      refine ⟨fit.1,?_⟩
      change bits (v ||| (world ^^^ B i)) ⊆ D \ U
      rw [bits_union,bits_compl]
      exact union_subset fit.2 (sdiff_subset_sdiff (Subset.refl _) h)
    by_cases h1 : U ⊆ bits (B t.1)
    · exact ⟨_,List.mem_cons_self,hs _ h1⟩
    by_cases h2 : U ⊆ bits (B t.2.1)
    · exact ⟨_,by simp,hs _ h2⟩
    by_cases h3 : U ⊆ bits (B t.2.2)
    · exact ⟨_,by simp,hs _ h3⟩
    obtain ⟨n,hn,hsub⟩ := choose_case hc h1 h2 h3
    refine ⟨(u ||| n,v),List.mem_append_right _ (List.mem_map.mpr ⟨n,hn,rfl⟩),?_,fit.2⟩
    change bits (u ||| n) ⊆ U
    rw [bits_union]
    exact union_subset fit.1 hsub
  exact (hne rfl).elim

lemma neg_sound (rule : Implication) (hu : U ∈ pool)
    (fit : Fits U (u,v)) (hne : negBranch t u v ≠ []) :
    ∃ p ∈ negBranch t u v, Fits U p := by
  rw [negBranch] at hne ⊢
  split at hne
  next he =>
    rw [ite_eq_left he]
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

lemma branches_sound (rule : Implication) (hu : U ∈ pool)
    (fit : Fits U (u,v)) {R : Rules} {op : ℕ} (hop : op < 1195)
    (hne : branches R op u v ≠ []) :
    ∃ p ∈ branches R op u v, Fits U p := by
  rw [branches] at hne ⊢
  by_cases h0 : op < 512
  · rw [ite_eq_left h0] at hne ⊢
    exact pos_sound rule hu fit hne
  rw [ite_eq_right h0] at hne ⊢
  by_cases h1 : op < 1024
  · rw [ite_eq_left h1] at hne ⊢
    exact neg_sound rule hu fit hne
  rw [ite_eq_right h1]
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

end RH.Search

