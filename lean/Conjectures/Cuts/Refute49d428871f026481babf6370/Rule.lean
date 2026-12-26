import Conjectures.Cuts.Refute49d428871f026481babf6370.Step
namespace RH.Search
open Finset OE OI OI.Search
open scoped Classical

def Implication : Prop :=
  ∀ {a b c : ℕ} {U : Finset ℕ}, U ∈ pool → a ∈ keep → b ∈ keep → c ∈ keep →
    ∀ side : Finset ℕ, (side = U ∨ side = D \ U) →
    (∃ i ∈ row a, i ∉ row b ∧ i ∉ row c) →
    (∃ i ∈ row b, i ∉ row c ∧ i ∉ row a) →
    (∃ i ∈ row c, i ∉ row a ∧ i ∉ row b) →
    (∃ x ∈ side, x ∈ row a ∧ x ∈ row b ∧ x ∈ row c) →
    (∃ y ∈ D, y ∉ side ∧ y ∉ row a ∧ y ∉ row b ∧ y ∉ row c) →
    Cases (row a) (row b) (row c) side

lemma props {U : Finset ℕ} (hu : U ∈ pool) : U ⊆ D ∧ U.card ≤ 85 := by
  obtain ⟨hs,_,hc,_⟩ := mem_filter.mp hu
  exact ⟨mem_powerset.mp hs,hc⟩

lemma eligible {i : ℕ} (h : eligibleId i = true) :
    i ∈ keep ∧ row i = bits (B i) ∧ (bits (B i)).card ≤ 29 := by
  rw [eligibleId,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
  exact ⟨h.1,row_eq _ (mem_range.mp (mem_sdiff.mp h.1).1),by rw [card_bits]; exact h.2⟩

lemma private_point {a b c : ℕ} (h : priv a b c = true) :
    ∃ i ∈ bits a, i ∉ bits b ∧ i ∉ bits c := by
  rw [priv,hit_iff,bits_minus,bits_union] at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨ha,hbc⟩ := mem_sdiff.mp hi
  exact ⟨i,ha,by simpa using hbc⟩

variable {U : Finset ℕ} {t : Triple} {u v : ℕ}

lemma small_rows (ht : allowed t = true) :
    (bits (B t.1)).card ≤ 29 ∧ (bits (B t.2.1)).card ≤ 29 ∧
    (bits (B t.2.2)).card ≤ 29 := by
  simp only [allowed,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,_⟩,_⟩,_⟩ := ht
  exact ⟨(eligible ha).2.2,(eligible hb).2.2,(eligible hc).2.2⟩

lemma apply_rule (rule : Implication) (hu : U ∈ pool) (ht : allowed t = true)
    {V : Finset ℕ} (hv : V = U ∨ V = D \ U)
    (hx : (V ∩ bits (source t)).Nonempty) (hy : (bits (exterior t) \ V).Nonempty) :
    Cases (bits (B t.1)) (bits (B t.2.1)) (bits (B t.2.2)) V := by
  simp only [allowed,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,pa⟩,pb⟩,pc⟩ := ht
  obtain ⟨ha,ea,_⟩ := eligible ha
  obtain ⟨hb,eb,_⟩ := eligible hb
  obtain ⟨hc,ec,_⟩ := eligible hc
  rw [←ea,←eb,←ec]
  apply rule hu ha hb hc V hv
  · rw [ea,eb,ec]; exact private_point pa
  · rw [ea,eb,ec]; exact private_point pb
  · rw [ea,eb,ec]; exact private_point pc
  · obtain ⟨x,hx⟩ := hx
    rw [source,bits_inter,bits_inter,mem_inter,mem_inter,mem_inter] at hx
    rw [ea,eb,ec]
    exact ⟨x,hx.1,hx.2.1.1,hx.2.1.2,hx.2.2⟩
  · obtain ⟨y,hy⟩ := hy
    rw [exterior,bits_compl,bits_union,bits_union] at hy
    simp only [mem_sdiff,mem_union,not_or] at hy
    rw [ea,eb,ec]
    exact ⟨y,hy.1.1,hy.2,hy.1.2.1.1,hy.1.2.1.2,hy.1.2.2⟩

lemma outside (hu : U ∈ pool) (ht : allowed t = true)
    (hx : (U ∩ bits (source t)).Nonempty) : (bits (exterior t) \ U).Nonempty := by
  obtain ⟨x,hx⟩ := hx
  rw [source,bits_inter,bits_inter,mem_inter,mem_inter,mem_inter] at hx
  obtain ⟨ha,hb,hc⟩ := small_rows ht
  rw [exterior,bits_compl,bits_union,bits_union]
  generalize B t.1 = a, B t.2.1 = b, B t.2.2 = c at hx ha hb hc ⊢
  have hs := (props hu).2
  have hy : 0 < (bits a ∩ bits b).card := card_pos.mpr ⟨x,mem_inter.mpr hx.2.1⟩
  have hz : 0 < ((bits a ∪ bits b) ∩ bits c).card :=
    card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_union_left _ hx.2.1.1,hx.2.2⟩⟩
  have he := card_union_add_card_inter (bits a) (bits b)
  have hf := card_union_add_card_inter (bits a ∪ bits b) (bits c)
  have hg := card_union_le ((bits a ∪ bits b) ∪ bits c) U
  have hi : ((bits a ∪ bits b ∪ bits c) ∪ U).card < D.card := by
    rw [D,card_range]; omega
  obtain ⟨y,hy,hnot⟩ := exists_mem_notMem_of_card_lt_card hi
  rw [mem_union,not_or] at hnot
  exact ⟨y,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy,hnot.1⟩,hnot.2⟩⟩

end RH.Search
