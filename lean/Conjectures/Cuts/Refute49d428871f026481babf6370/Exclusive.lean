import Conjectures.Cuts.Refute49d428871f026481babf6370.Needed
import Conjectures.Cuts.Refute49d428871f026481babf6370.Check

namespace RH
open Finset OE OI
open OI.Search (Triple bits_unit bits_union)
open scoped Classical

def Serves (t : Triple) (U : Finset ℕ) := sep U t.1 t.2.1 ∧ sep U t.1 t.2.2

theorem pins {t : Triple} (ht : t ∈ queries) {U : Finset ℕ} (h : Serves t U) :
    ∃ p, bits (yes t p) ⊆ U ∧ bits (yes t (!p)) ⊆ D \ U := by
  obtain ⟨hx,hy,hz,_⟩ := counts t ht
  have hu := bits_unit (mem_range.mp hx)
  have hv := bits_unit (mem_range.mp hy)
  have hw := bits_unit (mem_range.mp hz)
  obtain ⟨ha,hb⟩ := h
  by_cases e : t.1 ∈ U
  · refine ⟨false,?_⟩
    simp [Finset.insert_subset_iff,yes,hu,hv,hw,bits_union,e,hy,hz,ha.mp e,hb.mp e]
  · refine ⟨true,?_⟩
    have hy' := not_not.mp (mt ha.mpr e)
    have hz' := not_not.mp (mt hb.mpr e)
    simp [Finset.insert_subset_iff,yes,hu,hv,hw,bits_union,e,hx,hy',hz']

lemma exclusive {U : Finset ℕ} (hu : U ∈ pool) (hc : Clear U)
    {t s : Triple} (ht : t ∈ queries) (hs : s ∈ queries)
    (hp : Serves t U) (hq : Serves s U) (hl : t.1 < s.1) : False := by
  obtain ⟨p,ha,hb⟩ := pins ht hp
  obtain ⟨q,he,hf⟩ := pins hs hq
  have run := checked t ht s hs hl p q
  unfold test at run
  have ia : bits (yes t p ||| yes s q) ⊆ U := by rw [bits_union]; exact union_subset ha he
  have ib : bits (yes t (!p) ||| yes s (!q)) ⊆ D \ U := by rw [bits_union]; exact union_subset hb hf
  obtain ⟨_,_,_,hh,hi,hk⟩ := RH.Search.complete (@RH.forced) hu ia ib run
  exact conflict_false (RH.Search.props hu).1 hc hh hi hk

theorem no_recovery {H : Finset (Finset ℕ)}
    (sub : old ⊆ H) (size : H.card = 175)
    (small : ∀ U ∈ H, U.card ≤ 85) (hd : ∀ U ∈ H, U ⊆ D) (he : ∀ U ∈ H, Clear U)
    (h : Recover H) : False := by
  obtain ⟨bound,hq⟩ := needed sub size small hd h
  choose! g hg hs using hq
  have inj : Set.InjOn g (↑queries : Set Triple) := by
    intro t ht s hS eq
    obtain ⟨hm,hp⟩ := mem_inter.mp (hg t ht)
    have h1 : Serves t (g t) := hs t ht
    have h2 : Serves s (g t) := by rw [eq]; exact hs s hS
    rcases lt_trichotomy t.1 s.1 with lt|e|gt
    · exact (exclusive hp (he _ hm) ht hS h1 h2 lt).elim
    · have hi : ∀ a ∈ queries, ∀ b ∈ queries, a.1 = b.1 → a = b := by decide +kernel
      exact hi t ht s hS e
    · exact (exclusive hp (he _ hm) hS ht h2 h1 gt).elim
  have lower := card_le_card_of_injOn g (fun t ht => hg t ht) inj
  have num : queries.card = 7 := by decide +kernel
  omega
end RH
