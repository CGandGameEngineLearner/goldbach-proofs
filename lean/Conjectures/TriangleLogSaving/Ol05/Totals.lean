import Mathlib
import Conjectures.TriangleLogSaving.Ol05.Bounds
import Conjectures.TriangleLogSaving.Ol05.Flip
import Conjectures.TriangleLogSaving.Ol05.Laws

namespace F
open Finset
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem flip_hit (V : Finset ℕ) (a : ℕ × ℕ × ℕ × ℕ) (ha : a ∈ need) :
    hit (D \ V) a ↔ hit V a := by
  rcases a with ⟨x,y,z,w⟩
  obtain ⟨hs,_,_⟩ := mem_filter.mp ha
  simp only [allT, mem_product] at hs
  obtain ⟨hx,hy,hz,hw⟩ := hs
  simp only [hit,flip_sep V hx hy,flip_sep V hz hw]

theorem net_valid {V : Finset ℕ} (h : V ∈ bigNet ∪ extras) :
    Cert.Valid V ∧ 0 ∉ V := by
  rcases mem_union.mp h with hb|he
  · obtain ⟨hv,hp,h1,h2⟩ := mem_filter.mp hb
    have hz := bigUnion_zero hv
    exact ⟨⟨bigUnion_sub hv,bigUnion_ok hv,h1,h2,bigSafe hv h1 h2,hp,
      ⟨0,mem_sdiff.mpr ⟨by decide,hz⟩⟩⟩,hz⟩
  · have hz := extras_zero he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    obtain ⟨hp,h1,h2,ho,hs⟩ := extra_sound j (mem_range.mp hj)
    exact ⟨⟨filter_subset _ _,ho,h1,h2,hs,hp,⟨0,mem_sdiff.mpr ⟨by decide,hz⟩⟩⟩,hz⟩

theorem valid_net
    (h : ∀ {V : Finset ℕ}, Cert.Valid V → 0 ∉ V → V ∈ bigUnion ∨ Cert.Listed V)
    {V : Finset ℕ} (hv : Cert.Valid V) (hz : 0 ∉ V) : V ∈ bigNet ∪ extras := by
  apply mem_union.mpr
  rcases h hv hz with hb|he|he
  · exact .inl (mem_filter.mpr ⟨hb,hv.pos,hv.orig,hv.orig'⟩)
  · exact .inr he
  · exact False.elim (extras_zero he (mem_sdiff.mpr ⟨by decide,hz⟩))

def awayZero (V : Finset ℕ) : Finset ℕ := if 0 ∈ V then D \ V else V
def shortSide (V : Finset ℕ) : Finset ℕ := if V.card ≤ 85 then V else D \ V

theorem away_mem
    (h : ∀ {V : Finset ℕ}, Cert.Valid V → 0 ∉ V → V ∈ bigUnion ∨ Cert.Listed V)
    {V : Finset ℕ} (hv : V ∈ pool) : awayZero V ∈ bigNet ∪ extras := by
  have hh := ((pool_iff_valid V).mp hv).1
  unfold awayZero
  split
  · rename_i hz
    exact valid_net h hh.swap (fun ht => (mem_sdiff.mp ht).2 hz)
  · rename_i hz
    exact valid_net h hh hz

theorem short_mem {V : Finset ℕ} (hv : V ∈ bigNet ∪ extras) :
    shortSide V ∈ pool := by
  have hh := (net_valid hv).1
  have hc := flip_card hh.sub
  unfold shortSide
  split
  · rename_i hle
    exact (pool_iff_valid _).mpr ⟨hh,hle⟩
  · exact (pool_iff_valid _).mpr ⟨hh.swap,by omega⟩

theorem norm_card : (bigNet ∪ extras).card = 165419 := by
  have hd : Disjoint bigNet extras := by
    apply disjoint_left.mpr
    intro V hv he
    exact disjoint_left.mp extras_disj he (mem_filter.mp hv).1
  rw [card_union_of_disjoint hd,bigNet_card,extras_card]

theorem pool_card
    (h : ∀ {V : Finset ℕ}, Cert.Valid V → 0 ∉ V → V ∈ bigUnion ∨ Cert.Listed V) :
    pool.card = 165419 := by
  apply Eq.trans _ norm_card
  refine card_bij' (fun V _ => awayZero V) (fun V _ => shortSide V)
    (fun _ hv => away_mem h hv) (fun _ hv => short_mem hv) ?_ ?_
  · intro V hv
    obtain ⟨hV,hc⟩ := (pool_iff_valid V).mp hv
    have he := flip_card hV.sub
    change shortSide (awayZero V) = V
    by_cases hz : 0 ∈ V
    · have hgt : ¬ (D \ V).card ≤ 85 := by omega
      rw [awayZero,ite_eq_left hz,shortSide,ite_eq_right hgt,flip_twice hV.sub]
    · rw [awayZero,ite_eq_right hz,shortSide,ite_eq_left hc]
  · intro V hv
    obtain ⟨hV,hz⟩ := net_valid hv
    by_cases hc : V.card ≤ 85
    · rw [shortSide,ite_eq_left hc,awayZero,ite_eq_right hz]
    · have had : 0 ∈ D \ V := mem_sdiff.mpr ⟨by decide,hz⟩
      rw [shortSide,ite_eq_right hc,awayZero,ite_eq_left had,flip_twice hV.sub]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cost_iff
    (h : ∀ {V : Finset ℕ}, Cert.Valid V → 0 ∉ V → V ∈ bigUnion ∨ Cert.Listed V) :
    ∀ a ∈ need, ∀ n ≤ 7, cost a n ↔ ∃ V ∈ bigNet ∪ extras,
      hit V a ∧ (V.card ≤ n ∨ (D \ V).card ≤ n) := by
  intro a ha n hn
  constructor
  · rintro ⟨V,hv,hx,hc⟩
    refine ⟨awayZero V,away_mem h hv,?_⟩
    by_cases hz : 0 ∈ V
    · have hs := ((pool_iff_valid V).mp hv).1.sub
      rw [awayZero,ite_eq_left hz,flip_hit V a ha,flip_twice hs]
      exact ⟨hx,.inr hc⟩
    · rw [awayZero,ite_eq_right hz]
      exact ⟨hx,.inl hc⟩
  · rintro ⟨V,hv,hx,hc⟩
    have hV := (net_valid hv).1
    rcases hc with h1|h2
    · exact ⟨V,(pool_iff_valid V).mpr ⟨hV,by omega⟩,hx,h1⟩
    · exact ⟨D \ V,(pool_iff_valid _).mpr ⟨hV.swap,by omega⟩,(flip_hit V a ha).mpr hx,h2⟩

end F
