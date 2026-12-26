import Conjectures.TriangleLogSaving.Ow02.Rank
import Conjectures.TriangleLogSaving.Ow02.Certificates
import Conjectures.TriangleLogSaving.Ow02.Count
import Conjectures.TriangleLogSaving.Ow02.Quartet
import Conjectures.TriangleLogSaving.Ow02.Singular
import Conjectures.TriangleLogSaving.Ow02.Sufficient

namespace OW02
open PairErasure Finset OV01 OV03
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem quartets : ∀ p ∈ indices, ¬ safe (choice p) ↔ fails p = true := by
  rintro ⟨b,c⟩ h
  obtain ⟨hp,hlt⟩ := mem_filter.mp h
  obtain ⟨hb,hc⟩ := mem_product.mp hp
  have bc : b < c := hlt
  have ne : w b ≠ w c := fun e => bc.ne (win_inj hb hc e)
  have check := certificates (mem_range.mp hc) bc
  change ¬safe {w b,w c} ↔ quadBit b c = true
  constructor
  · intro hq
    exact check.1 (found (quad_only (fix_mem hb) (fix_mem hc) ne hq))
  · intro flag
    obtain ⟨hi,hj,lt,ready⟩ := check.2.2.1 flag
    exact quad_bad (fix_mem hb) (fix_mem hc) ne hi hj lt (ready_balanced ready)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem recovery : ∀ p ∈ indices, unique (choice p) ↔ ok p = true := by
  rintro ⟨b,c⟩ h
  obtain ⟨hp,hlt⟩ := mem_filter.mp h
  obtain ⟨hb,hc⟩ := mem_product.mp hp
  have bc : b < c := hlt
  have ne : w b ≠ w c := fun e => bc.ne (win_inj hb hc e)
  have check := certificates (mem_range.mp hc) bc
  have rank := verified_rank (mem_range.mp hc) bc
  change unique {w b,w c} ↔ (!(rankBit b c || pairBit b c)) = true
  rw [Bool.not_eq_true', Bool.or_eq_false_iff]
  constructor
  · intro good
    constructor
    · exact Bool.eq_false_iff.mpr fun hbad =>
        sing_bad (fix_mem hb) (fix_mem hc) (rank.mp hbad) good
    · apply Bool.eq_false_iff.mpr
      intro hbad
      obtain ⟨q,fi,fj,e⟩ := check.2.2.2 hbad
      obtain ⟨_,_,lt,r⟩ := check.2.2.1 q
      exact clash_bad (fix_mem hb) (fix_mem hc) (mem2.mpr ⟨fi,fj,lt,e⟩)
        (ready_balanced r) good
  · rintro ⟨nr,np⟩ u v hu hv hs
    by_contra hn
    let F := M.filter fun U => obs U u ≠ obs U v
    have hf : ∀ U, U ∈ F ↔ U ∈ M ∧ obs U u ≠ obs U v := fun _ => mem_filter
    have hh : ∀ U ∈ M, (obs U u)^2 = (obs U v)^2 :=
      fun U hU => hs U (mem_union_left _ hU)
    rcases bound hu hv hn hh hf with two | three
    · have p := check.2.1 (found_pair (clash_only (fix_mem hb) (fix_mem hc) ne hu hv hn hs hf two))
      exact Bool.false_ne_true (np.symm.trans p)
    · have q := rank.mpr (sing_of_three (fix_mem hb) (fix_mem hc) hu hv hn hs hf three)
      exact Bool.false_ne_true (nr.symm.trans q)

theorem answer : both.card = 827 ∧ (both.filter fun H => ¬ safe H).card = 3 ∧
    (sols.filter fun H => ¬ safe H).card = 13 :=
  counts recovery quartets

end OW02
