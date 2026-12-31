import Conjectures.TriangleLogSaving.Dn03.Align
import Conjectures.TriangleLogSaving.Dn03.Low
import Conjectures.TriangleLogSaving.Dn03.Triples

namespace DN03

lemma sufficient
    (low : ∀ j ∈ A, ∃ cert, lowOK (j % 15015) cert = true)
    (fork : ∀ {p q r l s v : ℕ}, nearKey p q r ∈ nearList → p ≤ 4501 →
      q ≤ D → r < k → l ∈ A → s < 3 → cell l s = q*v →
      4363 ≤ v → v ≤ 9021 → v.Prime → v ≠ p → forkKey p r l ∈ forkList)
    (owner : Bool → ℕ → ℕ)
    (aligned : ∀ (a r l : ℕ), a < k → r < k → l < k → tripleKey a r l ∈ triples →
      ∀ (rev : Bool) (h : ℕ), h < k → Live rev h a → Live rev h r → Live rev h l →
        owner rev (normH rev h) = a) : Check := by
  intro rev h hh
  have bound {x : ℕ} (hx : x ∈ A) : x < k :=
    Finset.mem_range.mp (Finset.mem_filter.mp hx).1
  have unique {a : ℕ} (hstart : Start rev h a) : owner rev (normH rev h) = a := by
    obtain ⟨ha,p,w,r,i,q,l,s,v,hp,hp',hpp,hw,_,hae,hr,hi,hre,_,hq,_,hl,hs,hle,
      hv,hv',hvp,hne⟩ := hstart
    obtain ⟨_,ca⟩ := low a ha.1
    obtain ⟨_,cr⟩ := low r hr.1
    have he := (low_sound ha.1 hp hp' hpp (by decide : 2 < 3) hae ca).1 hw
    have hn := (low_sound hr.1 hp hp' hpp hi hre cr).2 hq
    have hf := fork hn hp' hq (bound hr.1) hl.1 hs hle hv hv' hvp hne
    have ht := triple_mem hp' (bound ha.1) (bound hr.1) (bound hl.1) he hf
    exact aligned a r l (bound ha.1) (bound hr.1) (bound hl.1) ht rev h hh ha hr hl
  intro a b ha hb
  exact (unique ha).symm.trans (unique hb)

end DN03
