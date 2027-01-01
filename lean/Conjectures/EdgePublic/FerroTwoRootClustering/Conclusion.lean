import Conjectures.EdgePublic.FerroTwoRootClustering.Field
import Conjectures.EdgePublic.FerroTwoRootClustering.Vary
import Conjectures.EdgePublic.FerroTwoRootClustering.EndResult
import Conjectures.EdgePublic.FerroTwoRootClustering.WardResult

noncomputable section
namespace FTOD.Two
open Root Press Filter
open scoped Topology Classical

theorem links_of_mag {β m : ℝ} (hb : 0 < β) (hg : Mag β m) : Links β m := by
  have hv : Variation β := fun hr => thermal_lift hr hb
  intro ε he
  obtain ⟨t,α,x,q,ht,hta,ha,hx,hxr,hp,hs⟩ := tight_field hg hb he
  refine ⟨t,ht,hp,?_⟩
  intro z hz
  obtain ⟨n,hn,h2,hm⟩ := matching_exists hz
  refine ⟨n,hn,h2,?_⟩
  by_contra! h
  let Bad (r l : ℕ) := n ∣ r+3 ∧
    ε < |bond l β 0 (md l z) - bond r β t (md r z)|
  have hf : ∃ᶠ r in atTop, ∃ᶠ l in atTop, Bad r l := by
    exact h.mono fun _ hi => hi.2.mono fun _ hj => ⟨hi.1,hj⟩
  obtain ⟨s,hsq,hbad⟩ := scales hv hb hg Bad hf
  choose J inst e hj using fun i => hm (s.r i) (hbad i).1
  let instJ : ∀ i, Fintype (J i) := inst
  have hu := compare_sequence s hv hb hg hsq q e hj ht hta ha hx hxr
    (v:=t*α^2*x) (.inl rfl) hs
  have hd := compare_sequence s hv hb hg hsq q e hj ht hta ha hx hxr
    (v:=-(t*α^2*x)) (.inr rfl) hs
  obtain ⟨i,h₁,h₂⟩ := (hu.and hd).exists
  have hα := ht.trans_le hta
  have ht' : 0 < t*α^2*x := by positivity
  apply (hbad i).2.not_ge
  refine abs_le.mpr ⟨le_of_mul_le_mul_left ?_ ht',le_of_mul_le_mul_left ?_ ht'⟩
  · linarith only [h₂]
  · linarith only [h₁]

end FTOD.Two
