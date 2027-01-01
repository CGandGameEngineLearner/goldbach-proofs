import Conjectures.EdgePublic.FerroDisjointBlockDeficit.Coerce
import Conjectures.EdgePublic.FerroDisjointBlockDeficit.CutEnd
import Conjectures.EdgePublic.FerroDisjointBlockDeficit.LimitRadius

noncomputable section
namespace FTOD.EndWindow

theorem magnet_floor {β m : ℝ} (hb : 0 < β) (hg : Mag β m) (k : ℕ) :
    2*m ≤ floorRate β k := by
  obtain ⟨hp,hp'⟩ := floorRate_bounds hb k
  by_cases hm : 0 < m
  · apply recover hm hp
    intro q hq
    apply le_of_forall_pos_le_add
    intro ε hε
    have hsmall : 0 < ε/7 := by positivity
    obtain ⟨R,d,hd,hR⟩ := radius_cap hb hp hp' q hsmall
    obtain ⟨r,hr,l,hl,a,hmean,hcas⟩ :=
      near_floor hb hm hg (tilted_concentrates hb k) hq hsmall R hd
    linarith only [hcas,hR r hr l hl a hmean]
  · linarith only [hm,hp]

end FTOD.EndWindow
