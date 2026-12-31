import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.EtaleSpectrum
import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.EtaleLocal
import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.AffineLocal

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
namespace WRT

theorem etaleLocal {X Y : Scheme.{0}} (u : Y ⟶ X) [IsFinite u] [Etale u]
    (P : Ps Y) (hP : Presheaf.IsSheaf (J Y) P) (h : Local (J Y) P) :
    Local (J X) (F u ⋙ P) := by
  apply affineLocal u P
  intro R _ g S _ _ _ _ s hs
  obtain ⟨T, hT, hA, hf, hsp⟩ := ff_split u R g S s hs
  obtain ⟨n,p,q,hpq,hp⟩ := splitSpec R T S
  exact localOfCover (F u ⋙ P) g _ (ff_cover R T)
    (splitLocal u _ p (q ≫ s) (hpq.paste_vert hs) hp hP h)

end WRT
