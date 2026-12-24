import Conjectures.Bsd.ClosureP15RBalancedSub

/-! Private actual RRack cut recovery port, original Cat/Diagram/RackAPI.lean
14a46f109ee18a5a34d3ca705229751841e73586. Actual Rack.exists_ob/full/valid
and BSub.homL, Map.cut_map; no RRegular or RPack. Full3 carrier definitions only. NEED-PC1. -/
namespace Dot3Private
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04
open Sheet.Map.Total

theorem mapCutImageR504 {C D : Sheet} (G : C.Map D)
    [G.Total] [G.PP] (f : C.Arr) : G.cut f.im = (G.arr f).im := by
  rw [Arr.im, G.cut_map _ _ (all _) (all _) le_rfl,
    G.cut_full (all _), Arr.im, (G.arr_on _).src]

theorem rackExistsCutR504 {W : Coh} [W.Here] {P : GoodSet}
    (r : W.RRack P) {X : r.cat.Ob} {S : SlotV → W.C.Cut}
    (hs : (r.table X).IsCut S) (hp : ((r.table X).sub S).IsRF P) :
    ∃ U : r.cat.Cut, U ≤ X.full ∧ ∀ i, (r.pt i).cut U = S i := by
  have h := BSub.homL (r.valid X) hs
  obtain ⟨Y,hy⟩ := r.exists_ob hp
  rw [← hy] at h
  obtain ⟨f,hf,hfa⟩ := r.full h
  refine ⟨f.im, ?_, ?_⟩
  · rw [← hf.tgt]
    exact f.im_le_full
  · intro i
    rw [mapCutImageR504 (r.pt i) f, hfa i, Table.incl_apply,
      Ob.im_incl (hs.le i)]

theorem rackExistsBalancedCutR504 {W : Coh} [W.Here] {P : GoodSet}
    [W.KD P] [SlotTheory] [SlotAffine]
    (r : W.RRack P) {X : r.cat.Ob} {S : SlotV → W.C.Cut}
    (hs : W.Balanced (r.table X) S) :
    ∃ U : r.cat.Cut, U ≤ X.full ∧ ∀ i, (r.pt i).cut U = S i := by
  exact rackExistsCutR504 r hs.toIsCut
    (Conjectures.Bsd.ClosureP15RBalancedSub (r.property X) hs)
end Dot3Private
