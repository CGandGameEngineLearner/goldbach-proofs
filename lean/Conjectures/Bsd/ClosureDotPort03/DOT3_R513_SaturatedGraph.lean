import Conjectures.Bsd.ClosureDotPort03.DOT3_R512_RationalIntegral
/-! Actual kernel saturation using bundle target, true quotient epi and eta PP/comap. Original Coh/Plus.lean 98c5f9a1f27a80b23f05c54dfc9d7be1c9fbda00 and Domain 22fbea7cb07a1bb2954e8f7f7dbb53550dea5421. No assumed Integral. NEED-PC1. -/
noncomputable section
namespace Dot3Private
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem saturated_ker_bundle_R513 {W : Coh} (d : W.C.Arr) (hb : W.Bundle d.tgt) : W.Saturated d.src d.ker := by
  let q := d.src.proj d.ker
  have kt : q.ker = d.ker := proj_ker_R500 _ _ d.ker_le_full
  have qe : q.Epi := by unfold q Sheet.Ob.proj; exact Sheet.Coker.proj_epi ..
  refine ⟨d.ker_le_full,?_⟩
  change W.Bundle q.tgt
  apply (W.bundle_iff _).mpr
  intro V hv ev
  have hm : W.η.cut (q.comap V) = (W.η.arr q).comap (W.η.cut V) :=
    Sheet.Map.PP.comap (F:=W.η) q V (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) hv
  have he : W.η.cut (q.comap V) = (W.η.arr d).ker := calc
    _ = (W.η.arr q).comap ⊥ := hm.trans (congrArg (fun Z : W.G.Cut => (W.η.arr q).comap Z) ev)
    _ = W.η.cut q.ker := (eta_ker_R500 W q).symm
    _ = W.η.cut d.ker := congrArg (fun Z : W.C.Cut => W.η.cut Z) kt
    _ = _ := eta_ker_R500 W d
  have qs : q.src = d.src := proj_src_R500 _ _
  have hc : q.comap V ≤ d.src.full := by rw [← qs]; exact Sheet.Arr.comap_le_full ..
  have le := bundle_le_ker_R499 hb d rfl hc he.le
  have lm := Sheet.Arr.map_mono q le
  rw [← kt,Sheet.Arr.map_ker,Sheet.Arr.Epi.map_comap qe hv] at lm
  exact le_antisymm lm bot_le

theorem graph_eq_ker_R513 {C : Sheet} (f : C.Arr) :
    f.graph = ((f.src.snd f.tgt) - f.comp (f.src.fst f.tgt)).ker := by
  let d := (f.src.snd f.tgt) - f.comp (f.src.fst f.tgt)
  have par : (f.src.snd f.tgt).Par (f.comp (f.src.fst f.tgt)) := ⟨rfl,rfl⟩
  apply Sheet.Cut.ext
  intro z
  rw [Sheet.Arr.mem_graph, Sheet.Arr.mem_ker]
  change (z ∈ (f.src.plus f.tgt).full ∧ f (f.src.fst f.tgt z) = f.src.snd f.tgt z) ↔
    (z ∈ (f.src.plus f.tgt).full ∧ d z = 0)
  rw [show d z = f.src.snd f.tgt z - f (f.src.fst f.tgt z) from Sheet.Arr.sub_apply par z]
  exact and_congr_right fun _ => ⟨fun e => sub_eq_zero.mpr e.symm, fun e => (sub_eq_zero.mp e).symm⟩

theorem saturated_graph_bundle_R513 {W : Coh} (f : W.C.Arr) (hb : W.Bundle f.tgt) :
    W.Saturated (f.src.plus f.tgt) f.graph := by
  let d := (f.src.snd f.tgt) - f.comp (f.src.fst f.tgt)
  have dt : d.tgt = f.tgt := rfl
  have ds : d.src = f.src.plus f.tgt := rfl
  have sat : W.Saturated d.src d.ker := saturated_ker_bundle_R513 d (dt.symm ▸ hb)
  have ge : f.graph = d.ker := graph_eq_ker_R513 f
  rw [ge]
  exact ds ▸ sat

end Dot3Private
