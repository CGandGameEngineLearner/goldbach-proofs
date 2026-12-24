import Mathlib
import Conjectures.Bsd.ClosureBridgeLowerMega

open Conjectures.Bsd
open Conjectures.Bsd.BridgeLowerMega

namespace ShortLowerBridge

/-- One simultaneous construction suffices for every colour, including the auxiliary
curve. Use the very same witnesses for the marked tests and the rotation. -/
theorem world [SeedC04.EvalTheory] [SeedC03.Sheet.UPTheory]
    (tower : SeedEcTower.Tower.Existence) (packet : MegaC04C06Bundle)
    (supply : C07C08LowerSupply) (linear : C06LinearRAdapter)
    (a b : ℤ) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (k : ℕ) (hk : 0 < k) :
    C04C07Out a b h k := by
  classical
  obtain ⟨T, curve, laws, levels, ⟨bridge⟩⟩ := tower.exists_tower ⟨a, b, h⟩
  let family := fun j : SeedC03.Color => RadcomC06Faithful.colorCurve j T.E
  let curves := Finset.univ.image family
  have mem (j : SeedC03.Color) : family j ∈ curves :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  obtain ⟨P, W, coords, dense, trim, tor, scale, monster, regular, wide,
      len, tensor, lin, tag, book, sep, all⟩ :=
    packet.construction.simultaneous curves ⟨_, mem .E⟩
  obtain ⟨linR⟩ := linear.linearR W P
  obtain ⟨⟨Y, good, tagged⟩, K, nonneg, marks⟩ :=
    packet.c06Stage.build T W P sep (fun j => all _ (mem j))
  have inp : C07InputBridge (W := W) P Y K :=
    ⟨fun j => (all _ (mem j)).1, good, tagged, nonneg, marks⟩
  exact ⟨T, laws, levels, bridge, curve, hk, P, W, coords, dense, trim, tor, scale,
    monster, regular, linR, wide, len, tensor, lin, tag, Y, K, book, sep,
    inp, supply.c07.build inp⟩

/-- Transport the final independent tuple, retaining the equation of the tower. -/
theorem points (stage : MegaC14C15.C15.Stage) (adapter : ShortCurvePointAdapter)
    {a b : ℤ} {h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0} {k : ℕ}
    (data : C14C15FinalInputs a b h k) :
    ∃ P : Fin k → (weier a b).toAffine.Point,
      ∀ v : Fin k → ℤ, (∑ i, v i • P i) = 0 → v = 0 := by
  obtain ⟨T, tl, tv, tb, eq, W, co, tc, sc, Ps, reg,
    gs, hd, bm, M, core, energy, transfer, trans, final⟩ := data.exists_final
  exact adapter.map_indep T.E eq (stage.points Ps gs hd bm M final)

end ShortLowerBridge

theorem Conjectures.Bsd.BridgeLowerSpineToShort : (∀ [Conjectures.Bsd.SeedC03.Sheet.UPTheory] [Conjectures.Bsd.SeedC04.EvalTheory], Conjectures.Bsd.BridgeLowerMega.MegaEcMrpCoreBundle → Conjectures.Bsd.BridgeLowerMega.MegaC04C06Bundle → Conjectures.Bsd.BridgeLowerMega.C07C08LowerSupply → Conjectures.Bsd.BridgeLowerMega.C08SpineBundle → Conjectures.Bsd.BridgeLowerMega.MegaC09C10Bundle → Conjectures.Bsd.BridgeLowerMega.MegaC11C13Bundle → Conjectures.Bsd.BridgeLowerMega.MegaC14C15FullBundle → Conjectures.Bsd.BridgeLowerMega.CrossMegaLowerAdapters → Conjectures.Bsd.BridgeLowerMega.SpineLowerShort) := by
  intro _ _ foundations packet supply aux early middle last bridges a b h k hk order
  have w := ShortLowerBridge.world (bridges.ecMrp.toSeedEc foundations.tower)
    packet supply bridges.c06LinearR a b h k hk
  have rig := bridges.c04ToC09.toC09C10 order supply aux early w
  have mix := bridges.c09ToC11.toC11C13 supply aux middle rig
  have inputs := bridges.c11ToC14.toC14C15 last.horizontal last.arithmetic mix
  exact ShortLowerBridge.points last.c15Stage bridges.curvePoint inputs
