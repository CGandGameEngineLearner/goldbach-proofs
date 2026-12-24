import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureC08OptimizerTheory.M22_Wave

/- We use the certified C08 construction from hengbote's
   Conjectures.Bsd.ClosureC08OptimizerTheory (ea16e57a6), based on
   openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
   The two exports use the same spine, with separate proof structures. -/

namespace Conjectures.Bsd.CoreTransfer

open SeedC03 SeedC07 SeedC08 RadcomC08Spine RadcomMegaC07C08

private theorem optimizerCore : SeedC03.C08.CoreTheory :=
  SeedC03.C08.CoreTasks.coreTheory
    RadcomC08Spine.Rotor.atlas_task
    RadcomC08Spine.Rotor.passage_provider
    SeedC03.Rotor.audit_task
    SeedC03.actionTask
    RadcomC08Spine.Rotor.FusionProof.provide
    RadcomC08Spine.Rotor.KernelProof.provide
    RadcomC08Spine.Rotor.GainProof.provide
    SeedC03.C08.CoreTasks.focus

variable {W : Coh} {G : QGroup} {R : Rotor W G}
  {A : W.C.Ob} {x : ℝ → W.G.Cut} {X Y U : W.G.Cut}
  {F P : Profile G} {L : ℝ} {T : Kernel W G}

private theorem normalOld (h : KernelExt.Normal T R) : T.Normal R :=
  ⟨h.toInput, h.unit⟩

private theorem collapse_iff : RotorExt.Collapse R A x Y ↔ R.Collapse A x Y :=
  ⟨fun h => ⟨h.visible, h.target, h.leak⟩, fun h => ⟨h.visible, h.target, h.leak⟩⟩

private theorem agree_iff : RotorExt.Agree R A F P X Y L ↔ R.Agree A F P X Y L :=
  ⟨fun h => ⟨h.visible, h.core, h.nonneg, h.bound⟩,
   fun h => ⟨h.visible, h.core, h.nonneg, h.bound⟩⟩

private theorem gain_iff : RotorExt.Gain R T A F X U L ↔ R.Gain T A F X U L :=
  ⟨fun h => ⟨h.core, h.move⟩, fun h => ⟨h.core, h.move⟩⟩

private theorem focusNew {z : Z G} {ε : ℝ} (h : T.GoodFocus F z X ε) :
    KernelExt.GoodFocus T F z X ε :=
  ⟨h.lsc, h.thin, h.mass_pos, h.mass_le, h.comass_pos, h.comass_le, h.comass_close,
    h.reg, h.mask, h.rank, h.cost, h.objective, h.dev⟩

private theorem transfer : RadcomMegaC07C08.CoreTheory := by
  have c := optimizerCore
  constructor
  · intro W _ G R _
    have a := c.action R
    constructor
    · exact a.basic
    · intro A x hn hv hc hk
      exact a.orbit_of_cancellation hn hv hc hk
    · intro A X hx
      exact collapse_iff.mpr (a.collapse_tr hx)
    · intro A B x y X Y hx hy
      exact collapse_iff.mpr (a.cyl (collapse_iff.mp hx) (collapse_iff.mp hy))
    · intro A x Y X ε h hv hl
      exact a.gap_le (collapse_iff.mp h) hv hl
    · intro A X Y hy hx F P
      exact agree_iff.mpr (a.agree_len hy hx F P)
    · intro A Y hy ε he
      obtain ⟨δ, hd, h⟩ := a.exists_agree_thin hy ε he
      refine ⟨δ, hd, ?_⟩
      intro z y X F P hv hl hf hp
      exact agree_iff.mpr (h hv hl hf hp)
  · intro W _ G R _
    have k := c.kernel R
    constructor
    · intro T A ht ha hr
      exact k.amplify ht ha hr
    · intro T A ht ha hr
      exact k.amplifyRight ht ha hr
    · intro T B f ht hf hi hb
      exact k.map ht hf hi hb
    · intro T ht r
      exact k.tag ht r
    · intro T ht p
      exact k.core ht p
    · intro T ht p z
      exact k.tr_ker ht p z
    · intro T ht M P
      exact collapse_iff.mpr (k.collapse ht M P)
    · intro T F P D Q ht h
      exact agree_iff.mpr (k.agree_zero ht h)
  · intro W _ G R _
    have g := c.gain R
    constructor
    · intro T A F P X Y D ha ht hl
      exact gain_iff.mpr (g.gain (agree_iff.mp ha) (normalOld ht) hl)
    · intro T A ht ha F X
      exact gain_iff.mpr (g.gain_full (normalOld ht) ha F X)
    · intro T A F X U V L M hu hv
      exact gain_iff.mpr (g.inf (gain_iff.mp hu) (gain_iff.mp hv))
    · intro T A F X L
      simp only [gain_iff]
      exact g.gain_closed T A F X L
    · intro T A F X U Y L hu hr hy
      exact g.bound (gain_iff.mp hu) hr hy
    · intro T A F X U Y L hu hr hy hc
      exact g.clip (gain_iff.mp hu) hr hy hc
    · intro T F Y ht hf hr hy
      exact g.nonpos (normalOld ht) hf hr hy
  · intro W _ G R _
    have f := c.focus R
    constructor
    · intro T ht hw z ε he
      obtain ⟨F, h⟩ := f.exists_focus (normalOld ht) hw z ε he
      exact ⟨F, focusNew h⟩
    · intro _ T P ht hm hl hr z ε he
      obtain ⟨F, h, hv⟩ := f.exists_focus_mask (normalOld ht) hm hl hr z ε he
      exact ⟨F, focusNew h, hv.mono (fun _ h' => focusNew h')⟩

end Conjectures.Bsd.CoreTransfer

theorem Conjectures.Bsd.ClosureC08CoreTheory : (Conjectures.Bsd.RadcomMegaC07C08.CoreTheory) := by
  exact Conjectures.Bsd.CoreTransfer.transfer
