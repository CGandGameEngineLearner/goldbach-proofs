import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01ArBase
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01bArRank
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03Stage
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03bMotion
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03cPortal
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03dBundle1
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03eBundle2
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03fBundle3
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03gBundle4
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03hBundle5
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03iWc
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.RcBundleBuild.B16Rebate
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.RcBundleBuild.B17Specialize

-- Copyright 2025 OpenAI. All rights reserved.
-- Licensed under the Apache License, Version 2.0.
-- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
-- (OAI/NumberTheory/ShaFiniteness/Bundle/Build/Sound.lean)


/-!
# Soundness criterion
-/

section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR

namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}


/-- An anchor on raw labels implies all the Sound laws,
including the pole and specialization calculus and the rebate
after arbitrary finite modifications. -/
theorem Anchor.sound {W : WC wt} (R : W.Anchor) [R.Law] : W.Sound where
  rank_red := R.rank_red
  red_top := R.red_top
  red_bot := R.red_bot
  deg_bot := R.deg_bot
  good_top := R.good_top
  deg_bdd := R.deg_bdd
  usc := R.usc
  deg_sub := R.deg_sub
  deg_quot := R.deg_quot
  deg_prod := R.deg_prod
  red_prod := R.red_prod
  rebate := R.rebate
  specialize := R.specialize
  carries := R.carries
  compFee h k := R.compFee h k
  addFee h k := R.addFee h k
  negFee := R.negFee
  compSync h k := R.compSync h k
  addSync h k := R.addSync h k
  negSync := R.negSync
  integral_id A := (R.id A).integral
  spec_id A := (R.id A).spec
  integral_zero A B := (R.zero A B).integral
  spec_zero A B := (R.zero A B).spec
  integral_fst A B := (R.fst A B).integral
  spec_fst A B := (R.fst A B).spec
  integral_snd A B := (R.snd A B).integral
  spec_snd A B := (R.snd A B).spec
  integral_inl A B := (R.inl A B).integral
  spec_inl A B := (R.inl A B).spec
  integral_inr A B := (R.inr A B).integral
  spec_inr A B := (R.inr A B).spec
  integral_incl A X h := (R.incl A X h).integral
  spec_incl A X h := (R.incl A X h).spec
  integral_proj A X h := (R.proj A X h).integral
  spec_proj A X h := (R.proj A X h).spec
  integral_eval A i := (R.eval A i).integral
  spec_eval A i := (R.eval A i).spec
  integral_single A i := (R.single A i).integral
  spec_single A i := (R.single A i).spec
  transport_ex A _ e := by
    obtain ⟨c,h,k⟩ := R.transport A e
    exact ⟨c,h.integral,k.integral,h.spec⟩

end WC

end Conjectures.Bsd.ShaAvImpossibleV1
