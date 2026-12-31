import Conjectures.Bsd.ShaFinitenessNumberField.Part093
import Conjectures.Bsd.ShaFinitenessNumberField.Part022
import Conjectures.Bsd.ShaFinitenessNumberField.Part021
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P117
-- SPDX-License-Identifier: Apache-2.0

-- JetLinks
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Jets.Wheel, ShaAV.SF.Jets.LocalPaths, ShaAV.SF.Jets.Compare.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
noncomputable section
namespace Conjectures.Bsd.ShaAvJetsComplete.Raw
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvArenaV2
namespace Factory
variable {u : ParamV} {M : Type}
variable {K : Amb} [NumberField K] [IsGalois ℚ K] {A : ArenaV u K}
    (F : Factory A)

abbrev Path (i : u.Index) := (F.table i).Path
abbrev Paths := ∀ i, F.Path i

def quiet : F.Paths := fun i => (F.table i).still

def tor (i : u.Index) (t : u.Γ) := (F.table i).tor t

lemma site_t (i t) : (F.table i).Site (F.tor i t) := (F.table i).site_tor t

lemma site_z (S : SwitchV A M) (i σ) : (F.table i).Site (S.z i σ) :=
  (F.table i).site_z S i rfl σ

end Factory
namespace Table
abbrev LocalPath := @TableExt.LocalPath
abbrev local_still := @TableExt.local_still
abbrev pair_path := @TableExt.pair_path
abbrev ram_path := @TableExt.ram_path
abbrev Link := @JetsW3.RawExt.Table_Link
abbrev overlap := @JetsW3.RawExt.Table_overlap
abbrev endpoint := @JetsW3.RawExt.Table_endpoint
abbrev walk := @JetsW3.RawExt.Table_walk
end Table
end Conjectures.Bsd.ShaAvJetsComplete.Raw

namespace OAI.NumberTheory.RFS.Jets.Raw
export Conjectures.Bsd.ShaAvJetsComplete.Raw (Factory charge Scaling)
export Conjectures.Bsd.ShaAvJetsComplete.JetsW3.RawExt (Edge Trim)
end OAI.NumberTheory.RFS.Jets.Raw

namespace Conjectures.Bsd.ShaAvArenaV2.SwitchV
open Conjectures.Bsd.ShaAvCoarseV1
open OAI.NumberTheory
variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
    {A : ArenaV u K} {M : Type} (S : SwitchV A M)
def scalarGates (l : RFS.LayoutV u M) (i : u.Index) :=
  RFS.Jets.gatesV A l (u.lvl_dvd i) (S.β i)
end Conjectures.Bsd.ShaAvArenaV2.SwitchV
end
end

-- Wheel
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Jets.Wheel.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P102 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits EC NSA Pas Jets Filter

variable {u : ParamV} {M : Type}

namespace Jets
def wheelV (u : ParamV) : List u.Index :=
  none :: ((List.finRange u.cap).map some)

namespace WorkshopV

variable {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M)

section
variable (i : u.Index) (P : D.arena.Zone) (a : F.Path i)

def bend : D.script.R := Op.inflate (W.station i) (twistV u _ _ (S.scalarGates l i))

def raw : D.script.R := Op.inflate (W.both i)
  (Op.ofMatrix (by refine (imB1 (adB1 start D.n) _).pick ?_; exact (fun ρ => (F.table i).forward P a (jStdV u ρ.2 s i) (kStdV u ρ.2 s))))

def term : D.script.R :=
  Ring.inverse (W.bend l S i) * W.raw F i P a * W.bend l S i

end

def ride (σ : D.script.Br) (P : u.Index → D.arena.Zone) (a : F.Paths) :
    D.script.R :=
  ((wheelV u).map (fun i => W.term F l S i (P i) (a i))).prod *
    Op.gate ((permV D l σ)⁻¹)

def hub : D.script.Bop :=
  fun σ => W.ride F l S σ (fun i => S.z i σ) F.quiet

end WorkshopV

variable {D : ActDataV u} {s : ℝ} {W : WorkshopV D s} {F : Raw.Factory D.arena}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma TriV.mul {X Y} (hx : TriV W X) (hy : TriV W Y) : TriV W (X * Y) := by
  intro x y g h
  obtain ⟨_,_,_,h₁,h₂⟩ := via h
  exact (hx _ _ _ h₁).trans (hy _ _ _ h₂)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma TriV.gate (g : Gate) : TriV W (Op.gate g) := by
  intro x y a h
  rw [Op.coeff_gate] at h
  split at h
  next he => rw [he.1]
  exact (h rfl).elim

namespace WorkshopV

variable (W F) (l : LayoutV u M) (S : SwitchV D.arena M) (i : u.Index) {P : D.arena.Zone}
  (a : F.Path i)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma both_apply (x : D.S) : W.both i x = ipair (W.station i x) (W.probe x) :=
  hpPair_apply ..

include W in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma late {p : ℕ → Prop} (h : ∀ᶠ j in atTop, p j) : (Pin21.pred (adB1 start D.n) (fun ρ => p (jStdV u ρ.2 s i))) := by
  have h' := (u.j_sized D.large W.pos i).dyadic_atTop (h.mono (fun _ hj _ => hj))
  (revert h'; refine (askSt (adB1 start D.n) _).use ?_; rintro ⟨_,n⟩ h')
  exact h'

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
private lemma unit_all {S K:Type} [Field K] (M:Matrix S S K)
  [f:Fintype S] [d:DecidableEq S] (h:IsUnit M) :
  ∀ f':Fintype S, ∀ d':DecidableEq S,letI:=f';letI:=d';IsUnit M:=by
 intro f' d'
 cases Subsingleton.elim f f'
 cases Subsingleton.elim d d'
 exact h
private def UniversalUnit {S:Obj.{0}} {K:Type} [Field K] (M:HMatrix S S K):Prop :=
 Transfer.Prog.readProp ((ρ:(_:Unit)×Type)×Matrix ρ.2 ρ.2 K)
  (λρ=>∀ f:Fintype ρ.1.2, ∀ d:DecidableEq ρ.1.2,letI:=f;letI:=d;IsUnit ρ.2)
  (Transfer.Prog.push _ (λρ:(_:Unit)×Type=>Matrix ρ.2 ρ.2 K) (HMatrix S S K)
   (Transfer.Prog.push Unit (λ _=>Type) (fixed Type) Transfer.Prog.empty S) M)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
private lemma UniversalUnit.out {S:Obj.{0}} [HIdx S] {K:Type} [Field K]
  (M:HMatrix S S K) (h:UniversalUnit M):IsUnit M:=by
 rw [isUnit_iff_exists]
 revert h
 refine (askSt (adB1 (adB1 (adB1 (adB1 start S) M) (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_
 dsimp only [askSt,imB1]
 rintro ⟨⟨⟨⟨_,S⟩,M⟩,f⟩,d⟩ h
 let _ := f
 let _ := d
 exact isUnit_iff_exists.mp (h f d)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma raw_unit (hp : (F.table i).Site P) : IsUnit (W.raw F i P a) := by
  apply Op.inflate_isUnit
  rw [Op.isUnit_ofMatrix]
  refine UniversalUnit.out _ ?_
  have hj := W.late i (F.table i).runs
  (revert hj; refine (askSt (adB1 start D.n) _).use ?_; rintro ⟨_,n⟩ hj)
  exact unit_all _ (hj.forward_unit hp a _)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma raw_tri (hp : (F.table i).Site P) : TriV W (W.raw F i P a) := by
  intro x y g h
  unfold raw at h
  have he := zhl h
  rw [both_apply,both_apply] at he
  have hj := W.late i (F.table i).runs
  (revert hj he; refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) D.S) (W.station i)) x) (W.probe)) y) _).use ?_; rintro ⟨⟨⟨⟨⟨⟨_,n⟩,U⟩,st⟩,x⟩,pr⟩,y⟩ he hj)
  exact hj.forward_tri hp a _ _ _ he

def hubFrame (W : WorkshopV D s) (i : u.Index) : Arch.FrameV D (u.lvl i) where
  point := Arch.FrameV.readPoint (W.station i)
  raw := 1

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma bend_eq : W.bend l S i = (W.hubFrame i).bend (S.scalarGates l i) :=
  (W.hubFrame i).inflate_twist _ _ rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma bend_unit : IsUnit (W.bend l S i) := by
  rw [bend_eq]
  exact Arch.FrameV.bend_unit ..

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma bend_good : (W.bend l S i).Good D.n := by
  rw [bend_eq]
  exact Arch.FrameV.bend_good ..

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma bend_inv_good : (Ring.inverse (W.bend l S i)).Good D.n := by
  rw [bend_eq,Arch.FrameV.bend_inverse]
  exact Arch.FrameV.bend_good ..

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma bend_inv : Ring.inverse (W.bend l S i) =
    Op.inflate (W.station i) (twistV u _ _ (S.scalarGates l i)⁻¹) := by
  rw [bend_eq,Arch.FrameV.bend_inverse,(W.hubFrame i).inflate_twist _ _ rfl]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma station_tri (X : Op _ D.K Gate) : TriV W (Op.inflate (W.station i) X) :=
  fun _ _ _ h => by rw [Op.diag_inflate (W.orth_probe i).symm h]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma bend_tri : TriV W (W.bend l S i) :=
  W.station_tri _ _

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma bend_inv_tri : TriV W (Ring.inverse (W.bend l S i)) := by
  rw [bend_inv]
  exact W.station_tri _ _

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma term_tri (hp : (F.table i).Site P) : TriV W (W.term F l S i P a) :=
  ((W.bend_inv_tri l S i).mul (W.raw_tri _ _ _ hp)).mul (W.bend_tri l S i)

end WorkshopV
end Jets
end OAI.NumberTheory.RFS
end
end

-- JetsMount
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Jets.Mount.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P117 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits NSA Pas Growth

variable {q : Nat.Primes}

namespace WorkshopV
open EC

variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s) (F : Raw.Factory D.arena) (l : LayoutV u M) (S : SwitchV D.arena M) (i : u.Index)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma probe_both (X) :
    mount D.script W.probe X =
      mount D.script (W.both i) (hpInflate hpSnd X) := by
  rw [I6, I6, ← Op.inflate_ofMatrix, ← Op.inflate_subport,
    both, hpPair_snd]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma probe_bend (X) :
    Commute (mount D.script W.probe X) (W.bend l S i) := by
  rw [I6, bend]
  exact (Op.pure_ofMatrix _).qpu (W.orth_probe i).symm _

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma probe_bend_inv (X) :
    Commute (mount D.script W.probe X) (Ring.inverse (W.bend l S i)) := by
  rw [I6, bend_inv]
  exact (Op.pure_ofMatrix _).qpu (W.orth_probe i).symm _

abbrev WheelIdx (D : ActDataV u) (s : ℝ) (i : u.Index) :=
  ProdObj (StationV u D.n s i) (ProbeV u D.n s)

def rawMat (P : D.arena.Zone) (a : F.Path i) :
    HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K :=
  (by refine (imB1 (adB1 start D.n) _).pick ?_; exact (fun ρ => (F.table i).forward P a (jStdV u ρ.2 s i) (kStdV u ρ.2 s)))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma raw_mount (P a) :
    W.raw F i P a = mount D.script (W.both i) (rawMat F i P a) := rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma bend_robust (v : FinEmb D.K q) : o5 v (W.bend l S i) :=
  ⟨W.bend_unit .., (W.bend_good ..).local v, (W.bend_inv_good ..).local v⟩

variable {i} {v : FinEmb D.K q} {P : D.arena.Zone} {a : F.Path i}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
private lemma locallyUnitAll{S K:Type} [Field K] (v:FinEmb K q) (M:Matrix S S K)
  [f:Fintype S] [d:DecidableEq S] (h:IsUnit M/\LocalBoth v M):
  ∀ f':Fintype S, ∀ d':DecidableEq S,letI:=f';letI:=d';IsUnit M/\LocalBoth v M:=by
 intro f' d'
 cases Subsingleton.elim f f'
 cases Subsingleton.elim d d'
 exact h

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma raw_robust (hp : (F.table i).Site P) (h : (F.table i).LocalPath v P a) :
    o5 v (W.raw F i P a) := by
  rw [raw_mount]
  apply qXO
  have hj := W.late i ((F.table i).runs.and h)
  (revert hj; refine (askSt (adB1 start D.n) _).use ?_; rintro ⟨_,n⟩ hj)
  exact locallyUnitAll v _ ⟨hj.1.forward_unit hp a _, hj.2 _⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma term_robust (hp : (F.table i).Site P) (h : (F.table i).LocalPath v P a) :
    o5 v (W.term F l S i P a) :=
  ((W.bend_robust l S i v).inverse.mul (W.raw_robust F hp h)).mul (W.bend_robust ..)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma ride_at (σ) (P : u.Index → D.arena.Zone) (a : F.Paths)
    (hp : ∀ i, (F.table i).Site (P i)) (h : ∀ i, (F.table i).LocalPath v (P i) (a i)) :
    At v (W.ride F l S σ P a) := by
  suffices o5 v (W.ride F l S σ P a) from this.2
  unfold ride
  induction wheelV u with
  | nil => simpa using Pm D.script v ((permV D l σ)⁻¹)
  | cons i _ ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc]
    exact (W.term_robust F l S (hp i) (h i)).mul ih

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
lemma center_at (σ) (P : u.Index → D.arena.Zone) (hp : ∀ i, (F.table i).Site (P i))
    (v : FinEmb D.K D.arena.p) :
    At v (W.ride F l S σ P F.quiet) :=
  W.ride_at F l S σ P _ hp (fun i => (F.table i).local_still (hp i) v)

end WorkshopV
end OAI.NumberTheory.RFS.Jets
end
end
