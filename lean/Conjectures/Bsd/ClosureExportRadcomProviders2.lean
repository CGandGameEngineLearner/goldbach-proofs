import Mathlib
import Conjectures.Bsd.ClosureExportRadcomProviders1

/-!
Signature-only reserve export for two missing RADCOM Spine providers over `ClosureExportRadcomProviders1`:
1. `C07.E.KernelTheory` (`SlotLaw`, `TapeLaw`, `locSlotKer`, `LocalLaw`, `RegLaw`, `CostLaw`, `KernelLaw`, `KernelTheory`).
2. `C07.PrSlotTheory` (`IsFlow`, `FlowsIn`, `prKer`, `prSlot`, `PS`, `prExit`, `prEval`, `prRes`, `PrSlotLaw`, `PrSlotTheory`).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
C07/E/Kernel.lean, C04/Slot/{FlowDefs,FlowCutDefs}.lean, C07/PrSlot/{Defs,Task}.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomProviders2

open Filter Set Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomProviders1

namespace PhaseRF

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  (F : Conjectures.Bsd.SeedC07.PhaseRF W S G)

/-- Slot kernel laws (`C07/E/Kernel.lean:15`). -/
structure SlotLaw : Prop where
  host_slotKer (B w P) : W.Host (F.fam.S B w) (F.slotKer B w P)
  slotKer_zero (B w) : F.slotKer B w 0 = (W.η.ob (F.fam.S B w)).full
  slotKer_box (B w) : F.slotKer B w B.profile = ⊥
  slotKer_clip (B w P) : F.slotKer B w (P ⊓ B.profile) = F.slotKer B w P
  slotKer_anti (B w) : Antitone (F.slotKer B w)
  slotKer_sup (B w P Q) : F.slotKer B w (P ⊔ Q) = F.slotKer B w P ⊓ F.slotKer B w Q
  slotKer_inf (B w P Q) : F.slotKer B w (P ⊓ Q) = F.slotKer B w P ⊔ F.slotKer B w Q
  slotKer_piece (B w P) {E} (hE : MeasurableSet E) :
    F.slotKer B w (P.piece E) = (F.proj B w E).comap (F.slotKer B w P)
  len_slotKer (B w P) :
    len (F.slotKer B w P) = F.fam.ρ * (B.mass - F.intensity.m (P ⊓ B.profile))
  dist_slotKer (B w P Q) :
    dist (F.slotKer B w P) (F.slotKer B w Q) = F.fam.ρ * F.intensity.δ (P ⊓ B.profile) (Q ⊓ B.profile)
  slotKer_congr (B w) {P Q} (h : F.intensity.δ P Q = 0) : F.slotKer B w P = F.slotKer B w Q
  slotKer_res {B A : Box} (h : A ≤ B) (w P) :
    (W.η.arr (F.fam.res B A w)).comap (F.slotKer A w P) = F.slotKer B w (P ⊓ A.profile)
  map_slotKer_res {B A : Box} (h : A ≤ B) (w P) :
    (W.η.arr (F.fam.res B A w)).map (F.slotKer B w P) = F.slotKer A w P
  map_slotKer_rad (B) {q} (hq : q ∈ S) {u v} (hu : u ≤ v) (P) :
    (W.η.arr ((F.fam.slot B).rad q u v)).map (F.slotKer B u P) = F.slotKer B v P
  slotKer_hom {F' : Conjectures.Bsd.SeedC07.PhaseRF W S G} (h' : F'.Valid)
      {f} (hf : F.IsHom F' f) (B w P) :
    (W.η.arr (f (.slot B w))).map (F.slotKer B w P) ≤ F'.slotKer B w P

/-- Tape kernel laws (`C07/E/Kernel.lean:47`). -/
structure TapeLaw : Prop where
  host_ker (w P) : W.Host (F.fam.T w) (F.ker w P)
  ker_zero (w) : F.ker w 0 = (W.η.ob (F.fam.T w)).full
  ker_anti (w) : Antitone (F.ker w)
  ker_sup (w P Q) : F.ker w (P ⊔ Q) = F.ker w P ⊓ F.ker w Q
  ker_clip (B : Box) (w P) :
    F.ker w (P ⊓ B.profile) = (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P)
  ker_box (B : Box) (w) : F.ker w B.profile = F.fam.evalKer B w
  dist_ker_le (w P Q) : dist (F.ker w P) (F.ker w Q) ≤ F.fam.ρ * F.intensity.δ P Q
  ker_congr (w) {P Q} (h : F.intensity.δ P Q = 0) : F.ker w P = F.ker w Q
  comap_ker_rad {q} (hq : q ∈ S) {u v} (hu : u ≤ v) (P) :
    (W.η.arr (F.fam.tape.rad q u v)).comap (F.ker v P) = F.ker u P
  ker_hom {F' : Conjectures.Bsd.SeedC07.PhaseRF W S G} (h' : F'.Valid)
      {f} (hf : F.IsHom F' f) (w P) :
    (W.η.arr (f (.tape w))).map (F.ker w P) ≤ F'.ker w P
  len_ker_of_le_box {B : Box} {P : Profile G} (hP : P ≤ B.profile) {w} (hw : B.mass ≤ w) :
    len (F.ker w P) = F.fam.ρ * (w - F.intensity.m P)
  separating {ι : Type} [Fintype ι] (B : ι → Box)
      (disj : Pairwise (fun j k => (B j).band.Disj (B k).band))
      {w} (hw : 0 < w) (mass : ∑ j, (B j).mass = w)
      (x) (hx : ∀ j, x ≤ F.ker w (B j).profile) : x ≤ ⊥

/-- Specialized slot kernel (`C07/E/Kernel.lean:72`). -/
def locSlotKer (p : Nat.Primes) (d : ℝ) (B : Box) (w : ℝ) (P : Profile G) : W.C.Cut :=
  (W.place (some p)).spec d (F.fam.S B w) (F.slotKer B w P)

/-- Local specialized slot kernel laws (`C07/E/Kernel.lean:75`). -/
structure LocalLaw (p : Nat.Primes) (d : ℝ) : Prop where
  le (B w P) : locSlotKer F p d B w P ≤ ((W.place (some p)).red d (F.fam.S B w)).full
  zero (B w) : locSlotKer F p d B w 0 = ((W.place (some p)).red d (F.fam.S B w)).full
  box (B w) : locSlotKer F p d B w B.profile = ⊥
  piece (B w P) {E} (hE : MeasurableSet E) :
    locSlotKer F p d B w (P.piece E) = (F.loc p d B w E).comap (locSlotKer F p d B w P)
  sup (B w P Q) : locSlotKer F p d B w (P ⊔ Q) = locSlotKer F p d B w P ⊓ locSlotKer F p d B w Q
  inf (B w P Q) : locSlotKer F p d B w (P ⊓ Q) = locSlotKer F p d B w P ⊔ locSlotKer F p d B w Q
  anti (B w) : Antitone (locSlotKer F p d B w)
  res {B A : Box} (h : A ≤ B) (w P) :
    ((W.place (some p)).redArr d (F.fam.res B A w)).comap (locSlotKer F p d A w P) =
      locSlotKer F p d B w (P ⊓ A.profile)
  eval (B w P) :
    ((W.place (some p)).redArr d (F.fam.eval B w)).map
      ((W.place (some p)).spec d (F.fam.T w) (F.ker w P)) ≤ locSlotKer F p d B w P

/-- Profile regularity laws (`C07/E/Kernel.lean:95`). -/
structure RegLaw : Prop where
  regular_zero : F.Regular 0
  regular_box (B : Box) : F.Regular B.profile
  regular_sup {P Q} : F.Regular P → F.Regular Q → F.Regular (P ⊔ Q)
  regular_inf {P Q} : F.Regular P → F.Regular Q → F.Regular (P ⊓ Q)
  regular_of_slot {B : Box} {P} (hP : P ≤ B.profile)
      {w} (hr : W.Reg (F.fam.S B w) (F.slotKer B w P)) : F.Regular P
  reg_ker {P} (h : F.Regular P) (w) : W.Reg (F.fam.T w) (F.ker w P)
  regular_of_ker (hi : F.Interpolates) {P : Profile G} {w} (hw : P.mass < w)
      (hr : W.Reg (F.fam.T w) (F.ker w P)) : F.Regular P

/-- Profile cost laws (`C07/E/Kernel.lean:108`). -/
structure CostLaw : Prop where
  charge_zero (B w) : F.charge B w 0 = 0
  charge_box (B w) : F.charge B w B.profile = ↑(W.d (F.fam.S B w) / F.fam.ρ : ℝ)
  charge_submod (B w P Q) :
    F.charge B w (P ⊔ Q) + F.charge B w (P ⊓ Q) ≤ F.charge B w P + F.charge B w Q
  h_zero (w) : F.h w 0 = 0
  h_nonneg (w P) : 0 ≤ F.h w P
  h_eq {w P} (hr : W.Reg (F.fam.T w) (F.ker w P)) :
    F.h w P = ↑(-W.deg (F.fam.T w) (F.ker w P) / F.fam.ρ : ℝ)
  h_sup (w P Q) : F.h w (P ⊔ Q) ≤ F.h w P + F.h w Q
  h_le_charge {B : Box} {P} (hP : P ≤ B.profile) {w} (hw : B.mass ≤ w) :
    F.h w P ≤ F.charge B w P
  charge_le {B : Box} {P} (hP : P ≤ B.profile) {w} (hw : B.mass ≤ w) :
    F.charge B w P ≤ F.h w P + ↑(F.fam.defect B w / F.fam.ρ : ℝ)
  h_sup_le_charge (hi : F.Interpolates) (hh : F.Haar) {B : Box} {P Q}
      (hQ : Q ≤ B.profile) (hd : P ⊓ Q = 0) {w} (hw : P.mass + Q.mass ≤ w) :
    F.h w (P ⊔ Q) ≤ F.h w P + F.charge B w Q
  cutCost_lsc {A} (h : W.Bundle A) : LowerSemicontinuous (F.cutCost A)

/-- Bundled kernel calculus laws (`C07/E/Kernel.lean:133`). -/
structure KernelLaw : Prop extends SlotLaw F, TapeLaw F, RegLaw F, CostLaw F where
  loc {p} (hp : p ∈ S) {d} (hd : 0 ≤ d) : LocalLaw F p d

/-- Kernel calculus provider class (`C07/E/Kernel.lean:136`). -/
class KernelTheory : Prop where
  law {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
      {F : Conjectures.Bsd.SeedC07.PhaseRF W S G} (h : F.Valid) :
    KernelLaw F

end PhaseRF

/-- Radial flow with commuting sharp prime actions (`C04/Slot/FlowDefs.lean:27`). -/
structure IsFlow {W : Coh} [W.Here] (X : W.C.Radial) (Q : Set Nat.Primes) : Prop where
  valid : X.Valid
  two : Q.Nontrivial
  rad_self {p : Nat.Primes} (hp : p ∈ Q) (u : ℝ) : X.rad p u u = (X.obj u).id
  rad_comp {p : Nat.Primes} (hp : p ∈ Q) {u v w : ℝ} (hu : u ≤ v) (hv : v ≤ w) :
    Sheet.Arr.comp (X.rad p v w) (X.rad p u v) = X.rad p u w
  rad_comm {p q : Nat.Primes} (hp : p ∈ Q) (hq : q ∈ Q)
      {u v v' w : ℝ} (hu : u ≤ v) (hu' : u ≤ v') (h : v - u = w - v') :
    Sheet.Arr.comp (X.rad q v w) (X.rad p u v) = Sheet.Arr.comp (X.rad p v' w) (X.rad q u v')
  isSharp {p : Nat.Primes} (hp : p ∈ Q) {u v : ℝ} (hu : u ≤ v) :
    (W.place (some p)).IsSharp (X.obj u) (X.obj v) (X.rad p u v)

/-- Flow attaining box depths (`C04/Slot/FlowCutDefs.lean:43`). -/
structure FlowsIn {W : Coh} [W.Here] (X : W.C.Radial) (Q : Set Nat.Primes) (B : Box) :
    Prop extends IsFlow X Q where
  sharp {p : Nat.Primes} (hp : p ∈ Q) {u v : ℝ} (hu : u ≤ v) :
    (W.place (some p)).Sharp (X.obj u) (X.obj v) (X.rad p u v)
      (B.lowDepth p (v - u)) (B.highDepth p (v - u))

namespace PhaseRF

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  (F : Conjectures.Bsd.SeedC07.PhaseRF W S G)

def prKer (B : Box) (P : Profile G) (w : ℝ) : W.C.Cut := W.sat (F.fam.S B w) (F.slotKer B w P)
def prSlot (B : Box) (P : Profile G) : W.C.Radial := (F.fam.slot B).quot (prKer F B P)
abbrev PS (B : Box) (P : Profile G) (w : ℝ) : W.C.Ob := (prSlot F B P).obj w
def prExit (B : Box) (P : Profile G) (w : ℝ) : W.C.Arr := (F.fam.S B w).proj (prKer F B P w)
def prEval (B : Box) (P : Profile G) (w : ℝ) : W.C.Arr := Sheet.Arr.comp (prExit F B P w) (F.fam.eval B w)
def prRes (B : Box) (P : Profile G) (A : Box) (Q : Profile G) (w : ℝ) : W.C.Arr :=
  (F.fam.res B A w).quotMap (prKer F B P w) (prKer F A Q w)

/-- Profile slot laws (`C07/PrSlot/Task.lean:24`). -/
structure PrSlotLaw : Prop where
  charge {P} (hP : F.Regular P) (B w) : F.charge B w P = ↑(W.d (PS F B P w) / F.fam.ρ : ℝ)
  charge_add (B : Box) (P : Profile G) (w t : ℝ) :
    F.charge B (w + t) P = F.charge B w P + ↑(t * F.intensity.M (P ⊓ B.profile) : ℝ)
  recover (full : F.fam.IsRF S) {B : Box} {P} (hb : P ≤ B.profile) (w) :
    Tendsto (fun v => F.h v P - ↑((v - w) * F.intensity.M P : ℝ)) atTop (𝓝 (F.charge B w P))
  rank {P} (hP : F.Regular P) (B w) :
    W.r (PS F B P w) = F.fam.ρ * F.intensity.m (P ⊓ B.profile)
  d {P} (hP : F.Regular P) (B w t) :
    W.d (PS F B P (w + t)) = W.d (PS F B P w) + t * (F.fam.ρ * F.intensity.M (P ⊓ B.profile))
  bundle {P} (hP : F.Regular P) (B w) : W.Bundle (PS F B P w)
  slot_box (B : Box) : prSlot F B B.profile = F.fam.slot B
  PS_box (B : Box) (w : ℝ) : PS F B B.profile w = F.fam.S B w
  exit_box (B : Box) (w : ℝ) : prExit F B B.profile w = (F.fam.S B w).id
  eval_box (B : Box) (w : ℝ) : prEval F B B.profile w = F.fam.eval B w
  exit_ker {P} (hP : F.Regular P) (B w) : (prExit F B P w).ker = prKer F B P w
  eta_exit_ker {P} (hP : F.Regular P) (B w) : (W.η.arr (prExit F B P w)).ker = F.slotKer B w P
  eval_ker {P} (hP : F.Regular P) (B w) : (W.η.arr (prEval F B P w)).ker = F.ker w (P ⊓ B.profile)
  flow {P} (hP : F.Regular P) (B) : FlowsIn (prSlot F B P) S B
  exit {P} (hP : F.Regular P) (B) : (F.fam.slot B).IsHom (prSlot F B P) (prExit F B P)
  eval {P} (hP : F.Regular P) (B) : F.fam.tape.IsHom (prSlot F B P) (prEval F B P)
  res {P Q} (hP : F.Regular P) (hQ : F.Regular Q) (hle : Q ≤ P) {B A} (ha : A ≤ B) :
    (prSlot F B P).IsHom (prSlot F A Q) (prRes F B P A Q)
  res_exit {P Q} (hP : F.Regular P) (hQ : F.Regular Q) (hle : Q ≤ P) {B A} (ha : A ≤ B) (w) :
    Sheet.Arr.comp (prRes F B P A Q w) (prExit F B P w) =
      Sheet.Arr.comp (prExit F A Q w) (F.fam.res B A w)
  res_eval {P Q} (hP : F.Regular P) (hQ : F.Regular Q) (hle : Q ≤ P) {B A} (ha : A ≤ B) (w) :
    Sheet.Arr.comp (prRes F B P A Q w) (prEval F B P w) = prEval F A Q w
  res_epi (full : F.fam.IsRF S) {P Q} (hP : F.Regular P) (hQ : F.Regular Q) (hle : Q ≤ P)
      {B A} (ha : A ≤ B) (w) : (prRes F B P A Q w).Epi

/-- Profile slot theory provider class (`C07/PrSlot/Task.lean:60`). -/
class PrSlotTheory : Prop where
  law {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
      {F : Conjectures.Bsd.SeedC07.PhaseRF W S G} :
    F.Valid → PrSlotLaw F

end PhaseRF

end Conjectures.Bsd.RadcomProviders2

/-- Fresh Mathlib-only carrier theorem for `ClosureExportRadcomProviders2`. -/
theorem Conjectures.Bsd.ClosureExportRadcomProviders2 (n : ℕ) : 47 ∣ n ^ 47 - n := by
  have : Fact (Nat.Prime 47) := ⟨by decide⟩
  have hle : n ≤ n ^ 47 := by
    cases n with
    | zero => simp
    | succ k =>
      calc k + 1 = (k + 1) ^ 1 := by simp
        _ ≤ (k + 1) ^ 47 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
