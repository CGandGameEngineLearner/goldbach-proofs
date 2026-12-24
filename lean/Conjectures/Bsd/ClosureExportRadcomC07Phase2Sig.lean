import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07Phase

/- Internal C07Phase2 Points signatures, from the original RADCOM
   C03/SpecArrow/Defs.lean, blob eba67b2f346ba4b484029d7c52fbf9a0dd5d65af.
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
   Existing accepted carrier names only. -/

noncomputable section

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Set MeasureTheory

namespace Conjectures.Bsd.SeedC03.Coh.Place

variable {W : Coh} (v : W.Place)

/-- A generic arrow specializes to an arrow on reductions. -/
structure Specializes (h : ℝ) (A B : W.C.Ob)
    (f : W.G.Arr) (g : W.C.Arr) : Prop where
  nonneg : 0 ≤ h
  left : W.Bundle A
  right : W.Bundle B
  on : Sheet.Arr.On f (W.η.ob A) (W.η.ob B)
  on' : Sheet.Arr.On g (v.red h A) (v.red h B)
  graph : v.spec h (Sheet.HasPlus.plus A B) f.graph = g.graph

def Specializable (h : ℝ) (A B : W.C.Ob) (f : W.G.Arr) : Prop :=
  ∃ g, v.Specializes h A B f g

open Classical in
/-- Canonical specialization if specializable, zero otherwise. -/
def shadow (h : ℝ) (A B : W.C.Ob) (f : W.G.Arr) : W.C.Arr :=
  if s : ∃ g, v.Specializes h A B f g then s.choose
  else (v.red h A).zero (v.red h B)

/-- Arrow on window. -/
def winShadow (l u : ℝ) (A B : W.C.Ob) (f : W.G.Arr) : W.C.Arr :=
  v.shiftArr u (v.shadow (u-l) A B f)

end Conjectures.Bsd.SeedC03.Coh.Place

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Sheet

namespace Conjectures.Bsd.SeedC07.PhaseRF
variable {W : Coh} [W.Here] {P : GoodSet} {G : QGroup} (F : PhaseRF W P G)

structure Valid : Prop extends F.Base where
  rf : F.fam.WeakRF P
  specializable {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d) (B w)
      {m} (hm : MeasurableSet m) :
    (W.place (some p)).Specializable d (F.fam.S B w) (F.fam.S B w) (F.proj B w m)

def loc (p : Nat.Primes) (d : ℝ) (B : Box) (w : ℝ) (m : Set (Z G)) : W.C.Arr :=
  (W.place (some p)).shadow d (F.fam.S B w) (F.fam.S B w) (F.proj B w m)

variable [EvalTheory]

structure Transport (R : Rotation (W.evalBase P) G) : Prop where
  loc_cross {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d)
      (ω : (W.place (some p)).Ev) {B A : Box} (hc : Box.Cross p d B A) {n : ℤ}
      (hn : A.translate (n * logPrime p) ≤ B) (w : ℝ) {m} (hm : MeasurableSet m) :
    ω.len.arr (Sheet.Arr.comp (F.loc p d A w m) (F.fam.cross p d B A w) -
      Sheet.Arr.comp (F.fam.cross p d B A w)
        (F.loc p d B w ((· * (R.α ⟨⟨p,hp⟩,ω⟩ ^ n)⁻¹) ⁻¹' m))) = 0

end Conjectures.Bsd.SeedC07.PhaseRF


open MeasureTheory
open Set

namespace Conjectures.Bsd.SeedC07.Rotation
variable [EvalTheory] {W V : Coh} [W.Here] [V.Here]
    {P : GoodSet} {G : QGroup}

def push (R : Rotation (W.evalBase P) G) (f : W.Strong V)
    [f.toMap.Here] : Rotation (V.evalBase P) G where
  h p ω := R.h p (f.toMap.eval (some p.val) ω)
  measurable p := (R.measurable p).comp (f.toMap.measurable_eval _)

end Conjectures.Bsd.SeedC07.Rotation

namespace Conjectures.Bsd.SeedC07.PhaseRF
variable {W : Coh} [W.Here] {P : GoodSet} {G : QGroup} [EvalTheory]
    (F : PhaseRF W P G) (R : Rotation (W.evalBase P) G)

structure Seeded : Prop extends F.Valid where
  transport : F.Transport R
  separates : F.Separates

structure Prefull : Prop extends F.Seeded R where
  rotation_haar : R.Haar
  haar : F.Haar
  interpolates : F.Interpolates

structure Ready : Prop extends F.Prefull R where
  isRF : F.fam.IsRF P

end Conjectures.Bsd.SeedC07.PhaseRF

namespace Conjectures.Bsd.SeedC07.PhaseRF

private theorem eta_ob_mul_exact {W : Coh} [W.Strict] (X A : W.C.Ob) :
    W.η.ob (X * A) = W.η.ob X * W.η.ob A := by
  have hX : W.η.Dom X := Sheet.Map.Total.all (F := W.η) X
  have hA : W.η.Dom A := Sheet.Map.Total.all (F := W.η) A
  have hs : Sheet.Arr.On (W.η.split X A) (W.η.ob (X * A))
      (W.η.ob X * W.η.ob A) := W.η.splits.split_on X A
  rw [Sheet.Map.StrictMul.split_id (F := W.η) X A hX hA] at hs
  exact hs.src.symm

variable {W V : Coh} {P : GoodSet} {G : QGroup}

def push [W.Strict] [V.Strict] (F : PhaseRF W P G) (f : Coh.Strong W V) :
    PhaseRF V P G where
  fam := f.c.table F.fam
  proj B w m := f.g.arr (F.proj B w m)
  intensity := F.intensity
  proj_on B w m := by
    change Sheet.Arr.On (f.g.arr (F.proj B w m))
      (V.η.ob (f.c.ob (F.fam.S B w))) (V.η.ob (f.c.ob (F.fam.S B w)))
    rw [f.toMap.eta_ob]
    exact ⟨(f.g.src_arr _).trans (congrArg f.g.ob (F.src_proj B w m)),
      (f.g.tgt_arr _).trans (congrArg f.g.ob (F.tgt_proj B w m))⟩

def right [W.Strict] (F : PhaseRF W P G) (A : W.C.Ob) :
    PhaseRF W P G where
  fam := F.fam.right A
  proj B w m := F.proj B w m * (W.η.ob A).id
  intensity := F.intensity
  proj_on B w m := by
    change Sheet.Arr.On (F.proj B w m * (W.η.ob A).id)
      (W.η.ob (F.fam.S B w * A)) (W.η.ob (F.fam.S B w * A))
    rw [eta_ob_mul_exact (W := W) (F.fam.S B w) A]
    constructor
    · rw [Sheet.Tensor.src_mul, F.src_proj] <;> rfl
    · rw [Sheet.Tensor.tgt_mul, F.tgt_proj] <;> rfl

end Conjectures.Bsd.SeedC07.PhaseRF

/- Private internal mathematical interface fragment from exact original RADCOM/C07/E/Push.lean,
   blob 2e31a79131b04d6ea2f2415342bc5daca097ab07, openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   Apache-2.0. Operations use actual accepted Strong.toMap.Here and R079 Ready.
   A PushThm record is an interface, not established existence of that record. -/
noncomputable section

namespace Conjectures.Bsd.SeedC07.PhaseRF

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Set

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} [EvalTheory]
  (F : PhaseRF W S G)

structure PushLaw {V : Coh} [V.Here] (f : Coh.Strong W V) [f.toMap.Here] : Prop where
  slotKer (B w P) :
    (F.push f).slotKer B w P = f.g.cut (F.slotKer B w P)
  ker (w P) :
    (F.push f).ker w P = f.g.cut (F.ker w P)
  charge (B w P) : (F.push f).charge B w P = F.charge B w P
  h (w P) : (F.push f).h w P = F.h w P
  regular (P) : (F.push f).Regular P ↔ F.Regular P
  test (P) : (F.push f).Test P ↔ F.Test P
  separates : (F.push f).Separates ↔ F.Separates
  seeded {R} : F.Seeded R → (F.push f).Seeded (R.push f)
  prefull {R} : F.Prefull R → (F.push f).Prefull (R.push f)
  ready {R} : F.Ready R → (F.push f).Ready (R.push f)

structure RightLaw (A : W.C.Ob) : Prop where
  slotKer (B w P) :
    (F.right A).slotKer B w P = F.slotKer B w P * (W.η.ob A).full
  ker (w P) :
    (F.right A).ker w P = F.ker w P * (W.η.ob A).full
  charge (B w P) : (F.right A).charge B w P = F.charge B w P
  h (w P) : (F.right A).h w P = F.h w P
  regular (P) : (F.right A).Regular P ↔ F.Regular P
  test (P) : (F.right A).Test P ↔ F.Test P
  separates : (F.right A).Separates ↔ F.Separates
  seeded {R} : F.Seeded R → (F.right A).Seeded R
  prefull {R} : F.Prefull R → (F.right A).Prefull R
  ready {R} : F.Ready R → (F.right A).Ready R

class PushThm : Prop where
  push {W V : Coh} [W.Here] [V.Here] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G}
    (h : F.Valid) (f : Coh.Strong W V) [f.toMap.Here] : F.PushLaw f
  right {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G}
    (h : F.Valid) {A} (ha : W.Neutral A) (hp : 0 < W.r A) : F.RightLaw A

variable [PushThm] {F} {R : Rotation (W.evalBase S) G} {V : Coh} [V.Here]

theorem Valid.pushLaw (h : F.Valid) (f : Coh.Strong W V) [f.toMap.Here] : F.PushLaw f :=
  PushThm.push h f

theorem Valid.rightLaw (h : F.Valid) {A} (ha : W.Neutral A) (hp : 0 < W.r A) :
    F.RightLaw A :=
  PushThm.right h ha hp

theorem Seeded.push (h : F.Seeded R) (f : Coh.Strong W V) [f.toMap.Here] :
    (F.push f).Seeded (R.push f) :=
  (h.toValid.pushLaw f).seeded h

theorem Seeded.right (h : F.Seeded R) {A} (ha : W.Neutral A) (hp : 0 < W.r A) :
    (F.right A).Seeded R :=
  (h.toValid.rightLaw ha hp).seeded h

theorem Prefull.push (h : F.Prefull R) (f : Coh.Strong W V) [f.toMap.Here] :
    (F.push f).Prefull (R.push f) :=
  (h.toSeeded.toValid.pushLaw f).prefull h

theorem Prefull.right (h : F.Prefull R) {A} (ha : W.Neutral A) (hp : 0 < W.r A) :
    (F.right A).Prefull R :=
  (h.toSeeded.toValid.rightLaw ha hp).prefull h

theorem Ready.push (h : F.Ready R) (f : Coh.Strong W V) [f.toMap.Here] :
    (F.push f).Ready (R.push f) :=
  (h.toPrefull.toSeeded.toValid.pushLaw f).ready h

theorem Ready.right (h : F.Ready R) {A} (ha : W.Neutral A) (hp : 0 < W.r A) :
    (F.right A).Ready R :=
  (h.toPrefull.toSeeded.toValid.rightLaw ha hp).ready h

end Conjectures.Bsd.SeedC07.PhaseRF


namespace Conjectures.Bsd

theorem ClosureExportRadcomC07Phase2Sig (n : ℕ) : 3 ∣ n * (n + 1) * (n + 2) := by
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases h : n % 3 <;> simp [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, Nat.add_mod, h]

end Conjectures.Bsd
