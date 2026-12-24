import Mathlib
import Conjectures.Bsd.ClosureExportRadcomProviders2

/-!
Signature-only reserve export for three faithful RADCOM Spine C08 providers
over `ClosureExportRadcomProviders2`: `C08.OptimizerTheory`, `C08.Persistence`,
`C08.PhasePriceTheory`. Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/
noncomputable section
namespace Conjectures.Bsd.RadcomC08Spine
open Filter Set Topology MeasureTheory
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08

structure Germ {B : EvalBase.{1}} {G : QGroup} (R : Rotation B G) where
  u : Ultrafilter (ℝ × B.Site)
  z : Z G
  time : Tendsto Prod.fst u.toFilter atTop
  tendsto : Tendsto (fun i => R.θ i.1 i.2) u.toFilter (𝓝 z)
  avoid (A : ℝ → Set B.Site) :
    Tendsto (fun n => B.β (A n)) (u.map Prod.fst) (𝓝 0) → ∀ᶠ i in u.toFilter, i.2 ∉ A i.1

structure Rotor (W : Coh) (G : QGroup) where
  base : EvalBase.{1}
  rotation : Rotation base G
  v : base.good → W.Place
  eval : ∀ p, base.Ω p → W.C.LocLen

namespace Rotor
variable {W : Coh} {G : QGroup} (R : Rotor W G)

class Law : Prop where
  haar : R.rotation.Haar
  extended (p) : (R.v p).Extended
  weight (p) : (R.v p).weight = 1
  coprime : Pairwise (fun p q => (R.v p).Coprime (R.v q))
  local_eval (p ω) {A} : (R.v p).Local A → (R.eval p ω).Local A.full
  measurable (p) {A U} : (R.v p).Local A → U ≤ A.full →
    Measurable (fun ω => R.eval p ω U)
  integral (p) {A U} : (R.v p).Local A → U ≤ A.full →
    ∫ ω, R.eval p ω U ∂(R.base.μ p) = W.charge U
  eval_mul (p ω) {A B U} : W.Bundle A → (R.v p).Local B → U ≤ B.full →
    R.eval p ω (A.full * U) = W.r A * R.eval p ω U
  eval_spec (p ω) {A X h} : W.Visible A X → 0 ≤ h →
    R.eval p ω ((R.v p).spec h A X) = h * len X
  eval_spec_mul (p ω) {A X h B U} : W.Visible A X → 0 ≤ h → W.Bundle B →
    U ≤ ((R.v p).red h B).full →
    R.eval p ω ((R.v p).spec h A X * U) = len X * R.eval p ω U

def duration (p : R.base.good) (b : ℝ) : ℝ := b * pWeight p.val
def spec (p : R.base.good) (b : ℝ) := (R.v p).spec (R.duration p b)
def down (p : R.base.good) (long short : ℝ) :=
  (R.v p).down (R.duration p long) (R.duration p short)
def leak (g : Germ R.rotation) (b : ℝ) (A : W.C.Ob) (x y : ℝ → W.G.Cut) : ℝ :=
  limUnder g.u.toFilter fun i =>
    (R.eval i.2.1 i.2.2).gap (R.spec i.2.1 b A (x i.1)) (R.spec i.2.1 b A (y i.1))
    / pWeight i.2.1.val
def miss (g : Germ R.rotation) (b : ℝ) (A : W.C.Ob) (x y : ℝ → W.G.Cut) : ℝ :=
  R.leak g b A x y + R.leak g b A y x

structure Family (A : W.C.Ob) (x : Z G → W.G.Cut) : Prop where
  neutral : W.Neutral A
  visible (z) : W.Visible A (x z)
  continuous : Continuous x
  cheap (u : Z G) : W.Cheap A atTop (fun n : ℝ => x (u * Z.tau (-n)))
  matching : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (g : Germ R.rotation) (z : Z G) (b : ℝ), 0 < b → b ≤ δ * z.R →
      R.miss g b A (fun _ => x z) (fun n : ℝ => x (z * g.z⁻¹ * Z.tau (-n))) ≤ ε * b

def action : CoreAction W G := ⟨R.Family⟩

def Interp (g : Germ R.rotation) (A : W.C.Ob) (B b : ℝ)
    (X : W.G.Cut) (y : ℝ → W.G.Cut) (X' : W.G.Cut) (y' : ℝ → W.G.Cut) : Prop :=
  Tendsto (fun i =>
    let p := i.2.1
    (R.eval p i.2.2).gap
      ((R.down p B b A).map (R.spec p B A X ⊓ R.spec p B A (y i.1)))
      (R.spec p b A X' ⊓ R.spec p b A (y' i.1)) / pWeight p.val)
    g.u.toFilter (𝓝 0)
end Rotor

abbrev rotor [EvalTheory] {W : Coh} [W.Here] {P : GoodSet} {G : QGroup}
    (R : Rotation (Coh.evalBase W P) G) : Rotor W G where
  base := Coh.evalBase W P
  rotation := R
  v p := W.place (some p.val)
  eval _ := Coh.Place.Ev.len

class Scaling {W : Coh} {G : QGroup} (Φ : CoreAction W G) : Prop where
  reg {A X} : Φ.Code A X → ∀ z, W.Reg A (Φ.tr A X z)
  deg {A X} : Φ.Code A X → ∀ z, W.deg A (Φ.tr A X z) = z.R * W.deg A X

structure Kernel (W : Coh) (G : QGroup) where
  obj : W.C.Ob
  ker : Profile G → W.G.Cut
  width : ℝ
  ρ : ℝ

namespace Kernel
variable {W : Coh} {G : QGroup} (T : Kernel W G)

structure Basic : Prop where
  neutral : W.Neutral T.obj
  width_nonneg : 0 ≤ T.width
  ρ_pos : 0 < T.ρ
  rank : W.r T.obj = T.ρ * T.width
  visible (P) : W.Visible T.obj (T.ker P)
  ker_sup (P Q) : T.ker (P ⊔ Q) = T.ker P ⊓ T.ker Q
  len_ker (P) : len (T.ker P) = T.ρ * max (T.width - P.mass) 0

def cost (P : Profile G) : EReal := by
  classical exact if W.Reg T.obj (T.ker P) then ↑(-W.deg T.obj (T.ker P) / T.ρ : ℝ) else ⊤

def Fusion (R : Rotor W G) (g : Germ R.rotation) (P Q D : Profile G) (B b : ℝ) : Prop :=
  R.Interp g T.obj B b
    (T.ker P) (fun n : ℝ => T.ker (Q.rt (g.z⁻¹ * Z.tau (-n))))
    (T.ker D) (fun n : ℝ => T.ker (D.rt (g.z⁻¹ * Z.tau (-n))))

def Interpolation (R : Rotor W G) : Prop :=
  ∀ (g : Germ R.rotation) (M : ℝ), 0 < M → ∃ η : ℝ, 0 < η ∧
    ∀ (l h : ℝ), l < h → h - l < η →
    ∀ (V : Set (Z G)), MeasurableSet V → (∀ z ∈ V, z.t ∈ Ioo l h) →
    ∀ (a t r B b : ℝ), a ∈ Icc 0 M → t ∈ Icc 0 M → r ∈ Icc 0 M →
      0 < b → b ≤ B → Real.exp h * (a + t) ≤ B → r + b / Real.exp l ≤ a + t →
      T.Fusion R g (Profile.step V a) (Profile.step V t) (Profile.step V r) B b

structure Input (R : Rotor W G) : Prop extends T.Basic where
  interpolation : T.Interpolation R
  cheap (P : Profile G) : W.Cheap T.obj atTop (fun n : ℝ => T.ker (P.rt (Z.tau (-n))))
  dense : Dense {P : Profile G | P.Lsc ∧ W.Reg T.obj (T.ker P)}
  focus : 0 < T.width → ∀ (z : Z G) (ε : ℝ), 0 < ε →
    ∃ F : Profile G, F.Lsc ∧ F.ThinAt z ε ∧ 0 < F.mass ∧ W.Reg T.obj (T.ker F) ∧
      -W.deg T.obj (T.ker F) ≤ T.ρ * (T.width * F.comass + ε * F.mass)
end Kernel

class HasTapes {W : Coh} {G : QGroup} (R : Rotor W G) : Prop where
  exists_tape (w : ℝ) : 0 ≤ w → ∃ T : Kernel W G, T.Input R ∧ T.width = w ∧ T.ρ = 1

def rawTape {W : Coh} {G : QGroup} (R : Rotor W G) (w : ℝ) : Kernel W G := by
  have : Nonempty (Kernel W G) := ⟨⟨0, fun _ => ⊥, 0, 0⟩⟩
  exact Classical.epsilon fun T => T.Input R ∧ T.width = w ∧ T.ρ = 1

def tape {W : Coh} {G : QGroup} (R : Rotor W G) (w : ℝ) : Kernel W G :=
  { rawTape R (max w 0) with width := max w 0, ρ := 1 }

structure KernelPrice (G : QGroup) where
  cost : ℝ → Profile G → EReal

structure KernelPrice.Regular {G : QGroup} (k : KernelPrice G) (P : Profile G) : Prop where
  lsc : P.Lsc
  finite (w : ℝ) : k.cost w P ≠ ⊤

def price {W : Coh} {G : QGroup} (R : Rotor W G) : KernelPrice G :=
  ⟨fun w => (tape R w).cost⟩

class Optimal {W : Coh} {G : QGroup} (Φ : CoreAction W G) : Prop
    extends Φ.Basic, Scaling Φ where
  ends {A : W.C.Ob} {a b : W.G.Cut} (ha : Φ.Code A a) (hb : Φ.Code A b) (hab : a ≤ b)
    {n : ℕ} {p : Pens (Fin n) W.G.Cut} (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i)) (t : ℝ) :
    Φ.Code A (((W.D A).restrict (· ∈ Icc a b)).PHi p t) ∧
    Φ.Code A (((W.D A).restrict (· ∈ Icc a b)).PLo p t)

structure PreserveCore {G : QGroup} {W V : Coh} [W.Strict] [V.Strict]
    (F : Coh.Strong W V) (Φ : CoreAction W G) (Ψ : CoreAction V G) : Prop where
  orbit {A x} : Φ.Orbit A x → Ψ.Orbit (F.c.ob A) (fun z => F.g.cut (x z))
  core {A X} : Φ.Core A X → Ψ.Core (F.c.ob A) (F.g.cut X)
  code {A X} : Φ.Code A X → Ψ.Code (F.c.ob A) (F.g.cut X)
  tr {A X} : Φ.Core A X → ∀ z, Ψ.tr (F.c.ob A) (F.g.cut X) z = F.g.cut (Φ.tr A X z)

class OptimizerTheory : Prop where
  optimal {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    (R : Rotor W G) [R.Law] [HasTapes R] : Optimal R.action

class Persistence : Prop where
  preserve [EvalTheory] {W V : Coh} [W.Here] [V.Here]
    (F : Coh.Strong W V) [F.toMap.Here] {P : GoodSet} {G : QGroup}
    (R : Rotation (Coh.evalBase W P) G) (S : Rotation (Coh.evalBase V P) G)
    (hr : R.Haar) (hs : S.Haar)
    (compat : ∀ p ω, S.h p ω = R.h p (F.toMap.eval (some p.val) ω)) :
    PreserveCore F (rotor R).action (rotor S).action

class PhasePriceTheory [EvalTheory] : Prop where
  bridge {W : Coh} [W.Here] [W.Scaled] [W.TorComplete]
    {S : GoodSet} {G : QGroup} {F : SeedC07.PhaseRF W S G}
    {R : Rotation (Coh.evalBase W S) G} (h : F.Prefull R) :
    HasTapes (rotor R) ∧
    (∀ w, ∀ {P : Profile G}, P.Lsc → F.h w P = (price (rotor R)).cost w P) ∧
    (∀ {P : Profile G}, F.Test P ↔ (price (rotor R)).Regular P)

end Conjectures.Bsd.RadcomC08Spine

/-- Fresh Mathlib-only carrier theorem for `ClosureExportRadcomC08Spine`. -/
theorem Conjectures.Bsd.ClosureExportRadcomC08Spine (n : ℕ) : 59 ∣ n ^ 59 - n := by
  have : Fact (Nat.Prime 59) := ⟨by decide⟩
  have hle : n ≤ n ^ 59 := by
    cases n with
    | zero => simp
    | succ k =>
      calc k + 1 = (k + 1) ^ 1 := by simp
        _ ≤ (k + 1) ^ 59 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
