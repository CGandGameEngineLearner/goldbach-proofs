import Mathlib
import Conjectures.Bsd.ClosureShaInitialV2.W4AnchorMap
import Conjectures.Bsd.ClosureShaInitialV2.W2dCurveAndPortal

/-!
p619 W5 Part 1 (`W1 + W2`-ready, ZERO `W3` dep, ZERO duplicate shadow structs,
ZERO `ShowTheory` dep, ZERO `p283` reuse):

Verbatim anchors and pure-signature ports for `W5`:
1. `OAI.NumberTheory.ShaFiniteness.FsMod.Branch` (`D.R`, `D.Br`, `D.g`, `D.wt`,
   `D.emb`, `D.Block`, `D.Bop`, `D.pow`, `D.lift`, `D.proj`, `D.single`, `Bop.*`)
2. `OAI.NumberTheory.ShaFiniteness.FsMod.Res` (`Cabinet.res_surjective`,
   `res_self_apply`, `res_comp_apply`)
3. `OAI.NumberTheory.ShaFiniteness.Fee.Defs` (`FeeBranchMat`, `FeeOkMat`,
   `FeeProbe`, `Fee`, `Fee.ordinary`, `Fee.Valid`, `valid_ordinary`, `valid_mono`)
4. `OAI.NumberTheory.ShaFiniteness.Gauge.Basic` (`Gauge`, `GaugeRamp`, `Gauge.OK`,
   `Gauge.inv`)
5. `OAI.NumberTheory.ShaFiniteness.Bundle.WC.Match` (`CoatMatches` re-export)

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W5

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaInitialV2.W1 (FinEmb)

/-! ## 1. `ShaFiniteness.FsMod.Branch` (anchored onto `ShaAvArenaV2.Script` + `ImpossibleV1`) -/

namespace ScriptExt

variable (D : Script)

abbrev R := D.R
abbrev Br := D.Br
abbrev Bop := D.Bop
abbrev g : ℝ := scriptG D
abbrev wt : FinPlace D.K → ℝ := scriptWt D
abbrev emb {q : Nat.Primes} (u : FinEmb D.K q) (σ : D.Br) : FinEmb D.K q := D.emb u σ
abbrev Block {q : Nat.Primes} (u : FinEmb D.K q) (σ τ : D.Br) : Prop := D.Block u σ τ
abbrev pow (q : Nat.Primes) (d : ℝ) : D.R := scriptPow D q d
abbrev lift (T : D.R) : D.Bop := scriptLift D T
abbrev proj (s : Set D.Br) : D.Bop := scriptProj D s

def single (σ : D.Br) (T : D.R) : D.Bop := proj D {σ} * lift D T

theorem g_pos : 0 < g D := by
  change 0 < Real.log (1 + Real.exp 1) + (Module.finrank ℚ D.K : ℝ)
  have h1 : 0 < Real.log (1 + Real.exp 1) := Real.log_pos (by linarith [Real.exp_pos 1])
  have h2 : (0 : ℝ) < Module.finrank ℚ D.K := Nat.cast_pos.mpr Module.finrank_pos
  linarith

theorem wt_pos (u : FinPlace D.K) : 0 < wt D u :=
  VPlaceWeight_pos u.2

namespace Bop

variable {D}

def Good (T : D.Bop) : Prop := ∀ σ, Op.Good D.n (T σ)
def Costs (T : D.Bop) (c : ℝ) : Prop := ∀ σ, Op.cost D.n (T σ) ≤ c
abbrev Rat (T : D.Bop) : Prop := scriptBopRat D T
def Pure (T : D.Bop) : Prop := ∀ σ, Op.Pure (T σ)
def Scalar (T : D.Bop) : Prop := ∀ σ, ∃ x : Hy D.K, T σ = Op.scalar x
abbrev IntegralAt (T : D.Bop) {q : Nat.Primes} (u : FinEmb D.K q) : Prop :=
  scriptBopIntegralAt D T u
abbrev BlockConst (T : D.Bop) {q : Nat.Primes} (u : FinEmb D.K q) : Prop :=
  @Conjectures.Bsd.ShaAvArenaV2.Script.Bop.BlockConst D T q u
abbrev Local (T : D.Bop) {q : Nat.Primes} (u : FinEmb D.K q) : Prop :=
  @Conjectures.Bsd.ShaAvArenaV2.Script.Bop.Local D T q u
def DivAt (T : D.Bop) {q : Nat.Primes} (u : FinEmb D.K q) (d : ℝ) : Prop :=
  ∀ σ, Op.DivAt D.n (D.emb u σ) d (T σ)

end Bop
end ScriptExt

/-! ## 2. `ShaFiniteness.FsMod.Res` (anchored onto `ShaAvImpossibleV1.Cabinet`) -/

namespace CabinetExt

variable {D : Script} (C : Cabinet D) {s t u : C.menu}

theorem res_surjective (h : t.val.Thin s.val) : Function.Surjective (C.res s t) := by
  obtain ⟨w, hw⟩ := C.surj t
  rw [← C.res_ev h] at hw
  exact Function.Surjective.of_comp hw

theorem res_self_apply (s : C.menu) (x : (C.slot s).obj) : C.res s s x = x := by
  obtain ⟨w, hw⟩ := C.surj s
  obtain ⟨z, rfl⟩ := hw x
  exact DFunLike.congr_fun (C.res_ev (s := s) (t := s) ⟨rfl, le_rfl⟩ w) z

theorem res_comp_apply (h : u.val.Thin t.val) (k : t.val.Thin s.val) (x : (C.slot s).obj) :
    (C.res t u).comp (C.res s t) x = C.res s u x := by
  obtain ⟨w, hw⟩ := C.surj s
  obtain ⟨z, rfl⟩ := hw x
  have h1 := DFunLike.congr_fun (C.res_ev k w) z
  have h2 := DFunLike.congr_fun (C.res_ev h w) z
  have h3 := DFunLike.congr_fun (C.res_ev (⟨h.1.trans k.1, h.2.trans k.2⟩) w) z
  change C.res t u (C.res s t (C.ev s w z)) = C.res s u (C.ev s w z)
  rw [show C.res s t (C.ev s w z) = C.ev t w z from h1]
  rw [show C.res t u (C.ev t w z) = C.ev u w z from h2]
  rw [show C.res s u (C.ev s w z) = C.ev u w z from h3]

end CabinetExt

/-! ## 3. `ShaFiniteness.Fee.Defs` (anchored onto `ShaAvImpossibleV1.Fee`) -/

abbrev FeeBranchMat := @Conjectures.Bsd.ShaAvImpossibleV1.FeeBranchMat
abbrev FeeOkMat := @Conjectures.Bsd.ShaAvImpossibleV1.FeeOkMat
abbrev FeeProbe := @Conjectures.Bsd.ShaAvImpossibleV1.FeeProbe
abbrev Fee := @Conjectures.Bsd.ShaAvImpossibleV1.Fee
abbrev Opening := Conjectures.Bsd.ShaAvImpossibleV1.Opening

namespace FeeExt

variable {M M' : Menu} {D : Script} {f : Fee D} {s : Stamp}

theorem valid_ordinary (hs : s ∈ M) : (Fee.ordinary s : Fee D).Valid M where
  mem := hs
  thinner h := by cases h

theorem valid_mono (h : f.Valid M) (hm : M ≤ M') : f.Valid M' where
  mem := hm h.mem
  thinner e i t he := ⟨hm (h.thinner e i t he).1, (h.thinner e i t he).2⟩

end FeeExt

/-! ## 4. `ShaFiniteness.Gauge.Basic` (anchored onto `ShaAvArenaV2.Gauge` + `GaugeRamp`) -/

abbrev Gauge := Conjectures.Bsd.ShaAvArenaV2.Gauge
abbrev GaugeRamp := Conjectures.Bsd.ShaAvImpossibleV1.GaugeRamp

namespace GaugeExt

variable {K : Type} [Field K]

def rows := @Conjectures.Bsd.ShaAvArenaV2.Gauge.rows

def inv (h : K) (J : ℕ) : Matrix (Fin J) (Fin J) K :=
  Matrix.of fun i j => (-1) ^ (i.val - j.val) * i.val.choose j.val * h⁻¹ ^ j.val

variable {D : Script} (g : Gauge D)

abbrev G (r : ℕ) : D.Bop := g.G r

/-- Pure-germ inverse gauge block specification (verbatim `Gauge.OK`). -/
structure OK (B : D.Bop) : Prop where
  Ggood (r : ℕ) : ScriptExt.Bop.Good (g.G r)
  Gpure (r : ℕ) : ScriptExt.Bop.Pure (g.G r)
  Bgood : ScriptExt.Bop.Good B
  Bpure : ScriptExt.Bop.Pure B
  extraGood (r : ℕ) : ScriptExt.Bop.Good (g.G r * B)
  extraPure (r : ℕ) : ScriptExt.Bop.Pure (g.G r * B)
  GB : g.G 0 * B = 1
  BG : B * g.G 0 = 1
  cost : ScriptExt.Bop.Costs (g.G 0) (2 * sts (hnatToReal g.J / hnatToReal D.n))

end GaugeExt

/-! ## 5. `Bundle.WC.Match` anchor re-export -/

abbrev CoatMatches := @Conjectures.Bsd.ShaInitialV2.W2.CoatMatches

end Conjectures.Bsd.ShaInitialV2.W5
