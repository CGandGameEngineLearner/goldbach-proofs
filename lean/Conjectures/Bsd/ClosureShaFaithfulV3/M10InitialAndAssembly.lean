import Conjectures.Bsd.ClosureShaFaithfulV3.M09ActivationAndPrimer

/-!
Pure no-sugar, transparent Init.Invites, InitialTheory, Assembly.{Dimensions,target,multiplier,
Word,Tags,tags,offset,moves,testR,signal,Ready,Access}, and
Assembly.ImpossibleTheory (Pillar 9: statement of Assembly.impossible).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaFaithfulV3

open Filter
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.ShaFaithfulV3.NSA Conjectures.Bsd.ShaFaithfulV3.EC Conjectures.Bsd.ShaFaithfulV3.ScaleSeq

namespace Init

structure Invites (d : Script) : Prop where
  complex : letI := d.field; ∃ i : d.K, i ^ 2 = -1
  precision : d.n = QN 1000000000
  spectators : hnatToReal (hcard d.S) ≤ Cloud 650000000

end Init

class InitialTheory [TapeTheory] [FlagTheory.{1}] : Prop where
  start : ∃ C : ℝ, 1 ≤ C ∧ ∀ (D : Script), Init.Invites D → Room D.S D.n →
    ∃ S : Model D, S.menu = Menu.top ∧ Opening C D S.fee

namespace Assembly

structure Dimensions (n k : ℕ) : Prop where
  blocks : (n : ℝ) = 1e100
  digits : (k : ℝ) = 4e10

def target : ℝ := 1e65
def multiplier (u : Param) : ℝ := u.P * u.L / Real.sqrt u.h

abbrev Word (u : Param) (n k : ℕ) := Terminal.Step n k → (u.Box × u.Γ) × Fin u.r
abbrev Tags (u : Param) (n k : ℕ) := Terminal.Step n k → u.Γ

def tags {u : Param} {n k : ℕ} (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) (w : Word u n k) :
    Tags u n k :=
  fun step => tag q e (w step).1.1 (w step).1.2 (w step).2

def offset {u : Param} {n k : ℕ} (τ : Fin k → u.Γ) (step : Terminal.Step n k) (ℓ : Bool)
    (f : u.Box → u.Γ) (w : Word u n k) : u.Γ :=
  f (w step).1.1 + (if ℓ then ((w step).2 : ℕ) • τ step.2 else 0)

def moves {u : Param} {n k : ℕ} (l : Layout u (Word u n k)) (τ : Fin k → u.Γ) :
    Terminal.Moves n k :=
  fun step ℓ => Set.range fun f => l.shift (offset τ step ℓ f)

def testR [FlagTheory.{1}] {u : Param} {n k : ℕ} {V B : Type} [Fintype V] {w : V → ℝ}
    (s : Ops.Site w B) (q : V → Fin u.d → u.Γ) (l : Layout u (Word u n k))
    (e : Fin u.d → ℤ) (v : V) : s.X :=
  letI := s.rankLat
  dil (multiplier u) (s.meter.read (tags (q v) e ∘ l.mark.toFun))

def signal [FlagTheory.{1}] {u : Param} {V B : Type} [Fintype V] {w : V → ℝ}
    (s : Ops.Site w B) {M : Type} (l : Layout u M) : s.X :=
  letI := s.rankLat
  dil (Real.sqrt u.g)⁻¹ (s.meter.read l.y.toFun)

def SeedOutput (E : Geo) (u : Param) : Prop :=
  ∃ (K : Amb) (nf : NumberField K) (gal : IsGalois ℚ K)
    (B : letI := nf; letI := gal; Arena E u K)
    (q : letI := nf; letI := gal; B.Offsets),
    letI := nf; letI := gal; B.Prepared q

def Ready [FlagTheory.{1}] {u : Param} {V B : Type} [Fintype V] {w : V → ℝ}
    (s : Ops.Site w B) (q : V → Fin u.d → u.Γ) (bill : ℚ → (B → ℝ) → ℝ) : Prop :=
  ∀ n k : ℕ, Dimensions n k →
  ∀ (l : Layout u (Word u n k)) (τ : Fin k → u.Γ) (e : Fin u.d → ℤ),
    IsEdge e → (∀ v, Balanced (tags (q v) e ∘ l.mark.toFun)) →
      letI := s.rankLat
      Terminal.Winnable s.meter (moves l τ) (signal s l)
        (s.leaf (testR s q l e)) (fun a => bill a s.budget ≤ 21) target

class Access [TapeTheory] [FlagTheory.{1}] [PriceTheory] : Prop where
  activate (E : Geo) : ∀ᶠ u in large, ∀ a : ActData E u,
    ∃ ac : Account a, ∀ S : Model a.script, targetMenu ≤ S.menu →
      letI := a.nf; letI := a.gal
      Nonempty (TensorModel (S.site a.arena.unram targetMenu)) →
      ∀ q : a.arena.Offsets, a.arena.Prepared q →
        Ready (S.site a.arena.unram targetMenu) q ac.bill

/-- Pillar 9: Assembly.impossible (conditional top-level contradiction). -/
class ImpossibleTheory [TapeTheory] [FlagTheory.{1}] [InitialTheory] [OpsTheory]
    [Tensorization.{3}] [EdgeCollision] [Access] : Prop where
  impossible (E : Geo) : ∀ᶠ u in large, ¬ SeedOutput E u

end Assembly

end Conjectures.Bsd.ShaFaithfulV3
