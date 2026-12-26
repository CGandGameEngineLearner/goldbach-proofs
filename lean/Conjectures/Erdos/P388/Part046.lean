import Conjectures.Erdos.P388.Part035
import Conjectures.Erdos.P388.Part038
import Conjectures.Erdos.P388.Part045

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.PriceReadout
section FilePriceReadout
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.Restore
open OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Transport (Box)
open OAI.NumberTheory.Transcendence.MatrixApprox
open Consecutive.Rank Consecutive.Decode
open Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open Filter

namespace Readout

variable {P : ProbeParameters} {K : Type} [Field K] {T : ℕ}
  {v : P.I → P.Target × Fin P.σ.n → 𝓞 K}
  {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop}

abbrev Helpers (P : ProbeParameters) := {i : P.I // i ≠ P.star}

abbrev Tags (P : ProbeParameters) (O U K : Type) :=
  P.I → P.Target → Matrix (O × O) (U × U) K

abbrev Rows (P : ProbeParameters) (H O K : Type) :=
  P.I × P.Target → Bool → Matrix H O K

variable (r : PrimeTransport.Readers P T v E)

abbrev Cell (O U H : Type) :=
  Integral.Entry P.σ.n P.Target r.b.D O (Box P.s r.b.start) U (Box P.s r.b.hub) H

abbrev Full (O U H : Type) :=
  Block P.σ.n (Helpers P) P.Target r.b.D O (Box P.s r.b.start) U (Box P.s r.b.hub) H

abbrev carrier (i : P.I) (t : P.Target) (j : Fin P.σ.n) := r.A.total i (t,j)

variable {O U H : Type} [Fintype O]

def probe (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) (i : P.I) (a : Bool) :=
  Label.couple (J i) (fun t => S (i,t) a)

def payload (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) (i : P.I) (a : Bool) :
    Cell r O U H → 𝓞 K :=
  Integral.block r.b.minus r.b.plus (carrier r i) (probe J S i a)

def difference (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) (i : P.I) :
    Cell r O U H → 𝓞 K :=
  Integral.block r.b.minus r.b.plus (carrier r i) (probe J S i false - probe J S i true)

theorem difference_eq (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) (i : P.I) :
    difference r J S i = payload r J S i false - payload r J S i true :=
  Label.group_sub (fun x => r.b.minus ∘ x) (fun y => r.b.plus ∘ y)
    (fun t => piKronecker (carrier r i t)) (probe J S i false) (probe J S i true)

def old (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) (A : Finset (Helpers P)) :
    Full r O U H → 𝓞 K :=
  Integral.helper A (fun i => difference r J S i.val)

def fresh (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) :
    Full r O U H → 𝓞 K :=
  Integral.target (Helpers P) (payload r J S P.star false)

variable {F : Type} [Field F]

def tagsMap (J : Tags P O U (𝓞 K)) (φ : 𝓞 K →+* F) : Tags P O U F :=
  fun i t => (J i t).map φ

def rowsMap (S : Rows P H O (𝓞 K)) (φ : 𝓞 K →+* F) : Rows P H O F :=
  fun t a => (S t a).map φ

def routeMap (φ : 𝓞 K →+* F) (i : P.I) (t : P.Target) (j : Fin P.σ.n) :=
  (carrier r i t j).map φ

theorem old_map (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) (A : Finset (Helpers P))
    (φ : 𝓞 K →+* F) :
    φ ∘ old r J S A =
      stack (fun i : Helpers P => coupled r.b.minus r.b.plus (routeMap r φ i.val)
        (tagsMap J φ i.val) (fun t => rowsMap S φ (i.val,t) false - rowsMap S φ (i.val,t) true))
        A 0 := by
  rw [old, Integral.map_helper]
  exact congrArg (fun z => stack z A 0) (funext fun i => Integral.map_difference ..)

theorem fresh_map (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K))
    (φ : 𝓞 K →+* F) :
    φ ∘ fresh r J S =
      spike (Helpers P) (coupled r.b.minus r.b.plus (routeMap r φ P.star)
        (tagsMap J φ P.star) (fun t => rowsMap S φ (P.star,t) false)) := by
  rw [fresh, Integral.map_target, payload, probe, Integral.map_coupled]
  rfl

end Readout

end Consecutive.Price
end
end
end FilePriceReadout

-- Runs.PriceTrials
section FilePriceTrials
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.Restore
open OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Transport (Box)
open OAI.NumberTheory.Transcendence.MatrixApprox
open Consecutive.Rank Consecutive.Decode
open Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open Filter

namespace Readout

variable {P : ProbeParameters} {K : Type} [Field K] [NumberField K] {T : ℕ}
  {v : P.I → P.Target × Fin P.σ.n → 𝓞 K}
  {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop}
variable (r : PrimeTransport.Readers P T v E)
variable {O U H : Type} [Fintype O] [DecidableEq O] [Fintype U] [Fintype H]
    [Finite P.I] [Fintype P.Target] [DecidableEq P.Target]

variable {Axis : Type} [Fintype Axis] {M : Fin P.σ.n → Axis → ℤ}

def Certified (T : ℕ) (S : Rows P H O (𝓞 K))
    (z : P.I × P.Target → Axis → 𝓞 K) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p P.s (ZMod p)),
    SimCert (fun i x => φ (z i x)) (rowsMap S (W.base.comp φ)) false (Prod.mk P.star)
      (P.σ.Cstar * T * (p : ℝ)^(P.s-1)) (P.σ.rho * T * (p : ℝ)^(P.s-1))

def SmallTags (J : Tags P O U (𝓞 K)) (Ns : ℝ) (A : Finset (Helpers P)) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (red : 𝓞 K →+* ZMod p),
    TagBound (tagsMap J red P.star) P.σ.n P.σ.B Ns ∧
    TagBound (chosen A (fun i : Helpers P => tagsMap J red i.val)) P.σ.n P.σ.B Ns

theorem eventual_trials (g : Stage) (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K))
    (mom : Polar.Moments M)
    (z : P.I × P.Target → Axis → 𝓞 K)
    (expr : ∀ i t j, v i (t,j) = ∑ x, (M j x : 𝓞 K) * z (i,t) x)
    (cert : Certified T S z)
    (A : Finset (Helpers P)) (hA : A.Nonempty) {Ns c : ℝ}
    (tags : SmallTags J Ns A) (hc : g.a * P.σ.beta * P.σ.lam = 100*c)
    (x u : ℝ) :
    ∃ e : ℕ, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (_ : 𝓞 K →+* W p P.s (ZMod p)),
      ∃ q : Trial g (old r J S A) (fresh r J S) x (log (Nat.card (Channels P.σ.n r.b.D)))
        u (log Ns) (P.σ.n * P.σ.S^5) (c * P.X) p,
        Nat.card q.F ≤ p^e := by
  obtain ⟨e, hgrowth⟩ := r.growth
  refine ⟨e, ?_⟩
  unfold Certified at cert
  unfold SmallTags at tags
  filter_upwards [hgrowth, r.split, r.read (Alt := Bool) (R := H) (C := O) mom z expr,
    cert, tags] with p hsize hsplit hread hcert htags
  intro hp φ
  let red := W.base.comp φ
  obtain ⟨D, hd, hself⟩ := hread φ (rowsMap S red) false (hcert φ)
  obtain ⟨hb,hb'⟩ := htags red
  have hcold := hsplit φ (fun _ : P.Target => P.star) id
  have hhelper := hsplit φ (fun i : ↥A × P.Target => i.1.val.val) Prod.snd
  have haz : P.σ.n * log (Nat.card (r.Q p).V) ≤
      P.σ.n * log (Nat.card (r.Q p).B) + P.σ.n * P.σ.S ^ 5 := by
    linarith only [mul_le_mul_of_nonneg_left (r.aspect p) (Nat.cast_nonneg P.σ.n)]
  let q := Trial.of_tests (m := r.b.minus) (l := r.b.plus)
    (f := r.b.left φ) (g := r.b.right φ v P.star)
    (g' := fun i : Helpers P => r.b.right φ v i.val)
    (D := D) (π := (r.Q p).π)
    (R := routeMap r red P.star)
    (R' := fun i : Helpers P => routeMap r red i.val)
    (W := tagsMap J red P.star)
    (W' := fun i : Helpers P => tagsMap J red i.val)
    (P := fun t => rowsMap S red (P.star,t) false)
    (P' := fun i t => rowsMap S red (i.val,t) false - rowsMap S red (i.val,t) true)
    (a := 1) (b := 1) g x u (P.σ.n * P.σ.S^5) red (old r J S A) (fresh r J S)
    hA (by rw [one_smul]; exact old_map ..) (by rw [one_smul]; exact fresh_map ..)
    (Rank.of_scale P.σ) hc hb hb' hcold hhelper
    (r.b.project_left φ) (r.b.project_right φ v P.star)
    (fun i => r.b.project_right φ v i.val)
    hself (fun e i t => hd e i.val t true) haz
  exact ⟨q, hsize⟩

end Readout

end Consecutive.Price
end
end
end FilePriceTrials
