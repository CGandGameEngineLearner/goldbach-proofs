import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Arith.Scl
import Conjectures.Erdos.P388.Part089
import Conjectures.Erdos.P388.Part098
import Conjectures.Erdos.P388.Part112
import Conjectures.Erdos.P388.Part113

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

-- Runs.GammaLifts
section FileGammaLifts
section
noncomputable section

namespace Consecutive.Gamma

open Polynomial NumberField Real Filter Consecutive.Flat Consecutive.Fibre
  Consecutive.Realize Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport

variable {S : Finset ℕ} [primes : ∀ p : S, Fact p.val.Prime]
    {d s N L J : ℕ} {χ A H V B : ℝ} {par : Params}
    {ι : Type} {len : Entry L J → ℕ} {δ : ι → ℤ}

theorem simulation_lifts (J : ℕ)
    (hS : SimulationSet S χ A H V B par.x par.D d N s)
    (hp : Admissible par) (hu : ∀ i, |δ i| ≤ (par.k : ℤ))
    (hc : par.B₀ = clearing d N) (hk : 4 * par.k + 1 ≤ N)
    (hn : par.n ≤ N) (hL : L * par.Bx ≤ N) (hv : 3 * (par.k : ℝ) + 1 ≤ V) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (G : Groups K S d s),
      (∃ u : 𝓞 K, u ^ 2 = -1) ∧ G.x = (par.x : ℤ) ∧
      Nonempty G.Helpers ∧ Fintype.card G.Helpers ≤ S.card * d ∧
      Nonempty (∀ (p : S) (i : ι), Lift par (δ i) (G.c p) p.val s d N L J B) := by
  obtain ⟨K, fld, nf, G, huK, hx, localData, ne, card⟩ := simulation_groups hS
  refine ⟨K, fld, nf, G, huK, hx, ne, card, ⟨fun p i => Classical.choice ?_⟩⟩
  exact exists_lift (localData p) hx hp (hu i) (hS.primes p.val p.property).2.2.2.1
    hc hk hn hL hv

namespace Groups

variable {K : Type} [Field K] (G : Groups K S d s)
    (lifts : ∀ (p : S) (i : ι), Lift par (δ i) (G.c p) p.val s d N L J B)
    (T : ι → Slot len → ℤ)

def polynomials (p : S) (i : ι) : Slot len → ℤ[X] := (lifts p i).label (T i)

theorem polynomials_degree (p : S) (i : ι) (a : Slot len) :
    (G.polynomials lifts T p i a).natDegree ≤ d := (lifts p i).degree_le a

theorem polynomials_congr (hx : G.x = (par.x : ℤ)) (ht : ∀ i, Target par (δ i) (T i))
    (p : S) (i : ι) (a : Slot len) :
    (p.val : ℤ) ^ (2*s) ∣ (G.polynomials lifts T p i a).eval G.x - T i a := by
  rw [hx]
  exact (lifts p i).divisible (ht i) a

variable [NumberField K]

theorem labels_factored (j : G.Helpers) (i : ι) (a : Slot len) :
    G.labels T (G.polynomials lifts T) (some j,i) a =
      G.scale j * atRoot (G.polynomials lifts T j.1 i a) (G.root j) := rfl

theorem polynomials_encoded (hn : ∀ e, 0 < len e) (j : G.Helpers) (i : ι) :
    Encoded par.k par.l par.b par.n par.m par.B₀ par.Bx par.Bθ
      (fun a => atRoot (G.polynomials lifts T j.1 i a) (G.root j)) :=
  (lifts j.1 i).label_encoded hn (G.root_eq j)

end Groups

end Consecutive.Gamma
end
end
end FileGammaLifts

-- Runs.GammaLabels
section FileGammaLabels
section
noncomputable section

namespace Consecutive.Gamma.Groups

open Polynomial NumberField Real Filter Consecutive.Flat Consecutive.Fibre
  Consecutive.Realize Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport

variable {S : Finset ℕ} [primes : ∀ p : S, Fact p.val.Prime]
    {d s N L J : ℕ} {B : ℝ} {par : Params}
    {ι : Type} {len : Entry L J → ℕ} {δ : ι → ℤ}
    {K : Type} [Field K] (G : Groups K S d s)
    (lifts : ∀ (p : S) (i : ι), Lift par (δ i) (G.c p) p.val s d N L J B)
    (T : ι → Slot len → ℤ)

def target (i : ι) : Option (Slot len) → ℤ := Detect.homogeneous 1 (T i)

def inputs (p : S) (i : ι) : Option (Slot len) → ℤ[X] :=
  Detect.homogeneous 1 (G.polynomials lifts T p i)

theorem inputs_degree (p : S) (i : ι) (a : Option (Slot len)) :
    (G.inputs lifts T p i a).natDegree ≤ d := by
  cases a with
  | none => simp [inputs, Detect.homogeneous]
  | some a => simpa [inputs, Detect.homogeneous] using G.polynomials_degree lifts T p i a

theorem inputs_congr (hx : G.x = (par.x : ℤ)) (ht : ∀ i, Target par (δ i) (T i))
    (p : S) (i : ι) (a : Option (Slot len)) :
    (p.val : ℤ) ^ (2*s) ∣ (G.inputs lifts T p i a).eval G.x - target T i a := by
  cases a with
  | none => simp [inputs, target, Detect.homogeneous]
  | some a =>
    simpa [inputs, target, Detect.homogeneous] using G.polynomials_congr lifts T hx ht p i a

variable [NumberField K]

def raw : Option G.Helpers × ι → Slot len → 𝓞 K
  | (none,i) => Int.castRingHom (𝓞 K) ∘ T i
  | (some j,i) => (lifts j.1 i).values (T i) (G.root j)

def factor : Option G.Helpers × ι → 𝓞 K
  | (none,_) => 1
  | (some j,_) => G.scale j

theorem factor_ne (i : Option G.Helpers × ι) : G.factor i ≠ 0 := by
  rcases i with ⟨_|j,i⟩
  · exact one_ne_zero
  · exact G.scale_ne j

theorem raw_realized (hp : Admissible par) (hu : ∀ i, |δ i| ≤ (par.k : ℤ))
    (ht : ∀ i, Target par (δ i) (T i)) (hn : ∀ e, 0 < len e)
    (i : Option G.Helpers × ι) : Realized par (G.raw lifts T i) (G.factor i) := by
  rcases i with ⟨_|j,i⟩
  · exact (ht i).realized hp (hu i) _
  · exact (lifts j.1 i).realized (G.place j.1) hn (G.root_eq j)

theorem raw_integral (hp : Admissible par) (hu : ∀ i, |δ i| ≤ (par.k : ℤ))
    (ht : ∀ i, Target par (δ i) (T i)) (hn : ∀ e, 0 < len e) :
    Detect.IntegralLabels par (G.raw lifts T) :=
  ⟨fun i => (G.raw_realized lifts T hp hu ht hn i).unit,
   fun i => (G.raw_realized lifts T hp hu ht hn i).eqs⟩

theorem raw_point (i : Option G.Helpers × ι) :
    Detect.BinomialPoint par.B₀ N (G.raw lifts T i .x) := by
  rcases i with ⟨_|j,i⟩
  · exact Or.inl ⟨T i .x, rfl⟩
  · exact (lifts j.1 i).binomialPoint (G.root_eq j)

theorem homogeneous_labels :
    G.labels (target T) (G.inputs lifts T) =
      fun i => Detect.homogeneous (G.factor i) (G.raw lifts T i) := by
  funext i a
  rcases i with ⟨_|j,i⟩
  · cases a <;> simp [labels, target, Detect.homogeneous, factor, raw]
  · cases a <;>
      simp [labels, inputs, Detect.homogeneous, factor, raw, scale,
        coordinate, atRoot, polynomials, Lift.values]

end Consecutive.Gamma.Groups
end
end
end FileGammaLabels

-- Runs.GammaLiftBounds
section FileGammaLiftBounds
section
noncomputable section

namespace Consecutive.Gamma.Groups

open Polynomial NumberField Real Filter Consecutive.Flat Consecutive.Fibre
  Consecutive.Realize Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport

variable {S : Finset ℕ} [primes : ∀ p : S, Fact p.val.Prime]
    {d s N L J W D : ℕ} {B : ℝ} {par : Params}
    {ι : Type} {len : Entry L J → ℕ} {δ : ι → ℤ}
    {K : Type} [Field K] (G : Groups K S d s)
    (lifts : ∀ (p : S) (i : ι), Lift par (δ i) (G.c p) p.val s d N L J B)
    (T : ι → Slot len → ℤ)

theorem inputs_mass {P : ProbeParameters} (w : Network.Window P d W)
    (hi : ∀ p : S, p.val ≤ W)
    (hk : ∀ p : S, par.k < p.val) (hl : ∀ p : S, par.l ≤ p.val)
    (hlen : ∀ e, len e ≤ D) (hc : labelCost par s J D ≤ d)
    (hB : B ≤ span P 392) (p : S) (i : ι) (a : Option (Slot len)) :
    (mass (G.inputs lifts T p i a) : ℝ) ≤ exp (span P 391) := by
  cases a with
  | none => simpa [inputs, Detect.homogeneous] using Real.one_le_exp (span_pos P 391).le
  | some a =>
    simp only [inputs, Detect.homogeneous, one_mul, polynomials]
    apply Network.mass_bound
    apply ((lifts p i).label_log (hk p) (hl p) hlen a).trans
    have hlog : log (p.val : ℝ) ≤ log (W : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (primes p).out.pos) (Nat.cast_le.mpr (hi p))
    have hcost := (mul_le_mul (Nat.cast_le.mpr hc) hlog
      (Real.log_natCast_nonneg p.val) (Nat.cast_nonneg _)).trans w.budget
    exact (add_le_add hB hcost).trans (by scl unfold [span] only [scale_bounds P])

theorem target_small {P : ProbeParameters}
    (hT : ∀ i a, |(T i a : ℝ)| ≤ exp (2 * P.H / P.K))
    (i : ι) (a : Option (Slot len)) :
    |(target T i a : ℝ)| ≤ exp (2 * P.H / P.K) := by
  cases a with
  | none =>
    have hH := (exp_pos _).trans_le P.H_lo
    have hK := (exp_pos _).trans_le P.K_lo
    simpa [target, Detect.homogeneous] using
      Real.one_le_exp (show 0 ≤ 2 * P.H / P.K by positivity)
  | some a => simpa [target, Detect.homogeneous] using hT i a

variable [NumberField K] (P : ProbeParameters) {u : P.Target → ℤ}
    (H : ∀ (p : S) (i : P.Target), Lift par (u i) (G.c p) p.val s d N L J B)
    (t : P.Target → Slot len → ℤ)

theorem lift_coordinates (hs : P.s = s)
    (lo : ∀ p : S, exp (4 * P.X) * d ≤ p.val) (hi : ∀ p : S, p.val ≤ W)
    (w : Network.Window P d W) (hx : G.x = (par.x : ℤ))
    (ht : ∀ i, Target par (u i) (t i))
    (hk : ∀ p : S, par.k < p.val) (hl : ∀ p : S, par.l ≤ p.val)
    (hlen : ∀ e, len e ≤ D) (hc : labelCost par s J D ≤ d)
    (hB : B ≤ span P 392) (room : Room P (Option (Slot len)))
    (hT : ∀ i a, |(t i a : ℝ)| ≤ exp (2 * P.H / P.K)) :
    Coordinates (G.params P hs lo hi w) d W (target t)
      (fun i => Detect.homogeneous (G.factor i) (G.raw H t i)) G.tests := by
  rw [← G.homogeneous_labels H t]
  exact G.coordinates P hs lo hi w (target t) (G.inputs H t) room
    (target_small t hT) (G.inputs_degree H t)
    (G.inputs_mass H t w hi hk hl hlen hc hB) (G.inputs_congr H t hx ht)

end Consecutive.Gamma.Groups
end
end
end FileGammaLiftBounds

-- Runs.TransportAlgebraicObstruction
section FileTransportAlgebraicObstruction
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open Filter NumberField Real Polynomial
open Consecutive.Price.Readout
open Consecutive.Flat OAI.NumberTheory.Transcendence.Arith

variable {Axis Λ K : Type} [Fintype Axis] [Fintype Λ] [Nonempty Λ] [DecidableEq Λ]
    [Field K] [NumberField K] {S : Finset ℕ} [primes : ∀ p : S, Fact p.val.Prime]
    {R : Tuning Axis} {d W : ℕ} {H : ℝ}

structure Frame (R : Tuning Axis) (H : ℝ) (d W : ℕ) (S : Finset ℕ) : Prop where
  ready : R.Ready H
  pos : 0 < d
  order : exp (4*R.X) * d ≤ W
  fee : d * log W ≤ exp (-399*R.X)*H
  lo (p : S) : exp (4 * R.X) * d ≤ p.val
  hi (p : S) : p.val ≤ W
  ne : S.Nonempty
  weight : Heavy R.X H S

namespace Frame

variable (f : Frame R H d W S)

omit primes in
theorem window (Λ : Type) : Gamma.Network.Window (R.base Λ f.ready) d W :=
  ⟨f.pos, f.order, f.fee⟩

abbrev params (G : Gamma.Groups K S d R.s) (Λ : Type) : ProbeParameters :=
  G.params (R.base Λ f.ready) rfl f.lo f.hi (f.window Λ)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1200000 in
theorem obstruction_data (G : Gamma.Groups K S d R.s)
    {x : Λ → Axis → ℤ} {y : Option G.Helpers × Λ → Axis → 𝓞 K}
    (h : Coordinates (f.params G Λ) d W x y G.tests) (i j k : ℕ) :
    ∀ᶠ T : ℕ in atTop, IsEmpty
      (Plan (f.params G Λ) T y G.tests S i j k) := by
  obtain ⟨p, hp⟩ := f.ne
  let l : S := ⟨p,hp⟩
  obtain ⟨a⟩ : Nonempty (PPlace K l.val) := inferInstance
  obtain ⟨ρ, hρ⟩ := (G.place l).cover (G.split l) a
  let w : G.Helpers := ⟨l, ⟨ρ.hom,hρ⟩⟩
  let A := R.signs (f.params G Λ) rfl
  letI : Finite (f.params G Λ).I := by
    change Finite (Option G.Helpers)
    infer_instance
  exact eventual_obstruction A _ _ ⟨some w, Option.some_ne_none _⟩
    (h.readers A) (fun p h => (primes ⟨p,h⟩).out)
    (Heavy.mass (P := f.params G Λ) f.weight) i j k

theorem algebraic_obstruction (G : Gamma.Groups K S d R.s)
    (x : Λ → Axis → ℤ) (U : S → Λ → Axis → Polynomial ℤ)
    (hx : ∀ l a, |(x l a : ℝ)| ≤ exp (2 * H / R.K))
    (hd : ∀ p l a, (U p l a).natDegree ≤ d)
    (hm : ∀ p l a, (mass (U p l a) : ℝ) ≤ exp (exp (-391*R.X)*H))
    (hr : ∀ p l a, (p.val : ℤ)^(2*R.s) ∣ (U p l a).eval G.x - x l a)
    (i j k : ℕ) :
    ∀ᶠ T : ℕ in atTop, IsEmpty
      (Plan (f.params G Λ) T (G.labels x U) G.tests S i j k) :=
  f.obstruction_data G (G.coordinates (R.base Λ f.ready) rfl f.lo f.hi (f.window Λ)
    x U (R.base_room Λ f.ready) hx hd hm hr) i j k

end Frame
end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportAlgebraicObstruction

-- Runs.TransportFrame
section FileTransportFrame
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open Filter NumberField Real Polynomial
open Consecutive.Fibre

variable {Axis : Type} [Fintype Axis]
    {R : Tuning Axis} {ε δ A c : ℝ} {U : ℕ}

namespace Tuning

theorem frame_of_simulation (R : Tuning Axis)
    (hε : 0 < ε) (hε' : ε < 1) (hA : 0 < A) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ (H : ℝ), c * k * log k ≤ H →
      ∀ {S : Finset ℕ} {V B : ℝ} {x D N : ℕ},
      SimulationSet S R.X A H V B x D (fibreDegree ε k) N R.s →
      Frame R H (fibreDegree ε k) ⌈2*A*H⌉₊ S := by
  obtain ⟨M, hm⟩ := eventually_atTop.1 R.ready
  have large : ∀ᶠ k : ℕ in atTop, M ≤ c * k * log k := by scl only [hc]
  filter_upwards [large, Gamma.simulation_window R.X hε hε' hA hc]
    with k hk hwin
  intro H hH S V B x D N hs
  have ready : R.Ready H := hm H (hk.trans hH)
  have hpos : 0 < H := (exp_pos _).trans_le ready.large
  obtain ⟨w, h₁, h₂⟩ := hwin (R.base Unit ready) rfl hH hs
  exact ⟨ready, w.positive, w.large, w.budget, h₁, h₂, hs.nonempty,
    Heavy.of_lower hA hpos (fun _ hp => (hs.primes _ hp).2.1) hs.weight⟩

theorem choose_simulation (R : Tuning Axis) (C : ℝ)
    (hU : 0 < U) (hε : 0 < ε) (hε' : ε < 1 / 2) (hδ : 0 < δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ k : ℕ in atTop, ∀ (x D : ℕ) (H : ℝ),
      k ≤ x → 0 < D → D ≤ (x + k) ^ k → k * log x ≤ H →
      let d := fibreDegree ε k
      let S := simPrimes ⌊A * H⌋₊ (excluded D x d)
      SimulationSet S R.X A H (C*k) ((U * ε + δ) * H) x D d (U * k) R.s ∧
      Frame R H d ⌈2*A*H⌉₊ S := by
  have hs : 0 < R.s := lt_of_lt_of_le (by norm_num) R.s_lo
  obtain ⟨A, hA, hsim⟩ := simulation_sets R.X C hU hs hε hε' hδ
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hsim,
    R.frame_of_simulation hε (by linarith : ε < 1) (zero_lt_one.trans_le hA) zero_lt_one]
    with k hk hu hf
  intro x D H hx hD hD' hH d S
  have localSet := hu x D H hx hD hD' hH
  refine ⟨localSet, hf H ?_ localSet⟩
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_left (log_le_log (by positivity) (Nat.cast_le.mpr hx))
    (Nat.cast_nonneg k)).trans hH

end Tuning
end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportFrame

-- Runs.TransportFrameRestrict
section FileTransportFrameRestrict
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

variable {Axis Sub : Type} [Fintype Axis] [Fintype Sub] {R : Tuning Axis}
  {H : ℝ} {d W : ℕ} {S : Finset ℕ}

theorem Frame.restrict (f : Frame R H d W S) (e : Sub ↪ Axis) :
    Frame (R.restrict e) H d W S :=
  ⟨f.ready.restrict e, f.pos, f.order, f.fee, f.lo, f.hi, f.ne, f.weight⟩

end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportFrameRestrict
