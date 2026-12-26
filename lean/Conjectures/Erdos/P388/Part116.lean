import Conjectures.Erdos.P388.Part102
import Conjectures.Erdos.P388.Part103
import Conjectures.Erdos.P388.Part114
import Conjectures.Erdos.P388.Part115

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

-- Runs.CRTFixedGroups
section FileCRTFixedGroups
section
noncomputable section

namespace Consecutive.Final.Fixed.Frame.Schedule

open NumberField Realize Detect IntegerProxy Price Real Filter

variable {l d W : ℕ} {f : Frame l} (s : f.Schedule) {p : Params} {M B : ℝ}
    (r : Ready f p s.ω M)
    {S : Finset ℕ} [primes : ∀ q : S, Fact q.val.Prime]
    {K : Type} [Field K] [NumberField K]
    (F : PrimeTransport.Frame (s.tuning r) (f.height M) d W S)
    (G : Gamma.Groups K S d (s.tuning r).s)
    (lifts : ∀ (q : S) (i : Index f p),
      Lift p (offset i) (G.c q) q.val (s.tuning r).s d (f.U*p.k) f.L f.J B)
    (t : Index f p → Label f p s.ω M → ℤ)

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1300000 in
theorem plans (ht : ∀ i, Target p (offset i) (t i))
    (hx : G.x = (p.x : ℤ)) (hp : ∀ ℓ ∈ S, f.U*p.k < ℓ)
    (entries : ∀ᶠ T : ℕ in atTop, ∀ D : r.GroupModel F G lifts t T ⌊s.ρ*T⌋₊,
      ∃ a d, Readout.Entries T D.W D.S a d) :
    ∀ᶠ T : ℕ in atTop, Nonempty (Readout.Plan (F.params G (Index f p)) T
      (G.labels (Gamma.Groups.target t) (G.inputs lifts t)) G.tests S
      (2*Fintype.card (Label f p s.ω M)) 3 (2*Fintype.card (Label f p s.ω M)+1)) := by
  have hi := G.raw_injective lifts t r.regime.adm r.offset_bound ht (offset_inj _)
  have hr := s.layouts r (Q := F.params G (Index f p)) (x := G.raw lifts t)
    (z := G.labels (Gamma.Groups.target t) (G.inputs lifts t)) (E := G.tests)
    (S := S) rfl rfl hi
  have hρ : ∀ᶠ T : ℕ in atTop, 1 ≤ s.ρ*T :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/s.ρ))).mono
      fun _ h => (div_le_iff₀' s.aperture).mp h
  filter_upwards [hr,hρ,entries,eventually_gt_atTop 0,eventually_ge_atTop (f.dim s.ω)]
    with T hw hT he ht' hdim
  let D := r.groupModel F G lifts t s.aperture s.small hT
  have hL := r.group_tags F G s.aperture s.small hT
  have hc := r.group_certified F G lifts t s.aperture s.small hT ht s.depth
    s.degree s.radius hdim D
  have hm := s.layout_matches r (Q := F.params G (Index f p)) (x := G.raw lifts t)
    (E := G.tests) D s.radius ht' hL hp (G.raw_tests F lifts t hx ht T)
  exact hw hT hL D hc hm (he D)

end Consecutive.Final.Fixed.Frame.Schedule
end
end
end FileCRTFixedGroups

-- Runs.DecodeSimulation
section FileDecodeSimulation
section
noncomputable section
namespace Consecutive.Final.Fixed.Frame.Schedule

open Real Filter Ratio Realize Detect Fibre IntegerProxy

variable {l : ℕ} {f : Frame l} (s : f.Schedule)

def primes (A : ℝ) (p : Params) (M : ℝ) :=
  simPrimes ⌊A*f.height M⌋₊ (excluded p.D p.x (fibreDegree s.ε p.k))

structure Observation (A : ℝ) (p : Params) (M : ℝ) : Prop where
  ready : Ready f p s.ω M
  slack : Slack f p s.ω M
  frame : PrimeTransport.Frame (s.tuning ready) (f.height M) (fibreDegree s.ε p.k)
    ⌈2*A*f.height M⌉₊ (s.primes A p M)
  sim : SimulationSet (s.primes A p M) s.R.X A (f.height M) (4*p.k) (s.B (f.height M))
    p.x p.D (fibreDegree s.ε p.k) (f.U*p.k) s.R.s
  helpers : HelperScale p.k f.U (fibreDegree s.ε p.k) s.R.s s.R.X A (f.height M) (s.B (f.height M))
  length : l ≤ p.k
  overhead : Gamma.overhead f s.ω s.R.s ≤ fibreDegree s.ε p.k
  cleared : p.B₀ = Fibre.clearing (fibreDegree s.ε p.k) (f.U*p.k)

variable {b₀ : ℕ} {x k y : ℕ → ℕ}

theorem simulation (h : Source b₀ l x k y) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ i in atTop,
      s.Observation A (f.inst s.ω s.ε b₀ (x i) (k i) (y i)) (mass (x i) (k i)) := by
  obtain ⟨A,hA,hf⟩ := s.R.choose_simulation 4 f.Upos s.exponent s.half s.τ_pos
  refine ⟨A,hA,?_⟩
  filter_upwards [h.eventually_ready f s.precision s.exponent s.half s.allowance,
    h.eventually_slack f s.precision s.ε,h.grows.eventually hf,
    h.grows.eventually (eventually_helperScale hA f.Upos s.R.s s.exponent s.half s.τ_pos
      s.τ_bound),h.mass_tendsto.eventually (eventually_ge_atTop (2*A)),
    h.grows.eventually (Gamma.eventually_overhead f s.ω s.R.s
      (by linarith only [s.half] : s.ε < 1))] with i r hs hsim hhelp hA' hc
  let p := f.inst s.ω s.ε b₀ (x i) (k i) (y i)
  obtain ⟨ht,he⟩ := hsim p.x p.D (f.height (mass (x i) (k i))) r.regime.xge p.D_pos
    r.D_le r.log_magnitude
  exact ⟨r,hs,he.restrict (s.embedding r),ht,
    hhelp _ (hA'.trans r.observer) (r.log_mass.trans r.observer),hc.1,hc.2,rfl⟩

end Consecutive.Final.Fixed.Frame.Schedule
end
end
end FileDecodeSimulation
