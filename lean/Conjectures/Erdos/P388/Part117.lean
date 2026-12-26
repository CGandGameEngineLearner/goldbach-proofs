import Conjectures.Erdos.P388.Part102
import Conjectures.Erdos.P388.Part103
import Conjectures.Erdos.P388.Part113
import Conjectures.Erdos.P388.Part114
import Conjectures.Erdos.P388.Part115
import Conjectures.Erdos.P388.Part116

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

-- Runs.GammaModel
section FileGammaModel
section
noncomputable section

namespace Consecutive.Gamma

open NumberField Real Filter Consecutive.Fibre Consecutive.Realize
  Consecutive.IntegerProxy.PrimeTransport Consecutive.Price
open Consecutive.Final.Fixed (Ready Label)

variable {l d W : ℕ} {f : Final.Fixed.Frame l} {s : f.Schedule}
    {p : Params} {A M : ℝ} (r : Ready f p s.ω M)
    {S : Finset ℕ} [primes : ∀ q : S, Fact q.val.Prime]
    {K : Type} [Field K] [NumberField K]
    (fr : Frame (s.tuning r) (f.height M) d W S)
    (G : Groups K S d s.R.s)
    (lifts : ∀ (q : S) (i : Final.Fixed.Index f p),
      Lift p (Final.Fixed.offset i) (G.c q) q.val s.R.s d (f.U*p.k) f.L f.J
        (s.B (f.height M)))
    (t : Final.Fixed.Index f p → Label f p s.ω M → ℤ)

theorem model_conflict (ht : ∀ i, Target p (Final.Fixed.offset i) (t i))
    (hx : G.x = (p.x : ℤ))
    (hS : SimulationSet S s.R.X A (f.height M) (4*p.k) (s.B (f.height M))
      p.x p.D d (f.U*p.k) s.R.s) (hl : l ≤ p.k) (hc : overhead f s.ω s.R.s ≤ d)
    (entries : ∀ᶠ T : ℕ in atTop, ∀ D : r.GroupModel fr G lifts t T ⌊s.ρ*T⌋₊,
      ∃ a b, Readout.Entries T D.W D.S a b) : False := by

  have hp (a : ℕ) (ha : a ∈ S) : f.U*p.k < a := simulation_index_lt hS ⟨a,ha⟩
  have plans := s.plans r fr G lifts t ht hx hp entries
  rw [G.homogeneous_labels] at plans
  have hM : M ≤ f.height M := r.observer
  have hB := s.B_bound (r.regime.m_pos.le.trans hM)
  let c := 2*Fintype.card (Label f p s.ω M)
  have empty := ready_obstruction fr G lifts t r hS hx ht hl hc hM hB s.digits c 3 (c+1)
  obtain ⟨T,h₀,⟨q⟩⟩ := (empty.and plans).exists
  exact h₀.false q

end Consecutive.Gamma
end
end
end FileGammaModel

-- Runs.FibreLift
section FileFibreLift
section
noncomputable section

namespace Consecutive.Fibre.Margins

open Realize Detect Final.Fixed IntegerProbe Real NumberField
open OAI.NumberTheory.Transcendence.PolyAction

variable {K : Type} [Field K] {p : Params} {T J N U j L R : ℕ}
    {P : Prices T J} {ω χ H A B : ℝ} {s d ℓ F : ℕ} {a u : ℤ}
    {I : Bool → Finset (Slot (code p ω P.M L R) →₀ ℕ)}
    {z : Slot (code p ω P.M L R) → ℤ}
    (h : Margins p P N U j ω)
include h

theorem lifted_entry_bound
    (hscale : HelperScale p.k U d s χ A H B) (hχ : 0 ≤ χ) (hH : 0 ≤ H)
    (hw : helperWeight P.D P.R ω p.b p.m ≤ exp (350 * χ))
    (hI : ∀ t, ∀ i ∈ I t,
      Finsupp.weight (slotWeight (code p ω P.M L R) (xWeight p P.M) ω) i ≤ P.budget t)
    (hℓ : d < ℓ) (hℓ' : (ℓ : ℝ) ≤ 2 * A * H)
    (ha : 1 ≤ a ∧ a ≤ d * (ℓ : ℤ) ^ (2 * s)) (hl : p.l ≤ ℓ)
    (hlen : ∀ e, code p ω P.M L R e ≤ F) (hc : labelCost p s R F ≤ d)
    (y : Lift p u a ℓ s d (U * p.k) L R B)
    {β : 𝓞 K} (hβ : Flat.atRoot (fibrePolynomial ℤ d a) β = 0)
    (w : InfinitePlace K) (alt : Bool) (v v' : Fin (registerWidth p P.g j))
    (r : Decode.Row I) (o : Mon (Slot (code p ω P.M L R)) J) :
    w (Binomial.entry K .x p.B₀ (U * p.k) T J p.n p.b p.m
      (digitPoly _ .D) (digitPoly _ .Y)
      ((algebraMap (𝓞 K) K) ∘ y.values z β) alt v v' r o) ≤
      exp (exp (-140 * χ) * (T * H)) := by
  let ψ := w.embedding.comp (algebraMap (𝓞 K) K)
  have hroot : Flat.atRoot (fibrePolynomial ℤ d a) (ψ β) = 0 := by
    rw [← Flat.map_atRoot, hβ, map_zero]
  have hcost := y.translationCost (z := z) hscale.degree_le hl hlen hroot U
  have hcharge : helperCharge p.B₀ U p.k d a ≤ exp (-500 * χ) / 50 * H := by
    rw [y.clearing]
    exact hscale.charge hℓ hℓ' ha.1 ha.2
  have hbudget := helperBudget_le hχ hH (zero_le_one.trans (y.one_le_cost F))
    hw hcharge (hscale.slots hℓ hℓ' hc)
  rw [← y.values_map] at hcost
  exact h.helper_at_infinity w (y.one_le_cost F) (helperCharge_nonneg ..) hcost
    hI hbudget alt v v' r o

end Consecutive.Fibre.Margins
end
end
end FileFibreLift

-- Runs.FibreGroup
section FileFibreGroup
section
noncomputable section

namespace Consecutive.Fibre

open Realize Detect Final.Fixed IntegerProbe Real NumberField IntegerProxy Price Filter
open OAI.NumberTheory.Transcendence.PolyAction

variable {l d T W : ℕ} {f : Frame l} {s : f.Schedule} {p : Params} {M A B : ℝ}
    {S : Finset ℕ} [primes : ∀ q : S, Fact q.val.Prime]
    {K : Type} [Field K] [NumberField K]
    (r : Ready f p s.ω M) (hs : Slack f p s.ω M)
    (hscale : HelperScale p.k f.U d s.R.s s.R.X A (f.height M) B)
    (hS : SimulationSet S s.R.X A (f.height M) (4*p.k) B p.x p.D d (f.U*p.k) s.R.s)
    (hl : l ≤ p.k) (hc : Gamma.overhead f s.ω s.R.s ≤ d)
    (G : Gamma.Groups K S d s.R.s)
    (lifts : ∀ (q : S) (i : Index f p),
      Lift p (offset i) (G.c q) q.val s.R.s d (f.U*p.k) f.L f.J B)
    (t : Index f p → Label f p s.ω M → ℤ)

include r in
theorem height_nonneg : 0 ≤ f.height M := by
  have hM := r.regime.m_pos
  have hC := f.Cpos
  unfold Frame.height
  positivity

include r hs hscale hS hl hc

set_option maxHeartbeats 500000 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem group_helper_bound {V : ℕ} (hT : 6 ≤ T)
    (hV : V = registerWidth p f.g (⌊s.ρ*T⌋₊/2))
    (g : G.Helpers) (w : InfinitePlace K) (i : Index f p)
    (o : Mon (Label f p s.ω M) ⌊s.ρ*T⌋₊) (v v' : Fin V)
    (e : Decode.Row (r.setup.rows T)) (a : Bool) :
    w (Binomial.entry K .x p.B₀ (f.U*p.k) T ⌊s.ρ*T⌋₊ p.n p.b p.m
      (digitPoly _ .D) (digitPoly _ .Y)
      (Readout.coefficient ∘ G.raw lifts t (some g,i)) a v v' e o)
      ≤ exp (exp (-140 * s.R.X) * (T * f.height M)) := by
  subst V
  have hw : helperWeight f.C (f.C + 2) s.ω p.b p.m ≤ exp (350 * s.R.X) := by
    rw [r.power, r.projected]
    exact s.helpers
  have hle : p.l ≤ g.1.val := by
    rw [r.length]
    exact hl.trans ((Nat.le_mul_of_pos_left p.k f.Upos).trans (Gamma.simulation_index_lt hS g.1).le)
  have hℓ := (hS.primes _ g.1.property).2.2.1
  exact (s.margins r hs hT).lifted_entry_bound
    (K := K) (p := p) (L := f.L) (R := f.J) (P := s.prices r T) (ω := s.ω)
    (I := r.setup.rows T) (z := t i) (a := G.c g.1) (u := offset i)
    (β := G.root g) (F := f.digits s.ω)
    hscale s.R.X_pos.le (height_nonneg r) hw (s.rows r T)
    (G.place g.1).degree_lt hℓ (G.place g.1).parameter hle r.digits
    ((Gamma.overhead_eq r s.R.s).trans_le hc) (lifts g.1 i)
    (G.root_eq g) w a v v' e o

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1300000 in
theorem group_entries
    (F : PrimeTransport.Frame (s.tuning r) (f.height M) d W S)
    (ht : ∀ i, Target p (offset i) (t i))
    (hT : 6 ≤ T) (D : r.GroupModel F G lifts t T ⌊s.ρ*T⌋₊) :
    ∃ a b, Readout.Entries T D.W D.S a b := by
  have hV : FixedSetup.tagSize (F.params G (Index f p)) ⌊s.ρ*T⌋₊ =
      registerWidth p f.g (⌊s.ρ*T⌋₊/2) := by
    change Fintype.card (Fin (2 * radius f.g p.k + 1)) * _ = _
    rw [Fintype.card_fin, registerWidth]
  refine ⟨_, _, (s.margins r hs hT).readout (Q := F.params G (Index f p))
    (p := p) (K := K) (P := s.prices r T) (ω := s.ω) (L := f.L) (R := f.J)
    (I := r.setup.rows T) (x := G.raw lifts t) (G := D.W) (S := D.S)
    (z := t) (u := fun i => offset i) hV (s.on_fibre r D) rfl le_rfl
    (height_nonneg r) (fun _ _ => rfl) (fun i => offset_abs i) ht (s.rows r T) ?_⟩
  rintro ⟨g,hg⟩ w i o v v' e a
  change Option G.Helpers at g
  cases g with
  | none => exact (hg rfl).elim
  | some g =>
    exact group_helper_bound r hs hscale hS hl hc G lifts t hT hV g w i o v v' e a

end Consecutive.Fibre
end
end
end FileFibreGroup

-- Runs.FibreEntries
section FileFibreEntries
section
noncomputable section

namespace Consecutive.Fibre

open Realize Detect Final.Fixed Real NumberField IntegerProxy Price Filter

variable {l : ℕ} {f : Frame l} {s : f.Schedule} {p : Params} {A M : ℝ}
    [primes : ∀ q : s.primes A p M, Fact q.val.Prime]
    {K : Type} [Field K] [NumberField K]

theorem entries (o : s.Observation A p M)
    (G : Gamma.Groups K (s.primes A p M) (fibreDegree s.ε p.k) s.R.s)
    (lifts : ∀ (q : s.primes A p M) (i : Index f p),
      Lift p (offset i) (G.c q) q.val s.R.s (fibreDegree s.ε p.k) (f.U*p.k) f.L f.J
        (s.B (f.height M)))
    (t : Index f p → Label f p s.ω M → ℤ)
    (ht : ∀ i, Target p (offset i) (t i)) :
    ∀ᶠ T : ℕ in atTop, ∀ D : o.ready.GroupModel o.frame G lifts t T ⌊s.ρ*T⌋₊,
      ∃ a b, Readout.Entries T D.W D.S a b := by
  filter_upwards [eventually_ge_atTop 6] with T hT
  exact group_entries o.ready o.slack o.helpers o.sim o.length o.overhead G lifts t o.frame ht hT

end Consecutive.Fibre
end
end
end FileFibreEntries

-- Runs.GammaObservation
section FileGammaObservation
section
noncomputable section

namespace Consecutive.Gamma

open NumberField Real Filter Consecutive.Fibre Consecutive.Realize
  Consecutive.IntegerProxy.PrimeTransport Consecutive.Price
open Consecutive.Final.Fixed (Label)

variable {l : ℕ} {f : Final.Fixed.Frame l} {s : f.Schedule} {A M : ℝ}
    {p : Params} [primes : ∀ a : s.primes A p M, Fact a.val.Prime]
    (o : s.Observation A p M)

include o in
theorem observation_lifts :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (G : Groups K (s.primes A p M) (fibreDegree s.ε p.k) s.R.s),
      (∃ u : 𝓞 K, u ^ 2 = -1) ∧ G.x = (p.x : ℤ) ∧ Nonempty G.Helpers ∧
      Fintype.card G.Helpers ≤ (s.primes A p M).card * fibreDegree s.ε p.k ∧
      Nonempty (∀ (a : s.primes A p M) (i : Final.Fixed.Index f p),
        Lift p (Final.Fixed.offset i) (G.c a) a.val s.R.s (fibreDegree s.ε p.k)
          (f.U*p.k) f.L f.J (s.B (f.height M))) :=
  ready_lifts o.ready o.sim o.cleared

variable {K : Type} [Field K] [NumberField K]
    (G : Groups K (s.primes A p M) (fibreDegree s.ε p.k) s.R.s)
    (lifts : ∀ (a : s.primes A p M) (i : Final.Fixed.Index f p),
      Lift p (Final.Fixed.offset i) (G.c a) a.val s.R.s (fibreDegree s.ε p.k)
        (f.U*p.k) f.L f.J (s.B (f.height M)))
    (t : Final.Fixed.Index f p → Label f p s.ω M → ℤ)

theorem observation_conflict (hx : G.x = (p.x : ℤ))
    (ht : ∀ i, Target p (Final.Fixed.offset i) (t i))
    (entries : ∀ᶠ T : ℕ in atTop, ∀ D : o.ready.GroupModel o.frame G lifts t T ⌊s.ρ*T⌋₊,
      ∃ a b, Readout.Entries T D.W D.S a b) : False :=
  model_conflict o.ready o.frame G lifts t ht hx o.sim o.length o.overhead entries

end Consecutive.Gamma
end
end
end FileGammaObservation

-- Runs.GammaFinal
section FileGammaFinal
section
noncomputable section

namespace Consecutive.Gamma

open Filter NumberField Consecutive.Fibre Consecutive.Realize

variable {l : ℕ} {f : Final.Fixed.Frame l} {s : f.Schedule} {A M : ℝ} {p : Params}

theorem no_observation (o : s.Observation A p M) : False := by
  let : ∀ a : s.primes A p M, Fact a.val.Prime := simulation_primes o.sim
  obtain ⟨K, fld, nf, G, _, hx, _, _, ⟨lifts⟩⟩ := observation_lifts o
  obtain ⟨t,ht⟩ := o.ready.target
  exact observation_conflict o G lifts t hx ht
    (Fibre.entries o G lifts t ht)

theorem no_source {b₀ : ℕ} {x k y : ℕ → ℕ}
    (h : Final.Fixed.Source b₀ l x k y) : False := by
  have hl : 0 < l := lt_trans (by decide) h.length
  obtain ⟨f⟩ := Final.Fixed.frame_exists hl
  obtain ⟨s⟩ := f.schedule_exists hl
  obtain ⟨_, _, ho⟩ := s.simulation h
  obtain ⟨_,o⟩ := ho.exists
  exact no_observation o

theorem fixed_exclusion {b₀ : ℕ} (hb : 0 < b₀) : Final.FixedExclusion b₀ :=
  Final.Fixed.fixedExclusion_of_source hb fun _ _ _ _ h => no_source h

end Consecutive.Gamma
end
end
end FileGammaFinal
