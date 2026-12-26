import Conjectures.Erdos.P388.Part099
import Conjectures.Erdos.P388.Part100
import Conjectures.Erdos.P388.Part114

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

-- Runs.DetectGroups
section FileDetectGroups
section
noncomputable section

namespace Consecutive.Final.Fixed.Ready

open NumberField Realize Detect IntegerProxy
open OAI.NumberTheory.Transcendence.PolyAction
open Consecutive.Price.Readout

variable {l d W T : ℕ} {f : Frame l} {P : Params} {ω M B H ρ : ℝ}
  {S : Finset ℕ} [primes : ∀ p : S, Fact p.val.Prime]
  {K : Type} [Field K] [NumberField K]
  {A : PrimeTransport.Tuning (Option (Label f P ω M))}
  (r : Ready f P ω M)
  (F : PrimeTransport.Frame A H d W S)
  (G : Gamma.Groups K S d A.s)
  (lifts : ∀ (p : S) (i : Index f P),
    Lift P (offset i) (G.c p) p.val A.s d (f.U*P.k) f.L f.J B)
  (t : Index f P → Label f P ω M → ℤ)

abbrev GroupModel (T J₀ : ℕ) :=
  r.setup.Matrices (F.params G (Index f P)) (f.U*P.k) T J₀ (G.raw lifts t)

include r in
theorem group_plan (hρ : 0 < ρ) (hr : ρ ≤ rhoLimit f.C f.g) :
    Decode.Plan (fixedΓ P (xWeight P M) (yWeight P M) (gain P M)) f.g
      (fixedC P f.A f.C₀ f.W₀ f.N f.R) 3 ρ := by
  apply r.setup.plan hρ
  rwa [r.cap_eq]

theorem group_cutoff (r : Ready f P ω M) :
    fixedC P f.A f.C₀ f.W₀ f.N f.R + 2 < ↑(f.U*P.k : ℕ)*xWeight P M := by
  rw [← r.cutoff_eq]
  exact r.setup.cutoff_degree

theorem group_leading (r : Ready f P ω M) : P.n ≤ f.U*P.k := by
  rw [← r.cutoff_eq]
  exact r.setup.cutoff_n

include r in
theorem group_tags (hρ : 0 < ρ) (hr : ρ ≤ rhoLimit f.C f.g) (hT : 1 ≤ ρ*T) :
    FixedSetup.tagSize (F.params G (Index f P)) ⌊ρ*T⌋₊ ≤ (f.U*P.k)*T := by
  rw [← r.cutoff_eq]
  exact r.setup.cutoff_tags r.offset_bound (offset_inj _) hρ (by rwa [r.cap_eq]) hT rfl

def groupModel (hρ : 0 < ρ) (hr : ρ ≤ rhoLimit f.C f.g) (hT : 1 ≤ ρ*T) :
    r.GroupModel F G lifts t T ⌊ρ*T⌋₊ := by
  have ht : 0 < T := by
    by_contra! ht
    rw [Nat.eq_zero_of_le_zero ht,Nat.cast_zero,mul_zero] at hT
    exact one_pos.not_ge hT
  exact r.setup.model (r.group_plan hρ hr) ht r.group_cutoff r.group_leading
    (r.group_tags F G hρ hr hT) (G.raw_point lifts t)

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1300000 in
theorem group_certified
    (hρ : 0 < ρ) (hr : ρ ≤ rhoLimit f.C f.g) (hT : 1 ≤ ρ*T)
    (ht : ∀ i, Target P (offset i) (t i))
    (hs : A.s = f.m + 1)
    (hdeg : ((f.m:ℝ)+3)*(f.C+3)+1 ≤ A.σ.Cstar)
    (hrad : A.σ.rho ≤ ρ/2)
    (hdim : f.dim ω ≤ T)
    (D : r.GroupModel F G lifts t T ⌊ρ*T⌋₊) :
    Certified T D.S (G.labels (Gamma.Groups.target t) (G.inputs lifts t)) := by
  rw [G.homogeneous_labels]
  letI : Finite (F.params G (Index f P)).I := by
    change Finite (Option G.Helpers)
    infer_instance
  exact r.setup.model_certified (Q:=F.params G (Index f P)) (x:=G.raw lifts t)
    (μ:=G.factor) hs (by rw [r.cap_eq]; exact hdeg) hrad
    ht r.offset_bound (offset_inj _) (fun _ => rfl)
    (G.raw_integral lifts t r.regime.adm r.offset_bound ht len_pos)
    (r.group_plan hρ hr) (r.setup.separator r.offset_bound (offset_inj _))
    hT (r.dim.trans hdim) rfl r.group_cutoff r.group_leading G.factor_ne (fun _ => rfl) D

end Consecutive.Final.Fixed.Ready
end
end
end FileDetectGroups

-- Runs.GammaFrame
section FileGammaFrame
section
noncomputable section

namespace Consecutive.Gamma

open Polynomial NumberField Real Filter Consecutive.Flat Consecutive.Fibre
  Consecutive.Realize Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
  Consecutive.Price.Readout

theorem room (P : ProbeParameters) {Axis : Type} [Fintype Axis]
    (h : Fintype.card Axis ≤ P.σ.n) : Room P Axis := by
  have hc : (Fintype.card Axis : ℝ) ≤ P.σ.n := by exact_mod_cast h
  have hx := hc.trans (n_le P)
  have h1 : P.X ≤ P.H / P.K := by
    rw [le_div_iff₀ ((exp_pos _).trans_le P.K_lo)]
    scl only [scale_bounds P, K_le P]
  have h2 : P.X ≤ span P 391 := by scl unfold [span] only [scale_bounds P]
  have exp_bound (x : ℝ) : x ≤ exp x :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)
  exact ⟨(hx.trans h1).trans (exp_bound _), (hx.trans h2).trans (exp_bound _)⟩

variable {S : Finset ℕ} [primes : ∀ p : S, Fact p.val.Prime]
    {d N L J W D : ℕ} {A H V B : ℝ} {par : Params}
    {ι : Type} {len : Entry L J → ℕ} {δ : ι → ℤ}
    {R : Tuning (Option (Slot len))} (f : Frame R H d W S)
    {K : Type} [Field K] [NumberField K] (G : Groups K S d R.s)
    (lifts : ∀ (p : S) (i : ι), Lift par (δ i) (G.c p) p.val R.s d N L J B)
    (T : ι → Slot len → ℤ)

theorem simulation_index_lt {χ : ℝ} {s x a : ℕ}
    (h : SimulationSet S χ A H V B x a d N s) (p : S) : N < p.val := by
  obtain ⟨_,_,_,_,hl⟩ := h.local_data p.val p.property
  exact hl.index_lt

namespace Groups

theorem frame_coordinates
    (hS : SimulationSet S R.X A H V B par.x par.D d N R.s)
    (hx : G.x = (par.x : ℤ)) (ht : ∀ i, Target par (δ i) (T i))
    (hk : par.k ≤ N) (hl : par.l ≤ N) (hlen : ∀ e, len e ≤ D)
    (hc : labelCost par R.s J D ≤ d) (hB : B ≤ exp (-392*R.X) * H)
    (hT : ∀ i a, |(T i a : ℝ)| ≤ exp (2 * H / R.K)) :
    Coordinates (f.params G ι) d W (target T)
      (fun i => Detect.homogeneous (G.factor i) (G.raw lifts T i)) G.tests :=
  G.lift_coordinates (R.base ι f.ready) lifts T rfl f.lo f.hi (f.window ι) hx ht
    (fun p => hk.trans_lt (simulation_index_lt hS p))
    (fun p => hl.trans (simulation_index_lt hS p).le) hlen hc hB
    (R.base_room ι f.ready) hT

theorem obstruction [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (hS : SimulationSet S R.X A H V B par.x par.D d N R.s)
    (hx : G.x = (par.x : ℤ)) (ht : ∀ i, Target par (δ i) (T i))
    (hk : par.k ≤ N) (hl : par.l ≤ N) (hlen : ∀ e, len e ≤ D)
    (hc : labelCost par R.s J D ≤ d) (hB : B ≤ exp (-392*R.X) * H)
    (hT : ∀ i a, |(T i a : ℝ)| ≤ exp (2 * H / R.K)) (i j k : ℕ) :
    ∀ᶠ n : ℕ in atTop, IsEmpty
      (Plan (f.params G ι) n (fun i => Detect.homogeneous (G.factor i) (G.raw lifts T i))
        G.tests S i j k) :=
  f.obstruction_data G (G.frame_coordinates f lifts T hS hx ht hk hl hlen hc hB hT) i j k

end Groups

end Consecutive.Gamma
end
end
end FileGammaFrame

-- Runs.GammaReady
section FileGammaReady
section
noncomputable section

namespace Consecutive.Gamma

open NumberField Real Filter Consecutive.Fibre Consecutive.Realize
  Consecutive.IntegerProxy.PrimeTransport Consecutive.Price.Readout
open Consecutive.Final.Fixed (Ready Label)

variable {l d W s : ℕ} {f : Final.Fixed.Frame l} {par : Params}
    {ω M H ε : ℝ} {S : Finset ℕ} [primes : ∀ p : S, Fact p.val.Prime]
    {A B χ : ℝ}

def overhead (f : Final.Fixed.Frame l) (ω : ℝ) (s : ℕ) : ℕ :=
  2*s*(2*l+1+(f.b+f.J*⌊f.g/ω⌋₊+f.z+2)+2*f.digits ω+2)

theorem overhead_eq (r : Ready f par ω M) (s : ℕ) :
    labelCost par s f.J (f.digits ω) = overhead f ω s := by
  unfold labelCost stringCost entryCost overhead
  rw [r.length, r.power, r.projected, r.regime.twidth]

theorem eventually_overhead (f : Final.Fixed.Frame l) (ω : ℝ) (s : ℕ) (he : ε < 1) :
    ∀ᶠ k : ℕ in atTop, l ≤ k ∧ overhead f ω s ≤ fibreDegree ε k := by
  filter_upwards [eventually_ge_atTop l,
    (tendsto_fibreDegree he).eventually_ge_atTop (overhead f ω s : ℝ)] with k hk hh
  exact ⟨hk, Nat.cast_le.mp hh⟩

theorem ready_targets (r : Ready f par ω M) {C : ℝ}
    (hMH : M ≤ H) (hC : 0 < C) (hω : ω ≤ 1/C)
    {T : Final.Fixed.Index f par → Label f par ω M → ℤ}
    (ht : ∀ i, Target par (Final.Fixed.offset i) (T i)) (i : Final.Fixed.Index f par) (a : Label f par ω M) :
    |(T i a : ℝ)| ≤ exp (2 * H / C) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rcases Nat.eq_zero_or_pos (T i a).natAbs with hz | hp
  · rw [hz, Nat.cast_zero]
    exact (exp_pos _).le
  apply (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hp)).mp
  apply (r.target_bound (ht i) a).trans
  calc
    _ ≤ 2*(1/C)*M := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hω (by norm_num)) r.regime.m_pos.le
    _ = 2*M/C := by ring
    _ ≤ 2*H/C := by gcongr

theorem ready_lifts (r : Ready f par ω M)
    (hS : SimulationSet S χ A H (4*par.k) B par.x par.D d (f.U*par.k) s)
    (hc : par.B₀ = clearing d (f.U*par.k)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (G : Groups K S d s),
      (∃ u : 𝓞 K, u ^ 2 = -1) ∧ G.x = (par.x : ℤ) ∧
      Nonempty G.Helpers ∧ Fintype.card G.Helpers ≤ S.card * d ∧
      Nonempty (∀ (p : S) (i : Final.Fixed.Index f par),
        Lift par (Final.Fixed.offset i) (G.c p) p.val s d (f.U*par.k) f.L f.J B) := by

  apply simulation_lifts f.J hS r.regime.adm r.offset_bound hc
  · rw [← r.cutoff_eq]
    exact r.setup.cutoff_center
  · rw [← r.cutoff_eq]
    exact r.setup.cutoff_n
  · rw [← r.cutoff_eq]
    exact r.setup.cutoff_table
  · have hk : (1:ℝ) ≤ par.k := by exact_mod_cast r.regime.kpos
    linarith

variable {R : Tuning (Option (Label f par ω M))} (fr : Frame R H d W S)
    {K : Type} [Field K] [NumberField K] (G : Groups K S d R.s)
    (lifts : ∀ (p : S) (i : Final.Fixed.Index f par),
      Lift par (Final.Fixed.offset i) (G.c p) p.val R.s d (f.U*par.k) f.L f.J B)
    (T : Final.Fixed.Index f par → Label f par ω M → ℤ)

theorem ready_obstruction (r : Ready f par ω M)
    (hS : SimulationSet S R.X A H (4*par.k) B par.x par.D d (f.U*par.k) R.s)
    (hx : G.x = (par.x : ℤ)) (ht : ∀ i, Target par (Final.Fixed.offset i) (T i))
    (hl : l ≤ par.k) (hc : overhead f ω R.s ≤ d)
    (hMH : M ≤ H) (hB : B ≤ exp (-392*R.X) * H) (hω : ω ≤ 1/R.K) (i j k : ℕ) :
    ∀ᶠ n : ℕ in atTop, IsEmpty
      (Plan (fr.params G (Final.Fixed.Index f par)) n
        (fun i => Detect.homogeneous (G.factor i) (G.raw lifts T i)) G.tests S i j k) := by

  have hk : par.k ≤ f.U*par.k := Nat.le_mul_of_pos_left _ f.Upos
  exact G.obstruction fr lifts T hS hx ht hk (r.length.trans_le (hl.trans hk))
    r.digits ((overhead_eq r R.s).trans_le hc) hB
    (ready_targets r hMH R.K_pos hω ht) i j k

end Consecutive.Gamma
end
end
end FileGammaReady

-- Runs.GammaSelection
section FileGammaSelection
section
noncomputable section

namespace Consecutive.Gamma.Groups

open NumberField Real Filter Consecutive.Fibre Consecutive.Realize
  Consecutive.IntegerProxy.PrimeTransport Consecutive.Price
open OAI.NumberTheory.Transcendence.Arith (PPlace)

variable {S : Finset ℕ} [primes : ∀ p : S, Fact p.val.Prime]
    {d s N L J W : ℕ} {H B : ℝ} {par : Params}
    {ι : Type} {len : Entry L J → ℕ} {δ : ι → ℤ}
    {K : Type} [Field K] [NumberField K]

theorem raw_injective (G : Groups K S d s)
    (lifts : ∀ (p : S) (i : ι), Lift par (δ i) (G.c p) p.val s d N L J B)
    (T : ι → Slot len → ℤ) (hp : Admissible par) (hu : ∀ i, |δ i| ≤ (par.k : ℤ))
    (ht : ∀ i, Target par (δ i) (T i)) (hinj : Function.Injective δ)
    (i : Option G.Helpers) : Function.Injective (fun l => G.raw lifts T (i,l) .x) := by
  intro l l' h
  apply hinj
  cases i with
  | none =>
    change (T l .x : 𝓞 K) = (T l' .x : 𝓞 K) at h
    have he := Int.cast_injective h
    rw [(ht l).x_eq hp (hu l), (ht l').x_eq hp (hu l')] at he
    exact add_left_cancel he
  | some i =>
    simp only [raw, Lift.values_x] at h
    exact Int.cast_injective (add_left_cancel h)

variable {R : Tuning (Option (Slot len))} (fr : Frame R H d W S)
    (G : Groups K S d R.s)
    (lifts : ∀ (p : S) (i : ι), Lift par (δ i) (G.c p) p.val R.s d N L J B)
    (T : ι → Slot len → ℤ)

theorem raw_tests (hx : G.x = (par.x : ℤ)) (ht : ∀ i, Target par (δ i) (T i))
    (n : ℕ) :
    let P := fr.params G ι
    let x := G.raw lifts T
    ∀ ℓ ∈ S, ∀ w : PPlace K ℓ, ∃ i : Readout.Helpers P,
      (∀ a b, G.tests i.val (P.prec n) a b →
        w.val.abv ((b : K) - a) ≤ w.val.abv ((ℓ : K)^(P.prec n))) ∧
      ∀ l k, w.val.abv ((x (P.star,l) k : K) - x (i.val,l) k) ≤ w.val.abv (ℓ : K) := by
  intro P x ℓ hℓ w
  let p : S := ⟨ℓ,hℓ⟩
  obtain ⟨ρ,hρ⟩ := (G.place p).cover (G.split p) w
  let i : G.Helpers := ⟨p,ρ.hom,hρ⟩
  refine ⟨⟨some i, Option.some_ne_none _⟩, ?_, ?_⟩
  · intro a b h
    exact h w ρ rfl
  intro l k
  have hv := (lifts p l).raw_congr ρ (G.place p) hx (ht l) k
  change w.val.abv (((T l k : 𝓞 K) : K) -
    (((lifts p l).values (T l) (ρ.integers (G.place p).beta) k : 𝓞 K) : K)) ≤ _
  rw [RingOfIntegers.coe_eq_algebraMap, map_intCast, ← neg_sub, w.val.abv.map_neg]

  apply hv.trans
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero
    (show 2*R.s ≠ 0 by have := R.s_lo; omega)
  have hpow := w.val.abv_le_one ((ℓ : 𝓞 K)^b)
  rw [RingOfIntegers.coe_eq_algebraMap, map_pow, map_natCast] at hpow
  rw [hb, pow_succ, map_mul]
  exact mul_le_of_le_one_left (w.val.abv.nonneg _) hpow

end Consecutive.Gamma.Groups
end
end
end FileGammaSelection
