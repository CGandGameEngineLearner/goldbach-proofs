import Conjectures.Erdos.P388.Part068
import Conjectures.Erdos.P388.Part094
import Conjectures.Erdos.P388.Part099
import Conjectures.Erdos.P388.Part100
import Conjectures.Erdos.P388.Part101
import Conjectures.Erdos.P388.Part102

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

-- Runs.FinalPrices
section FileFinalPrices
section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid IntegerProbe

variable {l : ℕ} {f : Frame l} {p : Params} {ω M : ℝ}

def Frame.tilt (f : Frame l) (M : ℝ) : ℝ := f.g/(4*f.C)*M

structure Slack (f : Frame l) (p : Params) (ω M : ℝ) : Prop where
  charges : (10*(f.U:ℝ)+15)*p.k ≤ f.g*M/8
  coding : 70*(p.k:ℝ)+10*((p.b:ℝ)+p.m) ≤ ω*M
  radix : p.θ = Fixed.radix ω M
  tilt : log 3 ≤ ω*f.tilt M

namespace Ready

variable (r : Ready f p ω M)
include r

theorem gamma : 8*f.g ≤ fixedΓ p (xWeight p M) (yWeight p M) (gain p M) ∧
    fixedΓ p (xWeight p M) (yWeight p M) (gain p M)+f.g ≤ f.C := by
  have he := r.setup.cost_le
  rw [r.cap_eq] at he
  exact ⟨sub_nonneg.mp r.setup.gamma_low,he⟩

theorem tilt_nonneg : 0 ≤ f.tilt M := by
  have hg := r.regime.gpos
  have hc := f.Cpos
  have hm := r.regime.m_pos
  unfold Frame.tilt
  positivity

theorem tilt_small : f.tilt M ≤ M := by
  have h : f.g ≤ 4*f.C := by linarith only [r.regime.gsmall,f.cap_ge]
  have hc := f.Cpos
  exact mul_le_of_le_one_left r.regime.m_pos.le
    ((div_le_one (by positivity : 0 < 4*f.C)).mpr h)

omit r in
theorem truncation {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ rhoLimit f.C f.g) (T : ℕ) :
    3*(↑⌊ρ*T⌋₊:ℝ)*f.C ≤ f.g*T := by
  have hi := (le_min_iff.mp (le_min_iff.mp hr).2).1
  have hc := f.Cpos
  have h₁ := (le_div_iff₀ (by positivity : 0 < 3*(f.C+1))).mp hi
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg T)
  have h₃ := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ ρ*T)) hc.le
  linarith only [h₂,h₃,mul_nonneg hρ.le (Nat.cast_nonneg T)]

variable {ρ ζ : ℝ}

def prices (hρ : 0 < ρ) (hr : ρ ≤ rhoLimit f.C f.g)
    (hz : 0 < ζ) (hz' : ζ ≤ f.g/(2*(3*f.C+4))) (T : ℕ) :
    Prices T ⌊ρ*T⌋₊ where
  M := M
  H := (3*f.C+4)*M
  tilt := f.tilt M
  Γ := fixedΓ p (xWeight p M) (yWeight p M) (gain p M)
  g := f.g
  D := f.C
  R := f.C+2
  ζ := ζ
  main_pos := r.regime.m_pos
  tilt_nonneg := r.tilt_nonneg
  tilt_small := r.tilt_small
  tilt_budget := by
    unfold Frame.tilt
    have hc := f.Cpos
    apply le_of_eq
    field_simp
  slack_pos := r.regime.gpos
  slack_le := r.gamma.1
  price_le := by linarith only [r.gamma.2,r.regime.gpos]
  rows_pos := by linarith only [f.cap_ge]
  observer := by apply le_of_eq; ring
  truncation := truncation hρ hr T
  gap_pos := hz
  gap_le := by
    have hc := f.Cpos
    have h := (le_div_iff₀ (by positivity : 0 < 2*(3*f.C+4))).mp hz'
    linarith only [mul_le_mul_of_nonneg_right h r.regime.m_pos.le,
      mul_pos r.regime.gpos r.regime.m_pos]

theorem margins (hs : Slack f p ω M) (hρ : 0 < ρ) (hr : ρ ≤ rhoLimit f.C f.g)
    (hz : 0 < ζ) (hz' : ζ ≤ f.g/(2*(3*f.C+4))) {T : ℕ} (hT : 6 ≤ T) :
    Fibre.Margins p (r.prices hρ hr hz hz' T) f.N f.U (⌊ρ*T⌋₊/2) ω := by
  refine ⟨r.regime,rfl,r.gamma.2,r.precision_bound,?_,?_,hT,?_,
    hs.charges,hs.coding,hs.radix,hs.tilt⟩
  · unfold Frame.U cutoffScale
    omega
  · change max f.C (f.C+2) < f.U * (32*f.g)
    rw [max_eq_right (by linarith : f.C ≤ f.C+2)]
    exact cutoffScale_large _ _ _ r.regime.gpos
  · exact Nat.mul_div_le _ _

end Ready

namespace Source

variable {b₀ : ℕ} {x k y : ℕ → ℕ}

theorem eventually_slack (h : Source b₀ l x k y) (f : Frame l)
    (hp : f.prec ω) (ε : ℝ) :
    ∀ᶠ i in atTop,
      Slack f (f.inst ω ε b₀ (x i) (k i) (y i)) ω (mass (x i) (k i)) := by
  have hg := f.gpos (lt_trans (by decide) h.length)
  have hc := f.Cpos
  have hω := hp.1
  let η := ω*(f.g/(4*f.C))
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [h.small_linear (10*(f.U:ℝ)+15) (f.g/8) (by positivity),
    h.small_linear 70 (ω/2) (by positivity), h.mass_tendsto.eventually
      (eventually_ge_atTop (10*((f.b:ℝ)+f.z)/(ω/2))),
    h.mass_tendsto.eventually (eventually_ge_atTop (log 3/η))]
    with i he hu hm ht
  constructor
  · change (10*(f.U:ℝ)+15)*k i ≤ f.g*mass (x i) (k i)/8
    linarith only [he]
  · change 70*(k i:ℝ)+10*((f.b:ℝ)+f.z) ≤ ω*mass (x i) (k i)
    linarith only [hu,(div_le_iff₀ (by positivity : 0 < ω/2)).mp hm]
  · exact rfl
  · unfold Frame.tilt
    rw [← mul_assoc]
    exact (div_le_iff₀' hη).mp ht

end Source

end Consecutive.Final.Fixed
end
end
end FileFinalPrices

-- Runs.DecodeReady
section FileDecodeReady
section
noncomputable section

namespace Consecutive.Final.Fixed.Frame.Schedule

open Real Filter Ratio Realize Detect
open IntegerProxy.PrimeTransport (Tuning)

variable {l : ℕ} {f : Frame l} (s : f.Schedule) {p : Params} {M : ℝ}

def δ := min (f.g^2) s.ω

theorem δ_pos : 0 < s.δ :=
  lt_min (sq_pos_of_pos (f.gpos s.positive)) s.precision.1

theorem δ_le : s.δ ≤ s.ω := min_le_right _ _

theorem δ_count (r : Ready f p s.ω M) :
    s.δ ≤ Fintype.card (Index f p) * xWeight p M := by
  exact (min_le_left _ _).trans ((by linarith only [sq_nonneg f.g] :
    f.g^2 ≤ 4*f.g^2).trans r.count_lower)

theorem channels (r : Ready f p s.ω M) :
    Price.Numeric.channelFloor s.R.σ.S (log 18)
      (Consecutive.Label.basisCost {z : Label f p s.ω M // z ≠ .x}
        (fixedC p f.A f.C₀ f.W₀ f.N f.R) s.ρ s.δ 1) ≤ s.R.σ.n := by
  rw [r.cap_eq]
  refine Decode.feeCut_le (σ:=s.R.σ) s.fee _ ?_
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_le _).trans (r.dim.trans (Nat.le_succ _))

def τ := exp (-500*s.R.X)/100

theorem τ_pos : 0 < s.τ := by unfold τ; positivity

theorem τ_bound : f.U*s.ε+s.τ ≤ exp (-500*s.R.X)/50 := by
  unfold τ
  linarith only [s.clearing]

def B (H : ℝ) := (f.U*s.ε+s.τ)*H

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem B_bound {H : ℝ} (hH : 0 ≤ H) : s.B H ≤ exp (-392*s.R.X)*H := by
  apply mul_le_mul_of_nonneg_right _ hH
  apply s.τ_bound.trans
  have hx : -500*s.R.X ≤ -392*s.R.X := by linarith only [s.R.X_pos]
  linarith only [Real.exp_le_exp.mpr hx,exp_pos (-392*s.R.X)]

theorem zeta_pos : 0 < s.R.σ.zeta := by
  exact one_div_pos.mpr (by linarith only [s.R.σ.hS])

theorem restriction (r : Ready f p s.ω M) :
    Nonempty (Option (Label f p s.ω M) ↪ Fin (f.dim s.ω+1)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_option,Fintype.card_fin]
  exact Nat.succ_le_succ r.dim

def embedding (r : Ready f p s.ω M) : Option (Label f p s.ω M) ↪ Fin (f.dim s.ω+1) :=
  Classical.choice (s.restriction r)

abbrev tuning (r : Ready f p s.ω M) : Tuning (Option (Label f p s.ω M)) :=
  s.R.restrict (s.embedding r)

end Consecutive.Final.Fixed.Frame.Schedule
end
end
end FileDecodeReady

-- Runs.FinalSchedule
section FileFinalSchedule
section
noncomputable section

namespace Consecutive.Final.Fixed.Frame.Schedule

open Real Realize IntegerProbe

variable {l : ℕ} {f : Frame l} (s : f.Schedule) {p : Params} {M : ℝ}

abbrev prices (r : Ready f p s.ω M) (T : ℕ) : Prices T ⌊s.ρ*T⌋₊ :=
  r.prices s.aperture s.small s.zeta_pos s.saving T

theorem margins (r : Ready f p s.ω M) (hs : Slack f p s.ω M) {T : ℕ} (hT : 6 ≤ T) :
    Fibre.Margins p (s.prices r T) f.N f.U (⌊s.ρ*T⌋₊/2) s.ω :=
  r.margins hs s.aperture s.small s.zeta_pos s.saving hT

end Consecutive.Final.Fixed.Frame.Schedule
end
end
end FileFinalSchedule

-- Runs.CRTFixedReady
section FileCRTFixedReady
section
noncomputable section

namespace Consecutive.Final.Fixed.Frame.Schedule

open NumberField Realize Detect IntegerProxy IntegerProbe Price Real Filter
open OAI.NumberTheory.Transcendence.PolyAction

variable {l : ℕ} {f : Frame l} (s : f.Schedule) {p : Params} {M : ℝ}
    (r : Ready f p s.ω M)
    {K : Type} [Field K] [NumberField K] {Q : ProbeParameters} [Fintype Q.Target]
    {T : ℕ} {x : Q.I × Q.Target → Label f p s.ω M → 𝓞 K}

theorem rows (T : ℕ) (a : Bool) (e : Label f p s.ω M →₀ ℕ)
    (he : e ∈ r.setup.rows T a) :
    Finsupp.weight (slotWeight (f.len p s.ω M) (xWeight p M) s.ω) e ≤
      (s.prices r T).budget a := by
  have h := (Decode.mem_rowset r.setup.slot_pos).mp he
  change _ ≤ Decode.budget _ f.g (fixedC p f.A f.C₀ f.W₀ f.N f.R) T a at h
  rw [r.cap_eq] at h
  cases a <;> exact h

omit [NumberField K] in
theorem on_fibre (D : r.setup.Matrices Q (f.U*p.k) T ⌊s.ρ*T⌋₊ x) :
    Binomial.OnFibre (⌊s.ρ*T⌋₊/2) D.W D.S .x p.B₀ (f.U*p.k) T p.n p.b p.m
      (digitPoly _ .D) (digitPoly _ .Y) x :=
  Rank.FibrePair.Model.on_fibre D

end Consecutive.Final.Fixed.Frame.Schedule
end
end
end FileCRTFixedReady

-- Runs.CRTFixedLayout
section FileCRTFixedLayout
section
noncomputable section

namespace Consecutive.Final.Fixed.Frame.Schedule

open NumberField Realize Detect IntegerProxy IntegerProbe Price Real Filter
open OAI.NumberTheory.Transcendence.PolyAction

variable {l : ℕ} {f : Frame l} (s : f.Schedule) {p : Params} {M : ℝ}
    (r : Ready f p s.ω M)
    {K : Type} [Field K] [NumberField K] {Q : ProbeParameters} [Fintype Q.Target]
    {T : ℕ} {x : Q.I × Q.Target → Label f p s.ω M → 𝓞 K}

open OAI.NumberTheory.Transcendence.Arith (PPlace)

variable {E : Q.I → ℕ → 𝓞 K → 𝓞 K → Prop} {S : Finset ℕ}
   {z : Q.I × Q.Target → Option (Label f p s.ω M) → 𝓞 K}

include r in
theorem index_limit {T : ℕ} (hT : 0 < T)
    (a : Bool) (e : Label f p s.ω M →₀ ℕ) (he : e ∈ r.setup.rows T a) :
    e .x < (f.U * p.k)*T := by
  have pl := r.setup.plan s.aperture (by rw [r.cap_eq]; exact s.small)
  have hu := r.setup.cutoff_degree
  rw [r.cutoff_eq] at hu
  exact r.setup.row_lt pl hu hT a he

theorem layout_matches
    (D : r.setup.Matrices Q (f.U*p.k) T ⌊s.ρ*T⌋₊ x)
    (hρ : Q.σ.rho ≤ s.ρ/2) (hT : 0 < T)
    (hL : FixedSetup.tagSize Q ⌊s.ρ*T⌋₊ ≤ (f.U*p.k)*T)
    (hp : ∀ ℓ ∈ S, f.U*p.k < ℓ)
    (h : ∀ ℓ ∈ S, ∀ w : PPlace K ℓ, ∃ i : Readout.Helpers Q,
      (∀ a b, E i.val (Q.prec T) a b → w.val.abv ((b:K)-a) ≤ w.val.abv ((ℓ:K)^(Q.prec T))) ∧
      ∀ l k, w.val.abv ((x (Q.star,l) k : K) - x (i.val,l) k) ≤ w.val.abv (ℓ:K)) :
    Readout.Matches Q T E S D.W D.S := by
  have hn := r.setup.cutoff_n
  rw [r.cutoff_eq] at hn
  exact (s.on_fibre r D).matches (Numeric.prec_le Q T hρ rfl rfl)
    hn hT (s.index_limit r hT) hL hp h

variable [DecidableEq Q.Target] [Nonempty Q.Target]

include r in
theorem layouts
    (hσ : Q.σ = s.R.σ) (hcard : Fintype.card Q.Target = Fintype.card (Index f p))
    (hx : ∀ i, Function.Injective (fun l => x (i,l) .x)) :
    ∀ᶠ T : ℕ in atTop,
      1 ≤ s.ρ*T → FixedSetup.tagSize Q ⌊s.ρ*T⌋₊ ≤ (f.U*p.k)*T →
      ∀ D : r.setup.Matrices Q (f.U*p.k) T ⌊s.ρ*T⌋₊ x,
      Readout.Certified T D.S z → Readout.Matches Q T E S D.W D.S →
      (∃ a d, Readout.Entries T D.W D.S a d) →
      Nonempty (Readout.Plan Q T z E S (2*Fintype.card (Label f p s.ω M)) 3
        (2*Fintype.card (Label f p s.ω M)+1)) := by
  have pl := r.setup.plan s.aperture (by rw [r.cap_eq]; exact s.small)
  have hΓ := (le_add_of_nonneg_right r.regime.gpos.le).trans r.setup.cost_le
  have hδ : s.δ ≤ Fintype.card Q.Target * xWeight p M := by
    rw [hcard]
    exact s.δ_count r
  have hb : Fintype.card Q.Target * xWeight p M ≤ 3 := by
    rw [hcard]
    exact r.count_upper.trans (by norm_num)
  have he : ∀ t : {z : Label f p s.ω M // z ≠ .x},
      s.δ ≤ slotWeight (f.len p s.ω M) (xWeight p M) s.ω t.val := by
    rintro ⟨t, ht⟩
    cases t
    · exact False.elim (ht rfl)
    all_goals exact s.δ_le
  filter_upwards [Consecutive.Label.axis_size (Fintype.card Q.Target) pl hΓ r.setup.slot_pos,
    eventually_gt_atTop 0] with T hs hT hρ hL D hc hm hp
  obtain ⟨a,d,hp⟩ := hp
  exact Binomial.plan_of_axis (Binomial.axis (.x : Label f p s.ω M))
    pl hΓ r.setup.slot_pos r.setup.slot_le hρ rfl rfl s.δ_pos hδ he hb hx
    r.setup.adm.clearing hL (s.index_limit r hT) D hc hm hp
    (by rw [hσ]; exact s.channels r) hs.1 hs.2.1 hs.2.2

end Consecutive.Final.Fixed.Frame.Schedule
end
end
end FileCRTFixedLayout
