import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Arith.Scl
import Conjectures.Erdos.P388.Part045
import Conjectures.Erdos.P388.Part047
import Conjectures.Erdos.P388.Part048
import Conjectures.Erdos.P388.Part049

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

-- Runs.PriceSupply
section FilePriceSupply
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

open Label

variable {C F J Y : Type} [Fintype C] [Nonempty C] [Fintype F] [Nonempty F]
  [Fintype J] [Nonempty J] [Finite Y] [Nonempty Y] [Nonempty P.Target]

omit [NumberField K] [Finite P.I] [Fintype P.Target] [DecidableEq P.Target] [Nonempty P.Target] in
theorem minus_size :
    log (Nat.card (Channels P.σ.n (Box P.s r.b.start))) ≤ P.X := by
  rw [log_channels, Nat.card_eq_fintype_card]
  exact mul_le_mul_of_nonneg_left r.b.size_minus (Nat.cast_nonneg _)

omit [NumberField K] [Finite P.I] [Fintype P.Target] [DecidableEq P.Target] [Nonempty P.Target] in
theorem plus_size :
    log (Nat.card (Channels P.σ.n (Box P.s r.b.hub))) ≤ P.σ.cmask * P.X := by
  rw [log_channels, Nat.card_eq_fintype_card, ProbeParameters.X, mul_left_comm]
  exact mul_le_mul_of_nonneg_left r.b.size_plus (Nat.cast_nonneg _)

def aux (W : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) (i : Helpers P) :=
  probe W S i.val false - probe W S i.val true

omit [DecidableEq O] [DecidableEq P.Target] in
theorem geometric (p : ColdPrice K) (g : Stage)
    (W : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K))
    (Q Q₀ : Supply C F U H K) {c f : ℝ}
    (hG : 0 < g.G) (ht : g.t^2 ≤ 1) (hg : g.G/2 = P.σ.cmask)
    (hc : log (Nat.card C) ≤ log (Nat.card (P.Target × J)) + c)
    (hf : log (Nat.card F) ≤ log (Nat.card Y) + f)
    (hz : ∀ i, Q.spans (Integral.probeMap coefficient (aux W S i)))
    (hz₀ : Q₀.spans (Integral.probeMap coefficient (probe W S P.star false)))
    (hs : ∀ i, ∃ L : Reader P.Target J Y O U H K,
      L.good (Integral.probeMap coefficient (aux W S i)))
    (hs₀ : ∃ L : Reader P.Target J Y O U H K,
      L.good (Integral.probeMap coefficient (probe W S P.star false))) :
    Five p g (helpersField r W S) (targetField r W S false) (P.Target × J) Y P.X
      (fee g c f) := by
  have hX : 0 ≤ P.X := by unfold ProbeParameters.X Scale.B; positivity
  have hinj : Function.Injective (algebraMap (𝓞 K) K) := fun _ _ h => Subtype.ext h
  exact integral_bounds coefficient hinj p g Q Q₀ r.b.minus r.b.plus
    (fun i : Helpers P => carrier r i.val) (carrier r P.star)
    (aux W S) (probe W S P.star false) hG ht hX (minus_size r)
    (hg.symm ▸ plus_size r) hc hf r.b.minus_even r.b.plus_even
    (fun i t j => r.A.det_ne i.val (t,j)) (fun t j => r.A.det_ne P.star (t,j))
    hz hz₀ hs hs₀

end Readout

end Consecutive.Price
end
end
end FilePriceSupply

-- Runs.PriceMatch
section FilePriceMatch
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

def modulus (P : ProbeParameters) (T : ℕ) (primes : Finset ℕ) : ℤ :=
  ∏ p ∈ primes, (p : ℤ)^(P.prec T)

def delta (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) (i : P.I) :=
  probe J S i false - probe J S i true

def Matches (P : ProbeParameters) (T : ℕ)
    (E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop) (primes : Finset ℕ)
    (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) : Prop :=
  ∀ p ∈ primes, ∀ w : PPlace K p, ∃ i : Helpers P,
    (∀ a b, E i.val (P.prec T) a b → w.val.abv ((b : K) - a) ≤ w.val.abv ((p : K)^(P.prec T))) ∧
    ∃ A : P.Target → O → O → K, ∀ j o u u' h,
      w.val.abv ((delta J S P.star j o u u' h : K) -
        Integral.applyCols A (Integral.probeMap coefficient (delta J S i.val)) j o u u' h)
      ≤ w.val.abv ((p : K)^(P.prec T))

omit [Finite P.I] [Fintype U] [Fintype H] [DecidableEq O] [NumberField K] [Fintype P.Target] [DecidableEq P.Target] in
theorem target_diff (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) :
    targetField r J S false - targetField r J S true =
      coefficient ∘ difference r J S P.star := by
  rw [difference_eq]
  funext x
  exact (map_sub coefficient _ _).symm

omit [Finite P.I] [Fintype U] [Fintype H] [DecidableEq O] in
theorem global_match {primes : Finset ℕ} (hp : ∀ p ∈ primes, Nat.Prime p)
    {J : Tags P O U (𝓞 K)} {S : Rows P H O (𝓞 K)}
    (h : Matches P T E primes J S) :
    ∀ w : FinPlace K, w.abv (modulus P T primes) < 1 →
      ∃ i A, ∀ z, w.abv ((targetField r J S false - targetField r J S true) z -
        columns A (helpersField r J S i) z) ≤ w.abv (modulus P T primes) := by
  rw [target_diff]
  refine Gamma.local_test (K := K) (b := P.prec T) (P := fun w ρ =>
    ∃ i A, ∀ z, w.abv ((coefficient ∘ difference r J S P.star) z -
      columns A (helpersField r J S i) z) ≤ ρ) hp ?_
  intro p hpr w
  obtain ⟨i, hi, A, hA⟩ := h p hpr w
  refine ⟨i, Integral.blockColumns A, ?_⟩
  have ht : (((p : ℤ)^(P.prec T) : ℤ) : K) = (p : K)^(P.prec T) := by simp
  rw [← ht]
  refine Integral.transfer_columns w.val _ r.b.minus r.b.plus
    (carrier r P.star) (carrier r i.val) (delta J S P.star) (delta J S i.val) A ?_ ?_
  · intro t j x y
    rw [ht]
    exact hi _ _ (r.cong i.val i.property (t,j) x y)
  · rw [ht]
    exact hA

end Readout

end Consecutive.Price
end
end
end FilePriceMatch

-- Runs.PriceHeight
section FilePriceHeight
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
variable {O U H : Type} [Fintype O]

def weight (P : ProbeParameters) (T : ℕ) := (T : ℝ) * P.H

def helperCost (P : ProbeParameters) (T : ℕ) :=
  P.σ.zeta * (exp (-210 * P.X) * weight P T) / 4 + exp (-140 * P.X) * weight P T

def targetCost (P : ProbeParameters) (T : ℕ) (a : ℝ) :=
  P.σ.zeta * weight P T / 4 + a

structure Entries (T : ℕ) (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K))
    (a : ℝ) (d : ℤ) : Prop where
  first (w : InfinitePlace K) (j o u u' h) :
    w ((probe J S P.star false j o u u' h : 𝓞 K) : K) ≤ exp a
  second (j o u u' h) : (d : 𝓞 K) ∣ probe J S P.star true j o u u' h
  target (w : InfinitePlace K) (j o u u' h) :
    w ((delta J S P.star j o u u' h : 𝓞 K) : K) ≤ exp (4 * weight P T)
  helper (i : Helpers P) (w : InfinitePlace K) (j o u u' h) :
    w ((delta J S i.val j o u u' h : 𝓞 K) : K) ≤ exp (exp (-140 * P.X) * weight P T)
  cost : a ≤ 3 * weight P T
  gain : a + P.σ.zeta * weight P T ≤ log |(d : ℝ)|

omit [Fintype O] in
theorem block_bound (i : P.I) {Z : Label.Probe P.Target O U H (𝓞 K)} {a : ℝ}
    (hz : ∀ (w : InfinitePlace K) j o u u' h, w ((Z j o u u' h : 𝓞 K) : K) ≤ exp a) :
    Bound (coefficient ∘ Integral.block r.b.minus r.b.plus (carrier r i) Z)
      (P.σ.zeta * height P T i / 4 + a) := by
  intro w t
  cases w with
  | fin w =>
    rw [Gauge.arch_eq_zero (by simp), Real.exp_zero]
    exact w.abv_le_one _
  | inf w =>
    rw [Gauge.arch_eq (by simp), Real.exp_add]
    rcases t with ⟨⟨j,y,o⟩,⟨b,x,u,u',e⟩,h⟩
    simp only [Function.comp_apply, Integral.block, Label.group]
    split
    · rw [map_mul, map_mul]
      exact mul_le_mul (r.product_entry w i j y x) (hz w j o u u' h)
        ((Place.inf w).abv.nonneg _) (Real.exp_pos _).le
    · rw [map_zero, map_zero]
      positivity

variable {J : Tags P O U (𝓞 K)} {S : Rows P H O (𝓞 K)} {a : ℝ} {d : ℤ}

theorem first_bound (h : Entries T J S a d) :
    Bound (targetField r J S false) (targetCost P T a) := by
  have h₀ := block_bound r P.star (Z := probe J S P.star false) h.first
  rw [height, ite_eq_left rfl] at h₀
  exact h₀

theorem second_bound (h : Entries T J S a d) :
    ∀ (w : FinPlace K) t, w.abv (targetField r J S true t) ≤ w.abv d := by
  rintro w ⟨⟨j,y,o⟩,⟨b,x,u,u',e⟩,h'⟩
  simp only [targetField, Function.comp_apply, payload, Integral.block, Label.group]
  split
  · obtain ⟨q, hq⟩ := h.second j o u u' h'
    rw [hq, mul_left_comm, map_mul, map_intCast, map_mul]
    exact mul_le_of_le_one_right (w.abv.nonneg _) (w.abv_le_one _)
  · rw [map_zero, map_zero]
    exact w.abv.nonneg _

theorem helper_bound (h : Entries T J S a d) (i : Helpers P) :
    Bound (helpersField r J S i) (helperCost P T) := by
  have h₀ := block_bound r i.val (Z := delta J S i.val) (h.helper i)
  rw [height, ite_eq_right i.property] at h₀
  exact h₀

theorem target_bound (h : Entries T J S a d) :
    Bound (targetField r J S false - targetField r J S true) (targetCost P T (4 * weight P T)) := by
  have h₀ := block_bound r P.star (Z := delta J S P.star) h.target
  rw [height, ite_eq_left rfl] at h₀
  rw [target_diff]
  exact h₀

end Readout

end Consecutive.Price
end
end
end FilePriceHeight

-- Runs.PriceScale
section FilePriceScale
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open Flat Flat.Cap Geometry
open Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open OAI.NumberTheory.ABC (Scale)

namespace Stage

theorem second_width (g : Stage) : width g.second.sites = 2 * width g.sites - g.a := by
  have e : g.second.sites = {g.second.A, g.L, g.M, g.second.T} := by
    ext; simp [Placement.sites, second]
  have e' : width {g.second.A, g.L, g.M, g.second.T} =
      (dist g.second.A g.second.L + g.a + dist g.second.M g.second.T +
        dist g.second.A g.second.T) / 2 := by
    have h : -2 ≤ g.a + 2*g.G := by linarith only [g.ha, g.hG]
    simp only [second, Stage.L, Stage.M]
    rw [trapezoid h g.ha, dist_horiz h, sub_zero]
  rw [e, e', g.dist_second_AL, g.dist_second_MT, g.dist_second_AT, g.sites_width, g.dist_AT]
  ring

end Stage

namespace Numeric

variable (σ : Scale)

def scene : Stage where
  a := 1/100
  G := 2 * σ.cmask
  t := 1 / σ.S^40
  ha := by norm_num
  hG := by have := σ.cmask_pos; positivity

def saving : ℝ := (1/100) * σ.beta * σ.lam / 100

def exponent (χ : ℝ) : ℕ := ⌈exp (110 * χ)⌉₊

theorem geom :
    (scene σ).a ≤ 1/20 ∧ 1 ≤ (scene σ).G ∧ 0 < (scene σ).t ∧
    (scene σ).t ^ 2 ≤ 1 ∧ (scene σ).G/2 = σ.cmask ∧
    (scene σ).a * σ.beta * σ.lam = 100 * saving σ := by
  change 1 / 100 ≤ (1:ℝ)/20 ∧ 1 ≤ 2 * σ.cmask ∧ 0 < 1 / σ.S^40 ∧
    (1 / σ.S^40)^2 ≤ 1 ∧ 2 * σ.cmask / 2 = σ.cmask ∧
    1 / 100 * σ.beta * σ.lam = 100 * saving σ
  refine ⟨by norm_num, ?_, ?_, ?_, by ring, by unfold saving; ring⟩
  · scl unfold [Scale.cmask] only [σ.hS]
  · exact one_div_pos.mpr (pow_pos σ.S_pos _)
  · scl only [σ.hS]

theorem err : 100 * (scene σ).gap ≤ saving σ := by
  obtain ⟨-, hg, ht, h, -, -⟩ := geom σ
  refine (scene σ).gap_saving hg ?_ ?_ ht.le
  · nlinarith
  · change 100 * (1 / σ.S^40) ≤ _
    scl unfold [saving, Scale.beta, Scale.lam] only [σ.hS]

theorem width_upper : width (scene σ).sites ≤ 4 * σ.S^20 := by
  let g := scene σ
  have h0 : g.gap ≤ 1/2 := (g.gap_ub (geom σ).2.1).trans
    (by gcongr; exact (geom σ).2.2.2.1)
  have hw : width g.sites = g.gap + (1 + g.a + g.G) := by rw [← g.dist_AT, Stage.gap]; ring
  change width g.sites ≤ _
  rw [hw]
  have hc : g.a = 1/100 := rfl
  have hd : g.G = 2 * σ.S^20 := rfl
  linarith only [h0, hc, hd, one_le_pow₀ (n := 20) σ.one_le_S]

theorem gap_lower : 1 / (6 * σ.S^80) ≤ (scene σ).gap := by
  apply le_trans _ ((scene σ).gap_lb (geom σ).2.2.2.1)
  change 1 / (6 * σ.S^80) ≤ (1 / σ.S^40)^2 / 6
  rw [div_pow, one_pow, ← pow_mul]
  exact le_of_eq (by ring)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem fee_small {h : ℝ} (hh : h ≤ σ.n) :
    (scene σ).overhead (toll (scene σ).sites (σ.zeta/5)) h (σ.n * σ.S^5)
      < 83 * (scene σ).gap * (σ.n * σ.B) := by
  have kw := width_upper σ
  have kg := gap_lower σ
  have ku := (scene σ).gap_ub (geom σ).2.1
  have ht := (geom σ).2.2.2.1
  have hu : (scene σ).gap ≤ 1 := by linarith only [ht, ku]
  have ka : dist (scene σ).A (scene σ).T = 1 + 1/100 + 2 * σ.S^20 := (scene σ).dist_AT
  have cap : max (h + (1 + 1/100 + 2 * σ.S^20) * (σ.n * σ.S^5))
      ((width (scene σ).sites + (scene σ).gap) * log 2) ≤ σ.n * σ.S^30 := by
    apply max_le
    · scl only [σ.hS, σ.hn, hh]
    · scl only [σ.hS, σ.hn, kw, hu]
  have fee : toll (scene σ).sites (σ.zeta/5) ≤ σ.S^25 := by
    scl unfold [toll, Scale.zeta] only [σ.hS, kw]
  unfold Stage.overhead
  rw [ka]
  refine lt_of_le_of_lt (add_le_add (add_le_add (add_le_add fee cap) le_rfl) le_rfl) ?_
  scl unfold [Scale.B] only [σ.hS, σ.hn, kw, kg]

theorem cost_small {h : ℝ} (hh : h ≤ σ.n) :
    h + width (scene σ).second.sites * log 2 + (scene σ).a * log 2 ≤
      3 * (saving σ * (σ.n * σ.B)) := by
  have ha : (scene σ).a = 1/100 := rfl
  rw [Stage.second_width, ha]
  scl unfold [saving, Scale.beta, Scale.lam, Scale.B] only [σ.hS, σ.hn, hh, width_upper σ]

theorem test_premium :
    (2 + (scene σ).a + 2*(scene σ).G) * (σ.n * σ.S^5) ≤
    20 * (saving σ * (σ.n * σ.B)) := by
  have ha : (scene σ).a = 1/100 := rfl
  have hG : (scene σ).G = 2 * σ.S^20 := rfl
  rw [ha, hG]
  scl unfold [saving, Scale.beta, Scale.lam, Scale.B] only [σ.hS, σ.hn]

theorem short {h : ℝ} (hh : h ≤ σ.n) :
    1 + 8 * (h + 7 * (scene σ).gap * (σ.n * σ.B)) ≤ exp (σ.n * σ.B) := by
  have hu : (scene σ).gap ≤ 1 := by
    linarith only [(scene σ).gap_ub (geom σ).2.1, (geom σ).2.2.2.1]
  scl unfold [Scale.B] only [σ.hS, σ.hn, hh, hu]

theorem power_budget :
    1200 * positions (σ.n * σ.B) * (width (scene σ).sites + 1) ≤
      exponent (σ.n * σ.B) := by
  scl unfold [positions, exponent, Scale.B] only [σ.hS, σ.hn, width_upper σ]

theorem mass_budget :
    10 * exponent (σ.n * σ.B) ≤ exp (500 * (σ.n * σ.B)) := by
  scl unfold [exponent, Scale.B] only [σ.hS, σ.hn]

end Numeric

end Consecutive.Price
end
end
end FilePriceScale

-- Runs.PriceBudgets
section FilePriceBudgets
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport Readout Filter

namespace Numeric

variable (P : ProbeParameters) (T : ℕ)

def Adequate (P : ProbeParameters) (T d : ℕ) : Prop :=
  16 + 8 * log (positions P.X) + 8 * positions P.X * log d ≤ P.σ.zeta * weight P T

theorem enough_eventually (d : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ D : ℕ, D ≤ T^d → Adequate P T D := by
  have hp := H_pos P
  have hz := P.σ.zeta_pos
  let k := positions P.X
  have hk : 0 < k := Nat.ceil_pos.mpr (Real.exp_pos _)
  change ∀ᶠ T : ℕ in atTop, ∀ D : ℕ, D ≤ T^d →
    16 + 8 * log k + 8 * k * log D ≤ P.σ.zeta * ((T : ℝ) * P.H)
  scl only [hp, hz, hk]

private theorem probeScalePos (n : ℕ) (b : ℝ) (hn : 0 < n) (hb : 0 < b) :
    0 < (n : ℝ) * b := mul_pos (Nat.cast_pos.mpr hn) hb

set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem large_X : 0 < P.X := by
  exact probeScalePos P.σ.n P.σ.B P.σ.n_pos P.σ.B_pos

theorem nonneg_weight : 0 ≤ weight P T :=
  mul_nonneg (Nat.cast_nonneg _) (H_pos P).le

theorem helper_nonneg : 0 ≤ helperCost P T := add_nonneg (div_nonneg (mul_nonneg P.σ.zeta_pos.le
    (mul_nonneg (Real.exp_pos _).le (nonneg_weight P T))) (by norm_num))
    (mul_nonneg (Real.exp_pos _).le (nonneg_weight P T))

theorem helper_total : positions P.X * helperCost P T ≤ P.σ.zeta * weight P T / 4 := by
  have h : (positions P.X : ℝ) *
      (P.σ.zeta * exp (-210 * P.X) / 4 + exp (-140 * P.X)) ≤ P.σ.zeta / 4 := by
    scl unfold [positions, ProbeParameters.X, OAI.NumberTheory.ABC.Scale.B,
      OAI.NumberTheory.ABC.Scale.zeta] only [P.σ.hS, P.σ.hn]
  unfold helperCost
  linarith only [mul_le_mul_of_nonneg_right h (nonneg_weight P T)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem helper_limit : helperCost P T ≤ 5 * weight P T := by
  have hk : 1 ≤ (positions P.X : ℝ) := by
    have : 2 ≤ positions P.X := positions_ge (χ := P.X) (large_X P)
    exact_mod_cast this.trans' (by decide : 1 ≤ 2)
  linarith only [mul_le_mul_of_nonneg_left hk (helper_nonneg P T), helper_total P T,
    mul_le_mul_of_nonneg_right P.σ.zeta_le_one (nonneg_weight P T), nonneg_weight P T]

theorem target_limit : targetCost P T (4 * weight P T) ≤ 5 * weight P T := by
  unfold targetCost
  linarith only [mul_le_mul_of_nonneg_right P.σ.zeta_le_one (nonneg_weight P T), nonneg_weight P T]

theorem total_cost {a : ℝ} (ha : a ≤ 3 * weight P T) :
    targetCost P T a + positions P.X * helperCost P T ≤ 10 * (5 * weight P T) := by
  unfold targetCost
  linarith only [ha, helper_total P T, nonneg_weight P T,
    mul_le_mul_of_nonneg_right P.σ.zeta_le_one (nonneg_weight P T)]

theorem total_gain {a : ℝ} {d : ℤ} (hd : a + P.σ.zeta * weight P T ≤ log |(d : ℝ)|) :
    targetCost P T a + positions P.X * helperCost P T +
      P.σ.zeta / 5 * (5 * weight P T) / 2 ≤ log |(d : ℝ)| := by
  unfold targetCost
  linarith only [hd, helper_total P T]

theorem mass_cost {d : ℤ} (hd : exp (500 * P.X) * weight P T ≤ log |(d : ℝ)|) :
    2 * (exponent P.X * (5 * weight P T)) ≤ log |(d : ℝ)| := by
  have h : 10 * exponent P.X ≤ exp (500 * P.X) := mass_budget P.σ
  linarith only [mul_le_mul_of_nonneg_right h (nonneg_weight P T), hd]

variable {P T} {d : ℕ}

theorem Adequate.scale (h : Adequate P T d) :
    16 ≤ P.σ.zeta / 5 * (5 * weight P T) := by
  unfold Adequate at h
  linarith only [h, Real.log_natCast_nonneg (positions P.X),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (positions P.X)) (Real.log_natCast_nonneg d)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem Adequate.card (h : Adequate P T d) : 8 * log d ≤ 5 * weight P T := by
  have hk : 1 ≤ (positions P.X : ℝ) :=
    by exact_mod_cast (show 1 ≤ positions P.X from by
      have := positions_ge (χ := P.X) (large_X P)
      omega)
  unfold Adequate at h
  linarith only [h, Real.log_natCast_nonneg (positions P.X), nonneg_weight P T,
    mul_le_mul_of_nonneg_right hk (Real.log_natCast_nonneg d),
    mul_le_mul_of_nonneg_right P.σ.zeta_le_one (nonneg_weight P T)]

theorem Adequate.marked {Z : Type} [Finite Z] (h : Adequate P T (Nat.card Z))
    (r : ℕ) (hr : r ≤ positions P.X) :
    8 * log (Nat.card (Fin r × (Fin r → Z))) ≤ P.σ.zeta / 5 * (5 * weight P T) := by
  have hs := h.scale
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.cast_mul, Nat.cast_pow]
  by_cases hr0 : r = 0
  · rw [hr0, Nat.cast_zero, zero_mul, Real.log_zero]
    linarith only [hs]
  by_cases hd0 : Nat.card Z = 0
  · rw [hd0, Nat.cast_zero, zero_pow hr0, mul_zero, Real.log_zero]
    linarith only [hs]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hc : (r : ℝ) ≤ positions P.X := by exact_mod_cast hr
  unfold Adequate at h
  linarith only [h, Real.log_le_log (show 0 < (r : ℝ) by positivity) hc,
    mul_le_mul_of_nonneg_right hc (Real.log_natCast_nonneg (Nat.card Z))]

theorem modulus_log {primes : Finset ℕ} (hp : ∀ p ∈ primes, Nat.Prime p)
    (P : ProbeParameters) (T : ℕ) :
    log |(modulus P T primes : ℝ)| = (P.prec T : ℝ) * ∑ p ∈ primes, log p := by
  simp only [modulus, Int.cast_prod, Int.cast_pow, Int.cast_natCast]
  rw [abs_of_nonneg (Finset.prod_nonneg (fun _ _ => by positivity)),
    Real.log_prod (fun p hp' => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hp p hp').ne_zero)),
    Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => Real.log_pow ..)

end Numeric

end Consecutive.Price
end
end
end FilePriceBudgets

-- Runs.PriceImpossible
section FilePriceImpossible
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

abbrev minus := Channels P.σ.n (Box P.s r.b.start)
abbrev plus := Channels P.σ.n (Box P.s r.b.hub)
abbrev list := Channels P.σ.n r.b.D

set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem impossible (J Y : Type) (W : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K))
    (mom : Polar.Moments M)
    (z : P.I × P.Target → Axis → 𝓞 K)
    (expr : ∀ i t j, v i (t,j) = ∑ x, (M j x : 𝓞 K) * z (i,t) x)
    (cert : Certified T S z) (i₀ : Helpers P)
    (tags : ∀ A : Finset (Helpers P), (A.card : ℝ) ≤ exp (101 * P.X) →
      SmallTags W (Nat.card (P.Target × J)) A)
    {fee : ℝ} (hf : 0 ≤ fee) (hf' : fee ≤ P.σ.n)
    (geom : ∀ p : ColdPrice K, Label.Five p (Numeric.scene P.σ) (helpersField r W S)
      (targetField r W S false) (P.Target × J) Y P.X fee)
    {primes : Finset ℕ} (hp : ∀ p ∈ primes, Nat.Prime p)
    (mass : exp (500 * P.X) * weight P T ≤ (P.prec T : ℝ) * ∑ p ∈ primes, log p)
    (matchCols : Matches P T E primes W S)
    {a : ℝ} {d : ℤ} (bud : Entries T W S a d)
    (size : Numeric.Adequate P T (Nat.card (Full r O U H))) :
    False := by
  let g := Numeric.scene P.σ
  let χ := P.X
  obtain ⟨Hcold, menu, recov⟩ := exists_recovery K
  obtain ⟨hlo, hhi, hz, hl, hr⟩ := geom Hcold
  have hm : exp (500 * P.X) * weight P T ≤ log |(modulus P T primes : ℝ)| := by
    rwa [Numeric.modulus_log hp]
  have hu (i : Helpers P) : Bound ((↑(1 : 𝓞 K) : K) • helpersField r W S i)
      (5 * weight P T) := by
    rw [show ((1 : 𝓞 K) : K) = 1 from rfl, one_smul]
    exact (helper_bound r bud i).mono (Numeric.helper_limit ..)
  have hd : Bound ((↑(1 : 𝓞 K) : K) • (targetField r W S false - targetField r W S true))
      (5 * weight P T) := by
    rw [show ((1 : 𝓞 K) : K) = 1 from rfl, one_smul]
    exact (target_bound r bud).mono (Numeric.target_limit ..)
  have hζ : 0 < P.σ.zeta / 5 := div_pos P.σ.zeta_pos (by norm_num)
  have hζ' : P.σ.zeta / 5 ≤ 1 := by linarith only [P.σ.zeta_le_one]
  have gain : 100 * g.gap * χ ≤ Numeric.saving P.σ * χ :=
    mul_le_mul_of_nonneg_right (Numeric.err P.σ) (Numeric.large_X P).le
  refine (Numeric.fee_small P.σ hf').not_ge ?_
  refine g.finite_comparison (x := log (Nat.card (minus r)))
    (y := log (Nat.card (list r))) (z := log (Nat.card (plus r)) + log (Nat.card Y))
    (b := log (Nat.card (P.Target × J))) (χ := P.X) (σ := P.σ.n * P.σ.S ^ 5)
    (ε := Numeric.saving P.σ * χ) (fee := fee)
    menu recov (helpersField r W S) (targetField r W S false) (targetField r W S true) i₀
    (Numeric.geom P.σ).1 (Numeric.large_X P) hf hlo hhi hz hl hr
    (modulus P T primes) (Numeric.exponent P.X) size.scale hζ hζ' (Numeric.helper_nonneg ..)
    size.card (size.marked (Z := Full r O U H)) 1 one_ne_zero hu hd
    (Numeric.power_budget P.σ) (Numeric.mass_cost P T hm)
    (global_match r hp matchCols) 1 1 one_ne_zero one_ne_zero ?_ ?_
    (Numeric.total_cost P T bud.cost) d (Numeric.total_gain P T bud.gain) ?_
    gain (Numeric.test_premium P.σ) (Numeric.cost_small P.σ hf') (Numeric.short P.σ hf') ?_
  · intro i
    rw [one_smul]
    exact helper_bound r bud i
  · rw [one_smul]
    exact first_bound r bud
  · intro w x
    rw [one_mul]
    exact second_bound r bud w x
  · intro A hA hsize
    exact admits r g W S mom z expr cert A hA (tags A hsize)
      (Numeric.geom P.σ).2.2.2.2.2 _ _

end Readout

end Consecutive.Price
end
end
end FilePriceImpossible
