import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.JetCounting.ExponentialMoment
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Assembly.Estimates
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Assembly.Plan
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Certificate
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Decoder.Group
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Polar
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Probes
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.Bounds
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.Defs
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Zero.Statement
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.JetCounting.SimplexConcentration
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.JetCounting.TypicalMonomials
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.WittTransition.Filtration
import Conjectures.Erdos.P388.Part003
import Conjectures.Erdos.P388.Part012
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Computability.Partrec
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.RingTheory.MvPolynomial.Homogeneous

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

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Real

lemma positive_fiber {α β : Type} (g : α → β) {f : α → ℝ} {x : ℝ}
    (h : HasSum f x) (hx : 0 < x) :
    ∃ b, 0 < ∑' a : {a // g a = b}, f a := by
  by_contra! hn
  exact hx.not_ge ((h.tsum_fiberwise g).nonpos hn)

lemma condition {α β : Type} (w : α → β) (f : β → ℝ) (g : α → ℝ) {c : ℝ}
    (h : Tilt (fun a => f (w a)) g c) :
    ∃ b, ∃ _ : Fintype {a // w a = b},
      0 < ∑ a : {a // w a = b}, (c + 1 - exp (g a)) := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h
  obtain ⟨b, hb⟩ := positive_fiber w ((hx'.mul_left (c+1)).sub hy') (by linarith)
  have : Finite {a // w a = b} := by
    by_contra! hinf
    apply exp_ne_zero (f b)
    rw [← summable_const_iff (β := {a // w a = b})]
    refine (hx'.summable.subtype (fun a => w a = b)).congr fun a => ?_
    exact congrArg (fun y => exp (f y)) a.property
  let := Fintype.ofFinite {a // w a = b}
  refine ⟨b, inferInstance, (mul_pos_iff_of_pos_left (exp_pos (f b))).mp ?_⟩
  rw [Finset.mul_sum]
  rw [tsum_fintype] at hb
  apply lt_of_lt_of_eq hb
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [a.property, exp_add]
  ring

variable {I : Type} [Fintype I] {m p : ℕ} {D q : ℝ}

def proj (t : ℕ) : {x : Exps I m × ℕ // total p x = t} ↪ Exps I m where
  toFun x := x.val.1
  inj' := by
    rintro ⟨⟨e, n⟩, hn⟩ ⟨⟨f, l⟩, hl⟩ (hef : e = f)
    subst f
    have : n = l := Nat.add_left_cancel (hn.trans hl.symm)
    subst l
    rfl

lemma moment_grid (I : Type) [Fintype I] (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    ∃ E : ℝ, ∃ g : Finset (Exps I m),
      (∀ e, e ∈ g ↔ shiftEn p e ≤ E) ∧
      0 < ∑ e ∈ g, (bound I + 1 - exp (q/2 * err p D E e)) := by
  obtain ⟨t, inst, h⟩ := condition (total p) (fun t => -q * t) _
    (tilt_total (I := I) hp hq small hD)
  refine ⟨t, Finset.univ.map (proj (p := p) t), ?_, ?_⟩
  · intro e
    rw [Finset.mem_map, ← cast_natEnergy, Nat.cast_le]
    constructor
    · rintro ⟨⟨⟨e, n⟩, h⟩, _, rfl⟩
      exact (Nat.le_add_right _ n).trans h.le
    · rintro h
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
      exact ⟨⟨(e, n), hn.symm⟩, Finset.mem_univ _, rfl⟩
  · rw [Finset.sum_map]
    apply lt_of_lt_of_eq h
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [x.property]
    rfl

variable {a b c τ θ B : ℝ}

lemma charge {x z : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * B ≤ c - a) (hx : x ≤ θ * z) (y : ℝ) (hy : 1 ≤ y + θ * exp z) :
    (a+c) * θ * (B - exp z) ≤ c * y - a * exp x := by
  have hexp : exp x ≤ 1 + θ * exp z := by
    apply (exp_le_exp.mpr hx).trans
    have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ z)
      (sub_nonneg.mpr hθ') hθ.le (sub_add_cancel _ _)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
    exact h.trans (add_le_add_left (sub_le_self _ hθ.le) _)
  have h₁ := mul_le_mul_of_nonneg_left hy hc.le
  have h₂ := mul_le_mul_of_nonneg_left hexp ha
  linarith

lemma charge_err {r : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * B ≤ c - a) (hq : 0 < q) (hD : 0 < D)
    (hb : b ≤ θ * (q*D) / 2) (hτ : 1 ≤ θ * (q*D) / 2 * τ) (hr : 0 ≤ r) :
    (a+c) * θ * (B - exp (q/2 * r)) ≤
      c * (if r ≤ τ*D then 1 else 0) - a * exp (b * (r / D)) := by
  apply charge ha hc hθ hθ' hcost
  · calc
      _ ≤ θ * (q*D) / 2 * (r / D) := by gcongr
      _ = _ := by field_simp
  · split
    · exact le_add_of_nonneg_right (by positivity)
    · next hr =>
      rw [zero_add]
      calc
        _ ≤ θ * (q/2 * (τ*D)) := hτ.trans_eq (by ring)
        _ ≤ θ * (q/2 * r) := by gcongr; exact le_of_not_ge hr
        _ ≤ _ := by
          gcongr
          exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

lemma concentrated_of_rate (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * (bound I + 1) ≤ c - a)
    (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (rate : q * D = oddH m)
    (hb : b ≤ θ * oddH m / 2) (hτ : 1 ≤ θ * oddH m / 2 * τ) :
    Concentrated I m p D b τ a c := by
  obtain ⟨E, g, hg, hpos⟩ := moment_grid I hp hq small rate
  refine ⟨E, g, hg, ?_⟩
  have count : ((good g p D E τ).card : ℝ) =
      ∑ e ∈ g, if err p D E e ≤ τ * D then (1 : ℝ) else 0 := by
    rw [good, ← Finset.sum_filter]
    simp
  rw [count, ← sub_pos, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply lt_of_lt_of_le (mul_pos (show 0 < (a+c)*θ by positivity) hpos)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  rw [← rate] at hb hτ
  apply charge_err ha hc hθ hθ' hcost hq hD hb hτ
  exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sub_nonneg.mpr ((hg e).mp he))
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Lists
section FileLists
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open NumberField Filter OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt

def Certified (σ : Scale) (s : ℕ) [NeZero s] {Axis K : Type} [Field K] [NumberField K]
    (z : Fin σ.N → Axis → 𝓞 K) (T : ℕ) (d : ProbeData K σ) {p : ℕ} [Fact p.Prime]
    (red : 𝓞 K →+* W p s (ZMod p)) : Prop :=
  ∀ target : Fin σ.N,
    HasCert
      (fun i x => red (z i x))
      (fun i l => (d.probe i l).map (W.base.comp red))
      d.first target
      (σ.Cstar * T * (p : ℝ) ^ (s - 1))
      (σ.rho * T * (p : ℝ) ^ (s - 1))

def GivesProbes (σ : Scale) (s : ℕ) [NeZero s] {Axis K : Type} [Field K] [NumberField K]
    (z : Fin σ.N → Axis → 𝓞 K) (H : Fin σ.N → ℝ) : Prop :=
  ∃ growth : ℕ, ∃ᶠ T : ℕ in atTop,
    ∃ d : ProbeData K σ,
      (∀ i, d.h i = T * H i) ∧
      Fintype.card d.Row ≤ T ^ growth ∧
      Fintype.card d.Col ≤ T ^ growth ∧
      ∃ᶠ p : ℕ in atTop,
        ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* W p s (ZMod p)),
          Certified σ s z T d red

def NoList (σ : Scale) (s : ℕ) [NeZero s] (u : ℝ) (k : ℕ) (Axis : Type) : Prop :=
  ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K]
    (z : Fin σ.N → Axis → 𝓞 K) (H : Fin σ.N → ℝ),
    (∀ i j, i < j → σ.separation * H i ≤ H j) →
    (∀ i, ∃ (L : Type) (_ : Field L) (_ : NumberField L)
      (f : 𝓞 L →+* 𝓞 K) (y : Axis → 𝓞 L),
      (∀ x, f (y x) = z i x) ∧
      (∀ x (v : InfinitePlace L), v (y x : L) ≤ Real.exp (2 * H i / k)) ∧
      C * cost u L ≤ H i) →
    ¬ GivesProbes σ s z H

def ListObstruction : Prop :=
  ∀ (s : ℕ) [NeZero s], 10 ^ 6 ≤ s →
    ∀ u : ℝ, 0 < u →
      ∀ᶠ S : ℝ in atTop, ∀ᶠ k : ℕ in atTop,
        ∀ (Axis : Type) [Fintype Axis] [DecidableEq Axis] [Nonempty Axis] (n₀ : ℕ),
          ∃ σ : Scale, σ.S = S ∧ n₀ ≤ σ.n ∧ NoList σ s u k Axis

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end
end FileLists

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.MatchedScales
section FileMatchedScales
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open HorizontalPacket NumberField OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Witt Real Filter OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Assembly (Fits)

variable {σ : Scale} {d T q : ℕ}

private theorem degree (f : Fits σ T q) :
    σ.Cstar * T ≤ σ.n * (q : ℝ) / 10000 := by
  have hS := σ.S_pos
  have h : σ.Cstar * (2 * σ.gamma) ≤ 1 / 10000 := by
    unfold Scale.Cstar Scale.gamma
    field_simp
    linarith [σ.hS]
  calc
    _ ≤ σ.Cstar * (2 * σ.gamma * σ.n * q) :=
      mul_le_mul_of_nonneg_left f.hi σ.Cstar_pos.le
    _ = σ.Cstar * (2 * σ.gamma) * (σ.n * (q : ℝ)) := by ring
    _ ≤ (1 / 10000) * (σ.n * (q : ℝ)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

private theorem radius (hd : d ≤ σ.S) (f : Fits σ T q) :
    (σ.a + σ.beta * (4 * (d : ℝ)^2)) * σ.n * q ≤ σ.rho * T := by
  have hS := σ.S_pos
  have h₁ : σ.a + σ.beta * (4 * (d : ℝ)^2) ≤
      σ.a + σ.beta * (4 * σ.S^2) := by
    have := σ.beta_pos
    gcongr
  have h₂ : σ.a + σ.beta * (4 * σ.S^2) ≤ σ.rho * σ.gamma := by
    unfold Scale.a Scale.beta Scale.rho Scale.gamma
    field_simp
    nlinarith [σ.hS]
  calc
    _ ≤ σ.rho * σ.gamma * σ.n * q := by
      gcongr
      exact h₁.trans h₂
    _ = σ.rho * (σ.gamma * σ.n * q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left f.lo σ.rho_pos.le

variable {s : ℕ} [NeZero s] {S : Shape d s}

theorem packet_aspect {p : ℕ} [Fact p.Prime] [NeZero d] {P : Packet (Reduct d s p) p}
    (hd : d ≤ σ.S) (strong : Supports S P σ.a q) :
    log (Fintype.card P.V) ≤ σ.S^5 + log (Fintype.card P.B) := by
  have hV : 0 < (Fintype.card P.V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hB : 0 < (Fintype.card P.B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hS := σ.S_pos
  have ha := σ.a_pos
  have hs : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have bound : log (8 * (d : ℝ)^2 / σ.a) ≤ σ.S^2 := by
    calc
      _ ≤ log (σ.S^10) := by
        apply log_le_log (by positivity)
        rw [div_eq_mul_one_div, σ.inv_a]
        calc
          _ ≤ 8 * σ.S^2 * σ.S^7 := by gcongr
          _ = 8 * σ.S^9 := by ring
          _ ≤ _ := σ.mul_power_le (by norm_num) (by decide)
      _ = 10 * log σ.S := by rw [log_pow]; norm_num
      _ ≤ 10 * σ.S^1 := by rw [pow_one]; linarith [log_le_sub_one_of_pos hS]
      _ ≤ _ := σ.mul_power_le (by norm_num) (by decide)
  apply le_trans (log_le_log hV strong.dim)
  rw [log_mul (by positivity) hB.ne', log_pow, Nat.cast_pow]
  gcongr
  calc
    _ ≤ (d : ℝ)^3 * σ.S^2 := by
      exact mul_le_mul_of_nonneg_left bound (by positivity)
    _ ≤ σ.S^3 * σ.S^2 := by gcongr
    _ = _ := by ring

theorem packet_size {P : Families d s} (strong : P.Strong S σ.a q) :
    ∃ e : ℕ, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Fintype.card (P p).V ≤ p^e := by
  use (d + 1) * d^3
  filter_upwards [eventually_ge_atTop (4 * d^2 * q + 1)] with p hp
  intro inst
  apply (strong p).pop.trans
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_succ' p d]
  calc
    _ ≤ (4 * d^2 * q + 1) * p^d := by
      rw [add_mul, one_mul]
      gcongr
      exact one_le_pow₀ (by omega)
    _ ≤ _ := Nat.mul_le_mul_right _ hp

theorem masked_decode [NeZero d] {Axis K M : Type} [Fintype Axis] [Field K] [NumberField K]
    {A : Fin σ.n → Axis → ℤ} {z : Fin σ.N → Axis → 𝓞 K}
    {y : Fin σ.N → Fin σ.n → 𝓞 K} {P : Families d s}
    (mom : Polar.Moments A) (expr : ∀ i j, y i j = ∑ x, (A j x : 𝓞 K) * z i x)
    (hd : d ≤ σ.S) (f : Fits σ T q)
    (robust : ∀ (p : ℕ) [Fact p.Prime], Robust (P p) σ.a q)
    (mask : M → G d (𝓞 K)) (probes : ProbeData K σ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (red : 𝓞 K →+* W p s (ZMod p)),
      Certified σ s z T probes red →
      HasDecode σ.beta (fun i l => (probes.probe i l).map (W.base.comp red)) probes.first
        (P p).π (fun i j m => (P p).F (Unitriangular.map red (mask m * central d (y i j)))) := by
  filter_upwards [Polar.polar mom (NeZero.pos s) f.two_le_q] with p hp
  intro inst red cert
  simp_rw [map_mul, map_central, expr, map_sum, map_mul, map_intCast]
  intro target m
  obtain ⟨pol⟩ := @hp inst
  rw [Fintype.card_fin] at pol
  exact robust p pol cert (by positivity) (by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (degree f) (by positivity))
    σ.beta_pos.le
    (mul_le_mul_of_nonneg_right (radius hd f) (by positivity))
    target (fun j => Unitriangular.map red (mask (m j)))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end
end FileMatchedScales

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.SharedFactors
section FileSharedFactors
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

section
variable {p s : ℕ} [Fact p.Prime] {α β R : Type} [Fintype α] [CommRing R]

def pull (m : Matrix α α (W p s R)) :
    WP α s R →ₐ[R] WP α s R :=
  waeval <| (m.map (W.map C)).mulVec wx

structure IsTarget [DecidableEq α] [NeZero s] (E : ℕ)
    (M : β → (Matrix α α (W p s R))ˣ) (ρ D : ℝ)
    (f : WP α s R) : Prop where
  deg : Deg (wt p) D f
  order (b : β) (r : α → ℕ) (hr : ∀ j, r j ≤ E)
    {σ : Type} {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (G : W p s (MvPolynomial σ R))
    (Y Δ : α → W p s (MvPolynomial σ R))
    (hG : Low w 1 (W.base G))
    (hΔ : ∀ j, WLow w (E + s) (Δ j)) :
    let t : ℝ := ↑(∑ j, r j)
    Low w (((t - 1) / Fintype.card α - t / E + (E + s) * ρ) * D)
      (waeval (fun j => G ^ r j * Y j + Δ j) (pull (M b).val f))

end

open Filter

def Avoids {s p : ℕ} [NeZero s] [Fact p.Prime] {α β : Type}
    [Fintype α] [DecidableEq α] (E T₀ : ℕ)
    (M : β → (Matrix α α (W p s (ZMod p)))ˣ) (ρ : ℝ)
    (P : MvPolynomial α (ZMod p)) : Prop :=
  ∀ x : α → W p s (ZMod p), eval (W.base ∘ x) P ≠ 0 →
    ∀ T : ℕ, T₀ ∣ T →
      ∃ f, IsTarget E M ρ (T * (p : ℝ) ^ (s - 1)) f ∧ waeval x f ≠ 0

def WittPolynomialBound (deg : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (α β : Type) [Fintype α] [DecidableEq α] [Nontrivial α] [Fintype β],
    let d := deg (Fintype.card α) (Fintype.card β)
    Computable d ∧ ∀ E : ℕ, 10 * Fintype.card α ≤ E →
      ∃ s T₀ : ℕ, ∃ ρ : ℝ,
        10 ^ 6 ≤ s ∧ 0 < T₀ ∧ 0 < ρ ∧ ρ ≤ 1 / (10 * E) ∧
          ∀ [NeZero s], ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime]
          (M : β → (Matrix α α (W p s (ZMod p)))ˣ),
            ∃ P : MvPolynomial α (ZMod p),
              P ≠ 0 ∧ P.IsHomogeneous (d E) ∧ Avoids E T₀ M ρ P

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end
end FileSharedFactors

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Exponents
section FileExponents
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

variable {α : Type} [Fintype α] {p m B : ℕ}

def above (e : Exps α (m+1)) : Exps α m :=
  Finsupp.equivFunOnFinite.symm (fun a => e (a.1,a.2.succ))

def plug (x : Exps α m × (α → Fin B)) : Exps α (m+1) :=
  Finsupp.equivFunOnFinite.symm fun a =>
    Fin.cases (x.2 a.1).val (fun j => x.1 (a.1,j)) a.2

lemma above_plug (x : Exps α m × (α → Fin B)) : above (plug x) = x.1 := by
  ext ⟨i,j⟩
  simp [plug, above]

lemma base_plug (x : Exps α m × (α → Fin B)) (i : α) :
    plug x (i,0) = (x.2 i).val := by
  simp [plug]

lemma plug_inj : Function.Injective (plug (α:=α) (m:=m) (B:=B)) := by
  intro x y h
  refine Prod.ext ?_ (funext fun i => Fin.ext ?_)
  · rw [← above_plug, ← above_plug y, h]
  · rw [← base_plug, ← base_plug, h]

section
lemma box (s : Finset (Exps α m)) (B : ℕ) :
    ∃ t : Finset (Exps α (m+1)), t.card = s.card * B ^ Fintype.card α ∧
      ∀ e, e ∈ t ↔ above e ∈ s ∧ ∀ i, e (i,0) < B := by
  classical
  refine ⟨(s ×ˢ Finset.univ).image (plug (B:=B)), ?_, fun e => ?_⟩
  · rw [Finset.card_image_of_injective _ plug_inj, Finset.card_product, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [above_plug]
    refine ⟨(Finset.mem_product.mp hx).1, fun i => ?_⟩
    rw [base_plug]
    exact (x.2 i).isLt
  · rintro ⟨he, hb⟩
    refine ⟨(above e, fun i => ⟨_, hb i⟩),
      Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩, ?_⟩
    ext ⟨i,j⟩
    cases j using Fin.cases <;> simp [plug, above]

def en {s : ℕ} (p : ℕ) (a : α × Fin s) : ℝ :=
  ↑(2 * a.2.val - 1 : ℕ) * wt p a

lemma en_above (e : Exps α (m+1)) :
    weight (en p) e = shiftEn p (above e) := by
  have h (j : ℕ) : 2 * (j + 1) - 1 = 2*j+1 := by omega
  simp [shiftEn, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type,
    Fin.sum_univ_succ, en, wt, above, h]

lemma scaledWt_above (v : α → ℝ) (e : Exps α (m+1)) :
    weight (scaledWt p v) e =
      ∑ i, v i * (e (i,0) + rowWt p i (above e)) := by
  classical
  simp [rowWt, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type,
    Fin.sum_univ_succ, scaledWt, wt, above]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm _ (v i), mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)

lemma wt_above (e : Exps α (m+1)) :
    weight (wt p) e = ∑ i, (e (i,0) + rowWt p i (above e)) := by
  have : scaledWt (s:=m+1) p (fun _ : α => 1) = wt p := by
    funext a
    rw [scaledWt, one_mul]
  rw [← this, scaledWt_above]
  simp only [one_mul]

end

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end FileExponents

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Degree
section FileDegree
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Zero

def coarse (n : ℕ) := (2 * 3 ^ 5) ^ n * 2 + 1

def slots (n k Q : ℕ) : ℕ :=
  3 ^ (20 + 4 * k * ((2*Q+1) * coarse n))

def tests (n b E : ℕ) := b * (n * (E + 1) ^ n + 1)

def dilation (n E : ℕ) := (E + 1) * (n * (10*E + 2)) + 1

def number (n b E : ℕ) :=
  slots n (10*E) (tests n b E * dilation n E ^ n)

def buffer (E m : ℕ) := 2*(E + (m+1)) + m^3

def unitScale (n E m : ℕ) := n * (10*E + 2) * buffer E m

def exceptionalDegree (n b E : ℕ) :=
  (rise n)^[number n b E] (unitScale n E (number n b E))

open Primrec in
lemma primrec_exceptionalDegree {X : Type} [Primcodable X] {n b e : X → ℕ}
    (hn : Primrec n) (hb : Primrec b) (he : Primrec e) :
    Primrec (fun x => exceptionalDegree (n x) (b x) (e x)) := by
  have pow := Primrec₂.unpaired'.mp Nat.Primrec.pow
  let m x := number (n x) (b x) (e x)
  have k := nat_mul.comp (.const 10) he
  have g := nat_mul.comp hn (nat_add.comp k (.const 2))
  have L := nat_add.comp (nat_mul.comp (nat_add.comp he (.const 1)) g) (.const 1)
  have H := nat_mul.comp hb (nat_add.comp
    (nat_mul.comp hn (pow.comp (nat_add.comp he (.const 1)) hn)) (.const 1))
  have q := nat_mul.comp H (pow.comp L hn)
  have c := nat_add.comp (nat_mul.comp (pow.comp (.const (2 * 3^5)) hn) (.const 2)) (.const 1)
  have hm : Primrec m :=
    pow.comp (.const 3) (nat_add.comp (.const 20) (nat_mul.comp (nat_mul.comp (.const 4) k)
      (nat_mul.comp (nat_add.comp (nat_mul.comp (.const 2) q) (.const 1)) c)))
  have hT : Primrec (fun x => unitScale (n x) (e x) (m x)) :=
    nat_mul.comp g (nat_add.comp
      (nat_mul.comp (.const 2) (nat_add.comp he (nat_add.comp hm (.const 1))))
      (pow.comp hm (.const 3)))
  have hr : Primrec (fun y : X × ℕ => rise (n y.1) y.2) := by
    have j : Primrec jump := nat_mul.comp (nat_add.comp .id (.const 1)) .id
    exact nat_mul.comp (nat_mul.comp (.const 2) (nat_add.comp (hn.comp .fst) (.const 1)))
      ((hn.comp .fst).nat_iterate .snd (j.comp .snd).to₂)
  exact hm.nat_iterate hT hr.to₂

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end FileDegree

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Concentration
section FileConcentration
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

lemma slots_ge (n k Q : ℕ) : 10 ^ 6 ≤ slots n k Q := by
  unfold slots
  apply le_trans (show 10^6 ≤ 3^20 from by norm_num)
  gcongr
  · norm_num

variable {α : Type} [Fintype α] {m p k B Q : ℕ}

lemma exp_le_three : Real.exp 1 ≤ 3 :=
  Real.exp_one_lt_d9.le.trans (by norm_num)

lemma bound_le : bound α + 1 ≤ coarse (Fintype.card α) := by
  have h := Real.exp_nat_mul 1 5
  rw [mul_one, Nat.cast_ofNat] at h
  unfold bound coarse
  rw [h]
  push_cast
  gcongr
  calc
    _ ≤ 2 * (3 : ℝ)^5 := by gcongr; exact exp_le_three
    _ ≤ _ := by norm_num

lemma le_oddH (n : ℕ) : 1/2 * n ≤ oddH (3 ^ n) := by
  have h : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact exp_le_three
  calc
    _ ≤ 1/2 * Real.log ↑(3 ^ n : ℕ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      gcongr
      exact le_mul_of_one_le_right (by positivity) h
    _ ≤ 1/2 * harmonic (3 ^ n) := by
      gcongr
      simpa only [Nat.floor_natCast] using log_le_harmonic_floor ↑(3 ^ n : ℕ) (by positivity)
    _ ≤ _ := by
      unfold harmonic
      push_cast
      rw [Finset.mul_sum, oddH, Fin.sum_univ_eq_sum_range (fun j => 1 / (2*(j : ℝ)+1))]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← one_div, div_mul_div_comm, one_mul]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma oddH_le : oddH m ≤ m := by
  calc
    _ ≤ ∑ _ : Fin m, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left (by positivity)
    _ = _ := by simp

lemma concentrate_aux (hp : 0 < p) (hk : 0 < k) {R : ℝ} (hR : 1 ≤ R)
    (hc : (2*Q+1) * (bound α + 1) ≤ R)
    (hm : (2 : ℝ) * k * R ≤ oddH m)
    (hB : (m : ℝ) ^ 3 * (p : ℝ) ^ m ≤ B) :
    Concentrated α m p (k * (B : ℝ)) 0 (1 / k) Q (Q + 1) := by
  have : 0 < R := zero_lt_one.trans_le hR
  have hH : 0 < oddH m := lt_of_lt_of_le (by positivity) hm
  have : (0 : ℝ) < m := hH.trans_le oddH_le
  have : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB
  have hD : 0 < k * (B : ℝ) := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine concentrated_of_rate (θ := 1/R) (by positivity) (by positivity) (by positivity)
    ((div_le_one (by positivity)).mpr hR) ?_ hp (div_pos hH hD) hD ?_
    (div_mul_cancel₀ _ hD.ne') (by positivity) ?_
  · field_simp
    linarith
  · field_simp
    calc
      _ ≤ (m : ℝ) * m^2 * (p : ℝ)^m := by gcongr; exact oddH_le
      _ = (m : ℝ)^3 * (p : ℝ)^m := by ring
      _ ≤ _ := hB.trans (le_mul_of_one_le_left (by positivity) hk1)
  · field_simp
    linarith

lemma concentrate (hp : 0 < p) (hk : 0 < k) (hm : m = slots (Fintype.card α) k Q)
    (hB : m ^ 3 * p ^ m ≤ B) :
    Concentrated α m p (k * (B : ℝ)) 0 (1 / k) Q (Q + 1) := by
  refine concentrate_aux hp hk (R := (2*(Q : ℝ)+1) * coarse (Fintype.card α)) ?_ ?_ ?_
    (by exact_mod_cast hB)
  · unfold coarse
    push_cast
    apply one_le_mul_of_one_le_of_one_le
    all_goals exact le_add_of_nonneg_left (by positivity)
  · exact mul_le_mul_of_nonneg_left bound_le (by positivity)
  · rw [hm, slots]
    refine le_trans ?_ (le_oddH _)
    push_cast
    linarith

lemma grid (hp : 0 < p) (hk : 0 < k) (hm : m = slots (Fintype.card α) k Q)
    (hB : m ^ 3 * p ^ m ≤ B) :
    ∃ cut : ℝ, ∃ ok bad : Finset (Exps α m),
      Q * bad.card < ok.card ∧
      (∀ e, shiftEn p e ≤ cut ↔ e ∈ ok ∨ e ∈ bad) ∧
      ∀ e ∈ ok, ∀ i : α, |rowWt p i e - k * B| ≤ B := by
  classical
  obtain ⟨cut, g, hg, hc⟩ := concentrate hp hk hm hB
  let ok := good g p (k * (B : ℝ)) cut (1 / k)
  have sub : ok ⊆ g := Finset.filter_subset _ _
  refine ⟨cut, ok, g \ ok, ?_, ?_, ?_⟩
  · have : Q * g.card < (Q + 1) * ok.card := by
      simp only [zero_mul, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
      rwa [← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rwa [← Finset.card_sdiff_add_card_eq_card sub, mul_add, add_mul, one_mul, add_comm (Q * ok.card), Nat.add_lt_add_iff_right] at this
  · intro e
    rw [← hg, ← Finset.mem_union, Finset.union_sdiff_of_subset sub]
  · intro e he i
    obtain ⟨heg, he⟩ := Finset.mem_filter.mp he
    rw [err, one_div, inv_mul_cancel_left₀ (by positivity : (k:ℝ) ≠ 0)] at he
    apply le_trans _ ((le_add_of_nonneg_right (sub_nonneg.mpr ((hg e).mp heg))).trans he)
    unfold dev
    apply Finset.single_le_sum (f := fun j => |rowWt p j e - k * B|) (fun _ _ => abs_nonneg _)
    exact Finset.mem_univ i

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end FileConcentration

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Divisibility
section FileDivisibility
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} [Fact p.Prime] [NeZero s] {α σ R : Type} [CommRing R]

variable [DecidableEq α]

variable (p) in

def share (i : α) (r : α → ℕ) : WP α s R →ₐ[R] WP α s R :=
  waeval (p := p) fun j => wx i ^ r j * (if j = i then 1 else wx j)

def baseWt (i : α) (a : α × Fin s) : ℝ :=
  if a = (i, 0) then 1 else 0

variable {w : σ → ℝ} {i : α} {r : α → ℕ}
  {f : WP α s R} {d : ℝ}

lemma low_of_share (hf : Low (baseWt i) d (share p i r f)) (hw : ∀ a, 0 ≤ w a)
    (G : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G))
    (x : α → W p s (MvPolynomial σ R))
    (hi : x i = G ^ r i) (hdiv : ∀ j, G ^ r j ∣ x j) :
    Low w d (waeval x f) := by
  choose Y hY using hdiv
  let z := fun j => if j = i then G else Y j
  rw [show waeval x f = waeval z (share p i r f) by
    rw [share, algHom_waeval]
    refine waeval_congr (fun j => ?_) f
    rw [map_mul, map_pow, map_waeval_wx]
    by_cases hj : j = i
    · subst j; simpa [z] using hi
    · simpa [hj, z] using hY j]
  refine hf.waeval fun j a => ?_
  unfold baseWt
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simpa only [z, ↓reduceIte, W.base_apply] using hG
  · exact Low.any hw

inductive Var (α : Type)
  | g
  | y (j : α)
  | δ (j : α)

open Var

def pack {A : Type} (G : A) (Y Δ : α → A) : Var α → A
  | g => G
  | y j => Y j
  | δ j => Δ j

def charge (p k : ℕ) : Var α × Fin s → ℝ
  | (g, a) => if a = 0 then 1 else 0
  | (y _, _) => 0
  | (δ _, a) => k * (p : ℝ) ^ a.val

variable {k : ℕ}

omit [Fact p.Prime] [DecidableEq α] in
lemma charge_nonneg (v : Var α × Fin s) : 0 ≤ charge p k v := by
  unfold charge; split
  · split <;> positivity
  · exact le_rfl
  · positivity

omit [DecidableEq α] in
lemma low_g :
    Low (charge p k) 1 (W.base (wx (p := p) (s := s) (R := R) (g (α := α)))) := by
  rw [base_wx]; exact Low.X (by simp [charge])

omit [DecidableEq α] in
lemma low_specialize {q : WP (Var α) s R} (hq : Low (charge p k) d q)
    (hw : ∀ a, 0 ≤ w a)
    (G : W p s (MvPolynomial σ R)) (Y Δ : α → W p s (MvPolynomial σ R))
    (hG : Low w 1 (W.base G)) (hΔ : ∀ j, WLow w k (Δ j)) :
    Low w d (waeval (pack G Y Δ) q) := by
  refine hq.waeval ?_
  rintro (_ | j | j) a
  · change Low w (if a = 0 then 1 else 0) (G.slot a)
    split
    · subst a; exact hG
    · exact Low.any hw
  · exact Low.any hw
  · exact hΔ _ _

open OAI.NumberTheory.ABC.Vanishing

def slide (p : ℕ) (i : α) (r : α → ℕ) : Var α × Fin s → ℕ
  | (y j, a) => if j = i ∧ a = 0 then r j - 1 else r j * p ^ a.val
  | _ => 0

variable [CharP R p]

lemma slide_root (hi : ¬ p ∣ r i) :
    let Y' : α → W p s (WP (Var α) s R) :=
      fun j => W.map (Shear.send (y i, 0) (slide p i r)) (wx (y j))
    ∃ v, Y' i = v ^ r i ∧ ∀ j, v ^ r j ∣ Y' j := by
  intro Y'
  let U : W p s (WP (Var α) s R) :=
    W.mk fun a => if a = 0 then 1 else X (y i, a)
  have hU : W.base U = 1 := by simp [W.base_apply, U]
  obtain ⟨u, hu⟩ := Stability.root hi U hU
  have hri : 0 < r i := Nat.pos_of_ne_zero (fun h => hi (h ▸ dvd_zero p))
  have hu' : IsUnit u := by
    have : IsUnit (u ^ r i) := by rw [hu, W.isUnit_iff, hU]; exact isUnit_one
    exact isUnit_of_dvd_unit (dvd_pow_self u hri.ne') this
  let x : W p s (WP (Var α) s R) := W.teich (X (y i, 0))
  have he : Y' i = (x * u) ^ r i := by
    rw [mul_pow, hu]
    refine W.ext fun a => ?_
    rw [show x ^ r i = W.teich ((X (y i, 0)) ^ r i) from (map_pow _ _ _).symm,
      W.slot_teich_mul]
    by_cases ha : a = 0
    · subst a; simp [Y', slide, U, ← pow_succ, Nat.sub_add_cancel hri]
    · simp [Y', slide, U, ha, pow_mul]
  refine ⟨_, he, fun j => ?_⟩
  by_cases hj : j = i
  · subst j; exact he.symm.dvd
  rw [mul_pow]
  have ey : Y' j = x ^ r j * wx (y j) := by
    refine W.ext fun a => ?_
    rw [show x ^ r j = W.teich ((X (y i, 0)) ^ r j) from (map_pow _ _ _).symm,
      W.slot_teich_mul]
    simp [Y', slide, hj, pow_mul]
  rw [ey]
  exact mul_dvd_mul_left _ ((hu'.pow _).dvd)

lemma low_free_formal (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f)) :
    Low (charge p 0) d
      (waeval (fun j => wx (p := p) (R := R) g ^ r j * wx (y j)) f) := by

  apply Stability.low_of_shear (r := slide p i r) (b := (y i, 0)) (v := charge p 0)
  · intro z; rw [show charge p 0 (y i, (0 : Fin s)) = 0 from rfl, mul_zero, add_zero]
  obtain ⟨v, hv, hd⟩ := slide_root (s := s) (R := R) hi
  rw [algHom_waeval]
  simp only [map_mul, map_pow,
    Stability.map_wx_same (r := slide p i r) _ g (fun _ => rfl)]
  refine low_of_share hf charge_nonneg (wx g * v) ?_ _ ?_ ?_
  · rw [map_mul]
    exact low_g.mul_right charge_nonneg
  · rw [mul_pow, ← hv]
  · intro j
    rw [mul_pow]
    exact mul_dvd_mul_left _ (hd j)

lemma low_free (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f))
    (hw : ∀ a, 0 ≤ w a)
    (G : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G))
    (x : α → W p s (MvPolynomial σ R)) (hdiv : ∀ j, G ^ r j ∣ x j) :
    Low w d (waeval x f) := by
  choose Y hY using hdiv
  have h := low_specialize (low_free_formal hi hf) hw G Y 0 hG (fun _ => WLow.zero)
  rw [funext hY]
  simpa only [algHom_waeval, map_mul, map_pow, map_waeval_wx, pack] using h

def shrink (p k : ℕ) : Var α × Fin s → ℕ
  | (δ _, a) => k * p ^ a.val
  | _ => 0

lemma low_translated_formal (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f))
    (hk : ∀ j, s + r j ≤ k + 1) :
    Low (charge p k) d
      (waeval (fun j => wx (p := p) (R := R) g ^ r j * wx (y j) + wx (δ j)) f) := by

  apply Stability.low_of_shear (r := shrink p k) (b := (g, 0)) (v := charge p 0)
  · rintro ⟨(_ | j | j), a⟩ <;> simp [shrink, charge]
  rw [algHom_waeval]
  refine low_free hi hf charge_nonneg _ low_g _ fun j => ?_
  rw [map_add, map_mul, map_pow, Stability.map_wx_same _ g (fun _ => rfl)]
  refine dvd_add (dvd_mul_right _ _) ?_
  let G := wx (p := p) (s := s) (R := R) (g (α := α))
  calc
    _ ∣ W.teich (W.base G) ^ k := Stability.dvd_teich_power _ (hk j)
    _ ∣ _ := by
      refine ⟨wx (δ j), W.ext fun a => ?_⟩
      rw [← map_pow, W.slot_teich_mul]
      simp [shrink, G, pow_mul]

theorem stability (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f))
    (hk : ∀ j, s + r j ≤ k + 1) (hw : ∀ a, 0 ≤ w a)
    {G : W p s (MvPolynomial σ R)} {Y Δ : α → W p s (MvPolynomial σ R)}
    (hG : Low w 1 (W.base G)) (hΔ : ∀ j, WLow w k (Δ j)) :
    Low w d (waeval (fun j => G ^ r j * Y j + Δ j) f) := by
  have h := low_specialize (low_translated_formal hi hf hk) hw G Y Δ hG hΔ
  simpa only [algHom_waeval, map_add, map_mul, map_pow, map_waeval_wx, pack] using h

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end FileDivisibility

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Substitution
section FileSubstitution
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

open OAI.NumberTheory.Vojta.Geometry.Jacobian

variable {α R : Type} {s p E : ℕ} [Fact p.Prime] [CommRing R]
  {d : ℝ} {f : WP α s R}

section
variable [CharP R p]

def degFil (w : α → ℝ) : EnergyFiltration (MvPolynomial α R) where
  has := Deg w
  zero := Deg.zero
  weaken := Deg.mono
  add := Deg.add
  neg := Deg.neg
  one := Deg.one le_rfl
  mul := Deg.mul

def allowance : EnergyFiltration.Allowance where
  val j := ↑(2 * j - 1 : ℕ)
  nn := by norm_num
  mono := by intro i j h; rw [Nat.cast_le]; omega
  supadd := by intro i j; rw [← Nat.cast_add, Nat.cast_le]; omega

def F : EnergyFiltration (W p s (WP α s R)) :=
  (degFil (en p)).witt allowance

lemma F_wx (i : α) : (F (R:=R) (p:=p) (s:=s)).has 0 (wx i) := by
  intro j
  rw [slot_wx, zero_add]
  exact Deg.X le_rfl

lemma F_waeval (hf : Deg (en p) d f)
    {x : α → W p s (WP α s R)} (hx : ∀ i, F.has 0 (x i)) :
    Deg (en p) d (waeval x f) := by
  refine hf.waeval fun i j => ?_
  have h := hx i j
  rw [zero_add] at h
  exact h

lemma en_pull [Fintype α] (m : Matrix α α (W p s R))
    (hf : Deg (en p) d f) : Deg (en p) d (pull m f) := by
  refine F_waeval hf fun i => F.sum fun j _ => ?_
  dsimp only
  rw [← zero_add (0 : ℝ), Matrix.map_apply]
  refine F.mul ?_ (F_wx j)
  intro h
  rw [W.slot_map, zero_add]
  exact Deg.C (mul_nonneg (allowance.nonneg _) (by positivity))

lemma en_share [DecidableEq α] (i : α) (r : α → ℕ)
    (hf : Deg (en p) d f) : Deg (en p) d (share p i r f) := by
  refine F_waeval hf fun j => ?_
  rw [← zero_add (0 : ℝ)]
  apply F.mul
  · simpa only [mul_zero] using F.pow (F_wx (p:=p) (s:=s) (R:=R) i) (r j)
  · split
    · exact F.one
    · exact F_wx j

end

variable [DecidableEq α]

lemma wt_share (i : α) {r : α → ℕ} (hr : ∀ j, r j ≤ E)
    (hf : Deg (wt p) d f) : Deg (wt p) ((E + 1)*d) (share p i r f) := by
  have h : Deg (scaledWt p (fun _ => E + 1)) ((E + 1)*d) f :=
    hf.scaled (by positivity)
  refine h.waeval_scaled fun j => WDeg.mul ((WDeg.wx.pow _).mono ?_) ?_
  · rw [mul_one]
    exact Nat.cast_le.mpr (hr j)
  · split
    · exact WDeg.one.mono zero_le_one
    · exact WDeg.wx

lemma low_share (i : α) {r : α → ℕ}
    (hf : Low (scaledWt p (fun j => r j)) d f) :
    Low (scaledWt p (fun j => if j = i then 1 else 0)) d (share p i r f) := by
  let v : α → ℝ := fun j => if j = i then 1 else 0
  refine hf.waeval_scaled fun j => ?_
  rw [← add_zero ((r j : ℕ) : ℝ)]
  apply WLow.mul
  · have : (r j : ℝ) = r j * v i := by simp [v]
    rw [this]
    exact WLow.wx_scaled.pow _
  · split
    · exact WLow.one
    · rename_i hj
      have : v j = 0 := ite_eq_right hj
      change WLow (scaledWt p v) 0 (wx (R:=R) (s:=s) (p:=p) j)
      rw [← this]
      exact WLow.wx_scaled

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end FileSubstitution
