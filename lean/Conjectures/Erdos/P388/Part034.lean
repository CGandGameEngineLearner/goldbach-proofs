import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Cost.UpperBasic
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Cost.UpperRecovery
import Conjectures.Erdos.P388.Part033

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

-- Runs.PriceMidpoint
section FilePriceMidpoint
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost Flat Flat.Cap Geometry Placement

namespace Stage

variable (g : Stage)

theorem dist_second_AT : dist g.second.A g.second.T = 2 + g.a + 2*g.G := by
  rw [second, dist_horiz (by linarith [g.ha, g.hG])]
  ring

theorem dist_second_AL : dist g.second.A g.second.L = 2 * dist g.A g.L := by
  rw [g.dist_AL]
  simp only [second, L, Scene.dist_pt]
  rw [show (0 - -2 : ℝ)^2 + (g.t - -g.t)^2 = 2^2 * (1 + g.t^2) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem dist_second_MT : dist g.second.M g.second.T = 2 * dist g.M g.T := by
  simp only [second, M, T, Scene.dist_pt]
  rw [show (g.a + 2*g.G - g.a)^2 + (-g.t - g.t)^2 =
    2^2 * ((g.a + g.G - g.a)^2 + (0 - g.t)^2) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem dist_second_LT : dist g.second.L g.second.T = 2 * dist g.L g.P := by
  simp only [second, L, P, Scene.dist_pt]
  rw [show (g.a + 2*g.G - 0)^2 + (-g.t - g.t)^2 =
    2^2 * ((g.G + g.a/2 - 0)^2 + (0 - g.t)^2) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem second_eval : g.second.evals = {g.L, g.M, g.second.T} := by
  ext
  simp [Placement.evals, second]

theorem second_eval_width :
    width g.second.evals = (g.a + 2 * dist g.M g.T + 2 * dist g.L g.P) / 2 := by
  rw [g.second_eval, width_triangle, perim3, g.dist_LM, dist_comm g.second.T g.L]
  change (g.a + dist g.second.M g.second.T + dist g.second.L g.second.T) / 2 = _
  rw [g.dist_second_MT, g.dist_second_LT]

theorem eval_midpoint : width g.first.evals + width g.second.evals =
    2 * width g.base.evals := by
  change width g.first.evals + width g.second.evals = 2 * width g.evals
  rw [g.first_eval_width, g.second_eval_width, g.eval_width, g.dist_PT, dist_comm g.P g.L]
  ring

theorem ref_midpoint (x y z u v : ℝ) :
    g.first.ref x y z u v + g.second.ref x y z u v = 2 * g.base.ref x y z u v := by
  rw [first_ref, Placement.ref, dist_second_AL, dist_second_MT, dist_second_AT,
    show dist g.second.L g.second.M = g.a from g.dist_LM, Placement.ref,
    show dist g.base.L g.base.M = g.a from g.dist_LM,
    show dist g.base.A g.base.T = 1 + g.a + g.G from g.dist_AT,
    show dist g.base.A g.base.L = dist g.A g.L from rfl,
    show dist g.base.M g.base.T = dist g.M g.T from rfl]
  have hw := g.eval_midpoint
  rw [g.first_eval_width] at hw
  linear_combination u * hw

end Stage

namespace Placement

def sitesMap (p : Placement) : Fin 5 → Plane := ![p.A,p.L,p.M,p.P,p.T]

def stencil (I C A D V B R F : Type) : Layout (Fin 5) (Output I C A D V B R F) :=
  ((Layout.atom 2 (Tag I)).prod ((Layout.atom 2 C).prod
    (((Layout.atom 0 A).prod ((Layout.atom 1 D).prod ((Layout.atom 1 V).prod
      ((Layout.atom 3 V).prod (Layout.atom 4 B))))).prod (Layout.atom 4 R)))).prod
    (Layout.wire 0 4 F)

theorem map_stencil (p : Placement) (I C A D V B R F : Type) :
    (stencil I C A D V B R F).map p.sitesMap = p.output I C A D V B R F := by
  simp only [sitesMap, stencil, Layout.map_prod, Layout.map_atom, Layout.wire]
  rfl

end Placement

namespace Stage

variable (g : Stage)

theorem sites_midpoint : (2 : ℝ)⁻¹ • g.second.sitesMap +
    (2 : ℝ)⁻¹ • g.first.sitesMap = g.base.sitesMap := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [first, second, base, sitesMap, A, L, M, P, T, pt, Scene.pt] <;> ring

variable {K I C A D V B R F : Type} [Field K] [Finite I] [Finite C] [Finite A] [Finite D]
  [Finite V] [Finite B] [Finite R] [Finite F]
variable {p : UpperPrice K} {w : ℝ} {n : ℕ}

theorem cheap_midpoint (mid : p.HasMid w n) (hw : g.a ≤ w)
    (hn : Nat.card (Output I C A D V B R F) ≤ n) {Z : Output I C A D V B R F → K}
    {r t : ℝ} (hr : p.Cheap (g.first.output I C A D V B R F) Z r)
    (ht : p.Cheap (g.second.output I C A D V B R F) Z t) :
    p.Cheap (g.base.output I C A D V B R F) Z ((t + r + g.a * log 2) / 2) := by
  have hf := g.first.supp_output I C A D V B R F
  rw [← map_stencil] at hr ht hf
  have h := mid ht hr (by rw [g.first_sites]; simp) hf (g.first_width.le.trans hw) hn
  rwa [g.sites_midpoint, map_stencil, g.first_width] at h

theorem cheap_error (mid : p.HasMid w n) (hw : g.a ≤ w)
    (hn : Nat.card (Output I C A D V B R F) ≤ n) {Z : Output I C A D V B R F → K}
    {x y z b q u r : ℝ}
    (hr : p.Cheap (g.first.output I C A D V B R F) Z (g.first.ref x y z b q - 25*u))
    (ht : p.Cheap (g.second.output I C A D V B R F) Z (g.second.ref x y z b q + 20*u + r))
    (hcost : r + g.a * log 2 ≤ 3 * u) :
    p.Cheap (g.base.output I C A D V B R F) Z (g.base.ref x y z b q - u) := by
  refine (g.cheap_midpoint mid hw hn hr ht).mono ?_
  linarith only [hcost, g.ref_midpoint x y z b q]

end Stage

end Consecutive.Price
end
end
end FilePriceMidpoint

-- Runs.PriceSecond
section FilePriceSecond
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost

variable {K X R F W : Type} [Field K] [Finite X] [Fintype R] [Finite F] [Fintype W]
variable {P : UpperPrice K} {L : Layout Plane X} {A T : Plane}

theorem cheap_act {f : X × R → F → W → K} {g : X × R → F → W → R → K}
    {U : X × R → K} {c : ℝ}
    (hu : P.Cheap (L.prod (.atom T R)) U c)
    (hf : (L.prod (.atom T R)).At A f)
    (hg : (L.prod (.atom T R)).At T g) :
    P.Cheap ((L.prod (.atom T R)).prod (.wire A T F)) (act f g U)
      (c + dist A T * log (Nat.card W)) := by
  classical
  refine (hu.tmul (P.wire A T W)).of_pull_contract
    ((Layout.wire A T W).prod (.atom T R))
    (fun ((((x,_),_), (w,w'),h)) => ((x,h),w,w'))
    (fun (((x,b,b'), (w,w'),h)) => f x b w * g x b' w' h) ?_ (Layout.Pure.mul ?_ ?_) ?_
  · intro a i j e
    exact ⟨⟨e.1.1.1, e.2.2⟩,e.2.1⟩
  · apply Layout.At.pure (s := A)
    intro i j e
    exact congr (congr (hf _ _ e.1.1) (e.1.2.1 rfl)) (e.2.1.1 rfl)
  · apply Layout.At.pure (s := T)
    intro i j e
    exact congr (congr (congr (hg _ _ e.1.1) (e.1.2.2 rfl)) (e.2.1.2 rfl)) (e.2.2 rfl)
  · rintro ⟨⟨x,r⟩,b,b'⟩
    simp only [act, Fintype.sum_prod_type, tmul_apply, wire]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Finset.sum_eq_single w]
    · simp only [ite_true]
      exact Finset.sum_congr rfl (fun h _ => by ring)
    · intro y _ hy
      simp [hy.symm]
    · simp

namespace Placement

variable {I C A D V B : Type}
  [Finite I] [Finite C] [Finite A] [Finite D] [Finite V] [Finite B]

theorem run_cheap (p : Placement) (f : A → F → W → K) (g : B → R → F → W → R → K)
    {U : Raw I C A D V B R → K} {c : ℝ} (hu : P.Cheap (p.raw I C A D V B R) U c) :
    P.Cheap (p.output I C A D V B R F) (runTest (inlet f) (outlet g) U)
      (c + dist p.A p.T * log (Nat.card W)) :=
  unpack_output (cheap_act (pack_cheap hu) (p.inlet_at f) (p.outlet_at g))

end Placement

namespace Stage

open Placement

variable (g : Stage)
variable {I C A D V B : Type}
  [Finite I] [Finite C] [Finite A] [Finite D] [Finite V] [Finite B]

theorem two_tests {w : ℝ} {n : ℕ}
    (mid : P.HasMid w n) (hw : g.a ≤ w)
    (hn : Nat.card (Output I C A D V B R F) ≤ n)
    {U Z : Raw I C A D V B R → K} (f : A → F → W → K) (d : B → R → F → W → R → K)
    {x y z b u h σ : ℝ}
    (hu : P.Cheap (g.second.raw I C A D V B R) U (g.second.ref x y z b 0 + h))
    (hz : P.Cheap (g.second.raw I C A D V B R) Z (g.second.ref x y z b 0 + h))
    (hU : P.Cheap (g.first.output I C A D V B R F) (runTest (inlet f) (outlet d) U)
      (g.first.ref x y z b (log (Nat.card F)) - 25*u))
    (hZ : P.Cheap (g.first.output I C A D V B R F)
      (runTest (inlet f) (outlet d) Z - tmul Z (wire F K))
      (g.first.ref x y z b (log (Nat.card F)) - 25*u))
    (hu0 : 0 ≤ u) (hw0 : 0 ≤ Flat.width g.second.sites)
    (haspect : log (Nat.card W) ≤ log (Nat.card F) + σ)
    (hwire : (2 + g.a + 2*g.G) * σ ≤ 20*u)
    (hcost : h + Flat.width g.second.sites * log 2 + g.a * log 2 ≤ 3*u) :
    HasTest P g.A g.T F W (g.base.packed I C A D V B R) (pack U) (pack Z)
      (g.base.ref x y z b (log (Nat.card F)) - u) := by
  have cap : g.second.ref x y z b 0 + h + dist g.second.A g.second.T * log (Nat.card W) ≤
      g.second.ref x y z b (log (Nat.card F)) + 20*u + h := by
    rw [← g.dist_second_AT] at hwire
    unfold Placement.ref
    linarith only [mul_le_mul_of_nonneg_left haspect
      (dist_nonneg (x := g.second.A) (y := g.second.T)), hwire]
  have h0 := mul_nonneg hw0 (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))
  have ctrl := (g.second.run_cheap f d hu).mono cap
  have off := (g.second.run_cheap f d hz).mono cap
  have idc := hz.tmul (P.wire g.second.A g.second.T F)
  have hz' := off.sub idc (show g.second.sites.Nonempty by unfold Placement.sites; simp)
    (g.second.supp_output I C A D V B R F)
  refine Placement.has_test (p := g.base) (g.base.inlet_at f) (g.base.outlet_at d)
    (g.cheap_error mid hw hn hU (ctrl.mono ?_) hcost)
    (g.cheap_error mid hw hn hZ (hz'.mono ?_) hcost)
  · linarith only [h0]
  · rw [← add_assoc _ h (Flat.width _ * _), add_le_add_iff_right]
    apply max_le
    · exact le_rfl
    · unfold Placement.ref
      linarith only [hu0]

end Stage

end Consecutive.Price
end
end
end FilePriceSecond

-- Runs.PriceNumbers
section FilePriceNumbers
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost Flat

def positions (χ : ℝ) : ℕ := ⌈exp (100 * χ)⌉₊

theorem positions_ge {χ : ℝ} (hx : 0 < χ) : 2 ≤ positions χ := by
  have h : (1 : ℝ) < positions χ :=
    (Real.one_lt_exp_iff.mpr (by positivity)).trans_le (Nat.le_ceil _)
  exact_mod_cast (show 1 < positions χ by exact_mod_cast h)

theorem positions_log {χ : ℝ} (hx : 0 ≤ χ) :
    log (positions χ) ∈ Set.Icc (100 * χ) (100 * χ + log 2) := by
  have h : 1 ≤ exp (100 * χ) := Real.one_le_exp (by positivity)
  have hlo : exp (100 * χ) ≤ positions χ := Nat.le_ceil _
  have hhi : (positions χ : ℝ) ≤ exp (100 * χ) * 2 := by
    have := Nat.ceil_lt_add_one (Real.exp_pos (100 * χ)).le
    unfold positions
    linarith
  constructor
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlo
  · simpa only [Real.log_mul (Real.exp_pos _).ne' (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_exp] using Real.log_le_log ((Real.exp_pos _).trans_le hlo) hhi

theorem positions_card {χ : ℝ} (hx : 0 ≤ χ) {gap b : ℝ} (h0 : 0 ≤ gap)
    (hu : 1 + 8 * gap ≤ exp χ) (hb : b ≤ 1 + 4 * positions χ * gap) :
    b ≤ exp (101 * χ) := by
  have h : 1 ≤ exp (100 * χ) := Real.one_le_exp (by positivity)
  have hhi : (positions χ : ℝ) ≤ exp (100 * χ) * 2 := by
    have := Nat.ceil_lt_add_one (Real.exp_pos (100 * χ)).le
    unfold positions
    linarith
  rw [show 101 * χ = 100 * χ + χ by ring, Real.exp_add]
  linarith only [hb, h, mul_le_mul_of_nonneg_right hhi h0,
    mul_le_mul_of_nonneg_left hu (Real.exp_pos (100 * χ)).le]

namespace Stage

variable (g : Stage)

def overhead (fee h σ : ℝ) :=
  fee + max (h + dist g.A g.T * σ) ((width g.sites + g.gap) * log 2) +
    2 * width g.sites * log 2 + 1

theorem necessary {χ fee h σ u P v b ε : ℝ} (hx : 0 ≤ χ)
    (ha : g.a ≤ 1/20) (hu : u ≤ P + h) (hv : v ≤ b + σ)
    (herr : 100 * g.gap * χ ≤ ε)
    (hcomp : P - 7 * g.gap * χ + width {g.A, g.M, g.T} * log (positions χ) +
          dist g.A g.T * b ≤
        fee + max
          (u + dist g.A g.T * log (positions χ) + dist g.A g.T * v)
          (P + dist g.A g.T * b - ε +
            width g.sites * (log (positions χ) + log 2)) +
          2 * width g.sites * log 2 + 1) :
    83 * g.gap * χ ≤ g.overhead fee h σ := by
  let D := dist g.A g.T
  let r := log (positions χ)
  have hr : 0 ≤ r := Real.log_natCast_nonneg _
  have gain : D * r + 90 * g.gap * χ ≤ width {g.A,g.M,g.T} * r := by
    unfold D r
    linarith only [mul_le_mul_of_nonneg_left (positions_log hx).1 g.gap_nonneg,
      mul_le_mul_of_nonneg_right (g.position_gain ha) hr]
  have cost : max (u + D * r + D * v)
        (P + D * b - ε + width g.sites * (r + log 2)) ≤
      P + D * b + D * r + max (h + D * σ) ((width g.sites + g.gap) * log 2) := by
    rw [add_max]
    apply max_le
    · apply le_max_of_le_left
      linarith only [hu, mul_le_mul_of_nonneg_left hv (show 0 ≤ D from dist_nonneg)]
    · apply le_max_of_le_right
      have he : width g.sites = D + g.gap := by unfold D gap; ring
      have hd := mul_le_mul_of_nonneg_left (positions_log hx).2 g.gap_nonneg
      have hh : g.gap * r ≤ g.gap * (100 * χ + log 2) := hd
      rw [he]
      linarith only [hh, herr]
  unfold D r at gain cost
  unfold overhead
  linarith only [gain, cost, hcomp]

end Stage

end Consecutive.Price
end
end
end FilePriceNumbers

-- Runs.PriceActivation
section FilePriceActivation
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost Flat Placement

theorem exists_recovery (K : Type) [Field K] [NumberField K] :
    ∃ H : ColdPrice K, HeightPrice.Menu H ∧ Recovery H := by
  obtain ⟨H, hm, hp⟩ := exists_price K
  exact ⟨H, hm, recovery_of_productFormulaAt H hp⟩

namespace Stage

variable (g : Stage)
variable {K k I C A D V B R F W : Type} [Field K] [NumberField K] [Field k]
  [Finite I] [Finite C] [Finite A] [Finite D] [Finite V] [Finite B]
  [Fintype R] [Finite F] [Nonempty F] [Fintype W]
variable {H : ColdPrice K} {P : UpperPrice k} {red : 𝓞 K →+* k}

theorem activation_cost
    {U Z : Raw I C A D V B R → 𝓞 K} {x y z b χ u h σ ε fee w : ℝ} {n : ℕ}
    (ha : g.a ≤ 1/20) (hx : 0 < χ) (hfee : 0 ≤ fee)
    (hu : H.val (g.base.raw I C A D V B R) (algebraMap _ K ∘ U) = ↑u)
    (hu' : u ≤ g.base.ref x y z b 0 + h)
    (hz : (↑(g.base.ref x y z b 0 - 7 * g.gap * χ) : WithBot ℝ) ≤
      H.val (g.base.raw I C A D V B R) (algebraMap _ K ∘ Z))
    (hmark : ∀ r : ℕ, 1 ≤ r → r ≤ positions χ →
      H.val (wave (g.base.raw I C A D V B R) g.M r)
        (markedTensor r (algebraMap _ K ∘ U) (algebraMap _ K ∘ Z)) ≤
      ↑((r : ℝ) * u + fee))
    (hrec : P.Recovers w n H red
      (focal (g.base.packed I C A D V B R) g.M g.A g.T (positions χ))
      (focus (positions χ) (pack U) (pack Z)))
    (hw : width g.sites ≤ w)
    (hn : Nat.card (FocusIdx (positions χ) (Core I C A D V B × R)) * Nat.card F ^ 2 ≤ n)
    (haspect : log (Nat.card W) ≤ log (Nat.card F) + σ)
    (herr : 100 * g.gap * χ ≤ ε)
    (htest : HasTest P g.A g.T F W (g.base.packed I C A D V B R)
      (pack (red ∘ U)) (pack (red ∘ Z)) (g.base.ref x y z b (log (Nat.card F)) - ε)) :
    83 * g.gap * χ ≤ g.overhead fee h σ := by
  have hm (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ positions χ) :
      H.val (wave (g.base.packed I C A D V B R) g.M r)
        (markedTensor r (algebraMap _ K ∘ pack U) (algebraMap _ K ∘ pack Z)) ≤
      ↑((r : ℝ) * u + fee) :=
    (pack_marked H g.base (algebraMap _ K ∘ U) (algebraMap _ K ∘ Z) r).le.trans
      (hmark r hr hr')
  have hU : H.val (g.base.packed I C A D V B R) (algebraMap _ K ∘ pack U) = ↑u :=
    (pack_val H g.base (algebraMap _ K ∘ U)).trans hu
  have hZ : (↑(g.base.ref x y z b 0 - 7 * g.gap * χ) : WithBot ℝ) ≤
      H.val (g.base.packed I C A D V B R) (algebraMap _ K ∘ pack Z) :=
    hz.trans (pack_val H g.base (algebraMap _ K ∘ Z)).symm.le
  have hcomp := activation (positions_ge hx) g.A_mem g.M_mem g.T_mem g.position_bonus
    ⟨g.base.core I C A D V B, rfl⟩ (g.base.packed_supp ..) hU hZ hfee hm hrec hw hn htest
  have he : g.base.ref x y z b (log (Nat.card F)) =
      g.base.ref x y z b 0 + dist g.A g.T * log (Nat.card F) := by
    simp [Placement.ref, base]
  rw [he] at hcomp
  exact g.necessary hx.le ha hu' haspect herr hcomp

end Stage

end Consecutive.Price
end
end
end FilePriceActivation

-- Runs.PriceTrial
section FilePriceTrial
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost Flat Placement Filter

variable {K I C A D V B R : Type} [Field K] [NumberField K]
  [Finite I] [Finite C] [Finite A] [Finite D] [Finite V] [Finite B] [Fintype R]

structure Trial (g : Stage) (U Z : Raw I C A D V B R → 𝓞 K)
    (x y z b σ ε : ℝ) (p : ℕ) [Fact p.Prime] where
  red : 𝓞 K →+* ZMod p
  F : Type
  W : Type
  [fintypeW : Fintype W]
  [finiteF : Finite F]
  [nonemptyF : Nonempty F]
  f : A → F → W → ZMod p
  d : B → R → F → W → R → ZMod p
  aspect : log (Nat.card W) ≤ log (Nat.card F) + σ
  old (P : UpperPrice (ZMod p)) :
    P.Cheap (g.first.output I C A D V B R F) (runTest (inlet f) (outlet d) (red ∘ U))
      (g.first.ref x y z b (log (Nat.card F)) - 25*ε)
  fresh (P : UpperPrice (ZMod p)) :
    P.Cheap (g.first.output I C A D V B R F)
      (runTest (inlet f) (outlet d) (red ∘ Z) - tmul (red ∘ Z) (wire F (ZMod p)))
      (g.first.ref x y z b (log (Nat.card F)) - 25*ε)

instance {g : Stage} {U Z : Raw I C A D V B R → 𝓞 K} {x y z b σ ε : ℝ} {p : ℕ} [Fact p.Prime] (a : Trial g U Z x y z b σ ε p) : Fintype a.W := a.fintypeW
instance {g : Stage} {U Z : Raw I C A D V B R → 𝓞 K} {x y z b σ ε : ℝ} {p : ℕ} [Fact p.Prime] (a : Trial g U Z x y z b σ ε p) : Finite a.F := a.finiteF
instance {g : Stage} {U Z : Raw I C A D V B R → 𝓞 K} {x y z b σ ε : ℝ} {p : ℕ} [Fact p.Prime] (a : Trial g U Z x y z b σ ε p) : Nonempty a.F := a.nonemptyF

def Available (g : Stage) (U Z : Raw I C A D V B R → 𝓞 K)
    (x y z b σ ε : ℝ) : Prop :=
  ∃ e : ℕ, ∃ᶠ p : ℕ in atTop,
    ∃ (_ : Fact p.Prime) (q : Trial g U Z x y z b σ ε p), Nat.card q.F ≤ p ^ e

namespace Stage

variable (g : Stage)
variable {H : ColdPrice K}

theorem recovered_cost
    {U Z : Raw I C A D V B R → 𝓞 K} {x y z b χ u h σ ε fee : ℝ}
    (ha : g.a ≤ 1/20) (hx : 0 < χ) (hfee : 0 ≤ fee)
    (hu : H.val (g.base.raw I C A D V B R) (algebraMap _ K ∘ U) = ↑u)
    (hu' : u ≤ g.base.ref x y z b 0 + h)
    (hz : (↑(g.base.ref x y z b 0 - 7 * g.gap * χ) : WithBot ℝ) ≤
      H.val (g.base.raw I C A D V B R) (algebraMap _ K ∘ Z))
    (hmark : ∀ r : ℕ, 1 ≤ r → r ≤ positions χ →
      H.val (wave (g.base.raw I C A D V B R) g.M r)
        (markedTensor r (algebraMap _ K ∘ U) (algebraMap _ K ∘ Z)) ≤
      ↑((r : ℝ) * u + fee))
    (hrec : Recovery H)
    (hsecondU : H.val (g.second.raw I C A D V B R) (algebraMap _ K ∘ U) ≤
      ↑(g.second.ref x y z b 0 + h))
    (hsecondZ : H.val (g.second.raw I C A D V B R) (algebraMap _ K ∘ Z) ≤
      ↑(g.second.ref x y z b 0 + h))
    (herr : 100 * g.gap * χ ≤ ε)
    (hwire : (2 + g.a + 2*g.G) * σ ≤ 20*ε)
    (hcost : h + width g.second.sites * log 2 + g.a * log 2 ≤ 3*ε)
    (hav : Available g U Z x y z b σ ε) :
    83 * g.gap * χ ≤ g.overhead fee h σ := by
  obtain ⟨e, he⟩ := hav
  let X := Core I C A D V B × R
  let m := positions χ
  let w := max g.a (width g.sites)
  have hr := hrec (focal (g.base.packed I C A D V B R) g.M g.A g.T m)
    (focus m (pack U) (pack Z)) w (1 + e * 2)
  obtain ⟨p, ⟨hp, r, hrank⟩, hs, hf, hz'⟩ := (he.and_eventually (hr.and
    ((eventually_ge_atTop (Nat.card (FocusIdx m X))).and
      (eventually_ge_atTop (Nat.card (Raw I C A D V B R)))))).exists
  obtain ⟨P, hP⟩ := hs r.red
  have hfoc : Nat.card (FocusIdx m X) * Nat.card r.F ^ 2 ≤ p^(1 + e * 2) := by
    rw [pow_add, pow_one, pow_mul]
    exact Nat.mul_le_mul hf (Nat.pow_le_pow_left hrank 2)
  have hout : Nat.card (Output I C A D V B R r.F) ≤ p^(1 + e * 2) := by
    simp only [Output, Nat.card_prod, pow_add, pow_one, pow_mul, pow_two] at hz' ⊢
    exact Nat.mul_le_mul hz' (Nat.mul_le_mul hrank hrank)
  have h0 : 0 ≤ ε := herr.trans' (mul_nonneg
    (mul_nonneg (by norm_num) g.gap_nonneg) hx.le)
  have hw0 : 0 ≤ width g.second.sites := H.width_nonneg _ (by unfold Placement.sites; simp)
  have test := g.two_tests hP.mid (le_max_left ..) hout r.f r.d
    (hP.reduce hsecondU) (hP.reduce hsecondZ) (r.old P) (r.fresh P) h0 hw0 r.aspect hwire hcost
  exact g.activation_cost ha hx hfee hu hu' hz hmark hP (le_max_right ..) hfoc
    r.aspect herr test

end Stage

end Consecutive.Price
end
end
end FilePriceTrial

-- Runs.PriceScaled
section FilePriceScaled
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost Flat Placement

variable {K X : Type} [Field K] [NumberField K]

def asIntegral (Z : X → K) {a : ℝ} (h : Bound Z a) : X → 𝓞 K :=
  fun x => ⟨Z x, (FinPlace.isIntegral_iff _).mpr fun w => h.fin w x⟩

@[simp] theorem coe_asIntegral (Z : X → K) {a : ℝ} (h : Bound Z a) :
    algebraMap _ K ∘ asIntegral Z h = Z := rfl

omit [NumberField K] in
theorem marked_scaled [Finite X] (H : ColdPrice K) (L : Layout Plane X) (M : Plane)
    {U Z T Y : X → K} {d c : K} (hd : d ≠ 0) (hc : c ≠ 0)
    (ht : T = d • U) (hy : Y = c • Z) (n : ℕ) :
    H.val (wave L M n) (markedTensor n T Y) = H.val (wave L M n) (markedTensor n U Z) := by
  rw [ht, hy, scale_marked, val_smul (mul_ne_zero hc (pow_ne_zero _ hd))]

namespace Stage

variable (g : Stage)
variable {I C A D V B R : Type} [Finite I] [Finite C] [Finite A] [Finite D]
  [Finite V] [Finite B] [Fintype R]
variable {H : ColdPrice K}

def Admits (U Z : Raw I C A D V B R → K) (x y z b σ ε : ℝ) : Prop :=
  ∃ (T Y : Raw I C A D V B R → 𝓞 K) (d c : K), d ≠ 0 ∧ c ≠ 0 ∧
    algebraMap _ K ∘ T = d • U ∧ algebraMap _ K ∘ Y = c • Z ∧
    Available g T Y x y z b σ ε

theorem price_mismatch
    {U Z : Raw I C A D V B R → K} {x y z b χ u h σ ε fee : ℝ}
    (ha : g.a ≤ 1/20) (hx : 0 < χ) (hfee : 0 ≤ fee)
    (hu : H.val (g.base.raw I C A D V B R) U = ↑u)
    (hu' : u ≤ g.base.ref x y z b 0 + h)
    (hz : (↑(g.base.ref x y z b 0 - 7 * g.gap * χ) : WithBot ℝ) ≤
      H.val (g.base.raw I C A D V B R) Z)
    (hmark : ∀ r : ℕ, 1 ≤ r → r ≤ positions χ →
      H.val (wave (g.base.raw I C A D V B R) g.M r) (markedTensor r U Z) ≤
      ↑((r : ℝ) * u + fee))
    (hrec : Recovery H)
    (hsecondU : H.val (g.second.raw I C A D V B R) U ≤ ↑(g.second.ref x y z b 0 + h))
    (hsecondZ : H.val (g.second.raw I C A D V B R) Z ≤ ↑(g.second.ref x y z b 0 + h))
    (herr : 100 * g.gap * χ ≤ ε)
    (hwire : (2 + g.a + 2*g.G) * σ ≤ 20*ε)
    (hcost : h + width g.second.sites * log 2 + g.a * log 2 ≤ 3*ε)
    (hav : g.Admits U Z x y z b σ ε) :
    83 * g.gap * χ ≤ g.overhead fee h σ := by
  obtain ⟨T, Y, d, c, hd, hc, ht, hy, had⟩ := hav
  apply g.recovered_cost (H := H) (u := u) ha hx hfee _ hu' _ _ hrec
    _ _ herr hwire hcost had
  · rwa [ht, val_smul hd]
  · rwa [hy, val_smul hc]
  · intro r hr hr'
    rw [marked_scaled H _ _ hd hc ht hy]
    exact hmark r hr hr'
  · rwa [ht, val_smul hd]
  · rwa [hy, val_smul hc]

end Stage

end Consecutive.Price
end
end
end FilePriceScaled

-- Runs.PriceObstruction
section FilePriceObstruction
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost Flat Placement

variable {K I C A D V B R : Type} [Field K] [NumberField K]
  [Finite I] [DecidableEq I] [Fintype C] [DecidableEq C] [Finite A]
  [Finite D] [Finite V] [Finite B] [Fintype R]
variable {H : ColdPrice K}

omit [NumberField K] [DecidableEq C] in
theorem singleton_lower (p : Placement)
    (U : I → C × Body A D V B R → K) {u : ℝ}
    (hlo : ∀ i, (u : WithBot ℝ) ≤ H.val (p.raw I C A D V B R) (stack U {i} 0))
    (S : Finset I) (hS : S.Nonempty) :
    H.val (p.raw I C A D V B R) (stack U S 0) =
      ↑(H.real (p.raw I C A D V B R) (stack U S 0)) ∧
    u ≤ H.real (p.raw I C A D V B R) (stack U S 0) := by
  obtain ⟨i, hi⟩ := hS
  have h := (hlo i).trans
    (price_projection_mono H p.M (p.body A D V B R) U (Finset.singleton_subset_iff.mpr hi) 0)
  have hn : stack U S 0 ≠ 0 := by
    intro hz
    rw [hz, H.val_zero] at h
    exact WithBot.coe_ne_bot (bot_unique h)
  exact ⟨H.val_eq_real _ hn, WithBot.coe_le_coe.mp (h.trans (H.val_le_real ..))⟩

namespace Stage

variable (g : Stage)

theorem finite_comparison
    (hm : HeightPrice.Menu H) (hr : Recovery H)
    (U : I → C × Body A D V B R → K)
    (Z E : C × Body A D V B R → K) (i₀ : I)
    {x y z b χ fee σ ε ζ : ℝ} (ha : g.a ≤ 1/20) (hx : 0 < χ)
    (hgeo : 0 ≤ fee)
    (hlo : ∀ i,
      (↑(g.base.ref x y z b 0 - 7 * g.gap * χ) : WithBot ℝ) ≤
      H.val (g.base.raw I C A D V B R) (stack U {i} 0))
    (hhi : ∀ S, S.Nonempty → H.val (g.base.raw I C A D V B R) (stack U S 0) ≤
      ↑(g.base.ref x y z b 0 + fee))
    (hz : (↑(g.base.ref x y z b 0 - 7 * g.gap * χ) : WithBot ℝ) ≤
      H.val (g.base.raw I C A D V B R) (spike I Z))
    (hleft : ∀ S, S.Nonempty → H.val (g.second.raw I C A D V B R) (stack U S 0) ≤
      ↑(g.second.ref x y z b 0 + fee))
    (hright : H.val (g.second.raw I C A D V B R) (spike I Z) ≤
      ↑(g.second.ref x y z b 0 + fee))
    {h e a : ℝ} (m : ℤ) (n : ℕ) (hh : 16 ≤ ζ * h)
    (hzeta : 0 < ζ) (hzeta' : ζ ≤ 1) (he : 0 ≤ e)
    (hcard : 8 * log (Nat.card (Raw I C A D V B R)) ≤ h)
    (hcount : ∀ r : ℕ, r ≤ positions χ →
      8 * log (Nat.card (Fin r × (Fin r → Raw I C A D V B R))) ≤ ζ * h)
    (d : 𝓞 K) (hd : d ≠ 0)
    (hU : ∀ i, Bound ((d : K) • U i) h)
    (hD : Bound ((d : K) • (Z - E)) h)
    (hn : 1200 * positions χ * (width g.sites + 1) ≤ n)
    (hmass : 2 * (n * h) ≤ log |(m : ℝ)|)
    (hmatch : ∀ w : FinPlace K, w.abv m < 1 →
      ∃ i A, ∀ z, w.abv ((Z - E) z - columns A (U i) z) ≤ w.abv m)
    (q c : K) (hq : q ≠ 0) (hc : c ≠ 0)
    (hu : ∀ i, Bound (q • U i) e) (ht : Bound (c • Z) a)
    (hat : a + positions χ * e ≤ 10 * h)
    (l : ℤ) (hgain : a + positions χ * e + ζ * h / 2 ≤ log |(l : ℝ)|)
    (hdiv : ∀ (w : FinPlace K) t, w.abv (c * E t) ≤ w.abv l)
    (herr : 100 * g.gap * χ ≤ ε)
    (hwire : (2 + g.a + 2*g.G) * σ ≤ 20*ε)
    (hcost : fee + width g.second.sites * log 2 + g.a * log 2 ≤ 3*ε)
    (hsz : 1 + 8 * (fee + 7 * g.gap * χ) ≤ exp χ)
    (hav : ∀ S, S.Nonempty → (S.card : ℝ) ≤ exp (101 * χ) →
      g.Admits (stack U S 0) (spike I Z) x y z b σ ε) :
    83 * g.gap * χ ≤ g.overhead (toll g.sites ζ) fee σ := by
  have hmin := singleton_lower g.base U hlo
  have hmax (S : Finset I) (hS : S.Nonempty) :
      H.real (g.base.raw I C A D V B R) (stack U S 0) ≤ g.base.ref x y z b 0 + fee := by
    have h := hhi S hS
    rwa [(hmin S hS).1, WithBot.coe_le_coe] at h
  have hk : 0 < positions χ := lt_of_lt_of_le (by decide) (positions_ge hx)
  obtain ⟨S, hS, hsize, hprice, _, hmark⟩ := price_stack hm g.M_mem
    (g.base.supp_body A D V B R) U Z E i₀ (hmin {i₀} (Finset.singleton_nonempty _)).2
    hmax m n (positions χ) hk hh hzeta hzeta' he hcard hcount d hd hU hD hn hmass
    hmatch q c hq hc hu ht hat l hgain hdiv
  have hs : (S.card : ℝ) ≤ exp (101 * χ) := by
    apply positions_card hx.le (add_nonneg hgeo
      (mul_nonneg (mul_nonneg (by norm_num) g.gap_nonneg) hx.le)) hsz
    linarith only [hsize]
  have hfee : 0 ≤ toll g.sites ζ := by
    have hw := H.width_nonneg _ g.sites_ne
    exact add_nonneg (by norm_num)
      (div_nonneg (mul_nonneg (add_nonneg hw zero_le_one) (by norm_num)) hzeta.le)
  exact g.price_mismatch ha hx hfee (hmin S hS).1 hprice.2 hz (fun r _ => hmark r)
    hr (hleft S hS) hright herr hwire hcost (hav S hS hs)

end Stage

end Consecutive.Price
end
end
end FilePriceObstruction
