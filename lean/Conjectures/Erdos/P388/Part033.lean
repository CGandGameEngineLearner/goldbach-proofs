import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Cost.Copy
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Cost.FocusResult
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Cost.MarkedTools
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Cost.StackBoundSpec
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Cost.Switch
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Cost.UpperBasic
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.HeightPrice.Close
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.HeightPrice.Spec
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Arith.Place.Value
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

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

-- Runs.PriceBonus
section FilePriceBonus
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open Real (exp log)

open OAI.NumberTheory.ABC.Cost
open scoped Classical

variable {K I X : Type} [Field K] [Fintype I] [Nonempty I] [Finite X]

omit [Fintype I] [Finite X] in
theorem read_index {B : Layout Plane X} {Z : I → X → K} {s : Finset Plane}
    (hz : IsBlock s B Z) {a : Plane} (ha : a ∈ s) :
    ∃ f : X → I, B.At a f ∧ ∀ i x, Z i x ≠ 0 → f x = i := by
  let p (x : X) (i : I) := ∃ y : X, B.rel a x y ∧ Z i y ≠ 0
  refine ⟨fun x => Classical.epsilon (p x), ?_, ?_⟩
  · intro x y h
    have hxy : p x = p y := by
      funext i
      exact propext (exists_congr fun z => and_congr_left fun _ =>
        ⟨fun r => B.trans (B.symm h) r, fun r => B.trans h r⟩)
    exact congrArg Classical.epsilon hxy
  · intro i x hx
    obtain ⟨y, r, hy⟩ := Classical.epsilon_spec
      (show ∃ j, p x j from ⟨i, x, B.refl .., hx⟩)
    exact hz a ha _ _ y x (B.symm r) hy hx

theorem bonus_step {s t : Finset Plane} {a b c : Plane}
    (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ s)
    (hgain : Flat.width (insert c t) =
      Flat.width t + (dist a c + dist b c - dist a b) / 2)
    (previous : Bonus s (insert c t)) :
    Bonus s t := by
  intro K _ v p I X _ _ _ L Z d hs hz hd
  obtain ⟨f, hf, hfi⟩ := read_index hz ha
  obtain ⟨g, hg, hgi⟩ := read_index hz hb
  let new := L.prod (Layout.atom c I)
  let Y (i : I) := tmul (Z i) (fun j : I => if j = i then (1 : K) else 0)
  have hnew : new.supp ⊆ s := (Layout.supp_prod ..).trans
    (Set.union_subset hs ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hc)))
  have hblock : IsBlock (insert c t) new Y := by
    intro a' ha' i j x y r hx hy
    simp [Y] at hx hy
    rcases Finset.mem_insert.mp ha' with rfl | hx'
    · exact hx.1.symm.trans ((r.2 rfl).trans hy.1)
    · exact hz _ hx' _ _ _ _ r.1 hx.2 hy.2
  have hcost (i : I) : (d : WithBot ℝ) ≤ p.val new (Y i) := by
    rw [show new = L.prod (Layout.atom c I) from rfl]
    unfold Y
    rw [p.val_tmul, p.val_delta, add_zero]
    exact hd i
  have lower := previous p hnew hblock hcost
  let W : X × I → K := (∑ i, Z i) ∘ Prod.fst
  have hW : p.val new W ≤ p.val L (∑ i, Z i) := p.val_pull_le _ (fun _ _ _ h => h.1)
  have detect (x : X) (hx : (∑ i, Z i) x ≠ 0) : ∃ i, Z i x ≠ 0 := by
    by_contra! he
    exact hx (by simp [he])
  have diag : ∀ x : X × I, W x ≠ 0 → f x.1 = g x.1 := by
    intro x hx
    obtain ⟨i, hi⟩ := detect x.1 hx
    exact (hfi _ _ hi).trans (hgi _ _ hi).symm
  have hid : ∀ x : X × I, (∑ i, Y i) x = if f x.1 = x.2 then W x else 0 := by
    rintro ⟨x,j⟩
    simp only [Y, W, Finset.sum_apply, Function.comp_apply, tmul_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases he : f x = j
    · subst j
      rw [ite_eq_left rfl]
      exact (Finset.sum_eq_single_of_mem _ (Finset.mem_univ (f x))
        (fun i _ hi => by_contra fun hn => hi (hfi _ _ hn).symm)).symm
    · rw [ite_eq_right he]
      exact by_contra fun hn => he (hfi _ _ hn)
  have up := copy_filter_bound (L := new) (f := f ∘ Prod.fst) (g := g ∘ Prod.fst)
    (h := Prod.snd) p (fun _ _ h => hf _ _ h.1) (fun _ _ h => hg _ _ h.1)
    (fun _ _ h => h.2 rfl) diag hid
  rw [hgain, add_mul, ← add_assoc, WithBot.coe_add] at lower
  exact (WithBot.add_le_add_iff_right WithBot.coe_ne_bot).mp
    (lower.trans (up.trans (add_le_add hW le_rfl)))

end Consecutive.Price
end
end
end FilePriceBonus

-- Runs.PriceGeometry
section FilePriceGeometry
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open Real (exp log)

open OAI.NumberTheory.ABC.Cost MeasureTheory Flat Flat.Cap
open scoped RealInnerProductSpace

namespace Geometry

abbrev pt := Scene.pt

theorem dist_horiz {x y t : ℝ} (h : x ≤ y) :
    dist (pt x t) (pt y t) = y - x := by
  rw [Scene.dist_pt, sub_self]
  simpa using Real.sqrt_sq (sub_nonneg.mpr h)

theorem shadow_horiz {x y : ℝ} (h : x ≤ y) (t : ℝ) (v : Plane)
    (hv : 0 ≤ v 0) : ⟪pt x t, v⟫ ≤ ⟪pt y t, v⟫ := by
  simp [pt, Scene.pt, PiLp.inner_apply, Fin.sum_univ_two]
  exact mul_le_mul_of_nonneg_left h hv

theorem shadow_horiz_neg {x y : ℝ} (h : x ≤ y) (t : ℝ) (v : Plane)
    (hv : v 0 ≤ 0) : ⟪pt y t, v⟫ ≤ ⟪pt x t, v⟫ := by
  simp [pt, Scene.pt, PiLp.inner_apply, Fin.sum_univ_two]
  exact mul_le_mul_of_nonpos_left h hv

theorem width_along {s : Finset Plane} {x y z t : ℝ}
    (hx : pt x t ∈ s) (hy : pt y t ∈ s) (hz : z ∈ Set.Icc x y) :
    width (insert (pt z t) s) = width s := by
  rw [width_eq, width_eq]
  refine congrArg (fun f : Plane → ℝ => Real.sqrt (2 * Real.pi) * ∫ v, f v ∂μ) ?_
  funext v
  rw [ins ⟨_, hx⟩, max_eq_right]
  rcases le_total 0 (v 0) with hv | hv
  · exact (shadow_horiz hz.2 t v hv).trans (le_support hy v)
  · exact (shadow_horiz_neg hz.1 t v hv).trans (le_support hx v)

theorem trapezoid {x y u v : ℝ} (hxy : x ≤ y) (huv : u ≤ v) (z t : ℝ) :
    width {pt x z, pt u t, pt v t, pt y z} =
      (dist (pt x z) (pt u t) + (v - u) + dist (pt v t) (pt y z) + (y - x)) / 2 := by
  let A := pt x z
  let L := pt u t
  let M := pt v t
  let T := pt y z
  have hs (q : Plane) :
      Cap.support {A, L, M, T} q + Cap.support {A, M} q =
      Cap.support {A, M, T} q + Cap.support {A, M, L} q := by
    rw [show ({A, L, M, T} : Finset Plane) = {L, T, A, M} by ext; simp; tauto]
    rw [show ({A, M, T} : Finset Plane) = {T, A, M} by ext; simp; tauto]
    rw [show ({A, M, L} : Finset Plane) = {L, A, M} by ext; simp; tauto]
    rw [ins (Finset.insert_nonempty ..), ins (Finset.insert_nonempty ..),
      ins (Finset.insert_nonempty ..)]
    rcases le_total 0 (q 0) with h | h
    · have he : ⟪L, q⟫ ≤ Cap.support {A, M} q :=
        (shadow_horiz huv t q h).trans (le_support (by simp [M]) q)
      rw [max_eq_right (he.trans (le_max_right ..)), max_eq_right he]
    · have he : ⟪T, q⟫ ≤ Cap.support {A, M} q :=
        (shadow_horiz_neg hxy z q h).trans (le_support (by simp [A]) q)
      rw [max_eq_right he, add_comm]
  have h : width {A, L, M, T} + dist A M = width {A, M, T} + width {A, M, L} := by
    rw [← width_pair, width_eq, width_eq, width_eq, width_eq, ← mul_add, ← mul_add,
      ← integral_add (Cap.integrable _) (Cap.integrable _),
      ← integral_add (Cap.integrable _) (Cap.integrable _)]
    exact congrArg _ (integral_congr_ae (.of_forall hs))
  rw [width_triangle, width_triangle, perim3, perim3, dist_comm M L, dist_comm T A,
    dist_comm L A, show dist L M = v - u from dist_horiz huv,
    show dist A T = y - x from dist_horiz hxy] at h
  change width {A, L, M, T} = (dist A L + (v-u) + dist M T + (y-x)) / 2
  linarith only [h]

end Geometry

end Consecutive.Price
end
end
end FilePriceGeometry

-- Runs.PriceStage
section FilePriceStage
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open Real (exp log)

open OAI.NumberTheory.ABC.Cost Flat Flat.Cap Geometry

structure Stage where
  a : ℝ
  G : ℝ
  t : ℝ
  ha : 0 ≤ a
  hG : 0 ≤ G

namespace Stage

variable (g : Stage)

def A (_g : Stage) := pt (-1) 0

def L := pt 0 g.t

def M := pt g.a g.t

def P := pt (g.G + g.a/2) 0

def T := pt (g.a + g.G) 0

def sites : Finset Plane := {g.A, g.L, g.M, g.P, g.T}

def evals : Finset Plane := {g.L, g.M, g.P, g.T}

def gap := width g.sites - dist g.A g.T

@[simp] theorem A_mem : g.A ∈ g.sites := by simp [sites]
@[simp] theorem L_mem : g.L ∈ g.sites := by simp [sites]
@[simp] theorem M_mem : g.M ∈ g.sites := by simp [sites]
@[simp] theorem P_mem : g.P ∈ g.sites := by simp [sites]
@[simp] theorem T_mem : g.T ∈ g.sites := by simp [sites]

theorem sites_ne : g.sites.Nonempty := ⟨g.A, g.A_mem⟩

theorem P_between : g.G + g.a/2 ∈ Set.Icc (-1 : ℝ) (g.a + g.G) := by
  constructor <;> linarith [g.ha, g.hG]

theorem dist_AP : dist g.A g.P = 1 + g.G + g.a/2 := by
  rw [A, P, dist_horiz g.P_between.1]
  ring

theorem dist_PT : dist g.P g.T = g.a/2 := by
  rw [P, T, dist_horiz g.P_between.2]
  ring

theorem dist_AT : dist g.A g.T = 1 + g.a + g.G := by
  rw [A, T, dist_horiz (g.P_between.1.trans g.P_between.2)]
  ring

theorem dist_LM : dist g.L g.M = g.a := by
  rw [L, M, dist_horiz g.ha, sub_zero]

theorem dist_AL : dist g.A g.L = Real.sqrt (1 + g.t ^ 2) := by
  rw [A, L, Scene.dist_pt]
  simp

theorem dist_MT : dist g.M g.T = Real.sqrt (g.G ^ 2 + g.t ^ 2) := by
  rw [M, T, Scene.dist_pt]
  simp

theorem dist_AM : dist g.A g.M = Real.sqrt ((1 + g.a)^2 + g.t ^ 2) := by
  rw [A, M, Scene.dist_pt]
  simp [add_comm]

theorem sites_width :
    width g.sites = (dist g.A g.L + g.a + dist g.M g.T + dist g.A g.T) / 2 := by
  have e : g.sites = insert g.P {g.A, g.L, g.M, g.T} := by ext; simp [sites]; tauto
  rw [e, P, width_along (s := {g.A,g.L,g.M,g.T}) (t := 0) (x := -1) (y := g.a + g.G)
      (by simp [A]) (by simp [T]) g.P_between,
    g.dist_AT, A, L, M, T, trapezoid (g.P_between.1.trans g.P_between.2) g.ha]
  ring

theorem eval_width :
    width g.evals = (dist g.P g.L + g.a + dist g.M g.T + dist g.P g.T) / 2 := by
  have e : g.evals = ({g.P, g.L, g.M, g.T} : Finset Plane) := by ext; simp [evals]; tauto
  rw [e, P, L, M, T, trapezoid g.P_between.2 g.ha, dist_horiz g.P_between.2, sub_zero]

theorem core_width :
    width {g.A, g.M, g.P, g.T} = width {g.A, g.M, g.T} := by
  rw [show ({g.A, g.M, g.P, g.T} : Finset Plane) = insert g.P {g.A, g.M, g.T} by
    ext; simp; tauto]
  exact width_along (by simp [A]) (by simp [T]) g.P_between

theorem eval_bonus : Bonus g.sites {g.L, g.M, g.P, g.T} := by
  refine @bonus_insert {g.L, g.M, g.P, g.T} g.L g.P g.A (by simp) (by simp) ?_
  change width g.sites = width g.evals + _
  rw [g.sites_width, g.eval_width, dist_comm g.L g.A, dist_comm g.P g.A, dist_comm g.L g.P,
      g.dist_PT, g.dist_AP, g.dist_AT]
  ring

theorem position_bonus : Bonus g.sites {g.A, g.M, g.T} := by
  refine @bonus_step g.sites {g.A, g.M, g.T} g.A g.T g.P
    (by simp) (by simp) g.P_mem ?_ ?_
  · rw [show insert g.P {g.A,g.M,g.T} = ({g.A,g.M,g.P,g.T} : Finset Plane) by
      ext; simp; tauto]
    rw [g.core_width, dist_comm g.T g.P, g.dist_PT, g.dist_AP, g.dist_AT]
    ring
  · have e : g.sites = insert g.L (insert g.P {g.A,g.M,g.T}) := by
      ext; simp [sites]; tauto
    rw [e]
    refine @bonus_insert _ g.A g.M g.L (by simp) (by simp) ?_
    rw [← e, show insert g.P {g.A,g.M,g.T} = ({g.A,g.M,g.P,g.T} : Finset Plane) by
          ext; simp; tauto, g.core_width, g.sites_width, width_triangle, perim3,
        dist_comm g.T g.A, dist_comm g.M g.L, g.dist_LM]
    ring

end Stage

end Consecutive.Price
end
end
end FilePriceStage

-- Runs.PriceGap
section FilePriceGap
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open Real (exp log)

open OAI.NumberTheory.ABC.Cost Flat Flat.Cap

namespace Stage

variable (g : Stage)

theorem al_le : dist g.A g.L - 1 ∈ Set.Icc 0 (g.t^2 / 2) := by
  rw [g.dist_AL]
  simpa using Scene.gap (b := g.t) zero_lt_one

theorem mt_lo : 0 ≤ dist g.M g.T - g.G := by
  rw [g.dist_MT, sub_nonneg]
  exact (Real.sqrt_sq g.hG).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

theorem mt_hi (hG : 0 < g.G) : (dist g.M g.T - g.G) * g.G ≤ g.t ^ 2 / 2 := by
  rw [g.dist_MT]
  have h := (Scene.gap (b := g.t) hG).2
  rwa [← div_div, le_div_iff₀ hG] at h

theorem gap_eq : 2 * g.gap = (dist g.A g.L - 1) + (dist g.M g.T - g.G) := by
  rw [gap, g.sites_width, g.dist_AT]
  ring

theorem gap_nonneg : 0 ≤ g.gap := by
  linarith only [g.gap_eq, g.al_le.1, g.mt_lo]

theorem gap_lb (ht : g.t^2 ≤ 1) : g.t^2 / 6 ≤ g.gap := by
  have h : 1 + g.t^2 / 3 ≤ dist g.A g.L := by
    rw [g.dist_AL]
    apply Real.le_sqrt_of_sq_le
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg g.t), sq_nonneg g.t]
  linarith only [g.gap_eq, h, g.mt_lo]

theorem gap_ub (hG : 1 ≤ g.G) : g.gap ≤ g.t^2 / 2 := by
  have mt := g.mt_hi (zero_lt_one.trans_le hG)
  linarith only [g.gap_eq, g.al_le.2, mt, mul_le_mul_of_nonneg_left hG g.mt_lo]

theorem gap_masks (hG : 0 < g.G) (ht : g.t^2 ≤ 1) :
    (dist g.A g.L - 1) + g.G/2 * (dist g.M g.T - g.G) ≤ 5 * g.gap := by
  linarith only [g.gap_eq, g.gap_lb ht, g.mt_hi hG, g.mt_lo, sq_nonneg g.t]

theorem detour (ha : g.a ≤ 1 / 20) :
    dist g.A g.L + g.a - dist g.A g.M ≤ g.gap / 10 := by
  have eq : (dist g.A g.L + g.a - dist g.A g.M) *
      (dist g.A g.L + g.a + dist g.A g.M) = 2 * g.a * (dist g.A g.L - 1) := by
    rw [g.dist_AL, g.dist_AM]
    linear_combination (Real.sq_sqrt (show 0 ≤ 1 + g.t ^ 2 by positivity)) -
      (Real.sq_sqrt (show 0 ≤ (1 + g.a)^2 + g.t ^ 2 by positivity))
  have h := dist_triangle g.A g.L g.M
  rw [g.dist_LM] at h
  have am : 1 + g.a ≤ dist g.A g.M := by
    rw [g.dist_AM]
    exact (Real.sqrt_sq (show 0 ≤ 1 + g.a by linarith [g.ha])).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  have h2 : 2 ≤ dist g.A g.L + g.a + dist g.A g.M := by
    linarith only [g.al_le.1, am, g.ha]
  linarith only [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h), eq,
    mul_le_mul_of_nonneg_right ha g.al_le.1, g.gap_eq, g.mt_lo]

theorem position_gain (ha : g.a ≤ 1 / 20) :
    dist g.A g.T + 9/10 * g.gap ≤ width {g.A,g.M,g.T} := by
  have h : g.gap =
      (dist g.A g.L + g.a + dist g.M g.T + dist g.A g.T) / 2 - dist g.A g.T := by
    rw [gap, g.sites_width]
  rw [width_triangle, perim3, dist_comm g.T g.A]
  linarith only [h, g.detour ha, g.gap_nonneg]

theorem gap_saving {c : ℝ} (hG : 1 ≤ g.G) (ht : g.t ≤ 1)
    (hc : 100 * g.t ≤ c) (ht' : 0 ≤ g.t) : 100 * g.gap ≤ c := by
  linarith only [g.gap_ub hG, mul_le_mul_of_nonneg_left ht ht', hc, ht']

end Stage

end Consecutive.Price
end
end
end FilePriceGap

-- Runs.PriceAmplify
section FilePriceAmplify
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

variable {K X : Type} [Field K] [NumberField K]
variable {H : ColdPrice K} {s : Finset Plane} {L : Layout Plane X}

def Bound (T : X → K) (h : ℝ) : Prop :=
  ∀ (v : Place K) x, v.abv (T x) ≤ exp (Gauge.arch v h)

theorem Bound.fin {T : X → K} {h : ℝ} (ht : Bound T h) (w : FinPlace K) (x : X) :
    w.abv (T x) ≤ 1 := by
  simpa only [Place.abv_fin, Gauge.arch_eq_zero (show ¬ Gauge.IsArch (Place.fin w) by simp),
    Real.exp_zero] using ht (Place.fin w) x

theorem Bound.inf {T : X → K} {h : ℝ} (ht : Bound T h) (w : InfinitePlace K) (x : X) :
    w (T x) ≤ exp h := by
  have hi := ht (Place.inf w) x
  rw [Gauge.arch_eq (by simp)] at hi
  exact hi

theorem Bound.mono {T : X → K} {h b : ℝ} (ht : Bound T h) (he : h ≤ b) :
    Bound T b := by
  intro v x
  refine (ht v x).trans (Real.exp_le_exp.mpr ?_)
  unfold Gauge.arch
  split <;> first | exact he | exact le_rfl

theorem Bound.power {T : X → K} {h : ℝ} (ht : Bound T h) (n : ℕ) :
    Bound (tpow T n) ((n : ℝ) * h) := by
  intro v x
  rw [tpow_apply, map_prod]
  calc
    _ ≤ ∏ _i : Fin n, exp (Gauge.arch v h) :=
      Finset.prod_le_prod₀ (fun _ _ => v.abv.nonneg _) (fun _ _ => ht v _)
    _ = exp (Gauge.arch v (n * h)) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      unfold Gauge.arch
      split <;> simp

theorem tpow_congr (w : FinPlace K) {T V : X → K} {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (ht : ∀ x, w.abv (T x) ≤ 1)
    (hd : ∀ x, w.abv (T x - V x) ≤ ρ) (n : ℕ) (x : Fin n → X) :
    w.abv (tpow T n x - tpow V n x) ≤ ρ := by
  have hu : IsNonarchimedean w.abv :=
    Place.isNonarchimedean (.fin w) (by simp)
  have hv (i : X) : w.abv (V i) ≤ 1 := by
    calc
      w.abv (V i) = w.abv (T i + -(T i - V i)) := by rw [← sub_eq_add_neg, sub_sub_cancel]
      _ ≤ _ := hu _ _
      _ ≤ 1 := max_le (ht i) (by rw [w.abv.map_neg]; exact (hd i).trans hρ')
  have haux (a : Finset (Fin n)) :
      w.abv ((∏ i ∈ a, T (x i)) - (∏ i ∈ a, V (x i))) ≤ ρ := by
    induction a using Finset.induction_on with
    | empty => simpa
    | @insert j a hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj,
        show T (x j) * (∏ i ∈ a, T (x i)) - V (x j) * (∏ i ∈ a, V (x i)) =
          (T (x j) - V (x j)) * (∏ i ∈ a, T (x i)) +
            V (x j) * ((∏ i ∈ a, T (x i)) - (∏ i ∈ a, V (x i))) by ring]
      refine (hu _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_prod]
        exact (mul_le_of_le_one_right (w.abv.nonneg _)
          (Finset.prod_le_one₀ (fun _ _ => w.abv.nonneg _) (fun _ _ => ht _))).trans (hd _)
      · rw [map_mul]
        exact (mul_le_of_le_one_left (w.abv.nonneg _) (hv _)).trans ih
  exact haux Finset.univ

variable [Finite X]

omit [NumberField K] in
theorem val_smul {d : K} (hd : d ≠ 0) (H : ColdPrice K) (L : Layout Plane X) (T : X → K) :
    H.val L (d • T) = H.val L T := by
  rw [H.val_smul, trivAV_eq_one hd]
  simp [logBot]

theorem local_savings (hm : HeightPrice.Menu H) (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} {h p a ζ : ℝ} (m : ℤ) (hz : 0 < ζ) (hz' : ζ ≤ 1) (hh : 16 ≤ ζ * h)
    (hcard : 8 * log (Nat.card X) ≤ ζ * h)
    (hT : Bound T a) (ha : a ≤ 10 * h) (hmass : a + ζ * h / 2 ≤ log |(m : ℝ)|)
    (hc : ∀ w : FinPlace K, w.abv m < 1 →
      ∃ V, H.val L V ≤ ↑p ∧ ∀ x, w.abv (T x - V x) ≤ w.abv m) :
    H.val L T ≤ ↑(p + (Flat.width s + 1) * 300 / ζ) := by
  have half : log |(m : ℝ)| + -(ζ*h/2) ≥ a := by linarith
  refine hm (h := h) hs hL hz hz' hh ?_
    ((Gauge.light_log (m : K)).add (Gauge.light_arch (-(ζ * h / 2)))) ?_
    (hT.mono ha) ?_
  · linarith
  · rw [Gauge.mean_add (Gauge.light_log _) (Gauge.light_arch _),
      Gauge.product_formula, Gauge.mean_arch]
    exact le_of_eq (by ring)
  · intro v
    cases v with
    | inf w =>
      refine ⟨0, by simp, fun x => ?_⟩
      rw [sub_zero, Gauge.arch_eq (by simp)]
      change w (T x) ≤ exp (log (w m) + _)
      rw [w.map_intCast, Int.norm_eq_abs]
      exact (hT.inf w x).trans (Real.exp_le_exp.mpr half)
    | fin w =>
      by_cases hw : w.abv m < 1
      · obtain ⟨V, hp, hsmall⟩ := hc w hw
        refine ⟨V, hp, fun x => ?_⟩
        rw [Gauge.arch_eq_zero (by simp), add_zero, Pi.sub_apply]
        exact (hsmall x).trans (Real.le_exp_log _)
      · refine ⟨0, by simp, fun x => ?_⟩
        rw [sub_zero, Gauge.arch_eq_zero (by simp), add_zero]
        exact (hT.fin w x).trans ((not_lt.mp hw).trans (Real.le_exp_log _))

theorem local_transfer (hm : HeightPrice.Menu H) (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} {h p : ℝ} (m : ℤ) (hh : 16 ≤ h)
    (hcard : 8 * log (Nat.card X) ≤ h)
    (hT : Bound T h) (hmass : 2 * h ≤ log |(m : ℝ)|)
    (hc : ∀ w : FinPlace K, w.abv m < 1 →
      ∃ V, H.val L V ≤ ↑p ∧ ∀ x, w.abv (T x - V x) ≤ w.abv m) :
    H.val L T ≤ ↑(p + (Flat.width s + 1) * 300) := by
  have h := local_savings hm hs hL m zero_lt_one le_rfl (by simpa using hh :
    16 ≤ (1:ℝ) * h) (by simpa) hT (by linarith) (by linarith) hc
  simpa only [div_one] using h

theorem local_amplification (hm : HeightPrice.Menu H) (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} {h p : ℝ} (m : ℤ) (n : ℕ) (hn : 0 < n) (hh : 16 ≤ h)
    (hcard : 8 * log (Nat.card X) ≤ h)
    (d : 𝓞 K) (hd : d ≠ 0) (hT : Bound ((d : K) • T) h)
    (hmass : 2 * (n * h) ≤ log |(m : ℝ)|)
    (hc : ∀ w : FinPlace K, w.abv m < 1 →
      ∃ V, H.val L V ≤ ↑p ∧ ∀ x, w.abv (T x - V x) ≤ w.abv m) :
    H.val L T ≤ ↑(p + (Flat.width s + 1) * 300 / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (d : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hd
  have hh' : 16 ≤ n * h :=
    hh.trans (le_mul_of_one_le_left (by linarith : 0 ≤ h)
      (by exact_mod_cast (show 1 ≤ n from hn)))
  have hc' : 8 * log (Nat.card (Fin n → X)) ≤ n * h := by
    rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hcard hn'.le
  have hpow := local_transfer (p := n * p) hm hs ((L.supp_pow n).trans hL)
    m hh' hc' (hT.power n) hmass (by
      intro w hw
      obtain ⟨V, hp, hv⟩ := hc w hw
      refine ⟨tpow ((d : K) • V) n, ?_, ?_⟩
      · rw [H.val_tpow, val_smul hd', ← nsmul_eq_mul, WithBot.coe_nsmul]
        exact nsmul_le_nsmul_right hp n
      · apply tpow_congr w (w.abv.nonneg _) hw.le (hT.fin w)
        intro x
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, map_mul]
        exact (mul_le_of_le_one_left (w.abv.nonneg _) (w.abv_le_one d)).trans (hv x))
  by_cases ht : T = 0
  · simp [ht]
  rw [H.val_tpow, val_smul hd', H.val_eq_real L ht, ← WithBot.coe_nsmul,
    nsmul_eq_mul, WithBot.coe_le_coe] at hpow
  rw [H.val_eq_real L ht, WithBot.coe_le_coe]
  apply (mul_le_mul_iff_right₀ hn').mp
  rwa [mul_add, mul_div_cancel₀ _ hn'.ne']

theorem small_increase (hm : HeightPrice.Menu H) (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} {h p : ℝ} (m : ℤ) (n : ℕ) (k : ℕ) (hk : 0 < k) (hh : 16 ≤ h)
    (hcard : 8 * log (Nat.card X) ≤ h)
    (d : 𝓞 K) (hd : d ≠ 0) (hT : Bound ((d : K) • T) h)
    (hn : 1200 * k * (Flat.width s + 1) ≤ n)
    (hmass : 2 * (n * h) ≤ log |(m : ℝ)|)
    (hc : ∀ w : FinPlace K, w.abv m < 1 →
      ∃ V, H.val L V ≤ ↑(p + 1 / (4 * k)) ∧ ∀ x, w.abv (T x - V x) ≤ w.abv m) :
    H.val L T ≤ ↑(p + 1 / (2 * k)) := by
  have hw : 0 ≤ Flat.width s := H.width_nonneg s hs
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  refine (local_amplification hm hs hL m n (by exact_mod_cast hn') hh hcard d hd hT
    hmass hc).trans (WithBot.coe_le_coe.mpr ?_)
  have hfrac : (Flat.width s + 1) * 300 / n ≤ 1 / (4 * k) := by
    rw [div_le_div_iff₀ hn' (by positivity)]
    linarith
  linarith [show (1 : ℝ) / (2 * k) = 2 * (1 / (4 * k)) by field_simp; ring]

end Consecutive.Price
end
end
end FilePriceAmplify

-- Runs.PriceSelection
section FilePriceSelection
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

variable {I : Type} [Finite I] [DecidableEq I]

theorem choose_groups (i₀ : I) (F : Finset I → ℝ) {lo hi δ : ℝ} (hδ : 0 < δ)
    (hlo : lo ≤ F {i₀}) (hhi : ∀ S, S.Nonempty → F S ≤ hi) :
    ∃ S : Finset I, S.Nonempty ∧ lo ≤ F S ∧ δ * (S.card - 1 : ℝ) ≤ hi - lo ∧
      ∀ i, F (insert i S) ≤ F S + δ := by
  let := Fintype.ofFinite I
  let t : Finset (Finset I) := Finset.univ.erase ∅
  have ht (A : Finset I) : A ∈ t ↔ A.Nonempty := by
    simp [t, Finset.nonempty_iff_ne_empty]
  have hsingle := (ht {i₀}).mpr (Finset.singleton_nonempty _)
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image t
    (fun A => F A - δ * A.card) ⟨_, hsingle⟩
  have hsingle' := hmax {i₀} hsingle
  rw [Finset.card_singleton, Nat.cast_one] at hsingle'
  refine ⟨S, (ht S).mp hS, ?_, ?_, fun i => ?_⟩
  · have h : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr ((ht S).mp hS)
    linarith [mul_le_mul_of_nonneg_left h hδ.le]
  · linarith [hhi S ((ht S).mp hS)]
  · by_cases hiS : i ∈ S
    · rw [Finset.insert_eq_of_mem hiS]
      exact le_add_of_nonneg_right hδ.le
    have h := hmax (insert i S) ((ht _).mpr (Finset.insert_nonempty _ _))
    rw [Finset.card_insert_of_notMem hiS, Nat.cast_add, Nat.cast_one] at h
    linarith

theorem short_stack (i₀ : I) (F : Finset I → ℝ) {lo hi : ℝ} (k : ℕ) (hk : 0 < k)
    (hlo : lo ≤ F {i₀}) (hhi : ∀ S, S.Nonempty → F S ≤ hi) :
    ∃ S : Finset I, S.Nonempty ∧ lo ≤ F S ∧ (S.card : ℝ) ≤ 1 + 4 * k * (hi - lo) ∧
      ∀ i, F (insert i S) ≤ F S + 1 / (4 * k) := by
  obtain ⟨S, hS, hl, hcard, hf⟩ := choose_groups i₀ F
    (show 0 < 1 / (4 * k : ℝ) by positivity) hlo hhi
  refine ⟨S, hS, hl, ?_, hf⟩
  rw [one_div, inv_mul_le_iff₀ (by positivity)] at hcard
  linarith

end Consecutive.Price
end
end
end FilePriceSelection

-- Runs.PriceStack
section FilePriceStack
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost

abbrev Tag (I : Type) := Option (Option I)
abbrev Space (I C X : Type) := Tag I × C × X

variable {K I C X : Type} [Field K]
variable {s : Finset Plane} {M : Plane} {L : Layout Plane X}

def scene (I C : Type) (M : Plane) (L : Layout Plane X) : Layout Plane (Space I C X) :=
  (Layout.atom M (Tag I)).prod ((Layout.atom M C).prod L)

theorem supp_scene (I C : Type) (hm : M ∈ s) (hl : L.supp ⊆ s) :
    (scene I C M L).supp ⊆ s := by
  refine (Layout.supp_prod _ _).trans (Set.union_subset ?_ ?_)
  · exact (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr hm)
  · exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr hm)) hl)

def stack [DecidableEq I] (U : I → C × X → K) (S : Finset I) (D : C × X → K) :
    Space I C X → K
  | (none, _) => 0
  | (some none, z) => D z
  | (some (some i), z) => if i ∈ S then U i z else 0

def spike (I : Type) (D : C × X → K) : Space I C X → K
  | (some none, z) => D z
  | _ => 0

theorem spike_sub (I : Type) (D E : C × X → K) :
    spike I (D - E) = spike I D - spike I E := by
  funext x
  rcases x with ⟨_ | (_ | i), z⟩ <;> simp [spike]

def route (b : Bool) (t : Tag I) : Tag I :=
  match t with
  | none => none
  | some none => if b then t else none
  | some (some _) => if b then none else t

theorem route_local (I C : Type) (M : Plane) (L : Layout Plane X) :
    ((Layout.atom M Bool).prod (scene I C M L)).Local (scene I C M L)
      (fun (b,z) => (route b z.1,z.2)) := by
  rintro a ⟨b,t,u⟩ ⟨b',t',u'⟩ ⟨hb,ht,hu⟩
  refine ⟨fun e => ?_, hu⟩
  obtain rfl : b = b' := hb e
  obtain rfl : t = t' := ht e
  rfl

variable [DecidableEq I] [Finite I] [Finite C] [Finite X]

theorem marked_stack (H : ColdPrice K) (M : Plane) (L : Layout Plane X)
    (U : I → C × X → K) (S : Finset I) (D : C × X → K) (m : ℕ) :
    H.val (wave (scene I C M L) M m)
        (markedTensor m (stack U S 0) (spike I D)) ≤
      ↑((m : ℝ) * H.real (scene I C M L) (stack U S D)) := by
  refine markedTensor_price_le H m _ _ _ _ _ _ (route_local I C M L) ?_ ?_
  · rintro ⟨_ | (_ | i), z⟩ <;> simp [route, stack]
  · rintro ⟨_ | (_ | i), z⟩ <;> simp [route, stack, spike]

theorem price_projection (H : ColdPrice K) (M : Plane) (L : Layout Plane X)
    (U : I → C × X → K) (S : Finset I) (D : C × X → K) :
    H.val (scene I C M L) (stack U S 0) ≤ H.val (scene I C M L) (stack U S D) := by
  refine H.val_le_of_pull (f := fun z => (route false z.1,z.2)) ?_ ?_
  · exact (route_local I C M L).comp
      (((scene I C M L).local_const _ false).prod (scene I C M L).local_id)
  · rintro ⟨_ | (_ | i), z⟩ <;> simp [route, stack]

theorem price_projection_mono (H : ColdPrice K) (M : Plane) (L : Layout Plane X)
    (U : I → C × X → K) {S R : Finset I} (hr : S ⊆ R) (D : C × X → K) :
    H.val (scene I C M L) (stack U S D) ≤ H.val (scene I C M L) (stack U R D) := by
  let f : Tag I → Tag I
    | some (some i) => if i ∈ S then some (some i) else none
    | t => t
  refine H.val_le_of_pull (f := fun z => (f z.1,z.2)) ?_ ?_
  · exact fun _ _ _ h => ⟨fun e => congrArg f (h.1 e), h.2⟩
  · rintro ⟨_ | (_ | i), z⟩
    · rfl
    · rfl
    · by_cases h : i ∈ S
      · simp [f, stack, h, hr h]
      · simp [f, stack, h]

section Columns

variable [Fintype C] [DecidableEq C]

def columns (A : C → C → K) (U : C × X → K) (x : C × X) : K :=
  ∑ c, U (c, x.2) * A x.1 c

def source (i : I) (S : Finset I) : Tag I → Tag I
  | none => none
  | some none => some (some i)
  | some (some j) => if j ∈ S then some (some j) else none

def entries (A : C → C → K) : Tag I → C → C → K
  | some none, c, t => A c t
  | _, c, t => if t = c then 1 else 0

theorem one_more (H : ColdPrice K) (M : Plane) (L : Layout Plane X)
    (U : I → C × X → K) (S : Finset I) (i : I) (A : C → C → K) :
    H.val (scene I C M L) (stack U S (columns A (U i))) ≤
      H.val (scene I C M L) (stack U (insert i S) 0) := by
  let f : Space I C X × C → Space I C X :=
    fun ((tag,_,x),t) => (source i S tag,t,x)
  let g : Space I C X × C → K := fun ((tag,c,_),t) => entries A tag c t
  have hf : ((scene I C M L).prod (.atom M C)).Local (scene I C M L) f := by
    rintro a ⟨⟨tag,c,x⟩,t⟩ ⟨⟨tag',c',x'⟩,t'⟩ ⟨⟨ht,_,hx⟩,ha⟩
    exact ⟨fun e => congrArg (source i S) (ht e), ha, hx⟩
  have hg : ((scene I C M L).prod (.atom M C)).At M g := by
    rintro ⟨⟨tag,c,x⟩,t⟩ ⟨⟨tag',c',x'⟩,t'⟩ ⟨⟨ht,hc,_⟩,ha⟩
    obtain rfl : tag = tag' := ht rfl
    obtain rfl : c = c' := hc rfl
    obtain rfl : t = t' := ha rfl
    rfl
  refine H.val_le_of_pull_contract (.atom M C) f g hf hg.pure (fun _ => trivAV_le_one _) ?_
  rintro ⟨_ | (_ | j), c, x⟩
  · simp [f, source, stack]
  · simp [f, g, source, entries, stack, columns]
  · by_cases hj : j ∈ S
    · simp [f, g, source, entries, stack, hj]
    · simp [f, g, source, entries, stack, hj]

end Columns

section Heights

variable [NumberField K]

omit [Finite I] [Finite C] [Finite X] in
theorem stack_bound (S : Finset I) {U : I → C × X → K} {D : C × X → K}
    {c : K} {h : ℝ} (hu : ∀ i ∈ S, Bound (c • U i) h)
    (hd : Bound (c • D) h) :
    Bound (c • stack U S D) h := by
  rintro v ⟨_ | (_ | j), z⟩
  · simp [stack, (Real.exp_pos _).le]
  · exact hd v z
  · by_cases hj : j ∈ S
    · simpa [stack, hj] using hu j hj v z
    · simp [stack, hj, (Real.exp_pos _).le]

omit [Finite I] [Finite C] [Finite X] [DecidableEq I] in
theorem spike_bound (I : Type) {D : C × X → K}
    {c : K} {h : ℝ} (hd : Bound (c • D) h) : Bound (c • spike I D) h := by
  rintro v ⟨_ | (_ | j), z⟩
  · simp [spike, (Real.exp_pos _).le]
  · exact hd v z
  · simp [spike, (Real.exp_pos _).le]

omit [Finite I] [Finite C] [Finite X] in
theorem sub_stack_abv (S : Finset I) (U : I → C × X → K) {D E : C × X → K}
    {m : ℤ} (w : FinPlace K) (hc : ∀ x, w.abv (D x - E x) ≤ w.abv m) :
    ∀ x, w.abv (stack U S D x - stack U S E x) ≤ w.abv m := by
  rintro ⟨_ | (_ | j), z⟩
  · simp [stack, w.abv.nonneg]
  · exact hc z
  · simp [stack, w.abv.nonneg]

omit [Finite I] [Finite C] [Finite X] [NumberField K] in
theorem stack_ne_zero {S : Finset I} (hs : S.Nonempty) {U : I → C × X → K}
    (hn : ∀ i, U i ≠ 0) (D : C × X → K) :
    stack U S D ≠ 0 := by
  obtain ⟨i, hi⟩ := hs
  obtain ⟨z, hz⟩ := Function.ne_iff.mp (hn i)
  refine Function.ne_iff.mpr ⟨(some (some i),z), ?_⟩
  simpa [stack, hi] using hz

end Heights

end Consecutive.Price
end
end
end FilePriceStack

-- Runs.PriceExtract
section FilePriceExtract
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost

variable {K I C X : Type} [Field K] [NumberField K] [Finite I] [Finite X]
  [Fintype C] [DecidableEq I] [DecidableEq C]
variable {s : Finset Plane} {M : Plane} {L : Layout Plane X} {H : ColdPrice K}

theorem extract_stack (hm : HeightPrice.Menu H) (hM : M ∈ s) (hL : L.supp ⊆ s)
    (U : I → C × X → K) (D : C × X → K) (i₀ : I)
    {lo hi : ℝ} (hlo : lo ≤ H.real (scene I C M L) (stack U {i₀} 0))
    (hhi : ∀ S, S.Nonempty → H.real (scene I C M L) (stack U S 0) ≤ hi)
    {h : ℝ} (m : ℤ) (n k : ℕ) (hk : 0 < k) (hh : 16 ≤ h)
    (hcard : 8 * log (Nat.card (Space I C X)) ≤ h)
    (d : 𝓞 K) (hd : d ≠ 0)
    (hU : ∀ i, Bound ((d : K) • U i) h)
    (hD : Bound ((d : K) • D) h)
    (hn : 1200 * k * (Flat.width s + 1) ≤ n)
    (hmass : 2 * (n * h) ≤ log |(m : ℝ)|)
    (hc : ∀ w : FinPlace K, w.abv m < 1 →
      ∃ i A, ∀ z, w.abv (D z - columns A (U i) z) ≤ w.abv m) :
    ∃ S : Finset I, S.Nonempty ∧ lo ≤ H.real (scene I C M L) (stack U S 0) ∧
      (S.card : ℝ) ≤ 1 + 4 * k * (hi - lo) ∧
      H.val (scene I C M L) (stack U S D) ≤
        ↑(H.real (scene I C M L) (stack U S 0) + 1 / (2 * k)) := by
  obtain ⟨S, hS, hl, hsize, hcheap⟩ := short_stack i₀
    (fun R => H.real (scene I C M L) (stack U R 0)) k hk hlo hhi
  refine ⟨S, hS, hl, hsize, small_increase hm ⟨_, hM⟩ (supp_scene I C hM hL)
    m n k hk hh hcard d hd (stack_bound S (fun i _ => hU i) hD) hn hmass ?_⟩
  intro w hw
  obtain ⟨i, A, hc'⟩ := hc w hw
  refine ⟨_, (one_more H M L U S i A).trans ?_, sub_stack_abv S U w hc'⟩
  exact (H.val_le_real _ _).trans (WithBot.coe_le_coe.mpr (hcheap i))

omit [NumberField K] [DecidableEq C] in

theorem cost_of_difference (U : I → C × X → K) (S : Finset I) (D E : C × X → K)
    {k : ℕ} (hk : 0 < k)
    (hsmall : H.val (scene I C M L) (stack U S (D - E)) ≤
      ↑(H.real (scene I C M L) (stack U S 0) + 1 / (2 * k))) (r : ℕ) (hr : r ≤ k) :
    H.val (wave (scene I C M L) M r)
        (markedTensor r (stack U S 0) (spike I D - spike I E)) ≤
      ↑((r : ℝ) * H.real (scene I C M L) (stack U S 0) + 1/2) := by
  rw [← spike_sub]
  refine (marked_stack H M L U S (D - E) r).trans (WithBot.coe_le_coe.mpr ?_)
  have hreal : H.real (scene I C M L) (stack U S (D - E)) ≤
      H.real (scene I C M L) (stack U S 0) + 1 / (2 * k) := by
    by_cases hzero : stack U S (D - E) = 0
    · rw [hzero, H.real_zero]
      exact add_nonneg (H.real_nonneg _ _) (by positivity)
    rwa [H.val_eq_real _ hzero, WithBot.coe_le_coe] at hsmall
  refine (mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg r)).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (r : ℝ) ≤ k := by exact_mod_cast hr
  linarith

end Consecutive.Price
end
end
end FilePriceExtract

-- Runs.PriceInsert
section FilePriceInsert
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost

variable {K X : Type} [Field K]

theorem scale_marked (m : ℕ) (d c : K) (U C : X → K) :
    markedTensor m (d • U) (c • C) =
      (c * d^(m-1)) • markedTensor m U C := by
  funext ⟨k,x⟩
  simp only [markedTensor_eq_mul_prod_erase, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]
  ring

variable [NumberField K]

theorem bound_marked {U C : X → K} {e a : ℝ} (he : 0 ≤ e)
    (hu : Bound U e) (hc : Bound C a) (m : ℕ) :
    Bound (markedTensor m U C) (a + m * e) := by
  intro v z
  have he' : 0 ≤ Gauge.arch v e := by unfold Gauge.arch; split <;> simp [he]
  exact (markedTensor_abv m he' (hu v) (hc v) z).trans_eq (by
    unfold Gauge.arch; split <;> simp)

theorem finite_marked {U C : X → K} {e : ℝ} (hu : Bound U e)
    {d : ℤ} (hc : ∀ (w : FinPlace K) x, w.abv (C x) ≤ w.abv d) (m : ℕ) :
    ∀ (w : FinPlace K) x, w.abv (markedTensor m U C x) ≤ w.abv d := by
  rintro w ⟨k, x⟩
  rw [markedTensor_eq_mul_prod_erase, map_mul, map_prod]
  exact (mul_le_of_le_one_right (w.abv.nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => w.abv.nonneg _) (fun _ _ => hu.fin w _))).trans (hc w _)

variable {s : Finset Plane} {M : Plane} {L : Layout Plane X} {H : ColdPrice K} [Finite X]

theorem insert_from_difference (hm : HeightPrice.Menu H) (hM : M ∈ s) (hL : L.supp ⊆ s)
    {U C D : X → K} {h p e a ζ : ℝ} (m : ℕ) (d c : K) (hd : d ≠ 0) (hc : c ≠ 0)
    (hz : 0 < ζ) (hz' : ζ ≤ 1) (hh : 16 ≤ ζ * h) (he : 0 ≤ e)
    (hcard : 8 * log (Nat.card (Fin m × (Fin m → X))) ≤ ζ * h)
    (hu : Bound (d • U) e) (ht : Bound (c • C) a)
    (ha : a + m * e ≤ 10 * h)
    (g : ℤ) (hmass : a + m * e + ζ * h / 2 ≤ log |(g : ℝ)|)
    (hdiv : ∀ (w : FinPlace K) x, w.abv (c * D x) ≤ w.abv g)
    (hdiff : H.val (wave L M m) (markedTensor m U (C - D)) ≤ ↑p) :
    H.val (wave L M m) (markedTensor m U C) ≤ ↑(p + (Flat.width s + 1) * 300 / ζ) := by
  have hd' : c * d^(m-1) ≠ 0 := mul_ne_zero hc (pow_ne_zero _ hd)
  rw [← val_smul hd', ← scale_marked]
  refine local_savings hm ⟨_,hM⟩ (wave_supp m hL hM) g hz hz' hh hcard
    (bound_marked he hu ht m) ha hmass ?_
  intro w _
  refine ⟨markedTensor m (d • U) (c • (C - D)), ?_, fun x => ?_⟩
  · rwa [scale_marked, val_smul hd']
  · rw [smul_sub, markedTensor_sub, Pi.sub_apply, sub_sub_cancel]
    exact finite_marked (C := c • D) hu hdiv m w x

end Consecutive.Price
end
end
end FilePriceInsert

-- Runs.PriceJoint
section FilePriceJoint
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost

variable {K I C X : Type} [Field K] [NumberField K] [Finite I] [Finite X]
  [Fintype C] [DecidableEq I] [DecidableEq C]
variable {s : Finset Plane} {M : Plane} {L : Layout Plane X} {H : ColdPrice K}

def toll (s : Finset Plane) (ζ : ℝ) : ℝ := 1/2 + (Flat.width s + 1) * 300 / ζ

omit [Finite I] [DecidableEq I] [Finite X] [Fintype C] [DecidableEq C] in
theorem div_spike (I : Type) {D : C × X → K} {c : K} {g : ℤ}
    (hdiv : ∀ (w : FinPlace K) x, w.abv (c * D x) ≤ w.abv g) :
    ∀ (w : FinPlace K) x, w.abv (c * spike I D x) ≤ w.abv g := by
  rintro w ⟨_ | (_ | i), z⟩
  · simp [spike, w.abv.nonneg]
  · exact hdiv w z
  · simp [spike, w.abv.nonneg]

omit [Finite X] [Finite I] [DecidableEq I] [Fintype C] [DecidableEq C] in
theorem bound_zero {d : K} {h : ℝ} : Bound (d • (0 : X → K)) h := by
  intro v x
  simp [(Real.exp_pos _).le]

theorem price_stack (hm : HeightPrice.Menu H) (hM : M ∈ s) (hL : L.supp ⊆ s)
    (U : I → C × X → K) (D E : C × X → K) (i₀ : I)
    {lo hi : ℝ} (hlo : lo ≤ H.real (scene I C M L) (stack U {i₀} 0))
    (hhi : ∀ S, S.Nonempty → H.real (scene I C M L) (stack U S 0) ≤ hi)
    {h e a ζ : ℝ} (m : ℤ) (n k : ℕ) (hk : 0 < k) (hh : 16 ≤ ζ * h)
    (hz : 0 < ζ) (hz' : ζ ≤ 1) (he : 0 ≤ e)
    (hcard : 8 * log (Nat.card (Space I C X)) ≤ h)
    (hcount : ∀ r : ℕ, r ≤ k →
      8 * log (Nat.card (Fin r × (Fin r → Space I C X))) ≤ ζ * h)
    (d : 𝓞 K) (hd : d ≠ 0)
    (hU : ∀ i, Bound ((d : K) • U i) h)
    (hD : Bound ((d : K) • (D - E)) h)
    (hn : 1200 * k * (Flat.width s + 1) ≤ n)
    (hmass : 2 * (n * h) ≤ log |(m : ℝ)|)
    (hmatch : ∀ w : FinPlace K, w.abv m < 1 →
      ∃ i A, ∀ z, w.abv ((D - E) z - columns A (U i) z) ≤ w.abv m)
    (b c : K) (hb : b ≠ 0) (hc : c ≠ 0)
    (hu : ∀ i, Bound (b • U i) e) (ht : Bound (c • D) a)
    (ha : a + k * e ≤ 10 * h)
    (g : ℤ) (hgain : a + k * e + ζ * h / 2 ≤ log |(g : ℝ)|)
    (hdiv : ∀ (w : FinPlace K) z, w.abv (c * E z) ≤ w.abv g) :
    ∃ S : Finset I, S.Nonempty ∧ (S.card : ℝ) ≤ 1 + 4 * k * (hi - lo) ∧
      H.real (scene I C M L) (stack U S 0) ∈ Set.Icc lo hi ∧
      H.val (scene I C M L) (stack U S (D - E)) ≤
        ↑(H.real (scene I C M L) (stack U S 0) + 1 / (2 * k)) ∧
      ∀ r : ℕ, r ≤ k → H.val (wave (scene I C M L) M r)
          (markedTensor r (stack U S 0) (spike I D)) ≤
        ↑((r : ℝ) * H.real (scene I C M L) (stack U S 0) + toll s ζ) := by
  have hpos : 0 < h := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hh) hz.le
  have hh' : 16 ≤ h := hh.trans (mul_le_of_le_one_left hpos.le hz')
  obtain ⟨S, hS, hl, hsize, hδ⟩ := extract_stack hm hM hL U (D - E) i₀ hlo hhi
    m n k hk hh' hcard d hd hU hD hn hmass hmatch
  refine ⟨S, hS, hsize, ⟨hl, hhi S hS⟩, hδ, fun r hr => ?_⟩
  have hre := mul_le_mul_of_nonneg_right (show (r : ℝ) ≤ k by exact_mod_cast hr) he
  rw [toll, ← add_assoc]
  exact insert_from_difference hm hM (supp_scene I C hM hL) r b c hb hc hz hz' hh he
    (hcount r hr) (stack_bound S (fun i _ => hu i) bound_zero) (spike_bound I ht)
    (by linarith only [ha, hre]) g (by linarith only [hgain, hre]) (div_spike I hdiv)
    (cost_of_difference U S D E hk hδ r hr)

theorem exists_price (K : Type) [Field K] [NumberField K] :
    ∃ H : ColdPrice K, HeightPrice.Menu H ∧ H.ProductFormulaAt (RingHom.id K) :=
  HeightPrice.exists_price K

end Consecutive.Price
end
end
end FilePriceJoint

-- Runs.PricePlacement
section FilePricePlacement
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost Flat Flat.Cap Geometry

structure Placement where
  A : Plane
  L : Plane
  M : Plane
  P : Plane
  T : Plane

namespace Placement

variable (p : Placement)

def sites : Finset Plane := {p.A,p.L,p.M,p.P,p.T}

def evals : Finset Plane := {p.L,p.M,p.P,p.T}

def ref (x y z u v : ℝ) : ℝ :=
  dist p.A p.L * x + dist p.L p.M * y + dist p.M p.T * z +
    width p.evals * u + dist p.A p.T * v

abbrev Body (A D V B R : Type) := (A × D × V × V × B) × R

abbrev Raw (I C A D V B R : Type) := Space I C (Body A D V B R)

abbrev Output (I C A D V B R F : Type) := Raw I C A D V B R × F × F

def body (A D V B R : Type) : Layout Plane (Body A D V B R) :=
  ((Layout.atom p.A A).prod ((Layout.atom p.L D).prod ((Layout.atom p.L V).prod
      ((Layout.atom p.P V).prod (Layout.atom p.T B))))).prod (Layout.atom p.T R)

def raw (I C A D V B R : Type) : Layout Plane (Raw I C A D V B R) :=
  scene I C p.M (p.body A D V B R)

def output (I C A D V B R F : Type) : Layout Plane (Output I C A D V B R F) :=
  (p.raw I C A D V B R).prod (Layout.wire p.A p.T F)

theorem supp_body (A D V B R : Type) : (p.body A D V B R).supp ⊆ p.sites := by
  unfold body
  repeat' first
    | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
  all_goals simp [sites]

theorem supp_raw (I C A D V B R : Type) : (p.raw I C A D V B R).supp ⊆ p.sites :=
  supp_scene I C (by simp [sites]) (p.supp_body A D V B R)

theorem supp_output (I C A D V B R F : Type) :
    (p.output I C A D V B R F).supp ⊆ p.sites := by
  refine (Layout.supp_prod ..).trans (Set.union_subset (p.supp_raw ..) ?_)
  refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_) <;>
    refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_) <;> simp [sites]

end Placement

namespace Stage

variable (g : Stage)

def base : Placement := ⟨g.A, g.L, g.M, g.P, g.T⟩

def first : Placement := ⟨g.L, g.L, g.M, g.L, g.M⟩

def second : Placement :=
  ⟨pt (-2) (-g.t), g.L, g.M, pt (g.a + 2*g.G) (-g.t), pt (g.a + 2*g.G) (-g.t)⟩

theorem first_sites : g.first.sites = {g.L,g.M} := by
  ext
  simp [Placement.sites, first]

theorem first_eval : g.first.evals = {g.L,g.M} := by
  ext
  simp [Placement.evals, first]

theorem first_width : width g.first.sites = g.a :=
  (congrArg width g.first_sites).trans ((width_pair ..).trans g.dist_LM)

theorem first_eval_width : width g.first.evals = g.a :=
  (congrArg width g.first_eval).trans ((width_pair ..).trans g.dist_LM)

theorem first_ref (x y z u v : ℝ) :
    g.first.ref x y z u v = g.a * (y + u + v) := by
  rw [Placement.ref, first_eval_width]
  simp only [first, dist_self, g.dist_LM]
  ring

end Stage

end Consecutive.Price
end
end
end FilePricePlacement

-- Runs.PriceCore
section FilePriceCore
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost

namespace Placement

abbrev Core (I C A D V B : Type) := Space I C (A × D × V × V × B)

def core (p : Placement) (I C A D V B : Type) : Layout Plane (Core I C A D V B) :=
  scene I C p.M ((Layout.atom p.A A).prod ((Layout.atom p.L D).prod ((Layout.atom p.L V).prod
    ((Layout.atom p.P V).prod (Layout.atom p.T B)))))

def packed (p : Placement) (I C A D V B R : Type) : Layout Plane (Core I C A D V B × R) :=
  (p.core I C A D V B).prod (.atom p.T R)

variable {I C A D V B R F W K : Type}

def split : Raw I C A D V B R ≃ Core I C A D V B × R where
  toFun := fun (tag,c,x,r) => ((tag,c,x),r)
  invFun := fun ((tag,c,x),r) => (tag,c,x,r)
  left_inv _ := rfl
  right_inv _ := rfl

def pack (Z : Raw I C A D V B R → K) : Core I C A D V B × R → K := Z ∘ split.symm

theorem split_local (p : Placement) :
    (p.raw I C A D V B R).Local (p.packed I C A D V B R) split :=
  fun _ _ _ h => ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩

theorem packed_supp (p : Placement) (I C A D V B R : Type) :
    (p.packed I C A D V B R).supp ⊆ p.sites := by
  unfold packed core scene
  repeat' first
    | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
  all_goals simp [sites]

def runTest [CommSemiring K] [Fintype W] [Fintype R]
    (f : Core I C A D V B × R → F → W → K)
    (g : Core I C A D V B × R → F → W → R → K)
    (Z : Raw I C A D V B R → K) : Output I C A D V B R F → K :=
  fun j => act f g (pack Z) (split j.1,j.2)

theorem runTest_apply [CommSemiring K] [Fintype W] [Fintype R]
    (f : Core I C A D V B × R → F → W → K)
    (g : Core I C A D V B × R → F → W → R → K)
    (Z : Raw I C A D V B R → K) (tag : Tag I) (c : C) (x : A × D × V × V × B) (r : R)
    (u v : F) :
    runTest f g Z ((tag,c,x,r),u,v) =
      ∑ w, ∑ h, g ((tag,c,x),r) v w h * (f ((tag,c,x),r) u w * Z (tag,c,x,h)) := rfl

def inlet (f : A → F → W → K) (z : Core I C A D V B × R) := f z.1.2.2.1

def outlet (g : B → R → F → W → R → K) (z : Core I C A D V B × R) :=
  g z.1.2.2.2.2.2.2 z.2

theorem inlet_at (p : Placement) (f : A → F → W → K) :
    (p.packed I C A D V B R).At p.A (inlet f) :=
  fun _ _ h => congrArg f (h.1.2.2.1 rfl)

theorem outlet_at (p : Placement) (g : B → R → F → W → R → K) :
    (p.packed I C A D V B R).At p.T (outlet g) :=
  fun _ _ h => congrArg₂ g (h.1.2.2.2.2.2.2 rfl) (h.2 rfl)

variable [Finite I] [Finite C] [Finite A] [Finite D] [Finite V] [Finite B] [Finite R]

theorem pack_val [Field K] (H : ColdPrice K) (p : Placement)
    (Z : Raw I C A D V B R → K) :
    H.val (p.packed I C A D V B R) (pack Z) = H.val (p.raw I C A D V B R) Z :=
  H.val_equiv split.symm (p.split_local.symm) (fun _ => rfl)

omit [Finite I] [Finite C] [Finite A] [Finite D] [Finite V] [Finite B] [Finite R] in
def split_wave (n : ℕ) :
    Fin n × (Fin n → Raw I C A D V B R) ≃ Fin n × (Fin n → Core I C A D V B × R) where
  toFun := fun (k,x) => (k, split ∘ x)
  invFun := fun (k,x) => (k, split.symm ∘ x)
  left_inv _ := rfl
  right_inv _ := rfl

theorem pack_marked [Field K] (H : ColdPrice K) (p : Placement)
    (U Z : Raw I C A D V B R → K) (n : ℕ) :
    H.val (wave (p.packed I C A D V B R) p.M n) (markedTensor n (pack U) (pack Z)) =
    H.val (wave (p.raw I C A D V B R) p.M n) (markedTensor n U Z) := by
  apply Eq.symm
  refine H.val_equiv (split_wave n) ?_ ?_
  · exact fun a _ _ h => ⟨h.1, fun i => p.split_local a (h.2 i)⟩
  · rintro ⟨k,x⟩
    change markedTensor n U Z (k,x) = markedTensor n (pack U) (pack Z) (k,split ∘ x)
    rw [markedTensor_eq_mul_prod_erase, markedTensor_eq_mul_prod_erase]
    rfl

variable [Field K] {P : UpperPrice K} {p : Placement} {a : ℝ}

theorem pack_cheap {Z : Raw I C A D V B R → K}
    (h : P.Cheap (p.raw I C A D V B R) Z a) :
    P.Cheap (p.packed I C A D V B R) (pack Z) a := h.pull (p.split_local.symm)

theorem cheap_output [Finite F] {Z : Output I C A D V B R F → K}
    (h : P.Cheap (p.output I C A D V B R F) Z a) :
    P.Cheap ((p.packed I C A D V B R).prod (.wire p.A p.T F))
      (fun j => Z (split.symm j.1,j.2)) a :=
  h.pull (fun site _ _ hs => ⟨p.split_local.symm site hs.1, hs.2⟩)

theorem unpack_output [Finite F] {Z : (Core I C A D V B × R) × F × F → K}
    (h : P.Cheap ((p.packed I C A D V B R).prod (.wire p.A p.T F)) Z a) :
    P.Cheap (p.output I C A D V B R F) (fun j => Z (split j.1,j.2)) a :=
  h.pull (fun site _ _ hs => ⟨p.split_local site hs.1, hs.2⟩)

section

variable [Fintype W] [Fintype R] [Finite F]

theorem has_test {U Z : Raw I C A D V B R → K}
    {f : Core I C A D V B × R → F → W → K}
    {g : Core I C A D V B × R → F → W → R → K}
    (hf : (p.packed I C A D V B R).At p.A f)
    (hg : (p.packed I C A D V B R).At p.T g)
    (hu : P.Cheap (p.output I C A D V B R F) (runTest f g U) a)
    (hz : P.Cheap (p.output I C A D V B R F) (runTest f g Z - tmul Z (wire F K)) a) :
    HasTest P p.A p.T F W (p.packed I C A D V B R) (pack U) (pack Z) a :=
  ⟨f, g, hf, hg, cheap_output hu, cheap_output hz⟩

end

end Placement

end Consecutive.Price
end
end
end FilePriceCore

-- Runs.PriceMirror
section FilePriceMirror
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open Real (exp log)

open OAI.NumberTheory.ABC.Cost Geometry

namespace Stage

variable (g : Stage)

def flat : Stage := {g with t := 0}

def reflected : Stage := {g with t := -g.t}

theorem flat_AL : dist g.A g.flat.L = 1 := by
  rw [A, flat, L, dist_horiz (by norm_num)]
  norm_num

theorem flat_MT : dist g.flat.M g.T = g.G := by
  simp only [flat, M, T]
  rw [dist_horiz (by linarith only [g.hG])]
  ring

theorem mirror : StackBound.Mirror g.A g.L g.M g.T
    g.reflected.L g.reflected.M g.flat.L g.flat.M where
  al := by
    change dist g.reflected.A g.reflected.L = _
    rw [g.reflected.dist_AL, g.dist_AL]
    simp [reflected]
  lm := by
    rw [g.reflected.dist_LM, g.dist_LM]
    rfl
  mt := by
    change dist g.reflected.M g.reflected.T = _
    rw [g.reflected.dist_MT, g.dist_MT]
    simp [reflected]
  l_mid := by ext i; fin_cases i <;> norm_num [L, pt, Scene.pt, reflected, flat]
  m_mid := by ext i; fin_cases i <;> norm_num [M, pt, Scene.pt, reflected, flat]; ring
  path := by rw [g.flat_AL, g.flat.dist_LM, g.flat_MT, g.dist_AT]; rfl

theorem fee_eq (A D B : Type) :
    StackBound.fee g.A g.L g.M g.T A D B -
      StackBound.fee g.A g.flat.L g.flat.M g.T A D B =
    (dist g.A g.L - 1) * log (Nat.card A) +
    (dist g.M g.T - g.G) * log (Nat.card B) := by
  rw [StackBound.fee, StackBound.fee, g.dist_LM, g.flat.dist_LM, g.flat_AL, g.flat_MT]
  change _ + g.a * _ + _ - (_ + g.a * _ + _) = _
  ring

theorem gap_masks_sharp (hG : 0 < g.G) (ht : g.t ^ 2 ≤ 1) :
    (dist g.A g.L - 1) + g.G/2 * (dist g.M g.T - g.G) ≤ 7/2 * g.gap := by
  linarith only [g.gap_eq, g.gap_lb ht, g.mt_hi hG, g.mt_lo]

theorem mirror_fee (A D B : Type) (hG : 0 < g.G) (ht : g.t ^ 2 ≤ 1)
    {χ : ℝ} (hχ : 0 ≤ χ) (hA : log (Nat.card A) ≤ χ) (hB : log (Nat.card B) ≤ g.G/2 * χ) :
    2 * (StackBound.fee g.A g.L g.M g.T A D B -
      StackBound.fee g.A g.flat.L g.flat.M g.T A D B) ≤ 7 * g.gap * χ := by
  rw [g.fee_eq]
  linarith only [mul_le_mul_of_nonneg_left hA g.al_le.1, mul_le_mul_of_nonneg_left hB g.mt_lo,
    mul_le_mul_of_nonneg_right (g.gap_masks_sharp hG ht) hχ]

end Stage

end Consecutive.Price
end
end
end FilePriceMirror
