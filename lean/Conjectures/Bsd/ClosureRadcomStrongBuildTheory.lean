import Mathlib.Algebra.BigOperators.Fin
import Conjectures.Bsd.ClosureRadcomStrongBuildTheory.Step12

-- Adapted from OpenAI math RADCOM under Apache 2.0, revised for SeedC03 and version 4.36.


noncomputable section
namespace Conjectures.Bsd.SeedC03.Coh
open HeckeWeil.AR Sheet

variable {W : Coh} [W.Metric] {A : W.C.Ob}

-- Weight twice the tilt converts the objective into a distance penalty.
def probe (X : W.G.Cut) (t : ℝ) : Pens (Fin 1) W.G.Cut :=
  ⟨fun _ => 2 * t, fun _ => X⟩

omit [W.Metric] in
theorem probeScore (A : W.C.Ob) (X Y : W.G.Cut) (t : ℝ) :
    ((W.D A).penalize (probe X t)).score (-t) Y =
      W.deg A Y + t * len X - t * dist Y X := by
  rw [Cut.dist_eq]
  simp only [Deg.score, Deg.penalize, D, Pens.loss, probe, Fin.sum_univ_one, d1, gap,
    inf_comm X Y]
  ring

theorem probeBound (a : W.Bundle A) (X : W.G.Cut) {t : ℝ} (ht : 0 ≤ t) :
    BddAbove (((W.D A).penalize (probe X t)).score (-t) ''
      {y | ((W.D A).penalize (probe X t)).Reg y}) := by
  obtain ⟨c,hc⟩ := Metric.bdd a
  refine ⟨c + t * len X, ?_⟩
  rintro _ ⟨Y,hY,rfl⟩
  rw [probeScore]
  exact (sub_le_self _ (mul_nonneg ht dist_nonneg)).trans (add_le_add_left (hc hY) _)

-- Recover the closed hypograph from all one-target pressure tests.
theorem probeRecover (a : W.Bundle A) (X : W.G.Cut) (d : ℝ) :
    (W.Reg A X ∧ d ≤ W.deg A X) ↔
      ∀ t : ℝ, 0 ≤ t → d + t * len X ≤ (W.D A).P (probe X t) t := by
  constructor
  · rintro ⟨r,l⟩ t ht
    apply le_trans _ (le_csSup (probeBound a X ht) (Set.mem_image_of_mem _ (show X ∈
      {y | ((W.D A).penalize (probe X t)).Reg y} from r)))
    rw [probeScore, dist_self, mul_zero, sub_zero]
    exact add_le_add_left l _
  intro h
  by_contra hn
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp (Metric.closed a).isOpen_compl (X,d) hn
  obtain ⟨c,hc⟩ := Metric.bdd a
  obtain ⟨Y,r⟩ : ∃ Y, W.Reg A Y := by
    exact ⟨⊥, ⟨a,bot_le⟩, ⊥,bot_le,Sheet.Map.PP.bot⟩
  -- Outside the ball the penalty dominates the global degree bound.
  let t := max 0 ((c - d + δ)/δ)
  have ht : 0 ≤ t := le_max_left _ _
  have htδ : c - d + δ ≤ t * δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
  have u : (W.D A).P (probe X t) t ≤ d + t * len X - δ / 2 := by
    refine csSup_le ⟨_, Y, r, rfl⟩ ?_
    rintro _ ⟨Z,hZ,rfl⟩
    rw [probeScore]
    by_cases hz : dist Z X < δ
    · have m : W.deg A Z < d - δ / 2 := by
        by_contra! he
        apply hball (a := (Z,d - δ / 2)) _ ⟨hZ,he⟩
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
        exact ⟨hz, by constructor <;> linarith⟩
      linarith [mul_nonneg ht (dist_nonneg (x := Z) (y := X))]
    · linarith [hc (show W.Reg A Z from hZ), mul_le_mul_of_nonneg_left (le_of_not_gt hz) ht]
  linarith [h t ht]

end Conjectures.Bsd.SeedC03.Coh

namespace Conjectures.Bsd.SeedC03.Coh.Strong.Builder
open Sheet HeckeWeil.AR
variable {W V : Coh} [W.Metric] [V.Metric]
  {g : W.G.Map V.G} [g.Total] [g.PP] [g.Sym] [g.Strict]
  {R : W.C.Ob → V.C.Ob → Prop} (h : Builder W V g R)
include h

theorem preserves {A B X} (r : R A B) (hx : W.Reg A X) :
    V.Reg B (g.cut X) ∧ V.deg B (g.cut X) = W.deg A X := by
  have : g.ClosedSub := ⟨fun _ _ => Sheet.Map.Total.all _⟩
  have : g.LengthPreserving := .of_rk (fun _ _ => h.rk _)
  have e := g.len_cut (Sheet.Map.Total.all _) hx.le
  have equiv (d : ℝ) : (V.Reg B (g.cut X) ∧ d ≤ V.deg B (g.cut X)) ↔
      (W.Reg A X ∧ d ≤ W.deg A X) := by
    rw [probeRecover (h.bundle r).2, probeRecover hx.bundle, e]
    refine forall_congr' fun t => forall_congr' fun ht => ?_
    have z := h.P_fin r (probe X t) t (fun _ => mul_nonneg (by norm_num) ht) (fun _ => hx.le)
    exact iff_of_eq (congrArg (fun q => d + t * len X ≤ q) z)
  obtain ⟨hy,u⟩ := (equiv _).mpr ⟨hx,le_rfl⟩
  exact ⟨hy,le_antisymm ((equiv _).mp ⟨hy,le_rfl⟩).2 u⟩

variable [W.Strict] [V.Strict]

theorem construct :
    ∃ F : Strong W V, F.toMap.Over g ∧ ∀ ⦃A B⦄, R A B → F.c.ob A = B := by
  have book : Envelope.Logbook W V g R := by
    refine ⟨fun r => (h.bundle r).1, fun r => (h.bundle r).2, h.η, h.one, h.mul, h.plus, ?_⟩
    intro A ha
    obtain ⟨_,_,f,r,hf,i⟩ := h.ess ha
    exact ⟨_,_,r,f.inv,(by simp [hf.src,hf.tgt]),i.inv⟩
  obtain ⟨F,hF,e⟩ := Envelope.transports.extend book h.rk (fun _ _ _ => h.preserves)
  refine ⟨⟨F,?_⟩,hF,e⟩
  intro A ha
  change F.Uniform A
  obtain ⟨A',B,r,f,hf,i⟩ := book.covers ha
  refine F.uniform_of_iso ha hf i ?_
  intro n p t hp le
  rw [e r, funext hF.cut]
  exact h.P_fin r p t hp le

theorem singleValued {A B C} (hb : R A B) (hc : R A C) : B = C := by
  obtain ⟨_, _, e⟩ := h.construct
  exact (e hb).symm.trans (e hc)

end Conjectures.Bsd.SeedC03.Coh.Strong.Builder

theorem Conjectures.Bsd.ClosureRadcomStrongBuildTheory : (Conjectures.Bsd.SeedC03.Coh.Strong.BuildTheory) := by
  exact ⟨fun h => h.construct⟩
