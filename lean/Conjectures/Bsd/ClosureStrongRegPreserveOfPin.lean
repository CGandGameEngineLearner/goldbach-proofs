import Mathlib
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2

/-
Direct proof of Coh.Reg.preserve_of_pin. Along the diagonal the pinning
cost is the infimum of t * dist x y - deg y over regular cuts y. A closed
degree law with bounded degrees then recovers regularity and the degree.
-/

namespace Conjectures.Bsd.StrongRegPinAux
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology

variable {W : Coh}

theorem score_eq (A : W.C.Ob) (x y : W.G.Cut) (t : ℝ) :
    ((W.D A).penalize (Pens.single (t + t) x)).score (-t) y =
      t * len x - (t * dist x y - W.deg A y) := by
  have hd : dist x y = d1 x y := rfl
  simp only [Deg.score, Deg.penalize, Pens.loss, Pens.single, Finset.univ_unique,
    Finset.sum_singleton, Coh.D_deg]
  rw [hd]
  simp only [d1, gap, inf_comm x y]
  ring

theorem pin_eq (A : W.C.Ob) (x : W.G.Cut) (t : ℝ) :
    (W.D A).pinCost x t t = t * len x -
      sSup (((W.D A).penalize (Pens.single (t + t) x)).score (-t) '' {y | W.Reg A y}) := rfl

theorem image_eq (A : W.C.Ob) (x : W.G.Cut) (t : ℝ) :
    ((W.D A).penalize (Pens.single (t + t) x)).score (-t) '' {y | W.Reg A y} =
      (fun y => t * len x - (t * dist x y - W.deg A y)) '' {y | W.Reg A y} := by
  ext s
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, (score_eq A x y t).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, score_eq A x y t⟩

theorem bdd_image (A : W.C.Ob) (x : W.G.Cut) {t C : ℝ} (ht : 0 ≤ t)
    (hC : ∀ ⦃y⦄, W.Reg A y → W.deg A y ≤ C) :
    BddAbove ((fun y => t * len x - (t * dist x y - W.deg A y)) '' {y | W.Reg A y}) := by
  refine ⟨t * len x + C, ?_⟩
  rintro s ⟨y, hy, rfl⟩
  have h1 : 0 ≤ t * dist x y := mul_nonneg ht dist_nonneg
  have h2 := hC hy
  linarith

theorem pin_le (A : W.C.Ob) {x : W.G.Cut} {t C : ℝ} (ht : 0 ≤ t)
    (hC : ∀ ⦃y⦄, W.Reg A y → W.deg A y ≤ C) (hx : W.Reg A x) :
    (W.D A).pinCost x t t ≤ -W.deg A x := by
  rw [pin_eq, image_eq]
  have hmem : t * len x - (t * dist x x - W.deg A x) ∈
      (fun y => t * len x - (t * dist x y - W.deg A y)) '' {y | W.Reg A y} :=
    ⟨x, hx, rfl⟩
  have hle := le_csSup (bdd_image A x ht hC) hmem
  rw [dist_self, mul_zero] at hle
  linarith

theorem exists_of_pin_lt (A : W.C.Ob) (x : W.G.Cut) {t r : ℝ}
    (hne : ∃ y, W.Reg A y) (h : (W.D A).pinCost x t t < r) :
    ∃ y, W.Reg A y ∧ t * dist x y - W.deg A y < r := by
  rw [pin_eq, image_eq] at h
  obtain ⟨y0, hy0⟩ := hne
  have hn : ((fun y => t * len x - (t * dist x y - W.deg A y)) '' {y | W.Reg A y}).Nonempty :=
    ⟨_, ⟨y0, hy0, rfl⟩⟩
  obtain ⟨s, ⟨y, hy, rfl⟩, hs⟩ := exists_lt_of_lt_csSup hn (show t * len x - r < _ by linarith)
  exact ⟨y, hy, by linarith⟩

theorem core [W.Metric] {A : W.C.Ob} (hb : W.Bundle A) {x : W.G.Cut} {r : ℝ}
    (h : ∀ n : ℕ, ∃ y, W.Reg A y ∧ (n : ℝ) * dist x y - W.deg A y < r) :
    W.Reg A x ∧ -r ≤ W.deg A x := by
  choose y hy hlt using h
  obtain ⟨C, hC⟩ := Coh.Metric.bdd hb
  have hK := Coh.Metric.closed hb
  have hdeg (n : ℕ) : -r ≤ W.deg A (y n) := by
    have h1 : 0 ≤ (n : ℝ) * dist x (y n) := mul_nonneg (Nat.cast_nonneg n) dist_nonneg
    have h2 := hlt n
    linarith
  have hbound (n : ℕ) (hn : 1 ≤ n) : dist (y n) x ≤ (r + C) / n := by
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hpos, dist_comm]
    have h2 := hlt n
    have h3 := hC (hy n)
    linarith
  have htend : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (r + C))
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hbound n hn
  have hpair : Tendsto (fun n => (y n, -r)) atTop (𝓝 (x, -r)) :=
    htend.prodMk_nhds tendsto_const_nhds
  have hmem := hK.mem_of_tendsto hpair (Eventually.of_forall fun n => ⟨hy n, hdeg n⟩)
  exact hmem

theorem reg_bot {A : W.C.Ob} (hb : W.Bundle A) : W.Reg A ⊥ :=
  ⟨⟨hb, bot_le⟩, ⟨⊥, bot_le, Sheet.Map.PP.bot (F := W.η)⟩⟩

end Conjectures.Bsd.StrongRegPinAux

open Conjectures.Bsd.StrongRegPinAux in
theorem Conjectures.Bsd.ClosureStrongRegPreserveOfPin : (∀ (W V : Conjectures.Bsd.SeedC03.Coh) [W.Metric] [V.Metric] (A : W.C.Ob) (B : V.C.Ob) (X : W.G.Cut) (Y : V.G.Cut), W.Reg A X → V.Bundle B → (∀ t : ℝ, 0 ≤ t → (V.D B).pinCost Y t t = (W.D A).pinCost X t t) → V.Reg B Y ∧ V.deg B Y = W.deg A X) := by
  intro W V _ _ A B X Y hx hb eq
  obtain ⟨CW, hCW⟩ := Conjectures.Bsd.SeedC03.Coh.Metric.bdd hx.bundle
  obtain ⟨CV, hCV⟩ := Conjectures.Bsd.SeedC03.Coh.Metric.bdd hb
  have upW (t : ℝ) (ht : 0 ≤ t) : (V.D B).pinCost Y t t ≤ -W.deg A X := by
    rw [eq t ht]
    exact pin_le A ht hCW hx
  -- regularity of Y and the bound in one direction
  have stepV (ε : ℝ) (hε : 0 < ε) : V.Reg B Y ∧ -(-W.deg A X + ε) ≤ V.deg B Y := by
    apply core hb
    intro n
    apply exists_of_pin_lt B Y ⟨⊥, reg_bot hb⟩
    have := upW n (Nat.cast_nonneg n)
    linarith
  have hY : V.Reg B Y := (stepV 1 one_pos).1
  have lo : W.deg A X ≤ V.deg B Y := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have := (stepV (ε / 2) (half_pos hε)).2
    linarith
  refine ⟨hY, le_antisymm ?_ lo⟩
  -- the other direction: otherwise X itself would violate the closed law
  by_contra hlt
  push Not at hlt
  set r := (-V.deg B Y + -W.deg A X) / 2 with hr
  have hX := core (r := r) hx.bundle (x := X) (fun n => by
    apply exists_of_pin_lt A X ⟨X, hx⟩
    rw [← eq n (Nat.cast_nonneg n)]
    have := pin_le B (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hCV hY
    linarith)
  have := hX.2
  linarith
