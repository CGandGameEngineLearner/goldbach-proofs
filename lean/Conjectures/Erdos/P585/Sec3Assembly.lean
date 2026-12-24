import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.BernsteinChernoff
import Conjectures.Erdos.P585.CyclesSwitches
import Conjectures.Erdos.P585.Sec3Regularization
import Conjectures.Erdos.P585.Sec3BlockAux
import Conjectures.Erdos.P585.RegularSubgraphs
import Conjectures.Erdos.P585.Sunflower
import Conjectures.Erdos.P585.Sec3Claim31
import Conjectures.Erdos.P585.Sec3Bootstrap
import Conjectures.Erdos.P585.Sec3Blocks

/-!
# Section 3 Full Assembly: Reduction of Erdos Problem 585 to Proposition 2.1

This module assembles Section 3 of Xiaolin Wang and Guangmiao Yu,
A Solution to Erdos's Problem on Edge-Disjoint Cycles (2612.05410v1, pp. 3-4),
proving the exact top-level reduction:
```
theorem erdos_p585_of_components
    (hE3 : Spec.Prop_E3)
    (hE4 : Spec.Prop_E4)
    (h21 : Spec.Prop_Prop21) :
    ErdosP585Statement
```
combining:
- `Sec3Claim31`: Claim 3.1 and zero-degeneracy girth extraction;
- `Sec3Bootstrap`: 3-step descent eliminating `⌊L^{θ / 6}⌋`-regular bipartite subgraphs;
- `Sec3Blocks`: geometric exponent bucketing, `K_{4,4}`-free deduplication, Rao sunflower
  `q`-regular `h`-uniform subhypergraph extraction, and bounded block formation;
- `RegularSubgraphs` + `K44`: max-cut/min-degree core pruning and `log log` base change.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators
open SimpleGraph

/-! ## Section 1: Graph, Block-Partition, and Elementary Analytic Helpers -/

/-- Condition (2.1) passes to induced subgraphs. -/
lemma BlockPartition.SatisfiesCycleCond.induce {V : Type*} {G : SimpleGraph V}
    {L R : Set V} {r g₀ : ℕ} {bp : BlockPartition G L R r}
    (hcond : bp.SatisfiesCycleCond g₀) (S : Set V) :
    (bp.induce S).SatisfiesCycleCond g₀ := by
  intro u p hp hlen y hy x₁ x₂ hx₁ hx₂
  let f : G.induce S ↪g G := SimpleGraph.Embedding.induce S
  have hp' : (p.map f.toHom).IsCycle :=
    (SimpleGraph.Walk.isCycle_map_iff_of_injective f.injective).2 hp
  have hlen' : (p.map f.toHom).length ≤ g₀ := by
    simpa [SimpleGraph.Walk.length_map] using hlen
  have hx₁' : s(y.1, x₁.1) ∈ (p.map f.toHom).edges := by
    rw [SimpleGraph.Walk.edges_map, List.mem_map]
    exact ⟨s(y, x₁), hx₁, rfl⟩
  have hx₂' : s(y.1, x₂.1) ∈ (p.map f.toHom).edges := by
    rw [SimpleGraph.Walk.edges_map, List.mem_map]
    exact ⟨s(y, x₂), hx₂, rfl⟩
  exact hcond u.1 (p.map f.toHom) hp' hlen' y.1 hy x₁.1 x₂.1 hx₁' hx₂'

/-- Elementary exponential lower bound: `x / 2 ≤ 2 ^ x` for all `x ≥ 0`. -/
lemma half_mul_le_two_rpow {x : ℝ} (hx : 0 ≤ x) : x / 2 ≤ (2 : ℝ) ^ x := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : 1 + x * Real.log 2 ≤ Real.exp (x * Real.log 2) := by
    linarith [Real.add_one_le_exp (x * Real.log 2)]
  have h2 : Real.exp (x * Real.log 2) = (2 : ℝ) ^ x := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2] at h1
  nlinarith

/-- Double-exponential identity for `L = log₂(log₂ n)` when `16 ≤ n`. -/
lemma two_rpow_two_rpow_logb2 {n : ℕ} (hn : 16 ≤ n) :
    (2 : ℝ) ^ ((2 : ℝ) ^ Real.logb 2 (Real.logb 2 (n : ℝ))) = (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog16 : Real.logb 2 (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hlogn_ge4 : 4 ≤ Real.logb 2 (n : ℝ) := by
    rw [← hlog16]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hlogn_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  rw [Real.rpow_logb (by norm_num) (by norm_num) hlogn_pos,
    Real.rpow_logb (by norm_num) (by norm_num) hn_pos]

/-- From a bipartite graph with minimum degree `≥ s`, prune edges so every vertex in `LY`
has exact degree `s`. -/
private lemma exists_right_regular_bipartite_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    (H₀ : SimpleGraph V) [DecidableRel H₀.Adj]
    {LX LY : Set V} [DecidablePred (· ∈ LX)] [DecidablePred (· ∈ LY)]
    (hbip : BipartiteParts H₀ LX LY) {s : ℕ}
    (hmin : ∀ v : V, s ≤ H₀.degree v) :
    ∃ (H₁ : SimpleGraph V) (_ : DecidableRel H₁.Adj),
      H₁ ≤ H₀ ∧
      BipartiteParts H₁ LX LY ∧
      (∀ y : V, y ∈ LY → H₁.degree y = s) := by
  classical
  have hchoose : ∀ y : V, ∃ S : Finset V, S ⊆ H₀.neighborFinset y ∧ S.card = s := fun y =>
    Finset.exists_subset_card_eq (by rw [H₀.card_neighborFinset_eq_degree]; exact hmin y)
  let N : V → Finset V := fun y => Classical.choose (hchoose y)
  have hN_sub : ∀ y : V, N y ⊆ H₀.neighborFinset y := fun y => (Classical.choose_spec (hchoose y)).1
  have hN_card : ∀ y : V, (N y).card = s := fun y => (Classical.choose_spec (hchoose y)).2
  let H₁ : SimpleGraph V :=
    { Adj := fun u v => (u ∈ LX ∧ v ∈ LY ∧ u ∈ N v) ∨ (v ∈ LX ∧ u ∈ LY ∧ v ∈ N u)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => by
        rcases h with ⟨hL, hR, _⟩ | ⟨hL, hR, _⟩
        · exact hbip.not_mem_right_of_mem_left hL hR
        · exact hbip.not_mem_right_of_mem_left hL hR⟩ }
  have hH₁_le : H₁ ≤ H₀ := by
    intro u v h
    rcases h with ⟨_, _, huv⟩ | ⟨_, _, hvu⟩
    · exact ((H₀.mem_neighborFinset v u).mp (hN_sub v huv)).symm
    · exact (H₀.mem_neighborFinset u v).mp (hN_sub u hvu)
  refine ⟨H₁, inferInstance, hH₁_le, hbip.mono hH₁_le, ?_⟩
  intro y hy
  have hnbr : H₁.neighborFinset y = N y := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset]
    change ((y ∈ LX ∧ x ∈ LY ∧ y ∈ N x) ∨ (x ∈ LX ∧ y ∈ LY ∧ x ∈ N y)) ↔ x ∈ N y
    constructor
    · rintro (⟨hyL, _, _⟩ | ⟨_, _, hx⟩)
      · exact False.elim (hbip.not_mem_left_of_mem_right hy hyL)
      · exact hx
    · intro hx
      have hadj : H₀.Adj y x := (H₀.mem_neighborFinset y x).mp (hN_sub y hx)
      exact Or.inr ⟨hbip.adj_mem_left_of_mem_right hadj hy, hy, hx⟩
  rw [← H₁.card_neighborFinset_eq_degree, hnbr, hN_card y]

/-! ## Section 2: Low-Degree Branch Thresholds and Contradiction -/

/-- Analytic threshold for the Section 3 low-degree branch (`Δ ≤ 2^{L^6}`). -/
private lemma exists_L_for_low_deg_branch
    {C_in c_out c_out4 d₀_out4 R₀ θ : ℝ}
    (hCin : 0 < C_in) (hcout : 0 < c_out) (hc_out4 : 0 < c_out4)
    (hd₀_out4 : 1 ≤ d₀_out4) (hR₀ : 2 ≤ R₀) (hθ0 : 0 < θ) (_hθ1 : θ ≤ 1)
    {h : ℕ} (hh4 : 4 ≤ h) :
    ∃ L_lo : ℝ, 16 ≤ L_lo ∧ ∀ L : ℝ, L_lo ≤ L →
      let s : ℕ := Nat.ceil (100 * (h : ℝ) ^ 2 * L)
      (s : ℝ) ≤ (2 : ℝ) ^ (L ^ 6) ∧
      4 ≤ (2 : ℝ) ^ (L ^ 6) ∧
      R₀ ≤ L ^ ((2 : ℝ) / 5) ∧
      C_in * (L ^ ((2 : ℝ) / 5)) ^ 2 * Real.log (Real.log ((2 : ℝ) ^ (L ^ 6)) + 2) ≤ (s : ℝ) / 2 ∧
      d₀_out4 ≤ c_out * L ^ ((2 : ℝ) / 5) / Real.log (L ^ ((2 : ℝ) / 5)) ∧
      1 ≤ Nat.floor (L ^ (θ / 6)) ∧
      ((Nat.floor (L ^ (θ / 6)) : ℕ) : ℝ) ≤
        c_out4 * (c_out * L ^ ((2 : ℝ) / 5) / Real.log (L ^ ((2 : ℝ) / 5))) ^ θ := by
  let B1 : ℝ := 202 * (h : ℝ) ^ 2 + 1
  let B2 : ℝ := max 1 (R₀ ^ ((5 : ℝ) / 2))
  let B3 : ℝ := max 1 ((2 * (7 * C_in) / ((1 : ℝ) / 5)) ^ ((2 : ℝ) / ((1 : ℝ) / 5)))
  let B4 : ℝ := max 1 ((2 * (1 / c_out) / ((1 : ℝ) / 15)) ^ ((2 : ℝ) / ((1 : ℝ) / 15)))
  let B5 : ℝ := max 1 (d₀_out4 ^ (3 : ℝ))
  let B6 : ℝ := max 1 ((max 1 (1 / c_out4)) ^ (6 / θ))
  let L_lo : ℝ := max 16 (max B1 (max B2 (max B3 (max B4 (max B5 B6)))))
  refine ⟨L_lo, le_max_left _ _, ?_⟩
  intro L hL s
  have hL16 : 16 ≤ L := le_trans (le_max_left _ _) hL
  have hL1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hLB1 : B1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLB2 : B2 ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hLB3 : B3 ≤ L :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL
  have hLB4 : B4 ≤ L :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))) hL
  have hLB5 : B5 ≤ L :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))) hL
  have hLB6 : B6 ≤ L :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) |>
      fun h' => le_trans h' hL
  have hhR : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh4
  have hs_ge : 100 * (h : ℝ) ^ 2 * L ≤ (s : ℝ) := Nat.le_ceil _
  have hs_le : (s : ℝ) ≤ 101 * (h : ℝ) ^ 2 * L := by
    have hlt : (s : ℝ) < 100 * (h : ℝ) ^ 2 * L + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have hL5_ge_L : L ≤ L ^ 5 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 5 := pow_le_pow_right₀ hL1 (by omega)
  have hs_le_pow : (s : ℝ) ≤ (2 : ℝ) ^ (L ^ 6) := by
    have hhalf : L ^ 6 / 2 ≤ (2 : ℝ) ^ (L ^ 6) := half_mul_le_two_rpow (by positivity)
    have hpow6 : L ^ 6 = L * L ^ 5 := by ring
    have hB1' : 202 * (h : ℝ) ^ 2 ≤ L ^ 5 := by linarith
    have hmul : 101 * (h : ℝ) ^ 2 * L ≤ L ^ 6 / 2 := by
      rw [hpow6]
      nlinarith
    linarith
  have h4_le_pow : (4 : ℝ) ≤ (2 : ℝ) ^ (L ^ 6) := by
    have h2le : (2 : ℝ) ≤ L ^ 6 := by nlinarith [pow_le_pow_right₀ hL1 (show 1 ≤ 6 by omega)]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (L ^ 6) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2le
  have hR₀_le : R₀ ≤ L ^ ((2 : ℝ) / 5) := by
    have hinv : (1 : ℝ) / ((2 : ℝ) / 5) = (5 : ℝ) / 2 := by norm_num
    exact le_rpow_of_ge_rpow_inv (by linarith) (by norm_num) (by rw [hinv]; exact hLB2)
  have hE3_dens :
      C_in * (L ^ ((2 : ℝ) / 5)) ^ 2 * Real.log (Real.log ((2 : ℝ) ^ (L ^ 6)) + 2) ≤ (s : ℝ) / 2 := by
    have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hlog_pow : Real.log ((2 : ℝ) ^ (L ^ 6)) ≤ L ^ 6 := by
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      nlinarith [pow_nonneg hL_pos.le 6]
    have hL6_add2 : L ^ 6 + 2 ≤ L ^ 7 := by
      have hL6_ge2 : 2 ≤ L ^ 6 := by nlinarith [pow_le_pow_right₀ hL1 (show 1 ≤ 6 by omega)]
      have hmul : L ^ 6 * 2 ≤ L ^ 6 * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h7 : L ^ 7 = L ^ 6 * L := by ring
      linarith
    have hlog_inner : Real.log (Real.log ((2 : ℝ) ^ (L ^ 6)) + 2) ≤ 7 * Real.log L := by
      have hpos : 0 < Real.log ((2 : ℝ) ^ (L ^ 6)) + 2 := by
        rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        positivity
      calc
        Real.log (Real.log ((2 : ℝ) ^ (L ^ 6)) + 2)
            ≤ Real.log (L ^ 7) := Real.log_le_log hpos (by linarith)
        _ = 7 * Real.log L := by rw [Real.log_pow]; push_cast; ring
    have hml : (7 * C_in) * Real.log L ≤ L ^ ((1 : ℝ) / 5) :=
      mul_log_le_rpow_of_ge (by positivity) (by norm_num) hLB3
    have hrpow_sq : (L ^ ((2 : ℝ) / 5)) ^ 2 = L ^ ((4 : ℝ) / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
      norm_num
    have hprod_L : L ^ ((1 : ℝ) / 5) * L ^ ((4 : ℝ) / 5) = L := by
      rw [← Real.rpow_add hL_pos]
      norm_num
    calc
      C_in * (L ^ ((2 : ℝ) / 5)) ^ 2 * Real.log (Real.log ((2 : ℝ) ^ (L ^ 6)) + 2)
          ≤ C_in * (L ^ ((2 : ℝ) / 5)) ^ 2 * (7 * Real.log L) := by
            exact mul_le_mul_of_nonneg_left hlog_inner (by positivity)
      _ = ((7 * C_in) * Real.log L) * L ^ ((4 : ℝ) / 5) := by rw [hrpow_sq]; ring
      _ ≤ L ^ ((1 : ℝ) / 5) * L ^ ((4 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_right hml (Real.rpow_nonneg hL_pos.le _)
      _ = L := hprod_L
      _ ≤ (s : ℝ) / 2 := by
        have hhsq : (16 : ℝ) ≤ (h : ℝ) ^ 2 := by nlinarith
        nlinarith
  have hd_ge_third :
      L ^ ((1 : ℝ) / 3) ≤ c_out * L ^ ((2 : ℝ) / 5) / Real.log (L ^ ((2 : ℝ) / 5)) := by
    have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
    have hlogR_eq : Real.log (L ^ ((2 : ℝ) / 5)) = ((2 : ℝ) / 5) * Real.log L :=
      Real.log_rpow hL_pos _
    have hlogR_pos : 0 < Real.log (L ^ ((2 : ℝ) / 5)) := by rw [hlogR_eq]; positivity
    have hlogR_le : Real.log (L ^ ((2 : ℝ) / 5)) ≤ Real.log L := by rw [hlogR_eq]; linarith
    have hml : (1 / c_out) * Real.log L ≤ L ^ ((1 : ℝ) / 15) :=
      mul_log_le_rpow_of_ge (by positivity) (by norm_num) hLB4
    have h1 : Real.log L ≤ c_out * L ^ ((1 : ℝ) / 15) := by
      have := mul_le_mul_of_nonneg_left hml hcout.le
      rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt hcout), one_mul] at this
    have h2 : L ^ ((1 : ℝ) / 3) * Real.log (L ^ ((2 : ℝ) / 5)) ≤ c_out * L ^ ((2 : ℝ) / 5) := by
      calc
        L ^ ((1 : ℝ) / 3) * Real.log (L ^ ((2 : ℝ) / 5))
            ≤ L ^ ((1 : ℝ) / 3) * Real.log L :=
              mul_le_mul_of_nonneg_left hlogR_le (Real.rpow_nonneg hL_pos.le _)
        _ ≤ L ^ ((1 : ℝ) / 3) * (c_out * L ^ ((1 : ℝ) / 15)) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL_pos.le _)
        _ = c_out * (L ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 15)) := by ring
        _ = c_out * L ^ ((2 : ℝ) / 5) := by
              rw [← Real.rpow_add hL_pos]; norm_num
    exact (le_div_iff₀ hlogR_pos).mpr h2
  have hd₀_le : d₀_out4 ≤ c_out * L ^ ((2 : ℝ) / 5) / Real.log (L ^ ((2 : ℝ) / 5)) := by
    have hinv : (1 : ℝ) / ((1 : ℝ) / 3) = (3 : ℝ) := by norm_num
    have h1 : d₀_out4 ≤ L ^ ((1 : ℝ) / 3) :=
      le_rpow_of_ge_rpow_inv (by linarith) (by norm_num) (by rw [hinv]; exact hLB5)
    exact le_trans h1 hd_ge_third
  have hr₀_pos : 1 ≤ Nat.floor (L ^ (θ / 6)) := by
    refine Nat.le_floor ?_
    exact_mod_cast Real.one_le_rpow hL1 (by positivity)
  have hr₀_le :
      ((Nat.floor (L ^ (θ / 6)) : ℕ) : ℝ) ≤
        c_out4 * (c_out * L ^ ((2 : ℝ) / 5) / Real.log (L ^ ((2 : ℝ) / 5))) ^ θ := by
    have hinv : (1 : ℝ) / (θ / 6) = 6 / θ := by field_simp
    have hB6' : max 1 ((max 1 (1 / c_out4)) ^ (1 / (θ / 6))) ≤ L := by
      rw [hinv]; exact hLB6
    have h1 : 1 / c_out4 ≤ L ^ (θ / 6) :=
      le_trans (le_max_right 1 _)
        (le_rpow_of_ge_rpow_inv (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) (by positivity) hB6')
    have h2 : L ^ (θ / 6) ≤ c_out4 * L ^ (θ / 3) := by
      have hmul := mul_le_mul_of_nonneg_left h1 hc_out4.le
      rw [mul_one_div_cancel (ne_of_gt hc_out4)] at hmul
      have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hL_pos.le (θ / 6))
      rw [one_mul, mul_assoc, ← Real.rpow_add hL_pos, show θ / 6 + θ / 6 = θ / 3 by ring] at hmul2
      exact hmul2
    have h3 : (L ^ ((1 : ℝ) / 3)) ^ θ = L ^ (θ / 3) := by
      rw [← Real.rpow_mul hL_pos.le, show ((1 : ℝ) / 3) * θ = θ / 3 by ring]
    have h4 : (L ^ ((1 : ℝ) / 3)) ^ θ ≤
        (c_out * L ^ ((2 : ℝ) / 5) / Real.log (L ^ ((2 : ℝ) / 5))) ^ θ :=
      Real.rpow_le_rpow (Real.rpow_nonneg hL_pos.le _) hd_ge_third hθ0.le
    calc
      ((Nat.floor (L ^ (θ / 6)) : ℕ) : ℝ)
          ≤ L ^ (θ / 6) := Nat.floor_le (Real.rpow_nonneg hL_pos.le _)
      _ ≤ c_out4 * L ^ (θ / 3) := h2
      _ = c_out4 * (L ^ ((1 : ℝ) / 3)) ^ θ := by rw [h3]
      _ ≤ c_out4 * (c_out * L ^ ((2 : ℝ) / 5) / Real.log (L ^ ((2 : ℝ) / 5))) ^ θ :=
            mul_le_mul_of_nonneg_left h4 hc_out4.le
  exact ⟨hs_le_pow, h4_le_pow, hR₀_le, hE3_dens, hd₀_le, hr₀_pos, hr₀_le⟩

/-! ## Section 3: High-Degree Branch Thresholds and Contradiction -/

set_option maxHeartbeats 800000 in
/-- Analytic threshold for the Section 3 high-degree branch (geometric bucketing,
Rao sunflower extraction, and bounded block formation). -/
private lemma exists_L_for_high_deg_branch
    {h : ℕ} (hh4 : 4 ≤ h) {C_rao M_g : ℝ} (hCrao : 0 < C_rao) (hMg : 0 < M_g) :
    ∃ L_hi : ℝ, 32 ≤ L_hi ∧ ∀ L : ℝ, L_hi ≤ L →
      let q_exp : ℝ := 1 + 1 / (3 * (h : ℝ))
      let s : ℕ := Nat.ceil (100 * (h : ℝ) ^ 2 * L)
      let q : ℕ := Nat.ceil ((2 : ℝ) ^ (L ^ 4))
      L ^ 6 ≤ (2 : ℝ) ^ L ∧
      L ^ 4 + 4 ≤ (2 : ℝ) ^ L ∧
      ((Nat.ceil (Real.log ((2 : ℝ) ^ L / L ^ 6) / Real.log q_exp) + 1 : ℕ) : ℝ) ≤
        7 * (h : ℝ) * L ∧
      h ≤ q ∧
      2 ≤ q ∧
      192 * (h : ℝ) ^ 4 ≤ (q : ℝ) ^ ((1 : ℝ) / 4) ∧
      (M_g * L + 1) * Real.log (h : ℝ) + Real.log 16 ≤ Real.log (q : ℝ) / 4 ∧
      (∀ z : ℝ, L ^ 6 ≤ z →
        12 * (7 * (h : ℝ) * L) * (s : ℝ) ≤ (2 : ℝ) ^ (z / (24 * (h : ℝ))) ∧
        4 * (h : ℝ) ≤ (2 : ℝ) ^ (z / (2 * (h : ℝ))) ∧
        C_rao * (q : ℝ) * (2 * (2 : ℝ) ^ L) <
          (2 : ℝ) ^ (z / 2) / (2 * (4 * (h : ℝ)) ^ (h - 1))) := by
  let B1 : ℝ := 576
  let B2 : ℝ := 8484 * 48 * (h : ℝ) ^ 4 + 1
  let B3 : ℝ := 64 * C_rao * (4 * (h : ℝ)) ^ (h - 1) + 2
  let B4 : ℝ := 192 * 8 * (h : ℝ) ^ 4 + 1
  let B5 : ℝ := 8 * ((M_g + 1) * (h : ℝ) + 16) + 1
  let L_hi : ℝ := max 32 (max B1 (max B2 (max B3 (max B4 B5))))
  refine ⟨L_hi, le_max_left _ _, ?_⟩
  intro L hL q_exp s q
  have hL32 : 32 ≤ L := le_trans (le_max_left _ _) hL
  have hL1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hLB1 : B1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLB2 : B2 ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hLB3 : B3 ≤ L :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL
  have hLB4 : B4 ≤ L :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))) hL
  have hLB5 : B5 ≤ L :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))) |> fun h' => le_trans h' hL
  have hhR : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh4
  have hhR_pos : (0 : ℝ) < (h : ℝ) := by linarith
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hL6_le_2L : L ^ 6 ≤ (2 : ℝ) ^ L := by
    have hml : (12 : ℝ) * Real.log L ≤ L ^ (1 : ℝ) :=
      mul_log_le_rpow_of_ge (by norm_num) (by norm_num) (by
        have hEq : max (1 : ℝ) ((2 * (12 : ℝ) / (1 : ℝ)) ^ ((2 : ℝ) / (1 : ℝ))) = 576 := by norm_num
        rw [hEq]
        exact hLB1)
    rw [Real.rpow_one] at hml
    have h6log : 6 * Real.log L ≤ L * Real.log 2 := by nlinarith
    have hexp := Real.exp_le_exp.mpr h6log
    have hlhs : Real.exp (6 * Real.log L) = L ^ 6 := by
      rw [show (6 : ℝ) * Real.log L = ((6 : ℕ) : ℝ) * Real.log L by norm_num,
        ← Real.log_pow, Real.exp_log (pow_pos hL_pos 6)]
    have hrhs : Real.exp (L * Real.log 2) = (2 : ℝ) ^ L := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rwa [hlhs, hrhs] at hexp
  have hL4_add4 : L ^ 4 + 4 ≤ (2 : ℝ) ^ L := by
    have h1 : L ^ 4 + 4 ≤ L ^ 6 := by
      have hL2 : 2 ≤ L ^ 2 := by nlinarith
      have hL4 : 4 ≤ L ^ 4 := by nlinarith
      have h6 : L ^ 6 = L ^ 4 * L ^ 2 := by ring
      nlinarith
    linarith
  have hp_le : ((Nat.ceil (Real.log ((2 : ℝ) ^ L / L ^ 6) / Real.log q_exp) + 1 : ℕ) : ℝ) ≤
      7 * (h : ℝ) * L := by
    have hq_pos : 0 < q_exp := by dsimp only [q_exp]; positivity
    have hq_gt1 : 1 < q_exp := by dsimp only [q_exp]; linarith [div_pos one_pos (by positivity : 0 < 3 * (h : ℝ))]
    have hlogq_pos : 0 < Real.log q_exp := Real.log_pos hq_gt1
    have hlogq_ge : 1 / (6 * (h : ℝ)) ≤ Real.log q_exp := by
      have h1 := Real.one_sub_inv_le_log_of_pos hq_pos
      have hinv : 1 - q_exp⁻¹ = 1 / (3 * (h : ℝ) + 1) := by
        dsimp only [q_exp]
        field_simp
        ring
      rw [hinv] at h1
      have h2 : 1 / (6 * (h : ℝ)) ≤ 1 / (3 * (h : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact le_trans h2 h1
    have hlognum_le : Real.log ((2 : ℝ) ^ L / L ^ 6) ≤ L := by
      have hdiv_le : (2 : ℝ) ^ L / L ^ 6 ≤ (2 : ℝ) ^ L :=
        div_le_self (Real.rpow_nonneg (by norm_num) L) (one_le_pow₀ hL1)
      have h1 : Real.log ((2 : ℝ) ^ L / L ^ 6) ≤ Real.log ((2 : ℝ) ^ L) :=
        Real.log_le_log (div_pos (Real.rpow_pos_of_pos (by norm_num) L) (pow_pos hL_pos 6)) hdiv_le
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h1
      nlinarith
    have hrat_le : Real.log ((2 : ℝ) ^ L / L ^ 6) / Real.log q_exp ≤ 6 * (h : ℝ) * L := by
      rw [div_le_iff₀ hlogq_pos]
      have h1 : L = (6 * (h : ℝ) * L) * (1 / (6 * (h : ℝ))) := by field_simp
      have h2 : (6 * (h : ℝ) * L) * (1 / (6 * (h : ℝ))) ≤ (6 * (h : ℝ) * L) * Real.log q_exp :=
        mul_le_mul_of_nonneg_left hlogq_ge (by positivity)
      linarith
    have hrat_nn : 0 ≤ Real.log ((2 : ℝ) ^ L / L ^ 6) / Real.log q_exp := by
      refine div_nonneg (Real.log_nonneg ?_) hlogq_pos.le
      exact (one_le_div (pow_pos hL_pos 6)).mpr hL6_le_2L
    have hceil_lt : (Nat.ceil (Real.log ((2 : ℝ) ^ L / L ^ 6) / Real.log q_exp) : ℝ) <
        Real.log ((2 : ℝ) ^ L / L ^ 6) / Real.log q_exp + 1 := Nat.ceil_lt_add_one hrat_nn
    push_cast
    nlinarith
  have hq_ge_pow : (2 : ℝ) ^ (L ^ 4) ≤ (q : ℝ) := Nat.le_ceil _
  have hq_le_2pow : (q : ℝ) ≤ 2 * (2 : ℝ) ^ (L ^ 4) := by
    have hlt : (q : ℝ) < (2 : ℝ) ^ (L ^ 4) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (L ^ 4) := Real.one_le_rpow (by norm_num) (by positivity)
    linarith
  have hL_le_L3 : L ≤ L ^ 3 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by omega)
  have hL_le_L4 : L ≤ L ^ 4 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by omega)
  have hL_le_L6 : L ≤ L ^ 6 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by omega)
  have hhq : h ≤ q := by
    have h1 : (h : ℝ) ≤ (q : ℝ) := by
      have hhalf := half_mul_le_two_rpow (show 0 ≤ L ^ 4 by positivity)
      have hB4' : (h : ℝ) ≤ L ^ 4 / 2 := by nlinarith
      linarith
    exact_mod_cast h1
  have hq2 : 2 ≤ q := by omega
  have hmargin_good : 192 * (h : ℝ) ^ 4 ≤ (q : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : (2 : ℝ) ^ (L ^ 4 / 4) ≤ (q : ℝ) ^ ((1 : ℝ) / 4) := by
      calc
        (2 : ℝ) ^ (L ^ 4 / 4) = ((2 : ℝ) ^ (L ^ 4)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, one_div]
        _ ≤ (q : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hq_ge_pow (by norm_num)
    have h2 : L ^ 4 / 8 ≤ (2 : ℝ) ^ (L ^ 4 / 4) := by
      have := half_mul_le_two_rpow (show 0 ≤ L ^ 4 / 4 by positivity)
      linarith
    nlinarith
  have hmargin_cyc : (M_g * L + 1) * Real.log (h : ℝ) + Real.log 16 ≤ Real.log (q : ℝ) / 4 := by
    have hlogq_ge : L ^ 4 / 8 ≤ Real.log (q : ℝ) / 4 := by
      have h1 : Real.log ((2 : ℝ) ^ (L ^ 4)) ≤ Real.log (q : ℝ) :=
        Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hq_ge_pow
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h1
      nlinarith [pow_nonneg hL_pos.le 4]
    have hlogh : Real.log (h : ℝ) ≤ (h : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hhR_pos]
    have hlog16 : Real.log (16 : ℝ) ≤ 16 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)]
    have hlhs : (M_g * L + 1) * Real.log (h : ℝ) + Real.log 16 ≤ ((M_g + 1) * (h : ℝ) + 16) * L := by
      have h1 : (M_g * L + 1) * Real.log (h : ℝ) ≤ ((M_g + 1) * L) * (h : ℝ) :=
        mul_le_mul (by nlinarith) hlogh (Real.log_nonneg (by linarith)) (by positivity)
      nlinarith
    have hL4_ge : 8 * ((M_g + 1) * (h : ℝ) + 16) * L ≤ L ^ 4 := by
      have h4 : L ^ 4 = L * L ^ 3 := by ring
      rw [h4]
      nlinarith
    linarith
  refine ⟨hL6_le_2L, hL4_add4, hp_le, hhq, hq2, hmargin_good, hmargin_cyc, ?_⟩
  intro z hz
  have hz_pos : 0 < z := lt_of_lt_of_le (pow_pos hL_pos 6) hz
  have hs_le : (s : ℝ) ≤ 101 * (h : ℝ) ^ 2 * L := by
    have hlt : (s : ℝ) < 100 * (h : ℝ) ^ 2 * L + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (2 : ℝ) ^ (L ^ 6 / (24 * (h : ℝ))) ≤ (2 : ℝ) ^ (z / (24 * (h : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right hz (by positivity))
    have h2 : L ^ 6 / (48 * (h : ℝ)) ≤ (2 : ℝ) ^ (L ^ 6 / (24 * (h : ℝ))) := by
      have := half_mul_le_two_rpow (show 0 ≤ L ^ 6 / (24 * (h : ℝ)) by positivity)
      have hdiv : L ^ 6 / (24 * (h : ℝ)) / 2 = L ^ 6 / (48 * (h : ℝ)) := by ring
      linarith
    have h3 : 12 * (7 * (h : ℝ) * L) * (s : ℝ) ≤ 8484 * (h : ℝ) ^ 3 * L ^ 2 := by
      have hmul : 12 * (7 * (h : ℝ) * L) * (s : ℝ) ≤ 12 * (7 * (h : ℝ) * L) * (101 * (h : ℝ) ^ 2 * L) :=
        mul_le_mul_of_nonneg_left hs_le (by positivity)
      linarith
    have h4 : 8484 * (h : ℝ) ^ 3 * L ^ 2 ≤ L ^ 6 / (48 * (h : ℝ)) := by
      rw [le_div_iff₀ (by positivity : 0 < 48 * (h : ℝ))]
      have hB2' : 8484 * 48 * (h : ℝ) ^ 4 ≤ L ^ 4 := le_trans (by linarith) hL_le_L4
      calc
        8484 * (h : ℝ) ^ 3 * L ^ 2 * (48 * (h : ℝ))
            = (8484 * 48 * (h : ℝ) ^ 4) * L ^ 2 := by ring
        _ ≤ L ^ 4 * L ^ 2 := mul_le_mul_of_nonneg_right hB2' (sq_nonneg L)
        _ = L ^ 6 := by ring
    linarith
  · have h1 : (2 : ℝ) ^ (L ^ 6 / (2 * (h : ℝ))) ≤ (2 : ℝ) ^ (z / (2 * (h : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right hz (by positivity))
    have h2 : L ^ 6 / (4 * (h : ℝ)) ≤ (2 : ℝ) ^ (L ^ 6 / (2 * (h : ℝ))) := by
      have := half_mul_le_two_rpow (show 0 ≤ L ^ 6 / (2 * (h : ℝ)) by positivity)
      have hdiv : L ^ 6 / (2 * (h : ℝ)) / 2 = L ^ 6 / (4 * (h : ℝ)) := by ring
      linarith
    have h3 : 4 * (h : ℝ) ≤ L ^ 6 / (4 * (h : ℝ)) := by
      rw [le_div_iff₀ (by positivity : 0 < 4 * (h : ℝ))]
      have h16 : 16 * (h : ℝ) ^ 2 ≤ B2 := by
        dsimp only [B2]
        have hh2 : (16 : ℝ) ≤ (h : ℝ) ^ 2 := by nlinarith
        have hh4_ge : (h : ℝ) ^ 2 ≤ (h : ℝ) ^ 4 := by
          calc (h : ℝ) ^ 2 = (h : ℝ) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (h : ℝ) ^ 2 * (h : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
            _ = (h : ℝ) ^ 4 := by ring
        linarith
      have hL6_ge : B2 ≤ L ^ 6 := le_trans hLB2 hL_le_L6
      have hsq : 4 * (h : ℝ) * (4 * (h : ℝ)) = 16 * (h : ℝ) ^ 2 := by ring
      linarith
    linarith
  · rw [lt_div_iff₀ (by positivity : 0 < 2 * (4 * (h : ℝ)) ^ (h - 1))]
    have hlhs : C_rao * (q : ℝ) * (2 * (2 : ℝ) ^ L) * (2 * (4 * (h : ℝ)) ^ (h - 1)) ≤
        8 * C_rao * (4 * (h : ℝ)) ^ (h - 1) * (2 : ℝ) ^ (L ^ 4 + L) := by
      have hpow_add : (2 : ℝ) ^ (L ^ 4) * (2 : ℝ) ^ L = (2 : ℝ) ^ (L ^ 4 + L) :=
        (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      have h1 : C_rao * (q : ℝ) * (2 * (2 : ℝ) ^ L) * (2 * (4 * (h : ℝ)) ^ (h - 1)) ≤
          C_rao * (2 * (2 : ℝ) ^ (L ^ 4)) * (2 * (2 : ℝ) ^ L) * (2 * (4 * (h : ℝ)) ^ (h - 1)) := by
        gcongr
      calc
        C_rao * (q : ℝ) * (2 * (2 : ℝ) ^ L) * (2 * (4 * (h : ℝ)) ^ (h - 1))
            ≤ C_rao * (2 * (2 : ℝ) ^ (L ^ 4)) * (2 * (2 : ℝ) ^ L) * (2 * (4 * (h : ℝ)) ^ (h - 1)) := h1
        _ = 8 * C_rao * (4 * (h : ℝ)) ^ (h - 1) * ((2 : ℝ) ^ (L ^ 4) * (2 : ℝ) ^ L) := by ring
        _ = 8 * C_rao * (4 * (h : ℝ)) ^ (h - 1) * (2 : ℝ) ^ (L ^ 4 + L) := by rw [hpow_add]
    have hsplit : L ^ 4 + L + L ^ 6 / 4 ≤ z / 2 := by
      have hL2 : (8 : ℝ) ≤ L ^ 2 := by
        calc (8 : ℝ) ≤ 32 * 32 := by norm_num
          _ ≤ L * L := mul_le_mul hL32 hL32 (by norm_num) hL_pos.le
          _ = L ^ 2 := (sq L).symm
      have h8L4 : 8 * L ^ 4 ≤ L ^ 6 := by
        calc 8 * L ^ 4 ≤ L ^ 2 * L ^ 4 := mul_le_mul_of_nonneg_right hL2 (pow_nonneg hL_pos.le 4)
          _ = L ^ 6 := by ring
      linarith
    have hrhs_ge : (2 : ℝ) ^ (L ^ 4 + L) * (L ^ 6 / 8) ≤ (2 : ℝ) ^ (z / 2) := by
      have h1 : (2 : ℝ) ^ (L ^ 4 + L) * (2 : ℝ) ^ (L ^ 6 / 4) ≤ (2 : ℝ) ^ (z / 2) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hsplit
      have h2 : L ^ 6 / 8 ≤ (2 : ℝ) ^ (L ^ 6 / 4) := by
        have := half_mul_le_two_rpow (show 0 ≤ L ^ 6 / 4 by positivity)
        linarith
      exact le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) h1
    have hstrict : 8 * C_rao * (4 * (h : ℝ)) ^ (h - 1) < L ^ 6 / 8 := by
      have hL6_ge : B3 ≤ L ^ 6 := le_trans hLB3 hL_le_L6
      dsimp only [B3] at hL6_ge
      linarith
    have hstrict_mul :
        8 * C_rao * (4 * (h : ℝ)) ^ (h - 1) * (2 : ℝ) ^ (L ^ 4 + L) <
          (2 : ℝ) ^ (L ^ 4 + L) * (L ^ 6 / 8) := by
      rw [mul_comm ((2 : ℝ) ^ (L ^ 4 + L))]
      exact mul_lt_mul_of_pos_right hstrict (Real.rpow_pos_of_pos (by norm_num) _)
    exact lt_of_le_of_lt hlhs (lt_of_lt_of_le hstrict_mul hrhs_ge)

/-- Pure real-algebra ratio bound for the Rao sunflower inequality in the high-degree branch. -/
private lemma sunflower_ratio_bound
    {h M n' l Δ_H q : ℕ} {z L C_rao : ℝ}
    (hh4 : 4 ≤ h) (hCrao : 0 < C_rao) (hz_nn : 0 ≤ z)
    (hn'_pos : (0 : ℝ) < (n' : ℝ)) (hl1 : 1 ≤ l) (hΔH_pos : (0 : ℝ) < (Δ_H : ℝ))
    (hchoose_pos : (0 : ℝ) < (Nat.choose n' (h * l) : ℝ))
    (hΔH_le : (Δ_H : ℝ) ≤ (2 : ℝ) ^ (z * (1 + 1 / (3 * (h : ℝ)))))
    (hMn'_ge : (2 : ℝ) ^ (z * (1 - 1 / (24 * (h : ℝ)))) ≤ (M : ℝ) / (n' : ℝ))
    (hl_ge_quarter : (M : ℝ) / (4 * (h : ℝ) * (Δ_H : ℝ)) ≤ (l : ℝ))
    (hlog_ql : Real.log ((q : ℝ) * (l : ℝ) + 2) ≤ 2 * (2 : ℝ) ^ L)
    (hsun_base : C_rao * (q : ℝ) * (2 * (2 : ℝ) ^ L) <
      (2 : ℝ) ^ (z / 2) / (2 * (4 * (h : ℝ)) ^ (h - 1))) :
    (C_rao * (q : ℝ) * Real.log ((q : ℝ) * (l : ℝ) + 2)) ^ l <
      ((M : ℝ) / (2 * (l : ℝ))) ^ l / (Nat.choose n' (h * l) : ℝ) := by
  have hhR_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hl_posR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
  have hhl_pos : 1 ≤ h * l := Nat.mul_pos (by omega) hl1
  have hchoose_le : (Nat.choose n' (h * l) : ℝ) ≤
      ((Real.exp 1 * (n' : ℝ) / ((h : ℝ) * (l : ℝ))) ^ h) ^ l := by
    have hc := choose_le_exp_div_pow (n := n') (k := h * l) hhl_pos
    rw [Nat.cast_mul, pow_mul] at hc
    exact hc
  have hratio_ge : (2 : ℝ) ^ (z / 2) / (2 * (4 * (h : ℝ)) ^ (h - 1)) ≤
      ((M : ℝ) / (2 * (l : ℝ))) / ((Real.exp 1 * (n' : ℝ) / ((h : ℝ) * (l : ℝ))) ^ h) := by
    have halg :
        ((M : ℝ) / (2 * (l : ℝ))) / ((Real.exp 1 * (n' : ℝ) / ((h : ℝ) * (l : ℝ))) ^ h) =
          ((M : ℝ) / (2 * (n' : ℝ))) * ((l : ℝ) / (n' : ℝ)) ^ (h - 1) *
            ((h : ℝ) / Real.exp 1) ^ h := by
      have hpow_l : (l : ℝ) ^ h = (l : ℝ) * (l : ℝ) ^ (h - 1) := by
        rw [← pow_succ', show h - 1 + 1 = h by omega]
      have hpow_n' : (n' : ℝ) ^ h = (n' : ℝ) * (n' : ℝ) ^ (h - 1) := by
        rw [← pow_succ', show h - 1 + 1 = h by omega]
      rw [div_pow, mul_pow, mul_pow, div_pow, div_pow, hpow_l, hpow_n']
      have h1 : (Real.exp 1) ^ h ≠ 0 := pow_ne_zero h (ne_of_gt (Real.exp_pos 1))
      have h2 : (n' : ℝ) ≠ 0 := ne_of_gt hn'_pos
      have h3 : (n' : ℝ) ^ (h - 1) ≠ 0 := pow_ne_zero (h - 1) h2
      have h4 : (h : ℝ) ^ h ≠ 0 := pow_ne_zero h (ne_of_gt hhR_pos)
      have h5 : (l : ℝ) ≠ 0 := ne_of_gt hl_posR
      have h6 : (l : ℝ) ^ (h - 1) ≠ 0 := pow_ne_zero (h - 1) h5
      field_simp
    rw [halg]
    have hhe_ge1 : (1 : ℝ) ≤ ((h : ℝ) / Real.exp 1) ^ h := by
      refine one_le_pow₀ ?_
      rw [one_le_div (Real.exp_pos 1)]
      have hh4R : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh4
      linarith [Real.exp_one_lt_d9]
    have hln'_ge : (2 : ℝ) ^ (-(z * (9 / (24 * (h : ℝ))))) / (4 * (h : ℝ)) ≤ (l : ℝ) / (n' : ℝ) := by
      have h1 : ((M : ℝ) / (n' : ℝ)) / (4 * (h : ℝ) * (Δ_H : ℝ)) ≤ (l : ℝ) / (n' : ℝ) := by
        rw [div_div, mul_comm (n' : ℝ), ← div_div]
        exact div_le_div_of_nonneg_right hl_ge_quarter hn'_pos.le
      have h2 : (2 : ℝ) ^ (z * (1 - 1 / (24 * (h : ℝ)))) /
            (4 * (h : ℝ) * (2 : ℝ) ^ (z * (1 + 1 / (3 * (h : ℝ))))) ≤
          ((M : ℝ) / (n' : ℝ)) / (4 * (h : ℝ) * (Δ_H : ℝ)) := by
        calc
          (2 : ℝ) ^ (z * (1 - 1 / (24 * (h : ℝ)))) /
              (4 * (h : ℝ) * (2 : ℝ) ^ (z * (1 + 1 / (3 * (h : ℝ)))))
              ≤ (2 : ℝ) ^ (z * (1 - 1 / (24 * (h : ℝ)))) / (4 * (h : ℝ) * (Δ_H : ℝ)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (mul_le_mul_of_nonneg_left hΔH_le (by positivity))
          _ ≤ ((M : ℝ) / (n' : ℝ)) / (4 * (h : ℝ) * (Δ_H : ℝ)) :=
                div_le_div_of_nonneg_right hMn'_ge (by positivity)
      have h3 : (2 : ℝ) ^ (z * (1 - 1 / (24 * (h : ℝ)))) /
            (4 * (h : ℝ) * (2 : ℝ) ^ (z * (1 + 1 / (3 * (h : ℝ))))) =
          (2 : ℝ) ^ (-(z * (9 / (24 * (h : ℝ))))) / (4 * (h : ℝ)) := by
        rw [mul_comm (4 * (h : ℝ)), ← div_div, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 2
        field_simp
        ring
      linarith
    have hln'_pow :
        (2 : ℝ) ^ (-(z * (9 / (24 * (h : ℝ)))) * ((h - 1 : ℕ) : ℝ)) / (4 * (h : ℝ)) ^ (h - 1) ≤
          ((l : ℝ) / (n' : ℝ)) ^ (h - 1) := by
      have h1 := pow_le_pow_left₀ (by positivity) hln'_ge (h - 1)
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
      exact h1
    have hprod :
        (2 : ℝ) ^ (z * (1 - 1 / (24 * (h : ℝ))) + -(z * (9 / (24 * (h : ℝ)))) * ((h - 1 : ℕ) : ℝ)) /
            (2 * (4 * (h : ℝ)) ^ (h - 1)) ≤
          ((M : ℝ) / (2 * (n' : ℝ))) * ((l : ℝ) / (n' : ℝ)) ^ (h - 1) := by
      have hM2n' : (2 : ℝ) ^ (z * (1 - 1 / (24 * (h : ℝ)))) / 2 ≤ (M : ℝ) / (2 * (n' : ℝ)) := by
        have hEq : (M : ℝ) / (2 * (n' : ℝ)) = ((M : ℝ) / (n' : ℝ)) / 2 := by ring
        rw [hEq]
        exact div_le_div_of_nonneg_right hMn'_ge (by norm_num)
      have hmul := mul_le_mul hM2n' hln'_pow (by positivity) (by positivity)
      rw [div_mul_div_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hmul
      exact hmul
    have hexp_ge : z / 2 ≤
        z * (1 - 1 / (24 * (h : ℝ))) + -(z * (9 / (24 * (h : ℝ)))) * ((h - 1 : ℕ) : ℝ) := by
      have hhm1 : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
      rw [hhm1]
      have hEq : z * (1 - 1 / (24 * (h : ℝ))) + -(z * (9 / (24 * (h : ℝ)))) * ((h : ℝ) - 1) - z / 2 =
          z * (3 * (h : ℝ) + 8) / (24 * (h : ℝ)) := by
        field_simp; ring
      have hpos : 0 ≤ z * (3 * (h : ℝ) + 8) / (24 * (h : ℝ)) := by positivity
      linarith
    have h2pow : (2 : ℝ) ^ (z / 2) / (2 * (4 * (h : ℝ)) ^ (h - 1)) ≤
        ((M : ℝ) / (2 * (n' : ℝ))) * ((l : ℝ) / (n' : ℝ)) ^ (h - 1) :=
      le_trans (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge) (by positivity)) hprod
    calc
      (2 : ℝ) ^ (z / 2) / (2 * (4 * (h : ℝ)) ^ (h - 1))
          ≤ ((M : ℝ) / (2 * (n' : ℝ))) * ((l : ℝ) / (n' : ℝ)) ^ (h - 1) := h2pow
      _ = ((M : ℝ) / (2 * (n' : ℝ))) * ((l : ℝ) / (n' : ℝ)) ^ (h - 1) * 1 := (mul_one _).symm
      _ ≤ ((M : ℝ) / (2 * (n' : ℝ))) * ((l : ℝ) / (n' : ℝ)) ^ (h - 1) *
            ((h : ℝ) / Real.exp 1) ^ h :=
          mul_le_mul_of_nonneg_left hhe_ge1 (by positivity)
  have hbase_lt : C_rao * (q : ℝ) * Real.log ((q : ℝ) * (l : ℝ) + 2) <
      ((M : ℝ) / (2 * (l : ℝ))) / ((Real.exp 1 * (n' : ℝ) / ((h : ℝ) * (l : ℝ))) ^ h) := by
    have h1 : C_rao * (q : ℝ) * Real.log ((q : ℝ) * (l : ℝ) + 2) ≤
        C_rao * (q : ℝ) * (2 * (2 : ℝ) ^ L) :=
      mul_le_mul_of_nonneg_left hlog_ql (by positivity)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hsun_base hratio_ge)
  have hpow_lt :
      (C_rao * (q : ℝ) * Real.log ((q : ℝ) * (l : ℝ) + 2)) ^ l <
        (((M : ℝ) / (2 * (l : ℝ))) / ((Real.exp 1 * (n' : ℝ) / ((h : ℝ) * (l : ℝ))) ^ h)) ^ l :=
    pow_lt_pow_left₀ hbase_lt (mul_nonneg (by positivity) (Real.log_nonneg (by
      have : (0 : ℝ) ≤ (q : ℝ) * (l : ℝ) := by positivity
      linarith))) (by omega)
  rw [div_pow] at hpow_lt
  exact lt_of_lt_of_le hpow_lt (div_le_div_of_nonneg_left (by positivity) hchoose_pos hchoose_le)

set_option maxHeartbeats 1200000 in
/-- High-degree branch contradiction: when at least half of the edges of `H₁` touch `X_hi`
(vertices of degree `> 2^{L^6}`), geometric bucketing + `K_{4,4}`-free deduplication +
Rao sunflower + bounded block formation + `hE4` (`lam = 9`) + `h21` yields a contradiction. -/
private lemma high_degree_branch_contradiction
    {n h s : ℕ} {θ c₉ d₀_9 C_rao M_g T₀ : ℝ} {Dstar : ℕ}
    {W : Type} [Fintype W] [DecidableEq W]
    (hn : 16 ≤ n) (hh4 : 4 ≤ h) (_hθ0 : 0 < θ) (hCrao : 0 < C_rao)
    (_hc₉ : 0 < c₉) (hd₀_9 : d₀_9 ≤ 2 * (h : ℝ) / 3)
    (hDstar_pos : 1 ≤ Dstar) (hDstar_le : (Dstar : ℝ) ≤ c₉ * (2 * (h : ℝ) / 3) ^ θ)
    (hMg : 0 < M_g)
    (hrao : ∀ (w p : ℕ), 1 ≤ w → 2 ≤ p →
      ∀ F : Finset (Finset (Finset W)), (∀ S ∈ F, S.card = w) →
      (C_rao * (p : ℝ) * Real.log ((p : ℝ) * (w : ℝ) + 2)) ^ w < (F.card : ℝ) →
      ∃ G ⊆ F, IsSunflower p G)
    (hE4_9 : ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)] (d : ℝ) (j : ℕ),
      BipartiteParts G L R → d₀_9 ≤ d →
      d * (Fintype.card V : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) →
      (∀ v : V, (G.degree v : ℝ) ≤ 9 * d) → 1 ≤ j → (j : ℝ) ≤ c₉ * d ^ θ →
      ∃ (S : Finset V) (H : SimpleGraph S) (_ : DecidableRel H.Adj)
        (Ls Rs : Set S) (_ : DecidablePred (· ∈ Ls)) (_ : DecidablePred (· ∈ Rs)),
        S.Nonempty ∧ (∀ u v : S, H.Adj u v → G.Adj u.1 v.1) ∧
        BipartiteParts H Ls Rs ∧ H.IsRegularOfDegree j)
    (h21_body : ∀ (T : ℝ), T₀ ≤ T →
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
        (bp : BlockPartition G L R 3),
        (Fintype.card V : ℝ) ≤ Real.exp T →
        G.IsRegularOfDegree Dstar →
        bp.SatisfiesCycleCond (Nat.ceil (M_g * Real.log T)) →
        HasTwoEdgeDisjointCycles G)
    (H₁ : SimpleGraph W) [DecidableRel H₁.Adj]
    {LX LY : Set W} [DecidablePred (· ∈ LX)] [DecidablePred (· ∈ LY)]
    (hcardW : Fintype.card W ≤ n)
    (hH₁_bip : BipartiteParts H₁ LX LY)
    (hH₁_no : ¬ HasTwoEdgeDisjointCycles H₁)
    (hY_deg : ∀ y : W, y ∈ LY → H₁.degree y = s)
    (hY_ne : (Finset.univ.filter (· ∈ LY)).Nonempty)
    (hs_ge : 100 * (h : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (s : ℝ))
    (hs_pos : 1 ≤ s)
    (hlog_n_ge_T₀ : T₀ ≤ Real.log (n : ℝ))
    (hlog_log_n_le_L : Real.log (Real.log (n : ℝ)) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)))
    (hhi_sum :
      let L : ℝ := Real.logb 2 (Real.logb 2 (n : ℝ))
      let X_hi : Finset W := (Finset.univ.filter (· ∈ LX)).filter (fun x => (2 : ℝ) ^ (L ^ 6) < (H₁.degree x : ℝ))
      let Y : Finset W := Finset.univ.filter (· ∈ LY)
      (s : ℝ) * (Y.card : ℝ) / 2 ≤ ∑ x ∈ X_hi, (H₁.degree x : ℝ))
    (hL_hi_props :
      let L : ℝ := Real.logb 2 (Real.logb 2 (n : ℝ))
      let q_exp : ℝ := 1 + 1 / (3 * (h : ℝ))
      let q : ℕ := Nat.ceil ((2 : ℝ) ^ (L ^ 4))
      L ^ 6 ≤ (2 : ℝ) ^ L ∧
      L ^ 4 + 4 ≤ (2 : ℝ) ^ L ∧
      ((Nat.ceil (Real.log ((2 : ℝ) ^ L / L ^ 6) / Real.log q_exp) + 1 : ℕ) : ℝ) ≤
        7 * (h : ℝ) * L ∧
      h ≤ q ∧
      2 ≤ q ∧
      192 * (h : ℝ) ^ 4 ≤ (q : ℝ) ^ ((1 : ℝ) / 4) ∧
      (M_g * L + 1) * Real.log (h : ℝ) + Real.log 16 ≤ Real.log (q : ℝ) / 4 ∧
      (∀ z : ℝ, L ^ 6 ≤ z →
        12 * (7 * (h : ℝ) * L) * (s : ℝ) ≤ (2 : ℝ) ^ (z / (24 * (h : ℝ))) ∧
        4 * (h : ℝ) ≤ (2 : ℝ) ^ (z / (2 * (h : ℝ))) ∧
        C_rao * (q : ℝ) * (2 * (2 : ℝ) ^ L) <
          (2 : ℝ) ^ (z / 2) / (2 * (4 * (h : ℝ)) ^ (h - 1)))) :
    False := by
  classical
  set L : ℝ := Real.logb 2 (Real.logb 2 (n : ℝ))
  set X : Finset W := Finset.univ.filter (· ∈ LX)
  set Y : Finset W := Finset.univ.filter (· ∈ LY)
  set X_hi : Finset W := X.filter (fun x => (2 : ℝ) ^ (L ^ 6) < (H₁.degree x : ℝ))
  set q_exp : ℝ := 1 + 1 / (3 * (h : ℝ))
  set q : ℕ := Nat.ceil ((2 : ℝ) ^ (L ^ 4))
  rcases hL_hi_props with ⟨hL6_le_2L, hL4_add4, hp_le, hhq, hq2, hmargin_good, hmargin_cyc, hz_props⟩
  have hL_pos : 0 < L := by
    have h1 : (0 : ℝ) < Real.log (Real.log (n : ℝ)) := by
      have hlogn : (1 : ℝ) < Real.log (n : ℝ) := by
        have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hlog16 : 1 < Real.log (16 : ℝ) := by
          have : Real.exp 1 < (16 : ℝ) := by linarith [Real.exp_one_lt_d9]
          have := Real.log_lt_log (Real.exp_pos 1) this
          rwa [Real.log_exp] at this
        exact lt_of_lt_of_le hlog16 (Real.log_le_log (by norm_num) h16)
      exact Real.log_pos hlogn
    linarith
  have hhR_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hq_exp_gt1 : 1 < q_exp := by
    dsimp only [q_exp]; linarith [div_pos one_pos (by positivity : 0 < 3 * (h : ℝ))]
  have hn_eq : (n : ℝ) = (2 : ℝ) ^ ((2 : ℝ) ^ L) := (two_rpow_two_rpow_logb2 hn).symm
  have hXhi_deg : ∀ x ∈ X_hi, (2 : ℝ) ^ (L ^ 6) ≤ (H₁.degree x : ℝ) ∧
      (H₁.degree x : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ L) := by
    intro x hx
    refine ⟨le_of_lt (Finset.mem_filter.mp hx).2, ?_⟩
    rw [← hn_eq]
    have hdeg_le : H₁.degree x ≤ Fintype.card W := le_trans (H₁.degree_lt_card_verts x).le le_rfl
    exact_mod_cast le_trans hdeg_le hcardW
  -- 1. Geometric exponent bucketing on `X_hi`.
  let p : ℕ := Nat.ceil (Real.log ((2 : ℝ) ^ L / L ^ 6) / Real.log q_exp) + 1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.succ_pos _
  rcases weighted_geom_bucket_pigeonhole X_hi (fun x => H₁.degree x) (L ^ 6) ((2 : ℝ) ^ L) q_exp
      (pow_pos hL_pos 6) hL6_le_2L hq_exp_gt1 hXhi_deg with
    ⟨k, _, X', hX'sub_hi, hX'deg, hX'sum⟩
  set z : ℝ := L ^ 6 * q_exp ^ k
  have hz_ge : L ^ 6 ≤ z := by
    dsimp only [z]
    calc L ^ 6 = L ^ 6 * 1 := (mul_one _).symm
      _ ≤ L ^ 6 * q_exp ^ k := mul_le_mul_of_nonneg_left (one_le_pow₀ hq_exp_gt1.le) (by positivity)
  rcases hz_props z hz_ge with ⟨h12ps_le, h4h_le, hsun_base⟩
  have hX'sub_X : X' ⊆ X := Finset.Subset.trans hX'sub_hi (Finset.filter_subset _ _)
  have hdisj_X'Y : Disjoint X' Y := by
    rw [Finset.disjoint_left]
    intro x hx' hxY
    exact hH₁_bip.not_mem_right_of_mem_left (Finset.mem_filter.mp (hX'sub_X hx')).2
      (Finset.mem_filter.mp hxY).2
  -- Total degree on `X` equals `s * |Y|`.
  have hsumX_eq : ∑ x ∈ X, H₁.degree x = s * Y.card := by
    have h1 := bipartite_card_edges_eq_sum_left hH₁_bip
    have h2 := bipartite_card_edges_eq_sum_left hH₁_bip.symm
    have hYsum : ∑ y ∈ Y, H₁.degree y = s * Y.card := by
      calc ∑ y ∈ Y, H₁.degree y = ∑ _y ∈ Y, s :=
            Finset.sum_congr rfl fun y hy => hY_deg y (Finset.mem_filter.mp hy).2
        _ = s * Y.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    change ∑ x ∈ Finset.univ.filter (· ∈ LX), H₁.degree x = s * Y.card
    rw [← h1, h2]
    exact hYsum
  have hX'sum_lo : (s : ℝ) * (Y.card : ℝ) / (2 * (p : ℝ)) ≤ ∑ x ∈ X', (H₁.degree x : ℝ) := by
    have h1 : (s : ℝ) * (Y.card : ℝ) / 2 / (p : ℝ) ≤ (∑ x ∈ X_hi, (H₁.degree x : ℝ)) / (p : ℝ) :=
      div_le_div_of_nonneg_right hhi_sum hp_pos.le
    rw [div_div] at h1
    exact le_trans h1 hX'sum
  have hX'card_bound : (X'.card : ℝ) * (2 : ℝ) ^ z ≤ (s : ℝ) * (Y.card : ℝ) := by
    have h1 : (X'.card : ℝ) * (2 : ℝ) ^ z ≤ ∑ x ∈ X', (H₁.degree x : ℝ) := by
      calc (X'.card : ℝ) * (2 : ℝ) ^ z = ∑ _x ∈ X', (2 : ℝ) ^ z := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ X', (H₁.degree x : ℝ) := Finset.sum_le_sum fun x hx => (hX'deg x hx).1
    have h2 : ∑ x ∈ X', H₁.degree x ≤ ∑ x ∈ X, H₁.degree x :=
      Finset.sum_le_sum_of_subset_of_nonneg hX'sub_X (fun _ _ _ => Nat.zero_le _)
    have h2' : ∑ x ∈ X', H₁.degree x ≤ s * Y.card := h2.trans_eq hsumX_eq
    have h2R : ∑ x ∈ X', (H₁.degree x : ℝ) ≤ (s : ℝ) * (Y.card : ℝ) := by exact_mod_cast h2'
    linarith
  -- 2. Extract `Y'` of vertices in `Y` with at least `h` neighbors in `X'`.
  let Y' : Finset W := Y.filter (fun y => h ≤ (H₁.neighborFinset y ∩ X').card)
  have hdouble_X'Y : ∑ x ∈ X', H₁.degree x = ∑ y ∈ Y, (H₁.neighborFinset y ∩ X').card := by
    have h1 : ∀ x ∈ X', H₁.degree x = ∑ y ∈ Y, if H₁.Adj x y then 1 else 0 := by
      intro x hx
      rw [← H₁.card_neighborFinset_eq_degree, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      ext y
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hH₁_bip.adj_mem_right_of_mem_left h (Finset.mem_filter.mp (hX'sub_X hx)).2⟩, h⟩, fun h => h.2⟩
    calc
      ∑ x ∈ X', H₁.degree x
          = ∑ x ∈ X', ∑ y ∈ Y, if H₁.Adj x y then 1 else 0 := Finset.sum_congr rfl h1
      _ = ∑ y ∈ Y, ∑ x ∈ X', if H₁.Adj x y then 1 else 0 := Finset.sum_comm
      _ = ∑ y ∈ Y, (H₁.neighborFinset y ∩ X').card := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1
            ext x
            simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
            exact ⟨fun ⟨hx, hadj⟩ => ⟨hadj.symm, hx⟩, fun ⟨hadj, hx⟩ => ⟨hx, hadj.symm⟩⟩
  have hY'_card_lo : (Y.card : ℝ) / (4 * (p : ℝ)) ≤ (Y'.card : ℝ) := by
    have hsplit : ∑ y ∈ Y, (H₁.neighborFinset y ∩ X').card ≤ s * Y'.card + h * Y.card := by
      rw [← Finset.sum_filter_add_sum_filter_not Y (fun y => h ≤ (H₁.neighborFinset y ∩ X').card)]
      have hA : ∑ y ∈ Y', (H₁.neighborFinset y ∩ X').card ≤ s * Y'.card := by
        calc
          ∑ y ∈ Y', (H₁.neighborFinset y ∩ X').card
              ≤ ∑ _y ∈ Y', s := Finset.sum_le_sum fun y hy => by
                have hyY : y ∈ LY := (Finset.mem_filter.mp (Finset.filter_subset _ _ hy)).2
                calc (H₁.neighborFinset y ∩ X').card
                    ≤ (H₁.neighborFinset y).card := Finset.card_le_card Finset.inter_subset_left
                  _ = H₁.degree y := H₁.card_neighborFinset_eq_degree y
                  _ = s := hY_deg y hyY
          _ = s * Y'.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hB : ∑ y ∈ Y.filter (fun y => ¬ h ≤ (H₁.neighborFinset y ∩ X').card),
          (H₁.neighborFinset y ∩ X').card ≤ h * Y.card := by
        calc
          ∑ y ∈ Y.filter (fun y => ¬ h ≤ (H₁.neighborFinset y ∩ X').card),
              (H₁.neighborFinset y ∩ X').card
              ≤ ∑ _y ∈ Y.filter (fun y => ¬ h ≤ (H₁.neighborFinset y ∩ X').card), h :=
                Finset.sum_le_sum fun y hy => le_of_lt (not_le.mp (Finset.mem_filter.mp hy).2)
          _ = h * (Y.filter (fun y => ¬ h ≤ (H₁.neighborFinset y ∩ X').card)).card := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ h * Y.card := Nat.mul_le_mul_left h (Finset.card_filter_le _ _)
      exact Nat.add_le_add hA hB
    have hsplitR : ∑ x ∈ X', (H₁.degree x : ℝ) ≤ (s : ℝ) * (Y'.card : ℝ) + (h : ℝ) * (Y.card : ℝ) := by
      have hnat : ∑ x ∈ X', H₁.degree x ≤ s * Y'.card + h * Y.card := hdouble_X'Y.trans_le hsplit
      exact_mod_cast hnat
    have h4ph_le_s : 4 * (p : ℝ) * (h : ℝ) ≤ (s : ℝ) := by
      have h1 : 4 * (p : ℝ) * (h : ℝ) ≤ 4 * (7 * (h : ℝ) * L) * (h : ℝ) := by gcongr
      have h2 : 4 * (7 * (h : ℝ) * L) * (h : ℝ) = 28 * (h : ℝ) ^ 2 * L := by ring
      nlinarith
    have hhY_le : (h : ℝ) * (Y.card : ℝ) ≤ (s : ℝ) * (Y.card : ℝ) / (4 * (p : ℝ)) := by
      rw [le_div_iff₀ (by positivity : 0 < 4 * (p : ℝ))]
      have hmul : (h : ℝ) * (Y.card : ℝ) * (4 * (p : ℝ)) = (4 * (p : ℝ) * (h : ℝ)) * (Y.card : ℝ) := by ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_right h4ph_le_s (Nat.cast_nonneg _)
    have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have hcomb : (s : ℝ) * (Y.card : ℝ) / (4 * (p : ℝ)) ≤ (s : ℝ) * (Y'.card : ℝ) := by
      have hsub : (s : ℝ) * (Y.card : ℝ) / (2 * (p : ℝ)) - (s : ℝ) * (Y.card : ℝ) / (4 * (p : ℝ)) =
          (s : ℝ) * (Y.card : ℝ) / (4 * (p : ℝ)) := by ring
      linarith
    rw [div_eq_mul_inv, mul_assoc] at hcomb
    exact le_of_mul_le_mul_left (by simpa [div_eq_mul_inv] using hcomb) hs_posR
  have hY'ne : Y'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hYpos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hY_ne.card_pos
    have hpos : (0 : ℝ) < (Y.card : ℝ) / (4 * (p : ℝ)) := div_pos hYpos (by positivity)
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hY'_card_lo
    linarith
  -- 3. Choose `h`-subsets in `X'` for each `y ∈ Y'` and deduplicate via `K_{4,4}`-freeness.
  let edgeOf : W → Finset W := fun y =>
    if hy : h ≤ (H₁.neighborFinset y ∩ X').card then
      Classical.choose (Finset.exists_subset_card_eq hy)
    else ∅
  have hedgeOf : ∀ y ∈ Y', edgeOf y ⊆ X' ∧ (edgeOf y).card = h ∧ ∀ x ∈ edgeOf y, H₁.Adj x y := by
    intro y hy
    have hcond : h ≤ (H₁.neighborFinset y ∩ X').card := (Finset.mem_filter.mp hy).2
    have hspec := Classical.choose_spec (Finset.exists_subset_card_eq hcond)
    have hval : edgeOf y = Classical.choose (Finset.exists_subset_card_eq hcond) := by
      dsimp only [edgeOf]
      simp only [hcond, ↓reduceDIte]
    rw [hval]
    refine ⟨Finset.Subset.trans hspec.1 Finset.inter_subset_right, hspec.2, fun x hx => ?_⟩
    exact ((H₁.mem_neighborFinset y x).mp (Finset.mem_inter.mp (hspec.1 hx)).1).symm
  have hH₁_k44 : Spec.IsK44Free H₁ := spec_isK44Free_of_not_hasTwoEdgeDisjointCycles hH₁_no
  have hdisj_X'Y' : Disjoint X' Y' := Disjoint.mono_right (Finset.filter_subset _ _) hdisj_X'Y
  rcases dedup_hypergraph_of_k44Free H₁ hH₁_k44 X' Y' hdisj_X'Y' hY'ne h hh4 edgeOf hedgeOf with
    ⟨hY'_le_3M, hHsimp_ne, hHsimp_prop, labelOf, hlabel_spec, hlabel_inj⟩
  set H_simp : Finset (Finset W) := Y'.image edgeOf
  set M : ℕ := H_simp.card
  set n' : ℕ := X'.card
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hHsimp_ne.card_pos
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := by
    rcases hHsimp_ne with ⟨e₀, he₀⟩
    have hsub := (hHsimp_prop e₀ he₀).1
    have hcard := (hHsimp_prop e₀ he₀).2
    have hle : h ≤ n' := by rw [← hcard]; exact Finset.card_le_card hsub
    exact_mod_cast (show 0 < n' by omega)
  have hM_lo_Y : (Y.card : ℝ) / (12 * (p : ℝ)) ≤ (M : ℝ) := by
    have h1 : (Y'.card : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast hY'_le_3M
    have h2 : (Y.card : ℝ) / (12 * (p : ℝ)) = ((Y.card : ℝ) / (4 * (p : ℝ))) / 3 := by ring
    linarith
  -- 4. Degree bound `Δ_H` and density ratio `M / n'`.
  let Δ_H : ℕ := Nat.floor ((2 : ℝ) ^ (z * q_exp))
  have hΔH_le : (Δ_H : ℝ) ≤ (2 : ℝ) ^ (z * q_exp) := Nat.floor_le (by positivity)
  have hΔH_pos : 1 ≤ Δ_H := by
    refine Nat.le_floor ?_
    exact_mod_cast Real.one_le_rpow (by norm_num) (by positivity)
  have hΔH_posR : (0 : ℝ) < (Δ_H : ℝ) := by exact_mod_cast hΔH_pos
  have hHsimp_deg : ∀ v : W, (H_simp.filter (fun e => v ∈ e)).card ≤ Δ_H := by
    intro v
    by_cases hv : v ∈ X'
    · have hinj : Set.InjOn labelOf (H_simp.filter (fun e => v ∈ e) : Set (Finset W)) :=
        hlabel_inj.mono (Finset.filter_subset _ _)
      have himg_sub : (H_simp.filter (fun e => v ∈ e)).image labelOf ⊆ H₁.neighborFinset v := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨e, he, rfl⟩
        rcases Finset.mem_filter.mp he with ⟨heH, hve⟩
        exact (H₁.mem_neighborFinset v _).mpr ((hlabel_spec e heH).2.2 v hve)
      have hcard_le : (H_simp.filter (fun e => v ∈ e)).card ≤ H₁.degree v := by
        rw [← H₁.card_neighborFinset_eq_degree, ← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card himg_sub
      have hdeg_real : (H₁.degree v : ℝ) ≤ (2 : ℝ) ^ (z * q_exp) := (hX'deg v hv).2
      exact le_trans hcard_le (Nat.le_floor hdeg_real)
    · have hemp : H_simp.filter (fun e => v ∈ e) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he hve
        exact hv ((hHsimp_prop e he).1 hve)
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
  have hMn'_ge : (2 : ℝ) ^ (z * (1 - 1 / (24 * (h : ℝ)))) ≤ (M : ℝ) / (n' : ℝ) := by
    have hps_le : 12 * (p : ℝ) * (s : ℝ) ≤ (2 : ℝ) ^ (z / (24 * (h : ℝ))) := by
      have h1 : 12 * (p : ℝ) * (s : ℝ) ≤ 12 * (7 * (h : ℝ) * L) * (s : ℝ) := by gcongr
      exact le_trans h1 h12ps_le
    have h1 : (n' : ℝ) * (2 : ℝ) ^ z / (12 * (p : ℝ) * (s : ℝ)) ≤ (M : ℝ) := by
      have h2 : (n' : ℝ) * (2 : ℝ) ^ z / (s : ℝ) ≤ (Y.card : ℝ) :=
        (div_le_iff₀ (by exact_mod_cast hs_pos : (0 : ℝ) < (s : ℝ))).mpr (by linarith)
      have h3 : (n' : ℝ) * (2 : ℝ) ^ z / (s : ℝ) / (12 * (p : ℝ)) ≤ (Y.card : ℝ) / (12 * (p : ℝ)) :=
        div_le_div_of_nonneg_right h2 (by positivity)
      rw [div_div, mul_comm (s : ℝ)] at h3
      exact le_trans h3 hM_lo_Y
    have h2 : (2 : ℝ) ^ z / (12 * (p : ℝ) * (s : ℝ)) ≤ (M : ℝ) / (n' : ℝ) := by
      rw [le_div_iff₀ hn'_pos]
      have hEq : (2 : ℝ) ^ z / (12 * (p : ℝ) * (s : ℝ)) * (n' : ℝ) =
          (n' : ℝ) * (2 : ℝ) ^ z / (12 * (p : ℝ) * (s : ℝ)) := by ring
      rw [hEq]
      exact h1
    have h3 : (2 : ℝ) ^ (z * (1 - 1 / (24 * (h : ℝ)))) =
        (2 : ℝ) ^ z / (2 : ℝ) ^ (z / (24 * (h : ℝ))) := by
      rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [h3]
    exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hps_le) h2
  -- Lower bound `n'` from `M ≤ n'^h`, then lower bound `l = M / (2 h Δ_H)`.
  have hM_le_n'h : (M : ℝ) ≤ (n' : ℝ) ^ h := by
    have hsub : H_simp ⊆ X'.powersetCard h := fun e he =>
      Finset.mem_powersetCard.mpr (hHsimp_prop e he)
    have hcard : M ≤ Nat.choose n' h := by
      rw [← Finset.card_powersetCard]
      exact Finset.card_le_card hsub
    have hpow : Nat.choose n' h ≤ n' ^ h := by
      have h1 : Nat.choose n' h * Nat.factorial h ≤ n' ^ h := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow n' h
      exact le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos h)) h1
    exact_mod_cast le_trans hcard hpow
  have hMn'_le_pow : (M : ℝ) / (n' : ℝ) ≤ (n' : ℝ) ^ ((h - 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hn'_pos, Real.rpow_natCast, ← pow_succ, show h - 1 + 1 = h by omega]
    exact hM_le_n'h
  have hhm1_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < h - 1 by omega)
  have hn'_ge : (2 : ℝ) ^ (z * (1 - 1 / (24 * (h : ℝ))) / ((h - 1 : ℕ) : ℝ)) ≤ (n' : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) (le_trans hMn'_ge hMn'_le_pow)
      (inv_nonneg.mpr hhm1_pos.le)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul hn'_pos.le,
      mul_inv_cancel₀ (ne_of_gt hhm1_pos), Real.rpow_one, ← div_eq_mul_inv] at h1
    exact h1
  have hM_div_ge2 : (2 : ℝ) ≤ (M : ℝ) / (2 * (h : ℝ) * (Δ_H : ℝ)) := by
    have hM_ge : (2 : ℝ) ^ (z * (1 - 1 / (24 * (h : ℝ))) * (1 + 1 / ((h - 1 : ℕ) : ℝ))) ≤ (M : ℝ) := by
      have hmul := mul_le_mul hn'_ge hMn'_ge (by positivity) hn'_pos.le
      rw [mul_div_cancel₀ _ (ne_of_gt hn'_pos), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hmul
      have hexp : z * (1 - 1 / (24 * (h : ℝ))) / ((h - 1 : ℕ) : ℝ) + z * (1 - 1 / (24 * (h : ℝ))) =
          z * (1 - 1 / (24 * (h : ℝ))) * (1 + 1 / ((h - 1 : ℕ) : ℝ)) := by ring
      rwa [hexp] at hmul
    have hexp_ge : z * q_exp + z / (2 * (h : ℝ)) ≤
        z * (1 - 1 / (24 * (h : ℝ))) * (1 + 1 / ((h - 1 : ℕ) : ℝ)) := by
      have hhm1_cast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
      have hhm1_le : ((h - 1 : ℕ) : ℝ) ≤ (h : ℝ) := by linarith
      have hinv_ge : 1 / (h : ℝ) ≤ 1 / ((h - 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le hhm1_pos hhm1_le
      have h1 : (1 - 1 / (24 * (h : ℝ))) * (1 + 1 / (h : ℝ)) ≤
          (1 - 1 / (24 * (h : ℝ))) * (1 + 1 / ((h - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by
          have : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh4
          have : 1 / (24 * (h : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          linarith)
      have h2 : q_exp + 1 / (2 * (h : ℝ)) ≤ (1 - 1 / (24 * (h : ℝ))) * (1 + 1 / (h : ℝ)) := by
        dsimp only [q_exp]
        have hh4R : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh4
        have hdiff : (1 - 1 / (24 * (h : ℝ))) * (1 + 1 / (h : ℝ)) -
            (1 + 1 / (3 * (h : ℝ)) + 1 / (2 * (h : ℝ))) =
            (3 * (h : ℝ) - 1) / (24 * (h : ℝ) ^ 2) := by
          field_simp; ring
        have hpos : 0 ≤ (3 * (h : ℝ) - 1) / (24 * (h : ℝ) ^ 2) := by
          apply div_nonneg <;> nlinarith
        linarith
      have hz_nn : 0 ≤ z := le_trans (by positivity) hz_ge
      have h3 : z * (q_exp + 1 / (2 * (h : ℝ))) ≤
          z * ((1 - 1 / (24 * (h : ℝ))) * (1 + 1 / ((h - 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (le_trans h2 h1) hz_nn
      have hL_eq : z * q_exp + z / (2 * (h : ℝ)) = z * (q_exp + 1 / (2 * (h : ℝ))) := by ring
      have hR_eq : z * (1 - 1 / (24 * (h : ℝ))) * (1 + 1 / ((h - 1 : ℕ) : ℝ)) =
          z * ((1 - 1 / (24 * (h : ℝ))) * (1 + 1 / ((h - 1 : ℕ) : ℝ))) := by ring
      linarith
    have hM_ge2 : (2 : ℝ) ^ (z * q_exp) * (2 : ℝ) ^ (z / (2 * (h : ℝ))) ≤ (M : ℝ) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge) hM_ge
    rw [le_div_iff₀ (by positivity : 0 < 2 * (h : ℝ) * (Δ_H : ℝ))]
    calc
      2 * (2 * (h : ℝ) * (Δ_H : ℝ)) = (Δ_H : ℝ) * (4 * (h : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ (z * q_exp) * (2 : ℝ) ^ (z / (2 * (h : ℝ))) :=
            mul_le_mul hΔH_le h4h_le (by positivity) (by positivity)
      _ ≤ (M : ℝ) := hM_ge2
  -- 5. Verify Rao sunflower hypothesis for `l = M / (2 * h * Δ_H)`.
  set l : ℕ := M / (2 * h * Δ_H)
  have hl_ge2 : 2 ≤ l := by
    have h1 : 2 * (2 * h * Δ_H) ≤ M := by
      have h2 := (le_div_iff₀ (by positivity : 0 < 2 * (h : ℝ) * (Δ_H : ℝ))).mp hM_div_ge2
      exact_mod_cast h2
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr h1
  have hl1 : 1 ≤ l := by omega
  have hl_posR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
  have hl_ge_quarter : (M : ℝ) / (4 * (h : ℝ) * (Δ_H : ℝ)) ≤ (l : ℝ) := by
    have hdiv_lt : (M : ℝ) / (2 * (h : ℝ) * (Δ_H : ℝ)) < (l : ℝ) + 1 := by
      have hnat : M < (l + 1) * (2 * h * Δ_H) :=
        (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self l)
      have hreal : (M : ℝ) < ((l : ℝ) + 1) * (2 * (h : ℝ) * (Δ_H : ℝ)) := by exact_mod_cast hnat
      exact (div_lt_iff₀ (by positivity)).mpr hreal
    have hhalf : (M : ℝ) / (4 * (h : ℝ) * (Δ_H : ℝ)) =
        ((M : ℝ) / (2 * (h : ℝ) * (Δ_H : ℝ))) / 2 := by ring
    linarith
  have hlog_ql : Real.log ((q : ℝ) * (l : ℝ) + 2) ≤ 2 * (2 : ℝ) ^ L := by
    have hl_le_n : (l : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ L) := by
      rw [← hn_eq]
      have h1 : l ≤ M := Nat.div_le_self M _
      have h2 : M ≤ Y'.card := Finset.card_image_le
      have h3 : Y'.card ≤ Y.card := Finset.card_filter_le _ _
      have h4 : Y.card ≤ Fintype.card W := Finset.card_le_univ Y
      exact_mod_cast le_trans h1 (le_trans h2 (le_trans h3 (le_trans h4 hcardW)))
    have hq_le_2 : (q : ℝ) ≤ 2 * (2 : ℝ) ^ (L ^ 4) := by
      have hlt : (q : ℝ) < (2 : ℝ) ^ (L ^ 4) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (L ^ 4) := Real.one_le_rpow (by norm_num) (by positivity)
      linarith
    have hprod_le : (q : ℝ) * (l : ℝ) + 2 ≤ (2 : ℝ) ^ (2 * (2 : ℝ) ^ L) := by
      have h1 : (q : ℝ) * (l : ℝ) ≤ 2 * (2 : ℝ) ^ (L ^ 4) * (2 : ℝ) ^ ((2 : ℝ) ^ L) :=
        mul_le_mul hq_le_2 hl_le_n (Nat.cast_nonneg _) (by positivity)
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (L ^ 4) * (2 : ℝ) ^ ((2 : ℝ) ^ L) :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
          (Real.one_le_rpow (by norm_num) (by positivity))
      have h2 : (q : ℝ) * (l : ℝ) + 2 ≤ (2 : ℝ) ^ (2 + L ^ 4 + (2 : ℝ) ^ L) := by
        have hpow : (2 : ℝ) ^ (2 + L ^ 4 + (2 : ℝ) ^ L) =
            4 * ((2 : ℝ) ^ (L ^ 4) * (2 : ℝ) ^ ((2 : ℝ) ^ L)) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
          ring
        rw [hpow]; linarith
      exact le_trans h2 (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    calc
      Real.log ((q : ℝ) * (l : ℝ) + 2)
          ≤ Real.log ((2 : ℝ) ^ (2 * (2 : ℝ) ^ L)) :=
            Real.log_le_log (by positivity : (0 : ℝ) < (q : ℝ) * (l : ℝ) + 2) hprod_le
      _ = 2 * (2 : ℝ) ^ L * Real.log 2 := Real.log_rpow (by norm_num : (0 : ℝ) < 2) _
      _ ≤ 2 * (2 : ℝ) ^ L := by nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) L]
  have hsun_cond :
      (C_rao * (q : ℝ) * Real.log ((q : ℝ) * (l : ℝ) + 2)) ^ l <
        ((M : ℝ) / (2 * (l : ℝ))) ^ l / (Nat.choose n' (h * l) : ℝ) := by
    have hchoose_pos : (0 : ℝ) < (Nat.choose n' (h * l) : ℝ) := by
      have hhl_le_n' : h * l ≤ n' := by
        have hdouble_H : h * M ≤ n' * Δ_H := by
          have h1 : h * M = ∑ x ∈ X', (H_simp.filter (fun e => x ∈ e)).card := by
            have hsum_e : ∑ e ∈ H_simp, e.card = h * M := by
              calc ∑ e ∈ H_simp, e.card = ∑ _e ∈ H_simp, h :=
                    Finset.sum_congr rfl fun e he => (hHsimp_prop e he).2
                _ = h * M := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            rw [← hsum_e]
            have h2 : ∀ e ∈ H_simp, e.card = ∑ x ∈ X', if x ∈ e then 1 else 0 := by
              intro e he
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
              congr 1
              ext x
              simp only [Finset.mem_filter]
              exact ⟨fun hxe => ⟨(hHsimp_prop e he).1 hxe, hxe⟩, fun h => h.2⟩
            rw [Finset.sum_congr rfl h2, Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
          rw [h1]
          calc ∑ x ∈ X', (H_simp.filter (fun e => x ∈ e)).card
              ≤ ∑ _x ∈ X', Δ_H := Finset.sum_le_sum fun x _ => hHsimp_deg x
            _ = n' * Δ_H := by rw [Finset.sum_const, smul_eq_mul]
        have hl_mul : l * (2 * h * Δ_H) ≤ M := Nat.div_mul_le_self M _
        have hstep : 2 * (h * l) * Δ_H ≤ n' * Δ_H := by
          calc 2 * (h * l) * Δ_H = l * (2 * h * Δ_H) := by ring
            _ ≤ M := hl_mul
            _ ≤ h * M := Nat.le_mul_of_pos_left M (by omega)
            _ ≤ n' * Δ_H := hdouble_H
        have hstep2 : 2 * (h * l) ≤ n' := Nat.le_of_mul_le_mul_right hstep hΔH_pos
        omega
      exact_mod_cast Nat.choose_pos hhl_le_n'
    exact sunflower_ratio_bound hh4 hCrao (le_trans (by positivity) hz_ge) hn'_pos hl1 hΔH_posR
      hchoose_pos hΔH_le hMn'_ge hl_ge_quarter hlog_ql hsun_base
  -- 6. Apply Rao sunflower extraction to get a `q`-regular `h`-uniform subhypergraph.
  rcases extract_q_regular_hypergraph (fun w p hw hp F hFu hFc => hrao w p hw hp F hFu hFc)
      (by omega : 1 ≤ h) hq2 hHsimp_ne
      (fun e he => (hHsimp_prop e he).1) (fun e he => (hHsimp_prop e he).2)
      hHsimp_deg hl1 hsun_cond with
    ⟨W_rem, E_reg, hW_sub_X', hW_card, hEreg_sub, hEinW, hqreg, hdouble⟩
  have hdisj_WY' : Disjoint W_rem Y' := Disjoint.mono_left hW_sub_X' hdisj_X'Y'
  -- 7. Apply bounded block formation (`extract_bounded_block_subgraph_from_q_regular`).
  let g₀ : ℕ := Nat.ceil (M_g * Real.log (Real.log (n : ℝ)))
  have hg₀_margin : (g₀ : ℝ) * Real.log (h : ℝ) + Real.log 16 ≤ Real.log (q : ℝ) / 4 := by
    have hg₀_le : (g₀ : ℝ) ≤ M_g * L + 1 := by
      have hlog_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := by
        have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hlog16 : 1 ≤ Real.log (16 : ℝ) := by
          have : Real.exp 1 ≤ (16 : ℝ) := by linarith [Real.exp_one_lt_d9]
          have := Real.log_le_log (Real.exp_pos 1) this
          rwa [Real.log_exp] at this
        exact Real.log_nonneg (le_trans hlog16 (Real.log_le_log (by norm_num) h16))
      have h1 : (g₀ : ℝ) < M_g * Real.log (Real.log (n : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hMg.le hlog_nn)
      have h2 : M_g * Real.log (Real.log (n : ℝ)) ≤ M_g * L :=
        mul_le_mul_of_nonneg_left hlog_log_n_le_L hMg.le
      linarith
    have hlogh_nn : 0 ≤ Real.log (h : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ h by omega))
    have hmul := mul_le_mul_of_nonneg_right hg₀_le hlogh_nn
    linarith
  rcases extract_bounded_block_subgraph_from_q_regular H₁ hH₁_k44 W_rem Y' hdisj_WY' E_reg h q g₀
      hh4 hW_card hEinW hqreg hdouble labelOf
      (fun e he => ⟨(hlabel_spec e (hEreg_sub he)).1, (hlabel_spec e (hEreg_sub he)).2.2⟩)
      (hlabel_inj.mono hEreg_sub) hhq hmargin_good hg₀_margin with
    ⟨V_inc, G_inc, instGinc, L_inc, R_inc, instLinc, instRinc, bp,
      hVinc_ne, hGinc_le, hcond_inc, hGinc_avg, hGinc_max⟩
  have hVinc_nonempty : Nonempty V_inc := hVinc_ne.to_subtype
  -- 8. Apply `hE4` at `lam = 9` with `d = 2 * h / 3` and `j = Dstar`.
  have hGinc_max9 : ∀ v : V_inc, (G_inc.degree v : ℝ) ≤ 9 * (2 * (h : ℝ) / 3) := by
    intro v
    have h := hGinc_max v
    linarith
  rcases hE4_9 G_inc L_inc R_inc (2 * (h : ℝ) / 3) Dstar bp.bipartite hd₀_9
      hGinc_avg hGinc_max9 hDstar_pos hDstar_le with
    ⟨S_fin, H_fin, instHfin, _, _, _, _, hSfin_ne, hHfin_le, _, hHfin_reg⟩
  have hSfin_nonempty : Nonempty S_fin := hSfin_ne.to_subtype
  -- Restrict `bp` to `H_fin` via `bp.induce S_fin` and `.ofSubgraph`.
  have hHfin_le_ind : H_fin ≤ G_inc.induce (S_fin : Set V_inc) := fun u v huv => hHfin_le u v huv
  let bp_fin : BlockPartition H_fin (Spec.induceLeft L_inc S_fin) (Spec.induceRight R_inc S_fin) 3 :=
    (bp.induce (S_fin : Set V_inc)).ofSubgraph hHfin_le_ind
  have hcond_fin : bp_fin.SatisfiesCycleCond g₀ :=
    (hcond_inc.induce (S_fin : Set V_inc)).ofSubgraph hHfin_le_ind
  have hSfin_card : (Fintype.card S_fin : ℝ) ≤ Real.exp (Real.log (n : ℝ)) := by
    rw [Real.exp_log (by exact_mod_cast (show 0 < n by omega))]
    have h1 : Fintype.card S_fin ≤ Fintype.card V_inc := by
      rw [Fintype.card_coe]; exact Finset.card_le_univ S_fin
    have h2 : Fintype.card V_inc ≤ Fintype.card W := by
      rw [Fintype.card_coe]; exact Finset.card_le_univ V_inc
    exact_mod_cast le_trans h1 (le_trans h2 hcardW)
  -- 9. Apply `h21` (`Spec.Prop_Prop21`) at `T = Real.log n` and lift the two cycles back to `H₁`.
  have hcyc_fin : HasTwoEdgeDisjointCycles H_fin :=
    h21_body (Real.log (n : ℝ)) hlog_n_ge_T₀ H_fin
      (Spec.induceLeft L_inc S_fin) (Spec.induceRight R_inc S_fin)
      bp_fin hSfin_card hHfin_reg hcond_fin
  exact not_hasTwoEdgeDisjointCycles_of_map (fun v : S_fin => v.1.1)
    (Subtype.val_injective.comp Subtype.val_injective)
    (fun u v huv => hGinc_le u.1 v.1 (hHfin_le u v huv)) hH₁_no hcyc_fin

/-! ## Section 4: Top-Level Theorem (`erdos_p585_of_components`) -/

set_option maxHeartbeats 1200000 in
/-- Section 3 full reduction (Wang-Yu `2612.05410v1`, pp. 3-4):
combining auxiliary regularization (`E3`), polynomial-strength regular subgraph extraction (`E4`),
and Proposition 2.1 (`Prop_Prop21`) yields the exact frozen Erdos Problem 585 theorem. -/
theorem erdos_p585_of_components
    (hE3 : Spec.Prop_E3)
    (hE4 : Spec.Prop_E4)
    (h21 : Spec.Prop_Prop21) :
    ErdosP585Statement := by
  classical
  -- Unpack `E3`, `E4`, `Prop21`, and `rao_sunflower`.
  rcases hE3 with ⟨C_in, c_out, lam_out, R₀, hCin, hcout, hlam_out, hR₀_2, hE3_body⟩
  rcases hE4 with ⟨θ, hθ0, hθ1, hE4_body⟩
  have hE4_θ : PropE4At θ := hE4_body
  rcases hE4_body lam_out hlam_out with ⟨c_out4, d₀_out4, hc_out4, hd₀_out4, hE4_out⟩
  rcases hE4_body 9 (by norm_num) with ⟨c₉, d₀_9, hc₉, hd₀_9, hE4_9⟩
  rcases h21 with ⟨Dstar, hDstar64, M_g, T₀, hMg, hT₀, h21_body⟩
  rcases rao_sunflower with ⟨C_rao, hCrao, hrao⟩
  -- Fix the absolute constant `h ≥ 4` so `hE4` at `lam = 9` extracts `Dstar` from `avgDeg ≥ 2h/3`.
  let h : ℕ := max 4 (max (Nat.ceil (2 * d₀_9)) (Nat.ceil (2 * ((Dstar : ℝ) / c₉) ^ (1 / θ))))
  have hh4 : 4 ≤ h := le_max_left _ _
  have hd₀_9_le : d₀_9 ≤ 2 * (h : ℝ) / 3 := by
    have h1 : 2 * d₀_9 ≤ (h : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _))
    linarith
  have hDstar_le : (Dstar : ℝ) ≤ c₉ * (2 * (h : ℝ) / 3) ^ θ := by
    have h1 : 2 * ((Dstar : ℝ) / c₉) ^ (1 / θ) ≤ (h : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : ((Dstar : ℝ) / c₉) ^ (1 / θ) ≤ 2 * (h : ℝ) / 3 := by
      have hnn : 0 ≤ ((Dstar : ℝ) / c₉) ^ (1 / θ) := by positivity
      linarith
    have h3 := Real.rpow_le_rpow (by positivity) h2 hθ0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hθ0), Real.rpow_one] at h3
    exact (div_le_iff₀ hc₉).mp h3 |> fun h' => by linarith
  -- Obtain the three `L`-thresholds: moderate-regular elimination, low-degree branch, high-degree branch.
  have hE3_pack : Spec.Prop_E3 :=
    ⟨C_in, c_out, lam_out, R₀, hCin, hcout, hlam_out, hR₀_2, hE3_body⟩
  have h21_pack : Spec.Prop_Prop21 :=
    ⟨Dstar, hDstar64, M_g, T₀, hMg, hT₀, h21_body⟩
  rcases rule_out_bipartite_regular hE3_pack hθ0 hθ1 hE4_θ h21_pack with ⟨L_rule, hL_rule16, hRule⟩
  rcases exists_L_for_low_deg_branch hCin hcout hc_out4 hd₀_out4 hR₀_2 hθ0 hθ1 hh4 with
    ⟨L_lo, hL_lo16, hLoProps⟩
  rcases exists_L_for_high_deg_branch hh4 hCrao hMg with ⟨L_hi, hL_hi32, hHiProps⟩
  let L₀ : ℝ := max 32 (max T₀ (max L_rule (max L_lo L_hi)))
  let N₁ : ℕ := max 16 (Nat.ceil ((2 : ℝ) ^ ((2 : ℝ) ^ L₀)))
  let C₁ : ℝ := 500 * (h : ℝ) ^ 2
  -- Reduce to the base-2 `logb 2 (logb 2 n)` threshold via `K44.log_log_reduction_of_le`.
  apply log_log_reduction_of_le
  refine ⟨C₁, by positivity, N₁, ?_⟩
  intro n hn G hcard_edges
  by_contra hno
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : 0 < n := by omega
  let L : ℝ := Real.logb 2 (Real.logb 2 (n : ℝ))
  have hL_ge : L₀ ≤ L := by
    have h1 : (2 : ℝ) ^ ((2 : ℝ) ^ L₀) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
    have h2 : (2 : ℝ) ^ L₀ ≤ Real.logb 2 (n : ℝ) := by
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
      rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num)] at this
    have h3 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2
    rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num)] at h3
  have hL16 : 16 ≤ L := le_trans (by linarith [le_max_left 32 (max T₀ (max L_rule (max L_lo L_hi)))]) hL_ge
  have hL_T₀ : T₀ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
  have hL_rule : L_rule ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL_ge
  have hL_lo : L_lo ≤ L :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL_ge
  have hL_hi : L_hi ≤ L :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>
      fun h' => le_trans h' hL_ge
  rcases log_n_bounds_of_logb2 hn16 (max_le hL16 hL_T₀) with ⟨hlog_n_ge_T₀, hlog_log_n_le_L⟩
  -- 1. Opening density step: max-cut + min-degree core pruning (`s = ⌈100 h^2 L⌉`).
  let s : ℕ := Nat.ceil (100 * (h : ℝ) ^ 2 * L)
  have hs_ge : 100 * (h : ℝ) ^ 2 * L ≤ (s : ℝ) := Nat.le_ceil _
  have hs_pos : 1 ≤ s := by
    have : (1 : ℝ) ≤ (s : ℝ) := by
      have hhR : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh4
      nlinarith
    exact_mod_cast this
  have hedges_4ns : 4 * Fintype.card (Fin n) * s ≤ G.edgeFinset.card := by
    have hs_lt : (s : ℝ) < 100 * (h : ℝ) ^ 2 * L + 1 := Nat.ceil_lt_add_one (by positivity)
    have h4s_le : 4 * (s : ℝ) ≤ C₁ * L := by
      dsimp only [C₁]
      have hhR : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh4
      nlinarith
    have hncard : (G.edgeSet.ncard : ℝ) = (G.edgeFinset.card : ℝ) := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have hreal : (4 * (n : ℝ) * (s : ℝ)) ≤ (G.edgeFinset.card : ℝ) := by
      rw [← hncard]
      calc 4 * (n : ℝ) * (s : ℝ) = (n : ℝ) * (4 * (s : ℝ)) := by ring
        _ ≤ (n : ℝ) * (C₁ * L) := mul_le_mul_of_nonneg_left h4s_le (Nat.cast_nonneg _)
        _ = C₁ * (n : ℝ) * L := by ring
        _ ≤ (G.edgeSet.ncard : ℝ) := hcard_edges
    have hcard_fin : Fintype.card (Fin n) = n := Fintype.card_fin n
    rw [hcard_fin]
    exact_mod_cast hreal
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  rcases exists_bipartite_min_degree_core_of_edges G hs_pos hedges_4ns with
    ⟨S_core, H₀, instH₀, L₀p, R₀p, hScore_ne, hH₀_le, hH₀_bip, _, hH₀_min⟩
  have hScore_nonempty : Nonempty S_core := hScore_ne.to_subtype
  have hScore_card : Fintype.card S_core ≤ n := by
    rw [Fintype.card_coe]
    exact le_trans (Finset.card_le_univ S_core) (by simp)
  -- Orient bipartition `(LX, LY)` so `|LX| ≤ |LY|`.
  have hbal : ∃ (LX LY : Set S_core), BipartiteParts H₀ LX LY ∧
      (Finset.univ.filter (· ∈ LX)).card ≤ (Finset.univ.filter (· ∈ LY)).card := by
    by_cases hcmp : (Finset.univ.filter (· ∈ L₀p)).card ≤ (Finset.univ.filter (· ∈ R₀p)).card
    · exact ⟨L₀p, R₀p, hH₀_bip, hcmp⟩
    · exact ⟨R₀p, L₀p, hH₀_bip.symm, le_of_not_ge hcmp⟩
  rcases hbal with ⟨LX, LY, hH₀_bip_bal, hXY_card⟩
  -- 2. Prune edges at `LY` so every `y ∈ LY` has exact degree `s`.
  rcases exists_right_regular_bipartite_subgraph H₀ hH₀_bip_bal hH₀_min with
    ⟨H₁, instH₁, hH₁_le, hH₁_bip, hY_deg⟩
  have hH₁_no : ¬ HasTwoEdgeDisjointCycles H₁ :=
    not_hasTwoEdgeDisjointCycles_of_map Subtype.val Subtype.val_injective
      (fun u v huv => hH₀_le (hH₁_le huv)) hno
  let X : Finset S_core := Finset.univ.filter (· ∈ LX)
  let Y : Finset S_core := Finset.univ.filter (· ∈ LY)
  have hXY_sum_card : X.card + Y.card = Fintype.card S_core := by
    have hdisj : Disjoint X Y := by
      rw [Finset.disjoint_left]
      intro v hvX hvY
      exact hH₁_bip.not_mem_right_of_mem_left (Finset.mem_filter.mp hvX).2 (Finset.mem_filter.mp hvY).2
    have hunion : X ∪ Y = Finset.univ := by
      ext v
      simp only [X, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hH₁_bip.mem_left_or_right v
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hXY_le : X.card ≤ Y.card := hXY_card
  have hY_ne : Y.Nonempty := by
    have hpos : 0 < Fintype.card S_core := Fintype.card_pos
    exact Finset.card_pos.mp (by omega)
  -- 3. Split `X` into low-degree (`≤ 2^{L^6}`) and high-degree (`> 2^{L^6}`) vertices.
  let X_lo : Finset S_core := X.filter (fun x => (H₁.degree x : ℝ) ≤ (2 : ℝ) ^ (L ^ 6))
  let X_hi : Finset S_core := X.filter (fun x => (2 : ℝ) ^ (L ^ 6) < (H₁.degree x : ℝ))
  have hsum_split : (∑ x ∈ X_lo, (H₁.degree x : ℝ)) + (∑ x ∈ X_hi, (H₁.degree x : ℝ)) =
      (s : ℝ) * (Y.card : ℝ) := by
    have hsumX : ∑ x ∈ X, H₁.degree x = s * Y.card := by
      have h1 : H₁.edgeFinset.card = ∑ x ∈ X, H₁.degree x := by
        convert bipartite_card_edges_eq_sum_left hH₁_bip
      have h2 : H₁.edgeFinset.card = ∑ y ∈ Y, H₁.degree y := by
        convert bipartite_card_edges_eq_sum_left hH₁_bip.symm
      have hYsum : ∑ y ∈ Y, H₁.degree y = s * Y.card := by
        calc ∑ y ∈ Y, H₁.degree y = ∑ _y ∈ Y, s :=
              Finset.sum_congr rfl fun y hy => hY_deg y (Finset.mem_filter.mp hy).2
          _ = s * Y.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [← h1, h2, hYsum]
    have hpart : (∑ x ∈ X_lo, H₁.degree x) + (∑ x ∈ X_hi, H₁.degree x) = ∑ x ∈ X, H₁.degree x := by
      have hhi_eq : X_hi = X.filter (fun x => ¬ (H₁.degree x : ℝ) ≤ (2 : ℝ) ^ (L ^ 6)) := by
        ext x; simp [X_hi, not_le]
      rw [hhi_eq]
      exact Finset.sum_filter_add_sum_filter_not X _ (fun x => H₁.degree x)
    rw [hsumX] at hpart
    exact_mod_cast hpart
  by_cases hbranch : (s : ℝ) * (Y.card : ℝ) / 2 ≤ ∑ x ∈ X_lo, (H₁.degree x : ℝ)
  · -- Case A: Low-degree branch (`H_lo` has `Δ ≤ 2^{L^6}` and `avgDeg ≥ s / 2`).
    rcases hLoProps L hL_lo with
      ⟨hs_le_pow, h4_le_pow, hR₀_le, hE3_dens, hd₀_le, hr₀_pos, hr₀_le⟩
    let H_lo : SimpleGraph S_core :=
      { Adj := fun u v => H₁.Adj u v ∧ (u ∈ X_lo ∨ v ∈ X_lo)
        symm := ⟨fun _ _ ⟨hadj, hor⟩ => ⟨hadj.symm, hor.symm⟩⟩
        loopless := ⟨fun u ⟨h, _⟩ => H₁.loopless.irrefl u h⟩ }
    have hHlo_le : H_lo ≤ H₁ := fun _ _ h => h.1
    have hHlo_bip : BipartiteParts H_lo LX LY := hH₁_bip.mono hHlo_le
    have hHlo_no : ¬ HasTwoEdgeDisjointCycles H_lo :=
      not_hasTwoEdgeDisjointCycles_of_map id Function.injective_id hHlo_le hH₁_no
    have hHlo_k44 : Spec.IsK44Free H_lo := spec_isK44Free_of_not_hasTwoEdgeDisjointCycles hHlo_no
    have hHlo_deg_Xlo : ∀ x ∈ X_lo, H_lo.degree x = H₁.degree x := by
      intro x hx
      rw [← H_lo.card_neighborFinset_eq_degree, ← H₁.card_neighborFinset_eq_degree]
      congr 1; ext v
      simp only [SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.1, fun h => ⟨h, Or.inl hx⟩⟩
    have hHlo_deg_notXlo : ∀ x ∈ X, x ∉ X_lo → H_lo.degree x = 0 := by
      intro x hx hnx
      rw [← H_lo.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rcases (H_lo.mem_neighborFinset x v).mp hv with ⟨hadj, hxlo | hvlo⟩
      · exact hnx hxlo
      · exact hH₁_bip.not_mem_left_of_mem_right
          (hH₁_bip.adj_mem_right_of_mem_left hadj (Finset.mem_filter.mp hx).2)
          (Finset.mem_filter.mp (Finset.filter_subset _ _ hvlo)).2
    have hHlo_max : ∀ v : S_core, (H_lo.degree v : ℝ) ≤ (2 : ℝ) ^ (L ^ 6) := by
      intro v
      rcases hH₁_bip.mem_left_or_right v with hvL | hvR
      · have hvX : v ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvL⟩
        by_cases hvlo : v ∈ X_lo
        · rw [hHlo_deg_Xlo v hvlo]
          exact (Finset.mem_filter.mp hvlo).2
        · rw [hHlo_deg_notXlo v hvX hvlo, Nat.cast_zero]
          positivity
      · have hle : H_lo.degree v ≤ H₁.degree v := by
          rw [← H_lo.card_neighborFinset_eq_degree, ← H₁.card_neighborFinset_eq_degree]
          exact Finset.card_le_card fun w hw =>
            (H₁.mem_neighborFinset v w).mpr (hHlo_le ((H_lo.mem_neighborFinset v w).mp hw))
        rw [hY_deg v hvR] at hle
        have hleR : (H_lo.degree v : ℝ) ≤ (s : ℝ) := by exact_mod_cast hle
        exact le_trans hleR hs_le_pow
    have hHlo_edges : (s : ℝ) / 2 * (Fintype.card S_core : ℝ) ≤ 2 * (H_lo.edgeFinset.card : ℝ) := by
      have hcard_eq : (H_lo.edgeFinset.card : ℝ) = ∑ x ∈ X_lo, (H₁.degree x : ℝ) := by
        have h1 : H_lo.edgeFinset.card = ∑ x ∈ X, H_lo.degree x := by
          convert bipartite_card_edges_eq_sum_left hHlo_bip
        have h2 : ∑ x ∈ X, H_lo.degree x = ∑ x ∈ X_lo, H₁.degree x := by
          have hsdiff := Finset.sum_sdiff (f := fun x => H_lo.degree x)
            (show X_lo ⊆ X from Finset.filter_subset _ _)
          have hzero : ∑ x ∈ X \ X_lo, H_lo.degree x = 0 :=
            Finset.sum_eq_zero fun x hx =>
              hHlo_deg_notXlo x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2
          rw [← hsdiff, hzero, zero_add]
          exact Finset.sum_congr rfl fun x hx => hHlo_deg_Xlo x hx
        have h1' : H_lo.edgeFinset.card = ∑ x ∈ X_lo, H₁.degree x := by
          rw [h1]; exact h2
        exact_mod_cast h1'
      have hcard_le_2Y : (Fintype.card S_core : ℝ) ≤ 2 * (Y.card : ℝ) := by
        have : Fintype.card S_core ≤ 2 * Y.card := by omega
        exact_mod_cast this
      rw [hcard_eq]
      nlinarith
    have hE3_hyp : C_in * (L ^ ((2 : ℝ) / 5)) ^ 2 * Real.log (Real.log ((2 : ℝ) ^ (L ^ 6)) + 2) *
        (Fintype.card S_core : ℝ) ≤ 2 * (H_lo.edgeFinset.card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hE3_dens (Nat.cast_nonneg _)) hHlo_edges
    rcases hE3_body (L ^ ((2 : ℝ) / 5)) ((2 : ℝ) ^ (L ^ 6)) hR₀_le h4_le_pow
        H_lo hHlo_k44 hHlo_max hE3_hyp with
      ⟨S_e3, H_e3, instHe3, Ls_e3, Rs_e3, instLse3, instRse3, hSe3_ne, hHe3_le, hHe3_bip, hHe3_avg, hHe3_max⟩
    have hSe3_nonempty : Nonempty S_e3 := hSe3_ne.to_subtype
    let dH : ℝ := (2 * (H_e3.edgeFinset.card : ℝ)) / (S_e3.card : ℝ)
    have hSe3_pos : (0 : ℝ) < (S_e3.card : ℝ) := by exact_mod_cast hSe3_ne.card_pos
    have hdH_mul : dH * (Fintype.card S_e3 : ℝ) ≤ 2 * (H_e3.edgeFinset.card : ℝ) := by
      rw [Fintype.card_coe]
      dsimp only [dH]
      rw [div_mul_cancel₀ _ (ne_of_gt hSe3_pos)]
    have hdH_ge : d₀_out4 ≤ dH := le_trans hd₀_le hHe3_avg
    have hcoutR_nn : 0 ≤ c_out * L ^ ((2 : ℝ) / 5) / Real.log (L ^ ((2 : ℝ) / 5)) := by linarith
    have hr₀_le_dH : ((Nat.floor (L ^ (θ / 6)) : ℕ) : ℝ) ≤ c_out4 * dH ^ θ :=
      le_trans hr₀_le (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hcoutR_nn hHe3_avg hθ0.le) hc_out4.le)
    rcases hE4_out H_e3 Ls_e3 Rs_e3 dH (Nat.floor (L ^ (θ / 6)))
        hHe3_bip hdH_ge hdH_mul hHe3_max hr₀_pos hr₀_le_dH with
      ⟨S_reg, H_reg, instHreg, Ls_reg, Rs_reg, instLsreg, instRsreg, hSreg_ne, hHreg_le, hHreg_bip, hHreg_reg⟩
    have hSreg_nonempty : Nonempty S_reg := hSreg_ne.to_subtype
    have hSreg_card : Fintype.card S_reg ≤ n := by
      have h1 : Fintype.card S_reg ≤ Fintype.card S_e3 := by
        rw [Fintype.card_coe]; exact Finset.card_le_univ S_reg
      have h2 : Fintype.card S_e3 ≤ Fintype.card S_core := by
        rw [Fintype.card_coe]; exact Finset.card_le_univ S_e3
      omega
    have hcyc_reg : HasTwoEdgeDisjointCycles H_reg :=
      hRule n hn16 hL_rule H_reg Ls_reg Rs_reg hSreg_card hHreg_bip hHreg_reg
    exact not_hasTwoEdgeDisjointCycles_of_map (fun v : S_reg => v.1.1)
      (Subtype.val_injective.comp Subtype.val_injective)
      (fun u v huv => hHe3_le u.1 v.1 (hHreg_le u v huv)) hHlo_no hcyc_reg
  · -- Case B: High-degree branch (`∑_{x ∈ X_hi} deg(x) ≥ s * |Y| / 2`).
    have hhi_sum : (s : ℝ) * (Y.card : ℝ) / 2 ≤ ∑ x ∈ X_hi, (H₁.degree x : ℝ) := by linarith
    exact high_degree_branch_contradiction hn16 hh4 hθ0 hCrao hc₉ hd₀_9_le
      (by omega : 1 ≤ Dstar) hDstar_le hMg (fun w p hw hp F hFu hFc => hrao w p hw hp F hFu hFc)
      hE4_9 h21_body H₁ hScore_card hH₁_bip hH₁_no
      hY_deg hY_ne hs_ge hs_pos hlog_n_ge_T₀ hlog_log_n_le_L hhi_sum (hHiProps L hL_hi)

end Conjectures.Erdos.P585
