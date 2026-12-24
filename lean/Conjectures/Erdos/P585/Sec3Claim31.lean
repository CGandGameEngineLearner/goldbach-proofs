import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.BernsteinChernoff
import Conjectures.Erdos.P585.CyclesSwitches
import Conjectures.Erdos.P585.Sec3BlockAux
import Conjectures.Erdos.P585.RegularSubgraphs

/-!
# Section 3 Girth Extraction: Claim 3.1 and Zero-Degeneracy High-Girth Regular Subgraphs

This module provides:
1. Shared analytic, `K_{4,4}`-freeness, and Bernoulli conditional Chernoff helpers.
2. Oriented degeneracy and short-cycle counting via valid walk sequences.
3. `trivial_high_girth_regular`: zero-degeneracy girth extraction from `r`-regular bipartite
   graphs whenever `16 * K ^ (u + 1) ≤ r`.
4. `claim31_high_girth_regular`: Claim 3.1 (Wang-Yu p. 3) extracting a `D*`-regular bipartite
   subgraph of girth `> u` from any `r`-regular bipartite graph whose radius-`u` balls are
   `r^{1/8}`-degenerate.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators
open SimpleGraph

/-! ## Section 1: Elementary Real, Combinatorial, and Graph Helpers -/

/-- Universal `log` vs `rpow` bound: for all `ε > 0` and `y > 0`, `log y ≤ y ^ ε / ε`. -/
lemma s3_log_le_rpow_div {ε y : ℝ} (hε : 0 < ε) (hy : 0 < y) :
    Real.log y ≤ y ^ ε / ε := by
  have h1 : Real.log (y ^ ε) ≤ y ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy ε)
  rw [Real.log_rpow hy ε] at h1
  rw [le_div_iff₀ hε]
  linarith

/-- For all `a ≥ 2` and `u : ℕ`, `∑ j ∈ Icc 3 u, a ^ j ≤ a ^ (u + 1)`. -/
lemma geom_sum_icc_three_le {a : ℝ} (ha : 2 ≤ a) (u : ℕ) :
    ∑ j ∈ Finset.Icc 3 u, a ^ j ≤ a ^ (u + 1) := by
  induction u with
  | zero =>
    simp only [show Finset.Icc 3 0 = ∅ by decide, Finset.sum_empty]
    positivity
  | succ u ih =>
    by_cases hu : u < 2
    · have hemp : Finset.Icc 3 (u + 1) = ∅ := by
        ext x
        simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.sum_empty]
      positivity
    · have hins : Finset.Icc 3 (u + 1) = insert (u + 1) (Finset.Icc 3 u) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : u + 1 ∉ Finset.Icc 3 u := by
        simp only [Finset.mem_Icc]
        omega
      rw [hins, Finset.sum_insert hnot]
      have hpow_nn : 0 ≤ a ^ (u + 1) := pow_nonneg (by linarith) _
      calc
        a ^ (u + 1) + ∑ j ∈ Finset.Icc 3 u, a ^ j
            ≤ a ^ (u + 1) + a ^ (u + 1) := by linarith
        _ = 2 * a ^ (u + 1) := by ring
        _ ≤ a * a ^ (u + 1) := mul_le_mul_of_nonneg_right ha hpow_nn
        _ = a ^ (u + 2) := (pow_succ' a (u + 1)).symm

/-- For all `u : ℕ`, `∑ j ∈ Icc 3 u, (1 / 4) ^ j ≤ 1 / 16`. -/
lemma geom_sum_quarter_icc_three_le (u : ℕ) :
    ∑ j ∈ Finset.Icc 3 u, ((1 : ℝ) / 4) ^ j ≤ (1 : ℝ) / 16 := by
  have haux : ∀ m : ℕ, 3 ≤ m →
      (∑ j ∈ Finset.Icc 3 m, ((1 : ℝ) / 4) ^ j) + ((1 : ℝ) / 4) ^ m ≤ (1 : ℝ) / 16 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have h3 : Finset.Icc 3 3 = {3} := by decide
      rw [h3, Finset.sum_singleton]
      norm_num
    | succ m hm ih =>
      have hins : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : m + 1 ∉ Finset.Icc 3 m := by
        simp only [Finset.mem_Icc]
        omega
      rw [hins, Finset.sum_insert hnot]
      have hpow_nn : 0 ≤ ((1 : ℝ) / 4) ^ m := by positivity
      have hstep : 2 * ((1 : ℝ) / 4) ^ (m + 1) ≤ ((1 : ℝ) / 4) ^ m := by
        rw [pow_succ]
        nlinarith
      linarith
  by_cases hu : 3 ≤ u
  · have h := haux u hu
    have hnn : 0 ≤ ((1 : ℝ) / 4) ^ u := by positivity
    linarith
  · have hemp : Finset.Icc 3 u = ∅ := by
      ext x
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.sum_empty]
    norm_num

/-- Elementary binomial upper bound `C(n, k) ≤ (e * n / k) ^ k` for `1 ≤ k`. -/
lemma choose_le_exp_div_pow {n k : ℕ} (hk : 1 ≤ k) :
    (Nat.choose n k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h1 : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) ≤ (n : ℝ) ^ k := by
    have hnat : Nat.choose n k * Nat.factorial k ≤ n ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    exact_mod_cast hnat
  have h2 : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have hsingle : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ => (k : ℝ) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact le_trans hsingle hsum
  have h3 : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [h3] at h2
  have h4 : (k : ℝ) ^ k ≤ (Real.exp 1) ^ k * (Nat.factorial k : ℝ) :=
    (div_le_iff₀ hfac_pos).mp h2
  have h5 : (Nat.choose n k : ℝ) * (k : ℝ) ^ k ≤ (Real.exp 1 * (n : ℝ)) ^ k := by
    rw [mul_pow]
    calc
      (Nat.choose n k : ℝ) * (k : ℝ) ^ k
          ≤ (Nat.choose n k : ℝ) * ((Real.exp 1) ^ k * (Nat.factorial k : ℝ)) :=
            mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
      _ = (Real.exp 1) ^ k * ((Nat.choose n k : ℝ) * (Nat.factorial k : ℝ)) := by ring
      _ ≤ (Real.exp 1) ^ k * (n : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg (Real.exp_pos 1).le k)
  rw [div_pow, le_div_iff₀ (pow_pos hk_pos k)]
  exact h5

/-- For all `h ≥ 1`, `h * exp (-3 * h) ≤ 1 / 8`. -/
lemma nat_mul_exp_neg_three_le {h : ℕ} (hh : 1 ≤ h) :
    (h : ℝ) * Real.exp (-(3 * (h : ℝ))) ≤ (1 : ℝ) / 8 := by
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hexp_ge : 1 + (h : ℝ) ≤ Real.exp (h : ℝ) := by linarith [Real.add_one_le_exp (h : ℝ)]
  have hcube : (1 + (h : ℝ)) ^ 3 ≤ Real.exp (3 * (h : ℝ)) := by
    calc
      (1 + (h : ℝ)) ^ 3 ≤ (Real.exp (h : ℝ)) ^ 3 := pow_le_pow_left₀ (by linarith) hexp_ge 3
      _ = Real.exp ((3 : ℕ) * (h : ℝ)) := (Real.exp_nat_mul (h : ℝ) 3).symm
      _ = Real.exp (3 * (h : ℝ)) := by norm_num
  have hpoly : 8 * (h : ℝ) ≤ (1 + (h : ℝ)) ^ 3 := by
    have hdiff : (1 + (h : ℝ)) ^ 3 - 8 * (h : ℝ) = ((h : ℝ) - 1) ^ 2 * ((h : ℝ) + 5) +
        4 * ((h : ℝ) - 1) := by ring
    nlinarith
  have hpos : 0 < Real.exp (3 * (h : ℝ)) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 8)]
  linarith

/-- For `x ≥ 2`, `x / 2 ≤ ⌊x⌋`. -/
lemma half_le_floor_of_two_le {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (Nat.floor x : ℝ) := by
  have hlt : x - 1 < (Nat.floor x : ℝ) := by linarith [Nat.lt_floor_add_one x]
  linarith

/-- Contrapositive of `K44` theorem: no two edge-disjoint cycles implies `Spec.IsK44Free`. -/
lemma spec_isK44Free_of_not_hasTwoEdgeDisjointCycles {V : Type} [DecidableEq V]
    {G : SimpleGraph V} (h : ¬ HasTwoEdgeDisjointCycles G) : Spec.IsK44Free G := by
  intro A B hdisj hA hB hadj
  have hK : HasK44 G := by
    let eA : Fin 4 ≃ A := (A.equivFinOfCardEq hA).symm
    let eB : Fin 4 ≃ B := (B.equivFinOfCardEq hB).symm
    refine ⟨fun i => (eA i).1, fun j => (eB j).1, ?_, ?_, ?_, ?_⟩
    · intro i₁ i₂ hEq
      exact eA.injective (Subtype.ext hEq)
    · intro j₁ j₂ hEq
      exact eB.injective (Subtype.ext hEq)
    · intro i j hEq
      dsimp only at hEq
      have hmemB : (eA i).1 ∈ B := by
        rw [hEq]
        exact (eB j).2
      exact Finset.disjoint_left.mp hdisj (eA i).2 hmemB
    · intro i j
      exact hadj (eA i).1 (eA i).2 (eB j).1 (eB j).2
  exact not_hasK44_of_not_hasTwoEdgeDisjointCycles h hK

/-- Pull back `¬ HasTwoEdgeDisjointCycles` along any injective adjacency-preserving map. -/
lemma not_hasTwoEdgeDisjointCycles_of_map {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : W → V) (hf : Function.Injective f) (hadj : ∀ u v : W, H.Adj u v → G.Adj (f u) (f v))
    (hG : ¬ HasTwoEdgeDisjointCycles G) : ¬ HasTwoEdgeDisjointCycles H :=
  fun hH => hG (hH.of_hom_injective ⟨f, fun {u v} h => hadj u v h⟩ hf)

/-- Pull back `Spec.girthGt` along any injective adjacency-preserving map. -/
lemma girthGt_of_map {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {u : ℕ}
    (f : W → V) (hf : Function.Injective f) (hadj : ∀ x y : W, H.Adj x y → G.Adj (f x) (f y))
    (hG : Spec.girthGt G u) : Spec.girthGt H u := by
  intro x p hp
  let φ : H →g G := ⟨f, fun {a b} h => hadj a b h⟩
  have hp' : (p.map φ).IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective hf).2 hp
  have hlen : (p.map φ).length = p.length := SimpleGraph.Walk.length_map φ p
  rw [← hlen]
  exact hG (f x) (p.map φ) hp'

/-- `Prop_Prop21` applied to a `Dstar`-regular bipartite graph with high girth (singleton blocks). -/
lemma hasTwoEdgeDisjointCycles_of_girthGt
    {Dstar : ℕ} {M_g T₀ : ℝ}
    (h21_body : ∀ (T : ℝ), T₀ ≤ T →
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
        (bp : BlockPartition G L R 3),
        (Fintype.card V : ℝ) ≤ Real.exp T →
        G.IsRegularOfDegree Dstar →
        bp.SatisfiesCycleCond (Nat.ceil (M_g * Real.log T)) →
        HasTwoEdgeDisjointCycles G)
    {T : ℝ} (hT : T₀ ≤ T)
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts G L R)
    (hcard : (Fintype.card V : ℝ) ≤ Real.exp T)
    (hreg : G.IsRegularOfDegree Dstar)
    (hgirth : Spec.girthGt G (Nat.ceil (M_g * Real.log T))) :
    HasTwoEdgeDisjointCycles G := by
  let bp1 : BlockPartition G L R 1 := BlockPartition.singletons hbip
  let bp3 : BlockPartition G L R 3 := Spec.widenBlockPartition bp1 (by omega)
  have hcond1 : bp1.SatisfiesCycleCond (Nat.ceil (M_g * Real.log T)) :=
    BlockPartition.SatisfiesCycleCond.of_no_short_cycle bp1 hgirth
  exact h21_body T hT G L R bp3 hcard hreg
    (Spec.widenBlockPartition_satisfiesCycleCond bp1 (by omega) hcond1)

/-- Canonical `Spec.Prop_E4` witness predicate parameterized by the fixed exponent `θ`. -/
def PropE4At (θ : ℝ) : Prop :=
  ∀ (lam : ℝ), 1 ≤ lam →
    ∃ (c d₀ : ℝ), 0 < c ∧ 1 ≤ d₀ ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)] (d : ℝ) (j : ℕ),
        BipartiteParts G L R →
        d₀ ≤ d →
        d * (Fintype.card V : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) →
        (∀ v : V, (G.degree v : ℝ) ≤ lam * d) →
        1 ≤ j →
        (j : ℝ) ≤ c * d ^ θ →
        ∃ (S : Finset V) (H : SimpleGraph S) (_ : DecidableRel H.Adj)
          (Ls Rs : Set S) (_ : DecidablePred (· ∈ Ls)) (_ : DecidablePred (· ∈ Rs)),
          S.Nonempty ∧
          (∀ u v : S, H.Adj u v → G.Adj u.1 v.1) ∧
          BipartiteParts H Ls Rs ∧
          H.IsRegularOfDegree j

/-! ## Section 2: Product Bernoulli Space and Conditional High-Degree Chernoff Bounds -/

section BernoulliChernoffBridge

/-- The product `Bernoulli(p)` probability space on `α → Bool`. -/
def bernoulliProbSpace {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinProbSpace (α → Bool) :=
  FinProbSpace.pi (fun _ : α => FinProbSpace.bernoulli p hp0 hp1)

lemma bernoulliProbSpace_expect_eq {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X : (α → Bool) → ℝ) :
    (bernoulliProbSpace p hp0 hp1).expect X = bernoulliExp p X := rfl

/-- Injective coordinate pullback preserves `MutuallyIndep` on `FinProbSpace.pi`. -/
theorem pi_mutuallyIndep_comp_injective {α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (Q : α → FinProbSpace Bool) (φ : ι → α) (hφ : Function.Injective φ)
    (g : ι → Bool → ℝ) :
    (FinProbSpace.pi Q).MutuallyIndep (fun i ω => g i (ω (φ i))) := by
  classical
  intro f
  let F : α → Bool → ℝ := fun a b =>
    if h : ∃ i : ι, φ i = a then f (Classical.choose h) (g (Classical.choose h) b) else 1
  have hF_img : ∀ (i : ι) (b : Bool), F (φ i) b = f i (g i b) := by
    intro i b
    have hex : ∃ j : ι, φ j = φ i := ⟨i, rfl⟩
    have hch : Classical.choose hex = i := hφ (Classical.choose_spec hex)
    simp only [F, hex, ↓reduceDIte, hch]
  have hprod_eq : ∀ ω : α → Bool,
      (∏ i : ι, f i (g i (ω (φ i)))) = ∏ a : α, F a (ω a) := by
    intro ω
    have hsplit : (∏ a : α, F a (ω a)) =
        (∏ a ∈ Finset.univ.image φ, F a (ω a)) *
        (∏ a ∈ Finset.univ \ Finset.univ.image φ, F a (ω a)) := by
      rw [← Finset.prod_union Finset.disjoint_sdiff]
      congr 1
      ext a
      simp
    have hrest : (∏ a ∈ Finset.univ \ Finset.univ.image φ, F a (ω a)) = 1 := by
      refine Finset.prod_eq_one fun a ha => ?_
      have hnot : ¬ ∃ i : ι, φ i = a := by
        rintro ⟨i, rfl⟩
        exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      simp [F, hnot]
    rw [hsplit, hrest, mul_one, Finset.prod_image (fun i _ j _ h => hφ h)]
    refine Finset.prod_congr rfl fun i _ => (hF_img i (ω (φ i))).symm
  simp_rw [hprod_eq]
  rw [FinProbSpace.pi_expect_prod Q F]
  have hsplit_exp : (∏ a : α, (Q a).expect (F a)) =
      (∏ a ∈ Finset.univ.image φ, (Q a).expect (F a)) *
      (∏ a ∈ Finset.univ \ Finset.univ.image φ, (Q a).expect (F a)) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff]
    congr 1
    ext a
    simp
  have hrest_exp : (∏ a ∈ Finset.univ \ Finset.univ.image φ, (Q a).expect (F a)) = 1 := by
    refine Finset.prod_eq_one fun a ha => ?_
    have hnot : ¬ ∃ i : ι, φ i = a := by
      rintro ⟨i, rfl⟩
      exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have hFa : F a = fun _ => 1 := by
      funext b
      simp [F, hnot]
    rw [hFa, FinProbSpace.expect_const]
  rw [hsplit_exp, hrest_exp, mul_one, Finset.prod_image (fun i _ j _ h => hφ h)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hFi : F (φ i) = fun b => f i (g i b) := by
    funext b
    exact hF_img i b
  rw [hFi, ← FinProbSpace.pi_expect_coord Q (φ i) (fun b => f i (g i b))]

/-- Conditional upper-tail Chernoff bound for a Bernoulli coordinate `e₀` together with
a sum over a disjoint coordinate finset `S` (`e₀ ∉ S`). -/
theorem bernoulliExp_cond_high_sum_le {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (e₀ : α) (S : Finset α) (he₀ : e₀ ∉ S) (Δ : ℕ)
    (hΔ : 2 * Real.exp 1 * ((S.card : ℝ) * p) ≤ (Δ : ℝ)) :
    bernoulliExp p (fun ω : α → Bool =>
      if ω e₀ = true ∧ Δ ≤ (S.filter (fun e => ω e = true)).card then (1 : ℝ) else 0) ≤
      p * Real.exp (-(Δ : ℝ) * Real.log 2) := by
  let Q : α → FinProbSpace Bool := fun _ => FinProbSpace.bernoulli p hp0 hp1
  let P : FinProbSpace (α → Bool) := FinProbSpace.pi Q
  let indBool : Bool → ℝ := fun b => if b = true then 1 else 0
  let X : {e : α // e ∈ S} → (α → Bool) → ℝ := fun e ω => indBool (ω e.1)
  have hsum_eq : ∀ ω : α → Bool,
      ((S.filter (fun e => ω e = true)).card : ℝ) = ∑ e : {e : α // e ∈ S}, X e ω := by
    intro ω
    rw [Finset.card_filter, Nat.cast_sum]
    simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact (Finset.sum_coe_sort S (fun e => if ω e = true then (1 : ℝ) else 0)).symm
  let g₁ : (α → Bool) → ℝ := fun ω => indBool (ω e₀)
  let g₂ : (α → Bool) → ℝ := fun ω =>
    if (Δ : ℝ) ≤ ∑ e : {e : α // e ∈ S}, X e ω then 1 else 0
  have hpt : ∀ ω : α → Bool,
      (if ω e₀ = true ∧ Δ ≤ (S.filter (fun e => ω e = true)).card then (1 : ℝ) else 0) =
        g₁ ω * g₂ ω := by
    intro ω
    simp only [g₁, g₂, indBool, ← hsum_eq ω]
    have hiff : Δ ≤ (S.filter (fun e => ω e = true)).card ↔
        (Δ : ℝ) ≤ ((S.filter (fun e => ω e = true)).card : ℝ) := by exact_mod_cast Iff.rfl
    by_cases h1 : ω e₀ = true <;> by_cases h2 : Δ ≤ (S.filter (fun e => ω e = true)).card
    · simp [h1, h2, hiff.mp h2]
    · simp [h1, h2, mt hiff.mpr h2]
    · simp [h1]
    · simp [h1]
  rw [← bernoulliProbSpace_expect_eq p hp0 hp1]
  simp_rw [hpt]
  have hdisj : Disjoint ({e₀} : Finset α) S := Finset.disjoint_singleton_left.mpr he₀
  have hfact := FinProbSpace.pi_expect_mul_of_disjoint_support Q hdisj
    (g₁ := g₁) (g₂ := g₂)
    (fun f₁ f₂ h => by simp [g₁, h e₀ (Finset.mem_singleton_self e₀)])
    (fun f₁ f₂ h => by
      have hseq : ∑ e : {e : α // e ∈ S}, X e f₁ = ∑ e : {e : α // e ∈ S}, X e f₂ :=
        Finset.sum_congr rfl fun e _ => by simp [X, h e.1 e.2]
      simp only [g₂, hseq])
  change P.expect (fun ω => g₁ ω * g₂ ω) ≤ _
  rw [show P.expect (fun ω => g₁ ω * g₂ ω) = P.expect g₁ * P.expect g₂ from hfact]
  have hg₁ : P.expect g₁ = p := by
    have hcoord := FinProbSpace.pi_expect_coord Q e₀ indBool
    simpa [P, Q, g₁, indBool] using hcoord.trans (by simpa [indBool] using FinProbSpace.bernoulli_expect_ind hp0 hp1)
  have hind : P.MutuallyIndep X :=
    pi_mutuallyIndep_comp_injective Q Subtype.val Subtype.val_injective (fun _ => indBool)
  have hexpX : ∑ e : {e : α // e ∈ S}, P.expect (X e) = (S.card : ℝ) * p := by
    have heach : ∀ e : {e : α // e ∈ S}, P.expect (X e) = p := fun e => by
      have hcoord := FinProbSpace.pi_expect_coord Q e.1 indBool
      simpa [P, Q, X, indBool] using hcoord.trans (by simpa [indBool] using FinProbSpace.bernoulli_expect_ind hp0 hp1)
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hcher : P.prob (Finset.univ.filter (fun ω => (Δ : ℝ) ≤ ∑ e : {e : α // e ∈ S}, X e ω)) ≤
      Real.exp (-(Δ : ℝ) * Real.log 2) :=
    chernoff_upper_large_exp P X
      (fun e ω => by dsimp only [X, indBool]; split_ifs <;> norm_num)
      (fun e ω => by dsimp only [X, indBool]; split_ifs <;> norm_num)
      hind (by rw [hexpX]; exact hΔ)
  have hg₂ : P.expect g₂ = P.prob (Finset.univ.filter (fun ω => (Δ : ℝ) ≤ ∑ e, X e ω)) := by
    rw [← P.expect_indicator]
    congr 1
    funext ω
    dsimp only [g₂]
    refine if_congr ?_ rfl rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hg₁, hg₂]
  exact mul_le_mul_of_nonneg_left hcher hp0

/-- Expectation upper bound on `highDegSampledEdges G Δ ω` for any bounded-degree graph `G`. -/
theorem bernoulliExp_highDegSampledEdges_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {r Δ : ℕ} (hr : ∀ v : V, G.degree v ≤ r)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hΔ : 2 * Real.exp 1 * ((r : ℝ) * p) ≤ (Δ : ℝ)) :
    bernoulliExp p (fun ω : G.edgeFinset → Bool => ((highDegSampledEdges G Δ ω).card : ℝ)) ≤
      (Fintype.card V : ℝ) * (r : ℝ) * p * Real.exp (-(Δ : ℝ) * Real.log 2) := by
  let indPair : (v : V) → (u : {u : V // u ∈ G.neighborFinset v}) → (G.edgeFinset → Bool) → ℝ :=
    fun v u ω =>
      if ω ⟨s(v, u.1), G.mem_edgeFinset.2 ((G.mem_neighborFinset v u.1).1 u.2)⟩ = true ∧
          Δ < (sampledGraph G ω).degree v then 1 else 0
  have hpt : ∀ ω : G.edgeFinset → Bool,
      ((highDegSampledEdges G Δ ω).card : ℝ) ≤
        ∑ v : V, ∑ u : {u : V // u ∈ G.neighborFinset v}, indPair v u ω := by
    intro ω
    let pairs : Finset (Σ v : V, {u : V // u ∈ G.neighborFinset v}) :=
      Finset.univ.filter (fun p =>
        ω ⟨s(p.1, p.2.1), G.mem_edgeFinset.2 ((G.mem_neighborFinset p.1 p.2.1).1 p.2.2)⟩ = true ∧
        Δ < (sampledGraph G ω).degree p.1)
    have hsub : highDegSampledEdges G Δ ω ⊆ pairs.image (fun p => s(p.1, p.2.1)) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨he_samp, v, hv_e, hv_deg⟩
      rcases (mem_sampledGraph_edgeFinset_iff G ω e).mp he_samp with ⟨he_G, hωe⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he_G
        rcases Sym2.mem_iff.mp hv_e with rfl | rfl
        · refine Finset.mem_image.mpr ⟨⟨v, ⟨b, (G.mem_neighborFinset v b).2 hab⟩⟩, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hωe, hv_deg⟩
        · refine Finset.mem_image.mpr ⟨⟨v, ⟨a, (G.mem_neighborFinset v a).2 hab.symm⟩⟩, ?_, Sym2.eq_swap⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hv_deg⟩
          have hsub_e :
              (⟨s(v, a), G.mem_edgeFinset.2 hab.symm⟩ : G.edgeFinset) = ⟨s(a, v), he_G⟩ :=
            Subtype.ext Sym2.eq_swap
          rwa [hsub_e]
    have hnat : (highDegSampledEdges G Δ ω).card ≤ pairs.card :=
      le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hpairs_eq : (pairs.card : ℝ) =
        ∑ v : V, ∑ u : {u : V // u ∈ G.neighborFinset v}, indPair v u ω := by
      rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      dsimp only [indPair]
      split_ifs <;> simp
    rw [← hpairs_eq]
    exact_mod_cast hnat
  have hmono : bernoulliExp p (fun ω => ((highDegSampledEdges G Δ ω).card : ℝ)) ≤
      ∑ v : V, ∑ u : {u : V // u ∈ G.neighborFinset v}, bernoulliExp p (indPair v u) := by
    have h1 : bernoulliExp p (fun ω => ((highDegSampledEdges G Δ ω).card : ℝ)) ≤
        bernoulliExp p (fun ω => ∑ v : V, ∑ u : {u : V // u ∈ G.neighborFinset v}, indPair v u ω) := by
      unfold bernoulliExp
      exact Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (hpt ω) (bernoulliProb_nonneg hp0 hp1 ω)
    rw [bernoulliExp_sum] at h1
    have h2 : (∑ v : V, bernoulliExp p (fun ω => ∑ u : {u : V // u ∈ G.neighborFinset v}, indPair v u ω)) =
        ∑ v : V, ∑ u : {u : V // u ∈ G.neighborFinset v}, bernoulliExp p (indPair v u) :=
      Finset.sum_congr rfl fun v _ => bernoulliExp_sum p Finset.univ (indPair v)
    rwa [h2] at h1
  have heach : ∀ (v : V) (u : {u : V // u ∈ G.neighborFinset v}),
      bernoulliExp p (indPair v u) ≤ p * Real.exp (-(Δ : ℝ) * Real.log 2) := by
    intro v u
    let e₀ : G.edgeFinset := ⟨s(v, u.1), G.mem_edgeFinset.2 ((G.mem_neighborFinset v u.1).1 u.2)⟩
    let otherNb : Finset V := (G.neighborFinset v).erase u.1
    let toEdge : {w : V // w ∈ otherNb} → G.edgeFinset := fun w =>
      ⟨s(v, w.1), G.mem_edgeFinset.2 ((G.mem_neighborFinset v w.1).1 (Finset.mem_of_mem_erase w.2))⟩
    have htoEdge_inj : Function.Injective toEdge := by
      intro w₁ w₂ hEq
      have hsym : s(v, w₁.1) = s(v, w₂.1) := congrArg Subtype.val hEq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, hw⟩ | ⟨_, hvw₁⟩
      · exact Subtype.ext hw
      · exact False.elim (G.ne_of_adj ((G.mem_neighborFinset v w₁.1).1 (Finset.mem_of_mem_erase w₁.2)) hvw₁.symm)
    let S_vu : Finset G.edgeFinset := Finset.univ.image toEdge
    have he₀_not_mem : e₀ ∉ S_vu := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨w, _, hEq⟩
      have hsym : s(v, w.1) = s(v, u.1) := congrArg Subtype.val hEq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, hwu⟩ | ⟨_, hvw⟩
      · exact (Finset.mem_erase.mp w.2).1 hwu
      · exact G.ne_of_adj ((G.mem_neighborFinset v w.1).1 (Finset.mem_of_mem_erase w.2)) hvw.symm
    have hS_card : S_vu.card ≤ r := by
      rw [Finset.card_image_of_injective _ htoEdge_inj, Finset.card_univ, Fintype.card_coe]
      calc
        otherNb.card ≤ (G.neighborFinset v).card := Finset.card_erase_le
        _ = G.degree v := G.card_neighborFinset_eq_degree v
        _ ≤ r := hr v
    have hdeg_split : ∀ ω : G.edgeFinset → Bool, ω e₀ = true →
        (sampledGraph G ω).degree v = 1 + (S_vu.filter (fun e => ω e = true)).card := by
      intro ω hω0
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hu_mem : u.1 ∈ (sampledGraph G ω).neighborFinset v :=
        (SimpleGraph.mem_neighborFinset _ _ _).2 ⟨(G.mem_neighborFinset v u.1).1 u.2, hω0⟩
      rw [← Finset.card_erase_add_one hu_mem, Nat.add_comm]
      congr 1
      refine Finset.card_bij (fun w hw =>
        ⟨s(v, w), G.mem_edgeFinset.2 ((sampledGraph_le G ω)
          ((SimpleGraph.mem_neighborFinset _ _ _).1 (Finset.mem_of_mem_erase hw)))⟩) ?_ ?_ ?_
      · intro w hw
        have hwu : w ≠ u.1 := (Finset.mem_erase.mp hw).1
        have hw_adj : (sampledGraph G ω).Adj v w :=
          (SimpleGraph.mem_neighborFinset _ _ _).1 (Finset.mem_of_mem_erase hw)
        rcases hw_adj with ⟨hGvw, hωvw⟩
        refine Finset.mem_filter.mpr ⟨?_, hωvw⟩
        exact Finset.mem_image.mpr
          ⟨⟨w, Finset.mem_erase.mpr ⟨hwu, (G.mem_neighborFinset v w).2 hGvw⟩⟩, Finset.mem_univ _, rfl⟩
      · intro w₁ hw₁ w₂ hw₂ hEq
        have hsym : s(v, w₁) = s(v, w₂) := congrArg Subtype.val hEq
        have hG1 : G.Adj v w₁ := (sampledGraph_le G ω)
          ((SimpleGraph.mem_neighborFinset _ _ _).1 (Finset.mem_of_mem_erase hw₁))
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact False.elim (G.ne_of_adj hG1 h.symm)
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heS, hωe⟩
        rcases Finset.mem_image.mp heS with ⟨w, _, rfl⟩
        refine ⟨w.1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp w.2).1, ?_⟩, rfl⟩
        exact (SimpleGraph.mem_neighborFinset _ _ _).2
          ⟨(G.mem_neighborFinset v w.1).1 (Finset.mem_of_mem_erase w.2), hωe⟩
    have hfun_eq : indPair v u = fun ω : G.edgeFinset → Bool =>
        if ω e₀ = true ∧ Δ ≤ (S_vu.filter (fun e => ω e = true)).card then (1 : ℝ) else 0 := by
      funext ω
      dsimp only [indPair]
      by_cases h0 : ω e₀ = true
      · have hdeg := hdeg_split ω h0
        have hiff : Δ < (sampledGraph G ω).degree v ↔ Δ ≤ (S_vu.filter (fun e => ω e = true)).card := by
          omega
        simp [e₀, h0, hiff]
      · simp [e₀, h0]
    rw [hfun_eq]
    have hΔ_S : 2 * Real.exp 1 * ((S_vu.card : ℝ) * p) ≤ (Δ : ℝ) := by
      have hcardR : (S_vu.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hS_card
      have hmul : (S_vu.card : ℝ) * p ≤ (r : ℝ) * p := mul_le_mul_of_nonneg_right hcardR hp0
      have h2e : 0 ≤ 2 * Real.exp 1 := by positivity
      linarith [mul_le_mul_of_nonneg_left hmul h2e]
    exact bernoulliExp_cond_high_sum_le hp0 hp1 e₀ S_vu he₀_not_mem Δ hΔ_S
  calc
    bernoulliExp p (fun ω => ((highDegSampledEdges G Δ ω).card : ℝ))
        ≤ ∑ v : V, ∑ u : {u : V // u ∈ G.neighborFinset v}, bernoulliExp p (indPair v u) := hmono
    _ ≤ ∑ v : V, ∑ _u : {u : V // u ∈ G.neighborFinset v}, (p * Real.exp (-(Δ : ℝ) * Real.log 2)) :=
        Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => heach v u
    _ = ∑ v : V, (G.degree v : ℝ) * (p * Real.exp (-(Δ : ℝ) * Real.log 2)) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    _ ≤ ∑ _v : V, (r : ℝ) * (p * Real.exp (-(Δ : ℝ) * Real.log 2)) := by
        refine Finset.sum_le_sum fun v _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hp0 (Real.exp_pos _).le)
        exact_mod_cast hr v
    _ = (Fintype.card V : ℝ) * (r : ℝ) * p * Real.exp (-(Δ : ℝ) * Real.log 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end BernoulliChernoffBridge

/-! ## Section 3: Balls, Oriented Degeneracy, and Short-Cycle Counting -/

section ShortCycleCounting

variable {V : Type}

/-- Closed ball of radius `u` around `x` defined via extended graph distance `edist`. -/
noncomputable def ballEdist [Fintype V] (G : SimpleGraph V) (x : V) (u : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v : V => G.edist x v ≤ (u : ℕ∞))

/-- Every `k`-degenerate finset `B` admits a covering orientation with outdegree at most `k`. -/
theorem exists_orientation_of_degenerate [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (k : ℕ)
    (hdeg : ∀ S : Finset V, S.Nonempty → S ⊆ B →
      ∃ v ∈ S, (S.filter (fun w => G.Adj v w)).card ≤ k) :
    ∃ (D : V → V → Prop) (_ : DecidableRel D),
      (∀ a ∈ B, ∀ b ∈ B, G.Adj a b → D a b ∨ D b a) ∧
      (∀ a b : V, D a b → a ∈ B ∧ b ∈ B ∧ G.Adj a b) ∧
      (∀ a : V, (Finset.univ.filter (fun b => D a b)).card ≤ k) := by
  classical
  induction hcard : B.card using Nat.strong_induction_on generalizing B with
  | ind n ih =>
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · refine ⟨fun _ _ => False, inferInstance, ?_, ?_, ?_⟩
      · intro a ha; exact False.elim (Finset.notMem_empty a ha)
      · intro _ _ h; exact False.elim h
      · intro _; simp
    · rcases hdeg B hBne Finset.Subset.rfl with ⟨v, hvB, hvdeg⟩
      let B' : Finset V := B.erase v
      have hB'card : B'.card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hvB
      have hdeg' : ∀ S : Finset V, S.Nonempty → S ⊆ B' →
          ∃ w ∈ S, (S.filter (fun z => G.Adj w z)).card ≤ k :=
        fun S hSne hSB' => hdeg S hSne (Finset.Subset.trans hSB' (Finset.erase_subset v B))
      rcases ih B'.card hB'card B' hdeg' rfl with ⟨D', instD', hcov', hmem', hout'⟩
      let D : V → V → Prop := fun a b => D' a b ∨ (a = v ∧ b ∈ B ∧ G.Adj v b)
      refine ⟨D, inferInstance, ?_, ?_, ?_⟩
      · intro a ha b hb hab
        by_cases hav : a = v
        · exact Or.inl (Or.inr ⟨hav, hb, hav ▸ hab⟩)
        · by_cases hbv : b = v
          · exact Or.inr (Or.inr ⟨hbv, ha, hbv ▸ hab.symm⟩)
          · rcases hcov' a (Finset.mem_erase.mpr ⟨hav, ha⟩) b (Finset.mem_erase.mpr ⟨hbv, hb⟩) hab with h1 | h2
            · exact Or.inl (Or.inl h1)
            · exact Or.inr (Or.inl h2)
      · intro a b hab
        rcases hab with h1 | ⟨rfl, hbB, hvb⟩
        · rcases hmem' a b h1 with ⟨ha', hb', hadj⟩
          exact ⟨Finset.mem_of_mem_erase ha', Finset.mem_of_mem_erase hb', hadj⟩
        · exact ⟨hvB, hbB, hvb⟩
      · intro a
        by_cases hav : a = v
        · subst hav
          have hsub : Finset.univ.filter (fun b => D a b) ⊆ B.filter (fun b => G.Adj a b) := by
            intro b hb
            rcases (Finset.mem_filter.mp hb).2 with h1 | ⟨_, hbB, hab⟩
            · exact False.elim ((Finset.mem_erase.mp (hmem' a b h1).1).1 rfl)
            · exact Finset.mem_filter.mpr ⟨hbB, hab⟩
          exact le_trans (Finset.card_le_card hsub) hvdeg
        · have hEq : Finset.univ.filter (fun b => D a b) = Finset.univ.filter (fun b => D' a b) := by
            ext b
            simp [D, hav]
          rw [hEq]
          exact hout' a

/-- Finset of edge sets of all simple cycles of length at most `u` in `G`. -/
noncomputable def shortCycleEdgeSets [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : ℕ) : Finset (Finset (Sym2 V)) := by
  classical
  exact G.edgeFinset.powerset.filter (fun C =>
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length ≤ u ∧ p.edges.toFinset = C)

lemma mem_shortCycleEdgeSets_subset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : ℕ)
    {C : Finset (Sym2 V)} (hC : C ∈ shortCycleEdgeSets G u) : C ⊆ G.edgeFinset := by
  classical
  exact Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1

lemma mem_shortCycleEdgeSets_card [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : ℕ)
    {C : Finset (Sym2 V)} (hC : C ∈ shortCycleEdgeSets G u) :
    3 ≤ C.card ∧ C.card ≤ u := by
  classical
  rcases (Finset.mem_filter.mp hC).2 with ⟨v, p, hp, hlen, rfl⟩
  have hcard : p.edges.toFinset.card = p.length := by
    rw [List.toFinset_card_of_nodup hp.edges_nodup, SimpleGraph.Walk.length_edges]
  rw [hcard]
  exact ⟨hp.three_le_length, hlen⟩

lemma girthGt_of_no_shortCycleEdgeSets [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] {u : ℕ}
    (hle : G' ≤ G)
    (hno : ∀ C ∈ shortCycleEdgeSets G u, ¬ (C ⊆ G'.edgeFinset)) :
    Spec.girthGt G' u := by
  classical
  intro v p hp
  by_contra hnot
  have hlen : p.length ≤ u := not_lt.mp hnot
  let pG : G.Walk v v := p.mapLe hle
  have hpG : pG.IsCycle := (SimpleGraph.Walk.isCycle_mapLe hle).2 hp
  have hpG_len : pG.length ≤ u := by
    simpa [pG, SimpleGraph.Walk.length_mapLe] using hlen
  have hpG_edges : pG.edges = p.edges := SimpleGraph.Walk.edges_mapLe_eq_edges hle p
  let C : Finset (Sym2 V) := pG.edges.toFinset
  have hCsub' : C ⊆ G'.edgeFinset := by
    intro e he
    dsimp only [C] at he
    rw [hpG_edges, List.mem_toFinset] at he
    exact SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet he)
  have hCsub : C ⊆ G.edgeFinset := fun e he =>
    SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hle (SimpleGraph.mem_edgeFinset.mp (hCsub' he)))
  have hCmem : C ∈ shortCycleEdgeSets G u :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCsub, v, pG, hpG, hpG_len, rfl⟩
  exact hno C hCmem hCsub'

/-- Inductive step-count bound for sequences of length `k + 1` starting at `x₀`. -/
lemma card_valid_step_seqs_le [Fintype V] [DecidableEq V]
    (x₀ : V) (Rel : ℕ → V → V → Prop) [∀ t, DecidableRel (Rel t)]
    (bound : ℕ → ℕ)
    (hb : ∀ t x, (Finset.univ.filter (fun y => Rel t x y)).card ≤ bound t) :
    ∀ k : ℕ,
      ((Finset.univ : Finset (Fin (k + 1) → V)).filter
        (fun w => w 0 = x₀ ∧ ∀ i : Fin k, Rel i.1 (w i.castSucc) (w i.succ))).card ≤
        ∏ i : Fin k, bound i.1 := by
  intro k
  induction k with
  | zero =>
    rw [Fin.prod_univ_zero]
    refine Finset.card_le_one.mpr ?_
    intro w₁ hw₁ w₂ hw₂
    funext i
    have hi : i = 0 := Fin.eq_zero i
    rw [hi, (Finset.mem_filter.mp hw₁).2.1, (Finset.mem_filter.mp hw₂).2.1]
  | succ k ih =>
    let S_prev := (Finset.univ : Finset (Fin (k + 1) → V)).filter
      (fun w => w 0 = x₀ ∧ ∀ i : Fin k, Rel i.1 (w i.castSucc) (w i.succ))
    let S_curr := (Finset.univ : Finset (Fin (k + 2) → V)).filter
      (fun w => w 0 = x₀ ∧ ∀ i : Fin (k + 1), Rel i.1 (w i.castSucc) (w i.succ))
    let P := S_prev.sigma (fun w => Finset.univ.filter (fun y => Rel k (w (Fin.last k)) y))
    have hinj : S_curr.card ≤ P.card := by
      refine Finset.card_le_card_of_injOn
        (fun w => ⟨fun i : Fin (k + 1) => w i.castSucc, w (Fin.last (k + 1))⟩) ?_ ?_
      · intro w hw
        rcases (Finset.mem_filter.mp hw).2 with ⟨hw0, hwrel⟩
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · exact hw0
        · intro i
          exact hwrel i.castSucc
        · exact hwrel (Fin.last k)
      · intro w₁ _ w₂ _ hEq
        have h1 : (fun i : Fin (k + 1) => w₁ i.castSucc) = (fun i : Fin (k + 1) => w₂ i.castSucc) :=
          congrArg Sigma.fst hEq
        have h2 : w₁ (Fin.last (k + 1)) = w₂ (Fin.last (k + 1)) := by
          have hs := congrArg Sigma.snd hEq
          simpa using hs
        funext i
        refine Fin.lastCases ?_ ?_ i
        · exact h2
        · intro j
          exact congrFun h1 j
    have hP : P.card ≤ S_prev.card * bound k := by
      rw [Finset.card_sigma]
      calc
        ∑ w ∈ S_prev, (Finset.univ.filter (fun y => Rel k (w (Fin.last k)) y)).card
            ≤ ∑ _w ∈ S_prev, bound k := Finset.sum_le_sum fun w _ => hb k (w (Fin.last k))
        _ = S_prev.card * bound k := by simp
    rw [Fin.prod_univ_castSucc]
    exact le_trans hinj (le_trans hP (Nat.mul_le_mul_right (bound k) ih))

lemma walk_edges_eq_map_walkDirSteps {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.edges = (walkDirSteps p).map (fun e => s(e.1, e.2)) := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [walkDirSteps, ih]

lemma walkDirSteps_getElem {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ∀ (i : ℕ) (hi : i < (walkDirSteps p).length),
      (walkDirSteps p)[i] = (p.getVert i, p.getVert (i + 1)) := by
  induction p with
  | nil =>
    intro i hi
    simp [walkDirSteps] at hi
  | cons h q ih =>
    intro i hi
    cases i with
    | zero =>
      simp [walkDirSteps]
    | succ i =>
      simp only [walkDirSteps, List.getElem_cons_succ, SimpleGraph.Walk.getVert_cons_succ]
      exact ih i (by simpa [walkDirSteps] using hi)

/-- Edge set of a closed vertex tuple `w : Fin j → V` (`3 ≤ j`). -/
def closedTupleEdges [DecidableEq V] {j : ℕ} (hj : 3 ≤ j) (w : Fin j → V) : Finset (Sym2 V) :=
  (Finset.univ.image (fun i : Fin (j - 1) =>
    s(w ⟨i.1, by omega⟩, w ⟨i.1 + 1, by omega⟩))) ∪
    {s(w ⟨j - 1, by omega⟩, w ⟨0, by omega⟩)}

lemma closedTupleEdges_eq_walk_edges [DecidableEq V] {G : SimpleGraph V} {x₀ : V}
    (q : G.Walk x₀ x₀) {j : ℕ} (hj : 3 ≤ j) (hqlen : q.length = j) :
    closedTupleEdges hj (fun i : Fin j => q.getVert i.1) = q.edges.toFinset := by
  have hsteps_len : (walkDirSteps q).length = j := (walkDirSteps_length q).trans hqlen
  have hget_last : q.getVert j = x₀ := by
    rw [← hqlen]
    exact q.getVert_length
  ext e
  rw [walk_edges_eq_map_walkDirSteps, List.mem_toFinset, List.mem_map]
  simp only [closedTupleEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro (⟨i, rfl⟩ | rfl)
    · refine ⟨(q.getVert i.1, q.getVert (i.1 + 1)), ?_, rfl⟩
      have hi : i.1 < (walkDirSteps q).length := by omega
      rw [← walkDirSteps_getElem q i.1 hi]
      exact List.getElem_mem hi
    · refine ⟨(q.getVert (j - 1), q.getVert j), ?_, ?_⟩
      · have hi : j - 1 < (walkDirSteps q).length := by omega
        have hstep := walkDirSteps_getElem q (j - 1) hi
        rw [show j - 1 + 1 = j by omega] at hstep
        rw [← hstep]
        exact List.getElem_mem hi
      · rw [hget_last, SimpleGraph.Walk.getVert_zero]
  · rintro ⟨p, hp, rfl⟩
    rcases List.mem_iff_getElem.mp hp with ⟨idx, hidx, rfl⟩
    rw [walkDirSteps_getElem q idx hidx]
    by_cases hlt : idx < j - 1
    · exact Or.inl ⟨⟨idx, hlt⟩, rfl⟩
    · have hidx_eq : idx = j - 1 := by omega
      right
      subst hidx_eq
      rw [show j - 1 + 1 = j by omega, hget_last, SimpleGraph.Walk.getVert_zero]

/-- Trivial short-cycle counting bound: in any graph of max degree `≤ r`, there are at most
`|V| * r ^ (j - 1)` cycle edge-sets of length `j ≥ 3`. -/
theorem card_shortCycleEdgeSets_trivial [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r u j : ℕ)
    (hr : ∀ v : V, G.degree v ≤ r) (hj : 3 ≤ j) :
    ((shortCycleEdgeSets G u).filter (fun C => C.card = j)).card ≤
      Fintype.card V * r ^ (j - 1) := by
  classical
  let SeqAt (x₀ : V) : Finset (Fin j → V) :=
    (Finset.univ : Finset (Fin j → V)).filter (fun w =>
      w ⟨0, by omega⟩ = x₀ ∧
      ∀ i : Fin (j - 1), G.Adj (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩))
  have hSeq_card : ∀ x₀ : V, (SeqAt x₀).card ≤ r ^ (j - 1) := by
    intro x₀
    have hjeq : (j - 1) + 1 = j := by omega
    let eFin : Fin ((j - 1) + 1) ≃ Fin j := finCongr hjeq
    let S' := (Finset.univ : Finset (Fin ((j - 1) + 1) → V)).filter
      (fun w => w 0 = x₀ ∧ ∀ i : Fin (j - 1), G.Adj (w i.castSucc) (w i.succ))
    have hcard_eq : (SeqAt x₀).card = S'.card := by
      refine Finset.card_bij (fun w _ => fun i => w (eFin i)) ?_ ?_ ?_
      · intro w hw
        rcases (Finset.mem_filter.mp hw).2 with ⟨h0, hadj⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, fun i => hadj i⟩
      · intro w₁ _ w₂ _ hEq
        funext i
        have := congrFun hEq (eFin.symm i)
        simpa using this
      · intro w hw
        rcases (Finset.mem_filter.mp hw).2 with ⟨h0, hadj⟩
        refine ⟨fun i => w (eFin.symm i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · dsimp only
          have he0 : eFin.symm ⟨0, by omega⟩ = 0 := Fin.ext rfl
          rw [he0]; exact h0
        · intro i
          dsimp only
          have he1 : eFin.symm ⟨i.1, by omega⟩ = i.castSucc := Fin.ext rfl
          have he2 : eFin.symm ⟨i.1 + 1, by omega⟩ = i.succ := Fin.ext rfl
          rw [he1, he2]; exact hadj i
        · funext i
          simp
    rw [hcard_eq]
    have hbound := card_valid_step_seqs_le x₀ (fun _ x y => G.Adj x y) (fun _ => r)
      (fun _ x => by
        have hEq : Finset.univ.filter (fun y => G.Adj x y) = G.neighborFinset x := by
          ext y; simp
        rw [hEq, G.card_neighborFinset_eq_degree]
        exact hr x) (j - 1)
    simpa using hbound
  have hsub : (shortCycleEdgeSets G u).filter (fun C => C.card = j) ⊆
      Finset.univ.biUnion (fun x₀ : V => (SeqAt x₀).image (closedTupleEdges hj)) := by
    intro C hC
    rcases Finset.mem_filter.mp hC with ⟨hCshort, hCcard⟩
    rcases (Finset.mem_filter.mp hCshort).2 with ⟨x₀, p, hp, _, rfl⟩
    have hplen : p.length = j := by
      have hc : p.edges.toFinset.card = p.length := by
        rw [List.toFinset_card_of_nodup hp.edges_nodup, SimpleGraph.Walk.length_edges]
      omega
    refine Finset.mem_biUnion.mpr ⟨x₀, Finset.mem_univ x₀, Finset.mem_image.mpr ?_⟩
    refine ⟨fun i : Fin j => p.getVert i.1, ?_, closedTupleEdges_eq_walk_edges p hj hplen⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Walk.getVert_zero p, fun i => ?_⟩
    have hi : i.1 < (walkDirSteps p).length := by rw [walkDirSteps_length, hplen]; omega
    have hmem : (p.getVert i.1, p.getVert (i.1 + 1)) ∈ walkDirSteps p := by
      rw [← walkDirSteps_getElem p i.1 hi]
      exact List.getElem_mem hi
    exact walkDirSteps_adj p _ hmem
  calc
    ((shortCycleEdgeSets G u).filter (fun C => C.card = j)).card
        ≤ (Finset.univ.biUnion (fun x₀ : V => (SeqAt x₀).image (closedTupleEdges hj))).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ x₀ : V, ((SeqAt x₀).image (closedTupleEdges hj)).card := Finset.card_biUnion_le
    _ ≤ ∑ x₀ : V, (SeqAt x₀).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ ≤ ∑ _x₀ : V, r ^ (j - 1) := Finset.sum_le_sum fun x₀ _ => hSeq_card x₀
    _ = Fintype.card V * r ^ (j - 1) := by simp

/-- Oriented-degenerate short-cycle counting bound (Claim 3.1): if `G` has max degree `≤ r`
(`r ≥ 1`) and every radius-`u` ball is `r^{1/8}`-degenerate, then for `3 ≤ j ≤ u`,
the number of cycle edge-sets of length `j` is at most `|V| * 2 ^ j * r ^ ((9 / 16) * j)`. -/
theorem card_shortCycleEdgeSets_oriented [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r u j : ℕ)
    (hr1 : 1 ≤ r) (hr : ∀ v : V, G.degree v ≤ r) (hj3 : 3 ≤ j) (hju : j ≤ u)
    (hdeg : ∀ (x : V) (S : Finset V), S.Nonempty → S ⊆ ballEdist G x u →
      ∃ v ∈ S, ((S.filter (fun w => G.Adj v w)).card : ℝ) ≤ (r : ℝ) ^ ((1 : ℝ) / 8)) :
    (((shortCycleEdgeSets G u).filter (fun C => C.card = j)).card : ℝ) ≤
      (Fintype.card V : ℝ) * (2 : ℝ) ^ j * (r : ℝ) ^ ((9 : ℝ) / 16 * (j : ℝ)) := by
  classical
  let k : ℕ := Nat.floor ((r : ℝ) ^ ((1 : ℝ) / 8))
  have hk_le : (k : ℝ) ≤ (r : ℝ) ^ ((1 : ℝ) / 8) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg r) _)
  have hdeg_k : ∀ (x : V) (S : Finset V), S.Nonempty → S ⊆ ballEdist G x u →
      ∃ v ∈ S, (S.filter (fun w => G.Adj v w)).card ≤ k := by
    intro x S hSne hSB
    rcases hdeg x S hSne hSB with ⟨v, hvS, hvle⟩
    exact ⟨v, hvS, Nat.le_floor hvle⟩
  let Masks : Finset (Fin (j - 1) → Bool) :=
    Finset.univ.filter (fun mask => (Finset.univ.filter (fun i : Fin (j - 1) => mask i = false)).card ≤ j / 2)
  have hMasks_card : (Masks.card : ℝ) ≤ (2 : ℝ) ^ j := by
    have hnat : Masks.card ≤ 2 ^ (j - 1) := by
      calc
        Masks.card ≤ (Finset.univ : Finset (Fin (j - 1) → Bool)).card := Finset.card_filter_le _ _
        _ = 2 ^ (j - 1) := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hnat2 : Masks.card ≤ 2 ^ j := le_trans hnat (Nat.pow_le_pow_right (by omega) (by omega))
    exact_mod_cast hnat2
  have hper_x : ∀ x₀ : V,
      (((shortCycleEdgeSets G u).filter (fun C =>
        C.card = j ∧ ∃ p : G.Walk x₀ x₀, p.IsCycle ∧ p.edges.toFinset = C)).card : ℝ) ≤
        (2 : ℝ) ^ j * (r : ℝ) ^ ((9 : ℝ) / 16 * (j : ℝ)) := by
    intro x₀
    let B : Finset V := ballEdist G x₀ u
    rcases exists_orientation_of_degenerate G B k (hdeg_k x₀) with ⟨D, instD, hDcov, _, hDout⟩
    let GB : SimpleGraph V :=
      { Adj := fun a b => G.Adj a b ∧ a ∈ B ∧ b ∈ B
        symm := ⟨fun _ _ ⟨h, ha, hb⟩ => ⟨h.symm, hb, ha⟩⟩
        loopless := ⟨fun a ⟨h, _, _⟩ => G.loopless.irrefl a h⟩ }
    have hDcov_GB : ∀ a b : V, GB.Adj a b → D a b ∨ D b a :=
      fun a b ⟨h, ha, hb⟩ => hDcov a ha b hb h
    let SeqMask (mask : Fin (j - 1) → Bool) : Finset (Fin j → V) :=
      (Finset.univ : Finset (Fin j → V)).filter (fun w =>
        w ⟨0, by omega⟩ = x₀ ∧
        ∀ i : Fin (j - 1),
          if mask i = true then D (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩)
          else G.Adj (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩))
    have hSeqMask_card : ∀ mask ∈ Masks,
        ((SeqMask mask).card : ℝ) ≤ (r : ℝ) ^ ((9 : ℝ) / 16 * (j : ℝ)) := by
      intro mask hmask
      let f : ℕ := (Finset.univ.filter (fun i : Fin (j - 1) => mask i = true)).card
      let b : ℕ := (Finset.univ.filter (fun i : Fin (j - 1) => mask i = false)).card
      have hb_le : b ≤ j / 2 := (Finset.mem_filter.mp hmask).2
      have hfb : f + b = j - 1 := by
        have hdisj : Disjoint
            (Finset.univ.filter (fun i : Fin (j - 1) => mask i = true))
            (Finset.univ.filter (fun i : Fin (j - 1) => mask i = false)) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          have hm1 : mask i = true := (Finset.mem_filter.mp hi1).2
          have hm2 : mask i = false := (Finset.mem_filter.mp hi2).2
          rw [hm1] at hm2
          cases hm2
        have hunion :
            (Finset.univ.filter (fun i : Fin (j - 1) => mask i = true)) ∪
            (Finset.univ.filter (fun i : Fin (j - 1) => mask i = false)) = Finset.univ := by
          ext i
          cases mask i <;> simp
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have hjeq : (j - 1) + 1 = j := by omega
      let eFin : Fin ((j - 1) + 1) ≃ Fin j := finCongr hjeq
      let Rel : ℕ → V → V → Prop := fun t x y =>
        if ht : t < j - 1 then (if mask ⟨t, ht⟩ = true then D x y else G.Adj x y) else False
      let bnd : ℕ → ℕ := fun t =>
        if ht : t < j - 1 then (if mask ⟨t, ht⟩ = true then k else r) else 1
      have hnat : (SeqMask mask).card ≤ ∏ i : Fin (j - 1), bnd i.1 := by
        let S' := (Finset.univ : Finset (Fin ((j - 1) + 1) → V)).filter
          (fun w => w 0 = x₀ ∧ ∀ i : Fin (j - 1), Rel i.1 (w i.castSucc) (w i.succ))
        have hcard_eq : (SeqMask mask).card = S'.card := by
          refine Finset.card_bij (fun w _ => fun i => w (eFin i)) ?_ ?_ ?_
          · intro w hw
            rcases (Finset.mem_filter.mp hw).2 with ⟨h0, hstep⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, fun i => ?_⟩
            have hi := hstep i
            have he1 : eFin i.castSucc = ⟨i.1, by omega⟩ := Fin.ext rfl
            have he2 : eFin i.succ = ⟨i.1 + 1, by omega⟩ := Fin.ext rfl
            simp only [Rel, i.isLt, ↓reduceDIte, he1, he2]
            exact hi
          · intro w₁ _ w₂ _ hEq
            funext i
            have := congrFun hEq (eFin.symm i)
            simpa using this
          · intro w hw
            rcases (Finset.mem_filter.mp hw).2 with ⟨h0, hstep⟩
            refine ⟨fun i => w (eFin.symm i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
            · dsimp only
              have he0 : eFin.symm ⟨0, by omega⟩ = 0 := Fin.ext rfl
              rw [he0]; exact h0
            · intro i
              dsimp only
              have hi := hstep i
              simp only [Rel, i.isLt, ↓reduceDIte] at hi
              have he1 : eFin.symm ⟨i.1, by omega⟩ = i.castSucc := Fin.ext rfl
              have he2 : eFin.symm ⟨i.1 + 1, by omega⟩ = i.succ := Fin.ext rfl
              rw [he1, he2]
              exact hi
            · funext i
              simp
        rw [hcard_eq]
        refine card_valid_step_seqs_le x₀ Rel bnd (fun t x => ?_) (j - 1)
        by_cases ht : t < j - 1
        · simp only [Rel, bnd, ht, ↓reduceDIte]
          cases hmv : mask ⟨t, ht⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hEq : Finset.univ.filter (fun y => G.Adj x y) = G.neighborFinset x := by
              ext y; simp
            rw [hEq, G.card_neighborFinset_eq_degree]
            exact hr x
          · simp only [↓reduceIte]
            exact hDout x
        · simp only [Rel, bnd, ht, ↓reduceDIte]
          simp
      have hprod_eq : (∏ i : Fin (j - 1), bnd i.1) = k ^ f * r ^ b := by
        have hrew : (∏ i : Fin (j - 1), bnd i.1) =
            ∏ i : Fin (j - 1), if mask i = true then k else r := by
          refine Finset.prod_congr rfl fun i _ => ?_
          simp [bnd, i.isLt]
        rw [hrew, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
        have hcomp : Finset.univ.filter (fun i : Fin (j - 1) => ¬ mask i = true) =
            Finset.univ.filter (fun i : Fin (j - 1) => mask i = false) := by
          ext i
          cases mask i <;> simp
        rw [hcomp]
      rw [hprod_eq] at hnat
      have hcast : ((SeqMask mask).card : ℝ) ≤ (k : ℝ) ^ f * (r : ℝ) ^ b := by exact_mod_cast hnat
      have hkr : (k : ℝ) ^ f * (r : ℝ) ^ b ≤ ((r : ℝ) ^ ((1 : ℝ) / 8)) ^ f * (r : ℝ) ^ b :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le f) (pow_nonneg (Nat.cast_nonneg r) b)
      have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      exact le_trans hcast (le_trans hkr (claim31_rpow_bound hr1R hj3 hfb hb_le).2)
    have hsub : (shortCycleEdgeSets G u).filter (fun C =>
        C.card = j ∧ ∃ p : G.Walk x₀ x₀, p.IsCycle ∧ p.edges.toFinset = C) ⊆
        Masks.biUnion (fun mask => (SeqMask mask).image (closedTupleEdges hj3)) := by
      intro C hC
      rcases (Finset.mem_filter.mp hC).2 with ⟨hCcard, p, hp, rfl⟩
      have hplen : p.length = j := by
        have hc : p.edges.toFinset.card = p.length := by
          rw [List.toFinset_card_of_nodup hp.edges_nodup, SimpleGraph.Walk.length_edges]
        omega
      have hall_in_B : ∀ z ∈ p.support, z ∈ B := by
        intro z hz
        simp only [B, ballEdist, Finset.mem_filter, Finset.mem_univ, true_and]
        let q := p.takeUntil z hz
        have hqlen : q.length ≤ p.length := SimpleGraph.Walk.length_takeUntil_le_length p hz
        calc
          G.edist x₀ z ≤ (q.length : ℕ∞) := SimpleGraph.edist_le q
          _ ≤ (u : ℕ∞) := Nat.cast_le.mpr (by omega)
      have hlift : ∀ {a b : V} (w : G.Walk a b), (∀ z ∈ w.support, z ∈ B) →
          ∃ w' : GB.Walk a b, w'.length = w.length ∧ w'.edges = w.edges ∧ walkDirSteps w' = walkDirSteps w := by
        intro a b w hw
        induction w with
        | nil => exact ⟨SimpleGraph.Walk.nil, rfl, rfl, rfl⟩
        | @cons a c d hadj r ih =>
          have haB : a ∈ B := hw a (by simp)
          have hcB : c ∈ B := hw c (by simp)
          rcases ih (fun z hz => hw z (List.mem_cons_of_mem a hz)) with ⟨r', hrlen, hredg, hrdir⟩
          exact ⟨SimpleGraph.Walk.cons ⟨hadj, haB, hcB⟩ r', by simp [hrlen], by simp [hredg], by simp [walkDirSteps, hrdir]⟩
      rcases hlift p hall_in_B with ⟨pB, hpB_len, hpB_edg, _⟩
      have hpB_ge3 : 3 ≤ pB.length := by omega
      rcases walk_orientation_forward_majority GB D hDcov_GB pB hpB_ge3 with ⟨qB, hqB_or, _, hb_le, _⟩
      have hqB_len : qB.length = j := by
        rcases hqB_or with rfl | rfl
        · omega
        · rw [SimpleGraph.Walk.length_reverse]; omega
      have hqB_edges_finset : qB.edges.toFinset = p.edges.toFinset := by
        rcases hqB_or with rfl | rfl
        · rw [hpB_edg]
        · rw [SimpleGraph.Walk.edges_reverse, List.toFinset_reverse, hpB_edg]
      have hsteps_len : (walkDirSteps qB).length = j := (walkDirSteps_length qB).trans hqB_len
      let w : Fin j → V := fun i => qB.getVert i.1
      let mask : Fin (j - 1) → Bool := fun i => decide (D (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩))
      have hdrop_get : ∀ i : Fin (j - 1),
          ((walkDirSteps qB).dropLast)[i.1]'(by rw [List.length_dropLast, hsteps_len]; exact i.isLt) =
            (w ⟨i.1, by omega⟩, w ⟨i.1 + 1, by omega⟩) := by
        intro i
        rw [List.getElem_dropLast]
        exact walkDirSteps_getElem qB i.1 (by omega)
      have hcount_false :
          (Finset.univ.filter (fun i : Fin (j - 1) => mask i = false)).card =
            (walkDirSteps qB).dropLast.countP (fun e => !decide (D e.1 e.2)) := by
        have hlen_dl : (walkDirSteps qB).dropLast.length = j - 1 := by
          rw [List.length_dropLast, hsteps_len]
        have hmap : (walkDirSteps qB).dropLast =
            (List.finRange (j - 1)).map (fun i : Fin (j - 1) =>
              (w ⟨i.1, by omega⟩, w ⟨i.1 + 1, by omega⟩)) := by
          refine List.ext_getElem (by rw [List.length_map, List.length_finRange, hlen_dl]) ?_
          intro n hn1 hn2
          rw [List.getElem_map, List.getElem_finRange]
          exact hdrop_get ⟨n, by omega⟩
        rw [hmap, List.countP_map, List.countP_eq_length_filter]
        have hnodup : ((List.finRange (j - 1)).filter
            ((fun e : V × V => !decide (D e.1 e.2)) ∘
              fun i : Fin (j - 1) => (w ⟨i.1, by omega⟩, w ⟨i.1 + 1, by omega⟩))).Nodup :=
          (List.nodup_finRange (j - 1)).filter _
        rw [← List.toFinset_card_of_nodup hnodup]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
          List.mem_finRange, Function.comp_apply]
        dsimp only [mask]
        cases decide (D (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩)) <;> simp
      have hmask_mem : mask ∈ Masks := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hcount_false]
        omega
      refine Finset.mem_biUnion.mpr ⟨mask, hmask_mem, Finset.mem_image.mpr ?_⟩
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Walk.getVert_zero qB, fun i => ?_⟩, ?_⟩
      · by_cases hD : D (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩)
        · simp [mask, hD]
        · simp only [mask, hD, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hi : i.1 < (walkDirSteps qB).length := by omega
          have hmem : (w ⟨i.1, by omega⟩, w ⟨i.1 + 1, by omega⟩) ∈ walkDirSteps qB := by
            rw [← walkDirSteps_getElem qB i.1 hi]
            exact List.getElem_mem hi
          exact (walkDirSteps_adj qB _ hmem).1
      · rw [closedTupleEdges_eq_walk_edges qB hj3 hqB_len, hqB_edges_finset]
    have hnat : ((shortCycleEdgeSets G u).filter (fun C =>
        C.card = j ∧ ∃ p : G.Walk x₀ x₀, p.IsCycle ∧ p.edges.toFinset = C)).card ≤
        ∑ mask ∈ Masks, (SeqMask mask).card := by
      calc
        ((shortCycleEdgeSets G u).filter (fun C =>
            C.card = j ∧ ∃ p : G.Walk x₀ x₀, p.IsCycle ∧ p.edges.toFinset = C)).card
            ≤ (Masks.biUnion (fun mask => (SeqMask mask).image (closedTupleEdges hj3))).card :=
              Finset.card_le_card hsub
        _ ≤ ∑ mask ∈ Masks, ((SeqMask mask).image (closedTupleEdges hj3)).card := Finset.card_biUnion_le
        _ ≤ ∑ mask ∈ Masks, (SeqMask mask).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    have hcast : (((shortCycleEdgeSets G u).filter (fun C =>
        C.card = j ∧ ∃ p : G.Walk x₀ x₀, p.IsCycle ∧ p.edges.toFinset = C)).card : ℝ) ≤
        ∑ mask ∈ Masks, ((SeqMask mask).card : ℝ) := by exact_mod_cast hnat
    calc
      (((shortCycleEdgeSets G u).filter (fun C =>
          C.card = j ∧ ∃ p : G.Walk x₀ x₀, p.IsCycle ∧ p.edges.toFinset = C)).card : ℝ)
          ≤ ∑ mask ∈ Masks, ((SeqMask mask).card : ℝ) := hcast
      _ ≤ ∑ _mask ∈ Masks, (r : ℝ) ^ ((9 : ℝ) / 16 * (j : ℝ)) := Finset.sum_le_sum hSeqMask_card
      _ = (Masks.card : ℝ) * (r : ℝ) ^ ((9 : ℝ) / 16 * (j : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ j * (r : ℝ) ^ ((9 : ℝ) / 16 * (j : ℝ)) :=
          mul_le_mul_of_nonneg_right hMasks_card (Real.rpow_nonneg (Nat.cast_nonneg r) _)
  have hcover : (shortCycleEdgeSets G u).filter (fun C => C.card = j) ⊆
      Finset.univ.biUnion (fun x₀ : V =>
        (shortCycleEdgeSets G u).filter (fun C =>
          C.card = j ∧ ∃ p : G.Walk x₀ x₀, p.IsCycle ∧ p.edges.toFinset = C)) := by
    intro C hC
    rcases Finset.mem_filter.mp hC with ⟨hCshort, hCcard⟩
    rcases (Finset.mem_filter.mp hCshort).2 with ⟨x₀, p, hp, _, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨x₀, Finset.mem_univ x₀,
      Finset.mem_filter.mpr ⟨hCshort, hCcard, p, hp, rfl⟩⟩
  have hsum_nat : ((shortCycleEdgeSets G u).filter (fun C => C.card = j)).card ≤
      ∑ x₀ : V, ((shortCycleEdgeSets G u).filter (fun C =>
        C.card = j ∧ ∃ p : G.Walk x₀ x₀, p.IsCycle ∧ p.edges.toFinset = C)).card :=
    le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
  have hsum_cast : (((shortCycleEdgeSets G u).filter (fun C => C.card = j)).card : ℝ) ≤
      ∑ x₀ : V, (((shortCycleEdgeSets G u).filter (fun C =>
        C.card = j ∧ ∃ p : G.Walk x₀ x₀, p.IsCycle ∧ p.edges.toFinset = C)).card : ℝ) := by
    exact_mod_cast hsum_nat
  calc
    (((shortCycleEdgeSets G u).filter (fun C => C.card = j)).card : ℝ)
        ≤ ∑ x₀ : V, (((shortCycleEdgeSets G u).filter (fun C =>
            C.card = j ∧ ∃ p : G.Walk x₀ x₀, p.IsCycle ∧ p.edges.toFinset = C)).card : ℝ) := hsum_cast
    _ ≤ ∑ _x₀ : V, (2 : ℝ) ^ j * (r : ℝ) ^ ((9 : ℝ) / 16 * (j : ℝ)) :=
        Finset.sum_le_sum fun x₀ _ => hper_x x₀
    _ = (Fintype.card V : ℝ) * (2 : ℝ) ^ j * (r : ℝ) ^ ((9 : ℝ) / 16 * (j : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- Partitioning `∑ C ∈ shortCycleEdgeSets G u, p ^ C.card` by cycle length `j ∈ Icc 3 u`. -/
lemma sum_shortCycleEdgeSets_by_length [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : ℕ) (p : ℝ) :
    ∑ C ∈ shortCycleEdgeSets G u, p ^ C.card =
      ∑ j ∈ Finset.Icc 3 u,
        (((shortCycleEdgeSets G u).filter (fun C => C.card = j)).card : ℝ) * p ^ j := by
  have hmaps : ∀ C ∈ shortCycleEdgeSets G u, C.card ∈ Finset.Icc 3 u := fun C hC =>
    Finset.mem_Icc.mpr (mem_shortCycleEdgeSets_card G u hC)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcongr : ∑ C ∈ (shortCycleEdgeSets G u).filter (fun C => C.card = j), p ^ C.card =
      ∑ _C ∈ (shortCycleEdgeSets G u).filter (fun C => C.card = j), p ^ j :=
    Finset.sum_congr rfl fun C hC => by rw [(Finset.mem_filter.mp hC).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]

end ShortCycleCounting

/-! ## Section 4: Trivial High-Girth Regular Subgraph & Claim 3.1 -/

/-- Zero-degeneracy girth extraction lemma: from any nonempty `r`-regular bipartite graph
with `16 * K ^ (u + 1) ≤ r` (for a constant `K` depending only on `Dstar` and `hE4`),
extract a nonempty `Dstar`-regular bipartite subgraph of girth strictly greater than `u`. -/
theorem trivial_high_girth_regular
    {θ : ℝ} (hθ0 : 0 < θ) (hE4_θ : PropE4At θ)
    (Dstar : ℕ) (hDstar : 1 ≤ Dstar) :
    ∃ K : ℕ, 4 ≤ K ∧
      ∀ (r u : ℕ), 16 * K ^ (u + 1) ≤ r →
        ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
          (G : SimpleGraph V) [DecidableRel G.Adj]
          (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)],
          BipartiteParts G L R →
          G.IsRegularOfDegree r →
          ∃ (S : Finset V) (H : SimpleGraph S) (_ : DecidableRel H.Adj)
            (Ls Rs : Set S) (_ : DecidablePred (· ∈ Ls)) (_ : DecidablePred (· ∈ Rs)),
            S.Nonempty ∧
            (∀ x y : S, H.Adj x y → G.Adj x.1 y.1) ∧
            BipartiteParts H Ls Rs ∧
            H.IsRegularOfDegree Dstar ∧
            Spec.girthGt H u := by
  rcases hE4_θ 12 (by norm_num) with ⟨c₁₂, d₀, hc₁₂, hd₀, hE4_12⟩
  let K_real : ℝ := max 4 (max (2 * d₀) (2 * ((Dstar : ℝ) / c₁₂) ^ (1 / θ)))
  let K : ℕ := Nat.ceil K_real
  have hK4 : 4 ≤ K := by
    have : (4 : ℝ) ≤ (K : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
    exact_mod_cast this
  refine ⟨K, hK4, ?_⟩
  intro r u hr V _ _ _ G _ L R _ _ hbip hreg
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hK_ge4 : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
  have hK_le_r : K ≤ r := by
    have h1 : K ≤ K ^ (u + 1) := Nat.le_self_pow (Nat.succ_ne_zero u) K
    omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  let p : ℝ := (K : ℝ) / (r : ℝ)
  have hp0 : 0 ≤ p := div_nonneg hK_pos.le hr_pos.le
  have hp1 : p ≤ 1 := (div_le_one hr_pos).mpr (by exact_mod_cast hK_le_r)
  let m : ℝ := (Fintype.card V : ℝ)
  have hm_nn : 0 ≤ m := Nat.cast_nonneg _
  have hE_eq : (G.edgeFinset.card : ℝ) = m * (r : ℝ) / 2 := by
    have htwice : (2 : ℝ) * (G.edgeFinset.card : ℝ) = m * (r : ℝ) := by
      have hnat : 2 * G.edgeFinset.card = Fintype.card V * r := by
        rw [← G.sum_degrees_eq_twice_card_edges]
        simp [hreg.degree_eq]
      dsimp only [m]
      exact_mod_cast hnat
    linarith
  have hExp_edges : p * (G.edgeFinset.card : ℝ) = (K : ℝ) * m / 2 := by
    rw [hE_eq]
    dsimp only [p]
    field_simp [ne_of_gt hr_pos]
  let 𝒞 := shortCycleEdgeSets G u
  have hExp_cyc : ∑ C ∈ 𝒞, p ^ C.card ≤ m / 16 := by
    rw [sum_shortCycleEdgeSets_by_length]
    have hterm : ∀ j ∈ Finset.Icc 3 u,
        (((shortCycleEdgeSets G u).filter (fun C => C.card = j)).card : ℝ) * p ^ j ≤
          (m / (r : ℝ)) * (K : ℝ) ^ j := by
      intro j hj
      have hj3 : 3 ≤ j := (Finset.mem_Icc.mp hj).1
      have hcnt : (((shortCycleEdgeSets G u).filter (fun C => C.card = j)).card : ℝ) ≤
          m * (r : ℝ) ^ (j - 1) := by
        dsimp only [m]
        exact_mod_cast card_shortCycleEdgeSets_trivial G r u j (fun v => le_of_eq (hreg.degree_eq v)) hj3
      have hrp : (r : ℝ) ^ (j - 1) * p ^ j = (K : ℝ) ^ j / (r : ℝ) := by
        dsimp only [p]
        rw [div_pow]
        have hj_eq : j = (j - 1) + 1 := by omega
        conv_lhs => rhs; rhs; rw [hj_eq, pow_succ]
        have hne : (r : ℝ) ^ (j - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hr_pos)
        field_simp [hne, ne_of_gt hr_pos]
      calc
        (((shortCycleEdgeSets G u).filter (fun C => C.card = j)).card : ℝ) * p ^ j
            ≤ (m * (r : ℝ) ^ (j - 1)) * p ^ j := mul_le_mul_of_nonneg_right hcnt (pow_nonneg hp0 j)
        _ = m * ((r : ℝ) ^ (j - 1) * p ^ j) := by ring
        _ = m * ((K : ℝ) ^ j / (r : ℝ)) := by rw [hrp]
        _ = (m / (r : ℝ)) * (K : ℝ) ^ j := by ring
    have hsum1 : ∑ j ∈ Finset.Icc 3 u,
        (((shortCycleEdgeSets G u).filter (fun C => C.card = j)).card : ℝ) * p ^ j ≤
        (m / (r : ℝ)) * ∑ j ∈ Finset.Icc 3 u, (K : ℝ) ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hgeom : ∑ j ∈ Finset.Icc 3 u, (K : ℝ) ^ j ≤ (K : ℝ) ^ (u + 1) :=
      geom_sum_icc_three_le (by linarith) u
    have hdiv_le : (K : ℝ) ^ (u + 1) / (r : ℝ) ≤ (1 : ℝ) / 16 := by
      rw [div_le_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 16)]
      have hrR : (16 : ℝ) * (K : ℝ) ^ (u + 1) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    calc
      ∑ j ∈ Finset.Icc 3 u, (((shortCycleEdgeSets G u).filter (fun C => C.card = j)).card : ℝ) * p ^ j
          ≤ (m / (r : ℝ)) * (K : ℝ) ^ (u + 1) :=
            le_trans hsum1 (mul_le_mul_of_nonneg_left hgeom (div_nonneg hm_nn hr_pos.le))
      _ = m * ((K : ℝ) ^ (u + 1) / (r : ℝ)) := by ring
      _ ≤ m * ((1 : ℝ) / 16) := mul_le_mul_of_nonneg_left hdiv_le hm_nn
      _ = m / 16 := by ring
  let Δ : ℕ := 6 * K
  have hΔ_cond : 2 * Real.exp 1 * ((r : ℝ) * p) ≤ (Δ : ℝ) := by
    have hrp : (r : ℝ) * p = (K : ℝ) := by
      dsimp only [p]
      field_simp [ne_of_gt hr_pos]
    rw [hrp]
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hΔR : (Δ : ℝ) = 6 * (K : ℝ) := by exact_mod_cast rfl
    rw [hΔR]
    nlinarith
  have hExp_hi : bernoulliExp p (fun ω : G.edgeFinset → Bool => ((highDegSampledEdges G Δ ω).card : ℝ)) ≤
      (K : ℝ) * m / 8 := by
    have h1 := bernoulliExp_highDegSampledEdges_le G (fun v => le_of_eq (hreg.degree_eq v)) hp0 hp1 hΔ_cond
    have hrp : (r : ℝ) * p = (K : ℝ) := by
      dsimp only [p]
      field_simp [ne_of_gt hr_pos]
    have hexp_le : Real.exp (-(Δ : ℝ) * Real.log 2) ≤ (1 : ℝ) / 8 := by
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
      have hΔR : (Δ : ℝ) = 6 * (K : ℝ) := by exact_mod_cast rfl
      have h12 : (3 : ℝ) ≤ (Δ : ℝ) * Real.log 2 := by rw [hΔR]; nlinarith
      have he3 : (8 : ℝ) ≤ Real.exp 3 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc
          (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2e 3
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have hle_exp : Real.exp (-(Δ : ℝ) * Real.log 2) ≤ Real.exp (-3) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg] at hle_exp
      calc
        Real.exp (-(Δ : ℝ) * Real.log 2) ≤ (Real.exp 3)⁻¹ := hle_exp
        _ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he3
        _ = (1 : ℝ) / 8 := by norm_num
    calc
      bernoulliExp p (fun ω => ((highDegSampledEdges G Δ ω).card : ℝ))
          ≤ m * ((r : ℝ) * p) * Real.exp (-(Δ : ℝ) * Real.log 2) := by
            simpa [m, mul_assoc] using h1
      _ = m * (K : ℝ) * Real.exp (-(Δ : ℝ) * Real.log 2) := by rw [hrp]
      _ ≤ m * (K : ℝ) * ((1 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hm_nn hK_pos.le)
      _ = (K : ℝ) * m / 8 := by ring
  have hnet : ((K : ℝ) / 4) * m ≤
      p * (G.edgeFinset.card : ℝ) - (∑ C ∈ 𝒞, p ^ C.card) -
        bernoulliExp p (fun ω : G.edgeFinset → Bool => ((highDegSampledEdges G Δ ω).card : ℝ)) := by
    rw [hExp_edges]
    nlinarith
  rcases exists_pruned_subgraph_from_expectations_explicit G 𝒞
    (fun C hC => mem_shortCycleEdgeSets_subset G u hC)
    (fun C hC => Finset.card_pos.mp (by have := (mem_shortCycleEdgeSets_card G u hC).1; omega))
    Δ hp0 hp1 hnet with ⟨G', instG', hG'le, hG'edges, hG'no, hG'deg⟩
  let d : ℝ := (K : ℝ) / 2
  have hd_ge_d₀ : d₀ ≤ d := by
    have hK_ge : 2 * d₀ ≤ (K : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_ceil _)
    dsimp only [d]; linarith
  have hDstar_le : (Dstar : ℝ) ≤ c₁₂ * d ^ θ := by
    have hK_ge : 2 * ((Dstar : ℝ) / c₁₂) ^ (1 / θ) ≤ (K : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_ceil _)
    have hd_ge : ((Dstar : ℝ) / c₁₂) ^ (1 / θ) ≤ d := by dsimp only [d]; linarith
    have hbase_nn : 0 ≤ (Dstar : ℝ) / c₁₂ := div_nonneg (Nat.cast_nonneg Dstar) hc₁₂.le
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hd_ge hθ0.le
    rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel (ne_of_gt hθ0), Real.rpow_one] at hrpow
    exact (div_le_iff₀ hc₁₂).mp hrpow |> fun h => by linarith
  have hG'avg : d * (Fintype.card V : ℝ) ≤ 2 * (G'.edgeFinset.card : ℝ) := by
    dsimp only [d]
    change ((K : ℝ) / 2) * m ≤ 2 * (G'.edgeFinset.card : ℝ)
    linarith
  have hG'max : ∀ v : V, (G'.degree v : ℝ) ≤ 12 * d := by
    intro v
    have h1 : (G'.degree v : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hG'deg v
    have hΔR : (Δ : ℝ) = 6 * (K : ℝ) := by exact_mod_cast rfl
    dsimp only [d]
    linarith
  rcases hE4_12 G' L R d Dstar (hbip.mono hG'le) hd_ge_d₀ hG'avg hG'max hDstar hDstar_le with
    ⟨S, H, instH, Ls, Rs, instLs, instRs, hSne, hHle, hHbip, hHreg⟩
  have hG'girth : Spec.girthGt G' u := girthGt_of_no_shortCycleEdgeSets hG'le hG'no
  have hHgirth : Spec.girthGt H u := girthGt_of_map Subtype.val Subtype.val_injective hHle hG'girth
  exact ⟨S, H, instH, Ls, Rs, instLs, instRs, hSne,
    fun x y hxy => hG'le (hHle x y hxy), hHbip, hHreg, hHgirth⟩

/-- Claim 3.1 (Wang-Yu p. 3): if every radius-`u` ball in a nonempty `r`-regular bipartite
graph `G` is `r^{1/8}`-degenerate, then for `r ≥ r₀(Dstar, hE4)` there is a nonempty
`Dstar`-regular bipartite subgraph of `G` with girth strictly greater than `u`. -/
theorem claim31_high_girth_regular
    {θ : ℝ} (hθ0 : 0 < θ) (hE4_θ : PropE4At θ)
    (Dstar : ℕ) (hDstar : 1 ≤ Dstar) :
    ∃ r₀ : ℕ, 65536 ≤ r₀ ∧
      ∀ (r u : ℕ), r₀ ≤ r →
        ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
          (G : SimpleGraph V) [DecidableRel G.Adj]
          (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)],
          BipartiteParts G L R →
          G.IsRegularOfDegree r →
          (∀ (x : V) (S : Finset V), S.Nonempty → S ⊆ ballEdist G x u →
            ∃ v ∈ S, ((S.filter (fun w => G.Adj v w)).card : ℝ) ≤ (r : ℝ) ^ ((1 : ℝ) / 8)) →
          ∃ (S : Finset V) (H : SimpleGraph S) (_ : DecidableRel H.Adj)
            (Ls Rs : Set S) (_ : DecidablePred (· ∈ Ls)) (_ : DecidablePred (· ∈ Rs)),
            S.Nonempty ∧
            (∀ x y : S, H.Adj x y → G.Adj x.1 y.1) ∧
            BipartiteParts H Ls Rs ∧
            H.IsRegularOfDegree Dstar ∧
            Spec.girthGt H u := by
  rcases hE4_θ 12 (by norm_num) with ⟨c₁₂, d₀, hc₁₂, hd₀, hE4_12⟩
  let A : ℝ := max 16 (max (2 * d₀) (2 * ((Dstar : ℝ) / c₁₂) ^ (1 / θ)))
  let r₀ : ℕ := Nat.ceil (A ^ 4)
  have hA16 : 16 ≤ A := le_max_left _ _
  have hr₀_ge : 65536 ≤ r₀ := by
    have h1 : (65536 : ℝ) ≤ A ^ 4 := by
      have : (65536 : ℝ) = (16 : ℝ) ^ 4 := by norm_num
      rw [this]
      exact pow_le_pow_left₀ (by norm_num) hA16 4
    have h2 : (65536 : ℝ) ≤ (r₀ : ℝ) := le_trans h1 (Nat.le_ceil _)
    exact_mod_cast h2
  refine ⟨r₀, hr₀_ge, ?_⟩
  intro r u hr V _ _ _ G _ L R _ _ hbip hreg hdeg
  have hr_ge : 65536 ≤ r := le_trans hr₀_ge hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr_nn : 0 ≤ (r : ℝ) := hr_pos.le
  have hr_geA4 : A ^ 4 ≤ (r : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hr)
  have hr14_ge_A : A ≤ (r : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg (by linarith) 4) hr_geA4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)] at h1
    norm_num at h1
    exact h1
  have hr14_ge16 : (16 : ℝ) ≤ (r : ℝ) ^ ((1 : ℝ) / 4) := le_trans hA16 hr14_ge_A
  let p : ℝ := (r : ℝ) ^ (-(3 : ℝ) / 4)
  have hp0 : 0 ≤ p := Real.rpow_nonneg hr_nn _
  have hp1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ r by omega)) (by norm_num)
  have hrp : (r : ℝ) * p = (r : ℝ) ^ ((1 : ℝ) / 4) := by
    dsimp only [p]
    conv_lhs => lhs; rw [← Real.rpow_one (r : ℝ)]
    rw [← Real.rpow_add hr_pos]
    norm_num
  let m : ℝ := (Fintype.card V : ℝ)
  have hm_nn : 0 ≤ m := Nat.cast_nonneg _
  have hE_eq : (G.edgeFinset.card : ℝ) = m * (r : ℝ) / 2 := by
    have htwice : (2 : ℝ) * (G.edgeFinset.card : ℝ) = m * (r : ℝ) := by
      have hnat : 2 * G.edgeFinset.card = Fintype.card V * r := by
        rw [← G.sum_degrees_eq_twice_card_edges]
        simp [hreg.degree_eq]
      dsimp only [m]
      exact_mod_cast hnat
    linarith
  have hExp_edges : p * (G.edgeFinset.card : ℝ) = m * (r : ℝ) ^ ((1 : ℝ) / 4) / 2 := by
    rw [hE_eq]
    calc
      p * (m * (r : ℝ) / 2) = m * ((r : ℝ) * p) / 2 := by ring
      _ = m * (r : ℝ) ^ ((1 : ℝ) / 4) / 2 := by rw [hrp]
  let 𝒞 := shortCycleEdgeSets G u
  have hExp_cyc : ∑ C ∈ 𝒞, p ^ C.card ≤ m / 16 := by
    rw [sum_shortCycleEdgeSets_by_length]
    have hr316 : (8 : ℝ) ≤ (r : ℝ) ^ ((3 : ℝ) / 16) := by
      have h16 : (2 : ℝ) ≤ (r : ℝ) ^ ((1 : ℝ) / 16) := by
        have h2_16 : (2 : ℝ) ^ (16 : ℕ) ≤ (r : ℝ) := by
          calc
            (2 : ℝ) ^ (16 : ℕ) = (65536 : ℝ) := by norm_num
            _ ≤ (r : ℝ) := by exact_mod_cast hr_ge
        have hpow := Real.rpow_le_rpow (by positivity) h2_16 (by norm_num : (0 : ℝ) ≤ 1 / 16)
        rw [← Real.rpow_natCast (2 : ℝ) 16, ← Real.rpow_mul (by norm_num)] at hpow
        norm_num at hpow
        exact hpow
      have hcube : (2 : ℝ) ^ (3 : ℕ) ≤ ((r : ℝ) ^ ((1 : ℝ) / 16)) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) h16 3
      rw [← Real.rpow_natCast ((r : ℝ) ^ ((1 : ℝ) / 16)) 3, ← Real.rpow_mul hr_nn] at hcube
      norm_num at hcube
      exact hcube
    have hbase_le : 2 * (r : ℝ) ^ (-(3 : ℝ) / 16) ≤ (1 : ℝ) / 4 := by
      have hneg : (r : ℝ) ^ (-(3 : ℝ) / 16) = ((r : ℝ) ^ ((3 : ℝ) / 16))⁻¹ := by
        rw [show -(3 : ℝ) / 16 = -((3 : ℝ) / 16) by ring, Real.rpow_neg hr_nn]
      rw [hneg]
      have hinv : ((r : ℝ) ^ ((3 : ℝ) / 16))⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hr316
      linarith
    have hterm : ∀ j ∈ Finset.Icc 3 u,
        (((shortCycleEdgeSets G u).filter (fun C => C.card = j)).card : ℝ) * p ^ j ≤
          m * ((1 : ℝ) / 4) ^ j := by
      intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hj3, hju⟩
      have hcnt := card_shortCycleEdgeSets_oriented G r u j (by omega)
        (fun v => le_of_eq (hreg.degree_eq v)) hj3 hju hdeg
      have hpow_eq : (2 : ℝ) ^ j * (r : ℝ) ^ ((9 : ℝ) / 16 * (j : ℝ)) * p ^ j =
          (2 * (r : ℝ) ^ (-(3 : ℝ) / 16)) ^ j := by
        dsimp only [p]
        rw [← Real.rpow_natCast ((r : ℝ) ^ (-(3 : ℝ) / 4)) j, ← Real.rpow_mul hr_nn,
          mul_assoc, ← Real.rpow_add hr_pos, mul_pow,
          ← Real.rpow_natCast ((r : ℝ) ^ (-(3 : ℝ) / 16)) j, ← Real.rpow_mul hr_nn]
        congr 2
        ring
      calc
        (((shortCycleEdgeSets G u).filter (fun C => C.card = j)).card : ℝ) * p ^ j
            ≤ (m * (2 : ℝ) ^ j * (r : ℝ) ^ ((9 : ℝ) / 16 * (j : ℝ))) * p ^ j :=
              mul_le_mul_of_nonneg_right hcnt (pow_nonneg hp0 j)
        _ = m * ((2 : ℝ) ^ j * (r : ℝ) ^ ((9 : ℝ) / 16 * (j : ℝ)) * p ^ j) := by ring
        _ = m * (2 * (r : ℝ) ^ (-(3 : ℝ) / 16)) ^ j := by rw [hpow_eq]
        _ ≤ m * ((1 : ℝ) / 4) ^ j :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_le j) hm_nn
    calc
      ∑ j ∈ Finset.Icc 3 u, (((shortCycleEdgeSets G u).filter (fun C => C.card = j)).card : ℝ) * p ^ j
          ≤ ∑ j ∈ Finset.Icc 3 u, m * ((1 : ℝ) / 4) ^ j := Finset.sum_le_sum hterm
      _ = m * ∑ j ∈ Finset.Icc 3 u, ((1 : ℝ) / 4) ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ m * ((1 : ℝ) / 16) := mul_le_mul_of_nonneg_left (geom_sum_quarter_icc_three_le u) hm_nn
      _ = m / 16 := by ring
  let Δ : ℕ := Nat.floor (6 * (r : ℝ) ^ ((1 : ℝ) / 4))
  have hΔ_le : (Δ : ℝ) ≤ 6 * (r : ℝ) ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hΔ_ge : 6 * (r : ℝ) ^ ((1 : ℝ) / 4) - 1 ≤ (Δ : ℝ) := by
    linarith [Nat.lt_floor_add_one (6 * (r : ℝ) ^ ((1 : ℝ) / 4))]
  have hΔ_cond : 2 * Real.exp 1 * ((r : ℝ) * p) ≤ (Δ : ℝ) := by
    rw [hrp]
    have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith
  have hExp_hi : bernoulliExp p (fun ω : G.edgeFinset → Bool => ((highDegSampledEdges G Δ ω).card : ℝ)) ≤
      m * (r : ℝ) ^ ((1 : ℝ) / 4) / 8 := by
    have h1 := bernoulliExp_highDegSampledEdges_le G (fun v => le_of_eq (hreg.degree_eq v)) hp0 hp1 hΔ_cond
    have hexp_le : Real.exp (-(Δ : ℝ) * Real.log 2) ≤ (1 : ℝ) / 8 := by
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
      have hΔ_ge3 : (3 : ℝ) ≤ (Δ : ℝ) * Real.log 2 := by nlinarith
      have he3 : (8 : ℝ) ≤ Real.exp 3 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc
          (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2e 3
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have hle_exp : Real.exp (-(Δ : ℝ) * Real.log 2) ≤ Real.exp (-3) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg] at hle_exp
      calc
        Real.exp (-(Δ : ℝ) * Real.log 2) ≤ (Real.exp 3)⁻¹ := hle_exp
        _ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he3
        _ = (1 : ℝ) / 8 := by norm_num
    calc
      bernoulliExp p (fun ω => ((highDegSampledEdges G Δ ω).card : ℝ))
          ≤ m * ((r : ℝ) * p) * Real.exp (-(Δ : ℝ) * Real.log 2) := by
            simpa [m, mul_assoc] using h1
      _ = m * (r : ℝ) ^ ((1 : ℝ) / 4) * Real.exp (-(Δ : ℝ) * Real.log 2) := by rw [hrp]
      _ ≤ m * (r : ℝ) ^ ((1 : ℝ) / 4) * ((1 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hm_nn (Real.rpow_nonneg hr_nn _))
      _ = m * (r : ℝ) ^ ((1 : ℝ) / 4) / 8 := by ring
  have hnet : (m * (r : ℝ) ^ ((1 : ℝ) / 4)) / 4 ≤
      p * (G.edgeFinset.card : ℝ) - (∑ C ∈ 𝒞, p ^ C.card) -
        bernoulliExp p (fun ω : G.edgeFinset → Bool => ((highDegSampledEdges G Δ ω).card : ℝ)) := by
    rw [hExp_edges]
    nlinarith
  rcases exists_pruned_subgraph_from_expectations_explicit G 𝒞
    (fun C hC => mem_shortCycleEdgeSets_subset G u hC)
    (fun C hC => Finset.card_pos.mp (by have := (mem_shortCycleEdgeSets_card G u hC).1; omega))
    Δ hp0 hp1 hnet with ⟨G', instG', hG'le, hG'edges, hG'no, hG'deg⟩
  let d : ℝ := (r : ℝ) ^ ((1 : ℝ) / 4) / 2
  have hd_ge_d₀ : d₀ ≤ d := by
    have hA_d₀ : 2 * d₀ ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
    dsimp only [d]; linarith
  have hDstar_le : (Dstar : ℝ) ≤ c₁₂ * d ^ θ := by
    have hA_D : 2 * ((Dstar : ℝ) / c₁₂) ^ (1 / θ) ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
    have hd_ge : ((Dstar : ℝ) / c₁₂) ^ (1 / θ) ≤ d := by dsimp only [d]; linarith
    have hbase_nn : 0 ≤ (Dstar : ℝ) / c₁₂ := div_nonneg (Nat.cast_nonneg Dstar) hc₁₂.le
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hd_ge hθ0.le
    rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel (ne_of_gt hθ0), Real.rpow_one] at hrpow
    exact (div_le_iff₀ hc₁₂).mp hrpow |> fun h => by linarith
  have hG'avg : d * (Fintype.card V : ℝ) ≤ 2 * (G'.edgeFinset.card : ℝ) := by
    dsimp only [d]
    change ((r : ℝ) ^ ((1 : ℝ) / 4) / 2) * m ≤ 2 * (G'.edgeFinset.card : ℝ)
    linarith
  have hG'max : ∀ v : V, (G'.degree v : ℝ) ≤ 12 * d := by
    intro v
    have h1 : (G'.degree v : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hG'deg v
    dsimp only [d]
    linarith
  rcases hE4_12 G' L R d Dstar (hbip.mono hG'le) hd_ge_d₀ hG'avg hG'max hDstar hDstar_le with
    ⟨S, H, instH, Ls, Rs, instLs, instRs, hSne, hHle, hHbip, hHreg⟩
  have hG'girth : Spec.girthGt G' u := girthGt_of_no_shortCycleEdgeSets hG'le hG'no
  have hHgirth : Spec.girthGt H u := girthGt_of_map Subtype.val Subtype.val_injective hHle hG'girth
  exact ⟨S, H, instH, Ls, Rs, instLs, instRs, hSne,
    fun x y hxy => hG'le (hHle x y hxy), hHbip, hHreg, hHgirth⟩

end Conjectures.Erdos.P585
