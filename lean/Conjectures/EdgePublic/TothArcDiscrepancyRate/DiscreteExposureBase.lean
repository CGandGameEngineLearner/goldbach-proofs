import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CyclicFourierFejer
import Conjectures.EdgePublic.TothArcDiscrepancyRate.Rank1Det
import Conjectures.EdgePublic.TothArcDiscrepancyRate.SwitchEntropy

/-!
# Discrete-Time Torus Switch Network Base: Flattening, Soft Pins, Eq (5), Eq (31), and Variance

Bridges `TorusModel`'s `N`-slice Bernoulli(`p`) switch network on `X d l` to:
1. Chronological `M = N * (d * V d l)` step flattening matching `Rank1Det.swapPerm`.
2. Soft-pin configuration space `(ω, ξ)`, seam/slice blocked sets, and cyclic slice-shift invariance.
3. Section 1 eq (5) (`prob_subset_blockedSeam_le_eq5`) via `SwitchEntropy.layeredSwitchNetwork`.
4. Section 10.2 eq (31) (`eq31_two_point_blocked`), `sum_s_hit_le_inv_q`, global variance
   `var_blockedFrac_le`, and box variance `box_var_blockedFrac_le`.
-/

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase

open Finset Matrix
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CyclicFourierFejer
open Conjectures.EdgePublic.TothArcDiscrepancyRate.Rank1Det
open Conjectures.EdgePublic.TothArcDiscrepancyRate.SwitchEntropy

section Flattening

/-- Endpoints of a torus edge `e = (x, j)`. -/
def edgePair (d l : ℕ) (e : E d l) : X d l × X d l :=
  (e.1, fun i => e.1 i + if i = e.2 then 1 else 0)

theorem edgePair_ne (d l : ℕ) (e : E d l) : (edgePair d l e).1 ≠ (edgePair d l e).2 := by
  intro heq
  have h := congrFun heq e.2
  simp only [edgePair, ↓reduceIte] at h
  have h1 : (0 : ZMod (l + 3)) = 1 := by
    have := congrArg (fun z : ZMod (l + 3) => z - e.1 e.2) h
    simpa using this
  have hval := congrArg ZMod.val h1
  have hpos : 1 < l + 3 := by omega
  haveI : Fact (1 < l + 3) := ⟨hpos⟩
  simp [ZMod.val_one] at hval

theorem step_eq_swap (d l : ℕ) (e : E d l) :
    step d l e = Equiv.swap (edgePair d l e).1 (edgePair d l e).2 := rfl

/-- Total number of switches per slice: `d * V d l`. -/
abbrev K_edge (d l : ℕ) : ℕ := d * V d l

/-- Total number of chronological switch steps across `N` slices: `N * (d * V d l)`. -/
abbrev M_steps (d l N : ℕ) : ℕ := N * (d * V d l)

/-- Reversed bijection `(Fin N × Fin K) ≃ Fin (N * K)` so that `0` is the rightmost
(first-applied) factor in `permOf` and `N * K - 1` is the leftmost (last-applied) factor. -/
def revProdEquiv (N K : ℕ) : (Fin N × Fin K) ≃ Fin (N * K) :=
  (Equiv.prodCongr (Fin.revPerm (n := N)) (Fin.revPerm (n := K))).trans finProdFinEquiv

/-- Edge endpoints at chronological step `m : Fin (N * (d * V d l))`. -/
noncomputable def stepEdges (d l N : ℕ) (m : Fin (M_steps d l N)) : X d l × X d l :=
  edgePair d l (edgeEnum d l ((revProdEquiv N (K_edge d l)).symm m).2)

theorem stepEdges_ne (d l N : ℕ) (m : Fin (M_steps d l N)) :
    (stepEdges d l N m).1 ≠ (stepEdges d l N m).2 :=
  edgePair_ne d l _

/-- Flattened switch configuration `SwitchCfg d l N ≃ (Fin (N * (d * V d l)) → Bool)`. -/
def flatCfg (d l N : ℕ) : SwitchCfg d l N ≃ (Fin (M_steps d l N) → Bool) where
  toFun ω m := ω ((revProdEquiv N (K_edge d l)).symm m).1 ((revProdEquiv N (K_edge d l)).symm m).2
  invFun b s j := b (revProdEquiv N (K_edge d l) (s, j))
  left_inv ω := by
    funext s j
    simp
  right_inv b := by
    funext m
    simp

theorem bernWeight_eq_bernProdWeight (d l N : ℕ) (p : ℝ) (ω : SwitchCfg d l N) :
    bernWeight d l N p ω = bernProdWeight (fun _ : Fin (M_steps d l N) => p) (flatCfg d l N ω) := by
  unfold bernWeight bernProdWeight
  rw [← Equiv.prod_comp (revProdEquiv N (K_edge d l)), Fintype.prod_prod_type]
  apply Finset.prod_congr rfl; intro s _
  apply Finset.prod_congr rfl; intro j _
  simp [flatCfg]

/-- Helper: `swapPerm` with identity separators equals the reversed list product of transpositions. -/
theorem swapPerm_one_eq_listProd {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ {M : ℕ} (edges : Fin M → α × α) (bits : Fin M → Bool),
      swapPerm (fun _ : Fin (M + 1) => (1 : Equiv.Perm α)) edges bits =
        ((List.finRange M).reverse.map
          (fun m => if bits m then Equiv.swap (edges m).1 (edges m).2 else 1)).prod
  | 0, _, _ => by simp [swapPerm]
  | M + 1, edges, bits => by
    simp only [swapPerm, mul_one]
    rw [swapPerm_one_eq_listProd (fun k => edges k.succ) (fun k => bits k.succ)]
    rw [List.finRange_succ, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, List.map_reverse, List.map_reverse, List.map_map]
    rfl

/-- `permOf d l N ω` equals `swapPerm` with identity separators on `stepEdges` and `flatCfg ω`. -/
theorem permOf_eq_swapPerm (d l N : ℕ) (ω : SwitchCfg d l N) :
    permOf d l N ω =
      swapPerm (fun _ => (1 : Equiv.Perm (X d l))) (stepEdges d l N) (flatCfg d l N ω) := by
  rw [swapPerm_one_eq_listProd]
  unfold permOf slicePerm
  let K := K_edge d l
  let f : Fin N → Fin K → Equiv.Perm (X d l) := fun s j =>
    if ω s j then step d l (edgeEnum d l j) else 1
  have hL : ((List.finRange N).map (fun s => ((List.finRange K).map (f s)).prod)).prod =
      ((List.finRange N).flatMap (fun s => (List.finRange K).map (f s))).prod := by
    have hgen : ∀ (L : List (Fin N)) (g : Fin N → List (Equiv.Perm (X d l))),
        (L.map (fun s => (g s).prod)).prod = (L.flatMap g).prod := by
      intro L g
      induction L with
      | nil => simp
      | cons a rest ih => simp [List.flatMap_cons, List.prod_append, ih]
    exact hgen (List.finRange N) (fun s => (List.finRange K).map (f s))
  rw [hL]
  congr 1
  have hlen1 : ((List.finRange N).flatMap (fun s => (List.finRange K).map (f s))).length = N * K := by
    rw [List.length_flatMap]; simp [List.sum_replicate]
  have hlen2 : ((List.finRange (N * K)).reverse.map (fun m : Fin (N * K) =>
      if flatCfg d l N ω m then Equiv.swap (stepEdges d l N m).1 (stepEdges d l N m).2 else 1)).length =
      N * K := by simp
  apply List.ext_getElem (hlen1.trans hlen2.symm)
  intro idx h1 h2
  have hidx : idx < N * K := hlen1 ▸ h1
  have hKpos : 0 < K := by
    by_cases hKz : K = 0
    · rw [hKz, mul_zero] at hidx; exact absurd hidx (Nat.not_lt_zero _)
    · omega
  let q : Fin N := ⟨idx / K, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
  let r : Fin K := ⟨idx % K, Nat.mod_lt idx hKpos⟩
  have hlhs : ((List.finRange N).flatMap (fun s => (List.finRange K).map (f s)))[idx]'h1 = f q r := by
    have hflat_eq : ∀ (n : ℕ) (g : Fin n → Fin K → Equiv.Perm (X d l)),
        (List.finRange n).flatMap (fun s => (List.finRange K).map (g s)) =
          (List.finRange (n * K)).map (fun t =>
            g ⟨t.val / K, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.isLt (Nat.mul_comm n K))⟩
              ⟨t.val % K, Nat.mod_lt t.val hKpos⟩) := by
      intro n
      induction n with
      | zero => intro g; simp
      | succ n' ih =>
        intro g
        rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, ih (fun s => g s.succ)]
        apply List.ext_getElem
        · simp [Nat.succ_mul]; ring
        · intro i hi1 hi2
          simp only [List.length_append, List.length_map, List.length_finRange] at hi1 hi2
          by_cases hlt : i < K
          · rw [List.getElem_append_left (by simp [hlt])]
            simp only [List.getElem_map, List.getElem_finRange]
            congr 1
            · ext; simp [Nat.div_eq_of_lt hlt]
            · ext; simp [Nat.mod_eq_of_lt hlt]
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
            congr 1
            · ext; simp only [Fin.val_succ, Fin.val_cast, Fin.val_mk]
              have hdiv : i / K = (i - K) / K + 1 := by
                conv_lhs => rw [show i = (i - K) + K by omega]
                rw [Nat.add_div_right _ hKpos]
              omega
            · ext; simp only [Fin.val_cast, Fin.val_mk]
              conv_rhs => rw [show i = (i - K) + K by omega]
              rw [Nat.add_mod_right]
    have hget : ((List.finRange N).flatMap (fun s => (List.finRange K).map (f s)))[idx]'h1 =
        ((List.finRange (N * K)).map (fun t =>
          f ⟨t.val / K, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.isLt (Nat.mul_comm N K))⟩
            ⟨t.val % K, Nat.mod_lt t.val hKpos⟩))[idx]'(by simp [hidx]) := by
      congr 1; exact hflat_eq N f
    rw [hget]
    simp [q, r]
  rw [hlhs]
  simp only [List.getElem_map, List.getElem_reverse, List.length_finRange, List.getElem_finRange]
  have hrev_eq : revProdEquiv N K (q, r) = ⟨N * K - 1 - idx, by omega⟩ := by
    ext
    simp only [revProdEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Fin.revPerm_apply, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_rev, q, r]
    have hdm : K * (idx / K) + idx % K = idx := Nat.div_add_mod idx K
    have hqle : idx / K + 1 ≤ N := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hrle : idx % K + 1 ≤ K := Nat.mod_lt idx hKpos
    have h1le : 1 ≤ N * K := by omega
    have hidxle : idx ≤ N * K - 1 := by omega
    zify [hqle, hrle, h1le, hidxle]
    have : (K : ℤ) * ((idx / K : ℕ) : ℤ) + ((idx % K : ℕ) : ℤ) = (idx : ℤ) := by exact_mod_cast hdm
    nlinarith
  have hsymm : (revProdEquiv N K).symm ⟨N * K - 1 - idx, by omega⟩ = (q, r) := by
    rw [← hrev_eq, Equiv.symm_apply_apply]
  simp only [flatCfg, stepEdges, Equiv.coe_fn_mk, K]
  change (if ω q r then step d l (edgeEnum d l r) else 1) =
    if ω ((revProdEquiv N K).symm ⟨N * K - 1 - idx, by omega⟩).1
         ((revProdEquiv N K).symm ⟨N * K - 1 - idx, by omega⟩).2
    then Equiv.swap (edgePair d l (edgeEnum d l ((revProdEquiv N K).symm ⟨N * K - 1 - idx, by omega⟩).2)).1
                    (edgePair d l (edgeEnum d l ((revProdEquiv N K).symm ⟨N * K - 1 - idx, by omega⟩).2)).2
    else 1
  rw [hsymm]
  rfl

/-- `TorusModel.len` equals `CyclicFourierFejer.cycleLen`. -/
theorem len_eq_cycleLen (d l : ℕ) (σ : Equiv.Perm (X d l)) (x : X d l) :
    len d l σ x = cycleLen σ x := by
  have ⟨hpos, _, hper, hmin⟩ := len_spec d l σ x
  have hcpos := cycleLen_pos σ x
  have hcper : (σ : X d l → X d l)^[cycleLen σ x] x = x := Function.iterate_minimalPeriod
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    exact hmin (cycleLen σ x) hcpos hgt hcper
  · exact Function.IsPeriodicPt.minimalPeriod_le hpos hper

end Flattening

section SoftPinsAndEq5

/-- Soft-pin Bernoulli(`q`) configuration on the torus seam `X d l`. -/
abbrev SoftCfg (d l : ℕ) : Type := X d l → Bool

/-- Product Bernoulli(`q`) weight on soft-pin configurations. -/
def softWeight (d l : ℕ) (q : ℝ) (ξ : SoftCfg d l) : ℝ :=
  ∏ x : X d l, if ξ x then q else 1 - q

theorem softWeight_nonneg (d l : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ξ : SoftCfg d l) :
    0 ≤ softWeight d l q ξ := by
  unfold softWeight
  apply Finset.prod_nonneg; intro x _; split_ifs <;> linarith

theorem sum_softWeight_eq_one (d l : ℕ) (q : ℝ) :
    ∑ ξ : SoftCfg d l, softWeight d l q ξ = 1 := by
  unfold softWeight
  rw [← Fintype.prod_sum (fun (_ : X d l) (b : Bool) => if b then q else 1 - q)]
  apply Finset.prod_eq_one; intro x _; simp

/-- Joint product weight on `(ω, ξ) : SwitchCfg d l N × SoftCfg d l`. -/
def jointWeight (d l N : ℕ) (p q : ℝ) (cfg : SwitchCfg d l N × SoftCfg d l) : ℝ :=
  bernWeight d l N p cfg.1 * softWeight d l q cfg.2

theorem jointWeight_nonneg (d l N : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (cfg : SwitchCfg d l N × SoftCfg d l) :
    0 ≤ jointWeight d l N p q cfg :=
  mul_nonneg (bernWeight_nonneg d l N p hp0 hp1 cfg.1) (softWeight_nonneg d l hq0 hq1 cfg.2)

theorem sum_jointWeight_eq_one (d l N : ℕ) (p q : ℝ) :
    ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [jointWeight, ← Finset.mul_sum, sum_softWeight_eq_one, mul_one, sum_bernWeight_eq_one]

/-- Seam blocked vertices `ℬ_E`: vertices whose entire cycle under `σ` avoids soft pins `ξ`. -/
noncomputable def blockedSeam (d l : ℕ) (σ : Equiv.Perm (X d l)) (ξ : SoftCfg d l) :
    Finset (X d l) :=
  univ.filter (fun x => ∀ y ∈ cycleFinset σ x, ξ y = false)

theorem mem_blockedSeam_iff (d l : ℕ) (σ : Equiv.Perm (X d l)) (ξ : SoftCfg d l) (x : X d l) :
    x ∈ blockedSeam d l σ ξ ↔ ∀ y ∈ cycleFinset σ x, ξ y = false := by
  simp [blockedSeam]

/-- Soft-pin marginal probability that `T ⊆ blockedSeam d l σ ξ` given fixed `σ`. -/
theorem sum_softWeight_subset_blockedSeam (d l : ℕ) (σ : Equiv.Perm (X d l))
    (T : Finset (X d l)) (q : ℝ) :
    ∑ ξ : SoftCfg d l, (if T ⊆ blockedSeam d l σ ξ then softWeight d l q ξ else 0) =
      ∏ C ∈ (permCycles σ).filter (fun C => ¬ Disjoint C T), (1 - q) ^ C.card := by
  classical
  let hitCyc : Finset (Finset (X d l)) := (permCycles σ).filter (fun C => ¬ Disjoint C T)
  let U : Finset (X d l) := hitCyc.biUnion id
  have hiff : ∀ ξ : SoftCfg d l, T ⊆ blockedSeam d l σ ξ ↔ ∀ y ∈ U, ξ y = false := by
    intro ξ
    constructor
    · intro hsub y hyU
      rcases mem_biUnion.mp hyU with ⟨C, hChit, hyC⟩
      have hC := (mem_filter.mp hChit).1
      have hnd := (mem_filter.mp hChit).2
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨x, hxC, hxT⟩
      have hCeq : cycleFinset σ x = C := by
        rcases mem_image.mp hC with ⟨r, _, rfl⟩
        exact cycleFinset_eq_of_mem σ hxC
      exact ((mem_blockedSeam_iff d l σ ξ x).mp (hsub hxT)) y (hCeq.symm ▸ hyC)
    · intro hall x hxT
      rw [mem_blockedSeam_iff]
      intro y hyx
      apply hall y
      refine mem_biUnion.mpr ⟨cycleFinset σ x, mem_filter.mpr ⟨mem_image.mpr ⟨x, mem_univ x, rfl⟩, ?_⟩, hyx⟩
      rw [Finset.not_disjoint_iff]
      exact ⟨x, mem_cycleFinset_self σ x, hxT⟩
  have hsum_U : ∑ ξ : SoftCfg d l, (if ∀ y ∈ U, ξ y = false then softWeight d l q ξ else 0) =
      (1 - q) ^ U.card := by
    have hprod : ∑ ξ : SoftCfg d l, ∏ x : X d l,
        (if x ∈ U then (if ξ x = false then 1 - q else 0) else (if ξ x then q else 1 - q)) =
        ∏ x : X d l, (if x ∈ U then 1 - q else 1) := by
      rw [← Fintype.prod_sum (fun (x : X d l) (b : Bool) =>
        if x ∈ U then (if b = false then 1 - q else 0) else (if b then q else 1 - q))]
      apply Finset.prod_congr rfl
      intro x _
      by_cases hx : x ∈ U <;> simp [hx, Fintype.sum_bool]
    have hmatch : ∀ ξ : SoftCfg d l,
        (if ∀ y ∈ U, ξ y = false then softWeight d l q ξ else 0) =
          ∏ x : X d l, (if x ∈ U then (if ξ x = false then 1 - q else 0) else (if ξ x then q else 1 - q)) := by
      intro ξ
      by_cases hall : ∀ y ∈ U, ξ y = false
      · rw [if_pos hall]
        unfold softWeight
        apply Finset.prod_congr rfl
        intro x _
        by_cases hx : x ∈ U
        · simp [hx, hall x hx]
        · simp [hx]
      · rw [if_neg hall]
        push Not at hall
        rcases hall with ⟨y, hyU, hyt⟩
        symm
        apply Finset.prod_eq_zero (mem_univ y)
        simp [hyU, hyt]
    simp_rw [hmatch]
    rw [hprod]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 2
    ext x; simp
  simp_rw [hiff]
  rw [hsum_U]
  have hcard : U.card = ∑ C ∈ hitCyc, C.card := by
    exact Finset.card_biUnion (fun C₁ h1 C₂ h2 hne =>
      permCycles_disjoint σ (mem_filter.mp h1).1 (mem_filter.mp h2).1 hne)
  rw [hcard, Finset.prod_pow_eq_pow_sum]

/-- Partial permutation of the first `k` slices (in forward application order: slices `N-1` down to `N-k`). -/
noncomputable def partialSlicePerm (d l N : ℕ) (ω : SwitchCfg d l N) (k : ℕ) :
    Equiv.Perm (X d l) :=
  (((List.finRange N).drop (N - k)).map (slicePerm d l N ω)).prod

theorem partialSlicePerm_zero (d l N : ℕ) (ω : SwitchCfg d l N) :
    partialSlicePerm d l N ω 0 = 1 := by
  unfold partialSlicePerm
  have hdrop : (List.finRange N).drop (N - 0) = [] := by
    rw [Nat.sub_zero, List.drop_eq_nil_iff, List.length_finRange]
  rw [hdrop, List.map_nil, List.prod_nil]

theorem partialSlicePerm_full (d l N : ℕ) (ω : SwitchCfg d l N) :
    partialSlicePerm d l N ω N = permOf d l N ω := by
  unfold partialSlicePerm permOf
  simp

/-- Cyclic shift of slices by `k`: moves slice `s` to `(s + k) % N`. -/
def shiftSlices (d l N : ℕ) (hN : 0 < N) (k : ℕ) (ω : SwitchCfg d l N) : SwitchCfg d l N :=
  fun s j => ω ⟨(s.val + k) % N, Nat.mod_lt _ hN⟩ j

theorem bernWeight_shiftSlices (d l N : ℕ) (hN : 0 < N) (k : ℕ) (p : ℝ) (ω : SwitchCfg d l N) :
    bernWeight d l N p (shiftSlices d l N hN k ω) = bernWeight d l N p ω := by
  unfold bernWeight shiftSlices
  let e : Fin N ≃ Fin N :=
    { toFun := fun s => ⟨(s.val + k) % N, Nat.mod_lt _ hN⟩
      invFun := fun s => ⟨(s.val + (N - k % N)) % N, Nat.mod_lt _ hN⟩
      left_inv := fun s => by
        ext; dsimp only
        rw [Nat.mod_add_mod, add_assoc]
        have hdm := Nat.div_add_mod k N
        have hklt : k % N < N := Nat.mod_lt k hN
        have hsum : s.val + (k + (N - k % N)) = s.val + N * (k / N + 1) := by
          have hmul : N * (k / N + 1) = N * (k / N) + N := Nat.mul_succ N (k / N)
          omega
        rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
      right_inv := fun s => by
        ext; dsimp only
        rw [Nat.mod_add_mod, add_assoc]
        have hdm := Nat.div_add_mod k N
        have hklt : k % N < N := Nat.mod_lt k hN
        have hsum : s.val + ((N - k % N) + k) = s.val + N * (k / N + 1) := by
          have hmul : N * (k / N + 1) = N * (k / N) + N := Nat.mul_succ N (k / N)
          omega
        rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt] }
  exact Equiv.prod_comp e (fun s => ∏ j : Fin (d * V d l), if ω s j then p else 1 - p)

theorem permOf_shiftSlices_eq_conj (d l N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k ≤ N)
    (ω : SwitchCfg d l N) :
    permOf d l N (shiftSlices d l N hN (N - k) ω) =
      partialSlicePerm d l N ω k * permOf d l N ω * (partialSlicePerm d l N ω k)⁻¹ := by
  unfold permOf partialSlicePerm
  let L := (List.finRange N).map (slicePerm d l N ω)
  have hsplit : L = L.take (N - k) ++ L.drop (N - k) := (List.take_append_drop (N - k) L).symm
  have hdrop_map : L.drop (N - k) = ((List.finRange N).drop (N - k)).map (slicePerm d l N ω) := by
    simp [L, List.map_drop]
  have hshift_list : (List.finRange N).map (slicePerm d l N (shiftSlices d l N hN (N - k) ω)) =
      L.drop (N - k) ++ L.take (N - k) := by
    have hlen1 : ((List.finRange N).map (slicePerm d l N (shiftSlices d l N hN (N - k) ω))).length = N := by
      simp
    have hlen2 : (L.drop (N - k) ++ L.take (N - k)).length = N := by
      simp only [List.length_append, List.length_drop, List.length_take, L, List.length_map,
        List.length_finRange]
      omega
    apply List.ext_getElem (hlen1.trans hlen2.symm)
    intro i h1 h2
    have hi : i < N := by simp at h1; exact h1
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hslice_eq : slicePerm d l N (shiftSlices d l N hN (N - k) ω) ⟨i, hi⟩ =
        slicePerm d l N ω ⟨(i + (N - k)) % N, Nat.mod_lt _ hN⟩ := rfl
    rw [hslice_eq]
    by_cases hlt : i < k
    · have hlen_d : (L.drop (N - k)).length = k := by
        simp only [List.length_drop, L, List.length_map, List.length_finRange]; omega
      rw [List.getElem_append_left (by omega)]
      simp only [List.getElem_drop, L, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      congr 1
      ext; dsimp only
      rw [Nat.mod_eq_of_lt (by omega), add_comm]
    · have hlen_d : (L.drop (N - k)).length = k := by
        simp only [List.length_drop, L, List.length_map, List.length_finRange]; omega
      rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_take, L, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      congr 1
      ext; dsimp only
      have hmod : (i + (N - k)) % N = (i - k + N) % N := by congr 1; omega
      rw [hmod, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), hlen_d]
  rw [hshift_list, List.prod_append, ← hdrop_map]
  have hLprod : L.prod = (L.take (N - k)).prod * (L.drop (N - k)).prod := by
    conv_lhs => rw [hsplit, List.prod_append]
  change (L.drop (N - k)).prod * (L.take (N - k)).prod =
    (L.drop (N - k)).prod * L.prod * ((L.drop (N - k)).prod)⁻¹
  rw [hLprod]
  group

/-- Blocked vertices at slice `k` (`0 ≤ k ≤ N`): image of `blockedSeam` under `partialSlicePerm`. -/
noncomputable def blockedAtSlice (d l N : ℕ) (ω : SwitchCfg d l N) (ξ : SoftCfg d l) (k : ℕ) :
    Finset (X d l) :=
  (blockedSeam d l (permOf d l N ω) ξ).image (partialSlicePerm d l N ω k)

/-- Cyclic slice-shift invariance: for any `0 ≤ k ≤ N` and any `T`,
`P(T ⊆ blockedAtSlice ω ξ k) = P(T ⊆ blockedSeam ω ξ)`. -/
theorem prob_subset_blockedAtSlice_eq (d l N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k ≤ N)
    (p q : ℝ) (T : Finset (X d l)) :
    (∑ cfg : SwitchCfg d l N × SoftCfg d l,
        if T ⊆ blockedAtSlice d l N cfg.1 cfg.2 k then jointWeight d l N p q cfg else 0) =
      ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        if T ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 then jointWeight d l N p q cfg else 0 := by
  -- Bijection `(ω, ξ) ↦ (shiftSlices (N - k) ω, ξ ∘ (partialSlicePerm ω k)⁻¹)`!
  let sh : SwitchCfg d l N ≃ SwitchCfg d l N :=
    { toFun := shiftSlices d l N hN (N - k)
      invFun := shiftSlices d l N hN (k % N)
      left_inv := fun ω => by
        funext s j
        simp only [shiftSlices]
        congr 1; ext; dsimp only
        rw [Nat.mod_add_mod, add_assoc]
        have h1 : (s.val + (k % N + (N - k))) % N = s.val := by
          by_cases hkN : k = N
          · subst hkN; simp [Nat.mod_eq_of_lt s.isLt]
          · have hlt : k < N := by omega
            rw [Nat.mod_eq_of_lt hlt, show k + (N - k) = N by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt s.isLt]
        exact h1
      right_inv := fun ω => by
        funext s j
        simp only [shiftSlices]
        congr 1; ext; dsimp only
        rw [Nat.mod_add_mod, add_assoc]
        by_cases hkN : k = N
        · subst hkN; simp [Nat.mod_eq_of_lt s.isLt]
        · have hlt : k < N := by omega
          rw [Nat.mod_eq_of_lt hlt, show (N - k) + k = N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt s.isLt] }
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  conv_rhs => rw [← Equiv.sum_comp sh]
  apply Finset.sum_congr rfl
  intro ω _
  let τ : Equiv.Perm (X d l) := partialSlicePerm d l N ω k
  let eξ : SoftCfg d l ≃ SoftCfg d l :=
    { toFun := fun ξ x => ξ (τ⁻¹ x)
      invFun := fun ξ x => ξ (τ x)
      left_inv := fun ξ => by funext x; simp
      right_inv := fun ξ => by funext x; simp }
  conv_rhs => rw [← Equiv.sum_comp eξ]
  apply Finset.sum_congr rfl
  intro ξ _
  have hw : jointWeight d l N p q (sh ω, eξ ξ) = jointWeight d l N p q (ω, ξ) := by
    simp only [jointWeight, sh, eξ, Equiv.coe_fn_mk, bernWeight_shiftSlices]
    congr 1
    unfold softWeight
    exact Equiv.prod_comp τ⁻¹ (fun x => if ξ x then q else 1 - q)
  have hcyc : ∀ x : X d l, cycleFinset (permOf d l N (sh ω)) (τ x) = (cycleFinset (permOf d l N ω) x).image τ := by
    intro x
    have hconj : permOf d l N (sh ω) = τ * permOf d l N ω * τ⁻¹ :=
      permOf_shiftSlices_eq_conj d l N hN k hk ω
    have hiter : ∀ m : ℕ, ((permOf d l N (sh ω) : X d l → X d l)^[m]) (τ x) =
        τ (((permOf d l N ω : X d l → X d l)^[m]) x) := by
      intro m
      induction m with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hconj]
        simp
    ext y
    rw [mem_cycleFinset_iff_exists_iterate, mem_image]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨((permOf d l N ω : X d l → X d l)^[m]) x,
        (mem_cycleFinset_iff_exists_iterate _ _ _).mpr ⟨m, rfl⟩, (hiter m).symm⟩
    · rintro ⟨z, hz, rfl⟩
      rcases (mem_cycleFinset_iff_exists_iterate _ _ _).mp hz with ⟨m, rfl⟩
      exact ⟨m, hiter m⟩
  have hset : blockedSeam d l (permOf d l N (sh ω)) (eξ ξ) = blockedAtSlice d l N ω ξ k := by
    ext z
    simp only [blockedSeam, blockedAtSlice, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hz
      refine ⟨τ⁻¹ z, ?_, Equiv.apply_symm_apply τ z⟩
      intro y hy
      have hy' : τ y ∈ cycleFinset (permOf d l N (sh ω)) z := by
        have hcz := hcyc (τ⁻¹ z)
        have hinvz : τ (τ⁻¹ z) = z := by simp
        rw [hinvz] at hcz
        rw [hcz]
        exact mem_image_of_mem _ hy
      have hval := hz (τ y) hy'
      simpa [eξ] using hval
    · rintro ⟨x, hx, rfl⟩
      intro y hy
      rw [hcyc x] at hy
      rcases mem_image.mp hy with ⟨w, hw, rfl⟩
      simpa [eξ] using hx w hw
  rw [hw, hset]

/-- Shorthand for the torus layered switch network with hard pins `T` at layer `0`. -/
private noncomputable abbrev torusLayeredNet (d l N : ℕ) (T : Finset (X d l)) :
    SwitchNetwork ((Fin (M_steps d l N + 1) × X d l) ⊕ X d l) (M_steps d l N + Fintype.card (X d l)) :=
  layeredSwitchNetwork (stepEdges d l N) (stepEdges_ne d l N)
    (fun _ : Fin (M_steps d l N + 1) => (1 : Equiv.Perm (X d l))) (0 : Fin (M_steps d l N + 1)) T

/-- Equivalence between `(SwitchCfg d l N × SoftCfg d l)` and `Cfg (M_steps d l N + card (X d l))`. -/
private noncomputable def torusCfgEquiv (d l N : ℕ) :
    (SwitchCfg d l N × SoftCfg d l) ≃ Cfg (M_steps d l N + Fintype.card (X d l)) :=
  let M := M_steps d l N
  let eX : Fin (Fintype.card (X d l)) ≃ X d l := (Fintype.equivFin (X d l)).symm
  { toFun := fun ⟨ω, ξ⟩ k =>
      if h : k.val < M then flatCfg d l N ω ⟨k.val, h⟩
      else ξ (eX ⟨k.val - M, by omega⟩)
    invFun := fun c =>
      ((flatCfg d l N).symm (fun m => c ⟨m.val, by omega⟩),
       fun x => c ⟨M + (eX.symm x).val, by omega⟩)
    left_inv := fun ⟨ω, ξ⟩ => by
      refine Prod.ext ?_ ?_
      · dsimp only
        have hfun : (fun m : Fin M => if h : m.val < M then flatCfg d l N ω ⟨m.val, h⟩
            else ξ (eX ⟨m.val - M, by omega⟩)) = flatCfg d l N ω := by
          funext m; simp [m.isLt]
        rw [hfun, Equiv.symm_apply_apply]
      · funext x; dsimp only
        have hnot : ¬ (M + (eX.symm x).val < M) := by omega
        rw [dif_neg hnot]
        have hidx : (⟨M + (eX.symm x).val - M, by omega⟩ : Fin (Fintype.card (X d l))) = eX.symm x := by
          ext; dsimp only; omega
        rw [hidx, Equiv.apply_symm_apply]
    right_inv := fun c => by
      funext k; dsimp only
      by_cases hk : k.val < M
      · simp [hk]
      · rw [dif_neg hk]
        simp only [Equiv.symm_apply_apply]
        congr 1; ext; dsimp only; omega }

/-- Partial forward permutation of the first `m` chronological switches (`0 ≤ m ≤ M_steps`). -/
private noncomputable def initStepPerm (d l N : ℕ) (ω : SwitchCfg d l N) :
    ℕ → Equiv.Perm (X d l)
  | 0 => 1
  | m + 1 =>
    if hm : m < M_steps d l N then
      (if flatCfg d l N ω ⟨m, hm⟩ then
        Equiv.swap (stepEdges d l N ⟨m, hm⟩).1 (stepEdges d l N ⟨m, hm⟩).2 else 1) *
        initStepPerm d l N ω m
    else initStepPerm d l N ω m

private lemma initStepPerm_full (d l N : ℕ) (ω : SwitchCfg d l N) :
    initStepPerm d l N ω (M_steps d l N) = permOf d l N ω := by
  rw [permOf_eq_swapPerm, swapPerm_one_eq_listProd]
  let M := M_steps d l N
  have hgen : ∀ m : ℕ, m ≤ M →
      initStepPerm d l N ω m =
        (((List.finRange M).take m).reverse.map
          (fun k => if flatCfg d l N ω k then
            Equiv.swap (stepEdges d l N k).1 (stepEdges d l N k).2 else 1)).prod := by
    intro m
    induction m with
    | zero => intro _; simp [initStepPerm]
    | succ k ih =>
      intro hk
      have hlt : k < M_steps d l N := hk
      simp only [initStepPerm, hlt, ↓reduceDIte]
      rw [ih (Nat.le_of_succ_le hk)]
      have htake : (List.finRange M).take (k + 1) = (List.finRange M).take k ++ [⟨k, hlt⟩] := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left hk, Nat.min_eq_left (Nat.le_of_succ_le hk)]
        · intro i h1 h2
          simp only [List.getElem_take, List.getElem_finRange]
          by_cases hik : i < k
          · rw [List.getElem_append_left (by simp [Nat.min_eq_left (Nat.le_of_succ_le hk)]; exact hik)]
            simp
          · have hieq : i = k := by
              simp only [List.length_take, List.length_finRange, Nat.min_eq_left hk] at h1; omega
            subst hieq
            rw [List.getElem_append_right (by simp [Nat.min_eq_left (Nat.le_of_succ_le hk)])]
            simp [Nat.min_eq_left (Nat.le_of_succ_le hk)]
      rw [htake, List.reverse_append, List.reverse_singleton, List.map_append,
        List.map_singleton, List.prod_append, List.prod_singleton]
  have hM := hgen M le_rfl
  have htakeM : (List.finRange M).take M = List.finRange M := by
    rw [List.take_of_length_le]; simp
  rwa [htakeM] at hM

private lemma torusLayered_step_in (d l N : ℕ) (T : Finset (X d l))
    (cfg : SwitchCfg d l N × SoftCfg d l) (m : ℕ) (hm : m < M_steps d l N) (x : X d l) :
    (torusLayeredNet d l N T).stepPerm (torusCfgEquiv d l N cfg) (Sum.inl (⟨m, by omega⟩, x)) =
      Sum.inl (⟨m + 1, by omega⟩,
        (if flatCfg d l N cfg.1 ⟨m, hm⟩ then
          Equiv.swap (stepEdges d l N ⟨m, hm⟩).1 (stepEdges d l N ⟨m, hm⟩).2 else 1) x) := by
  rcases cfg with ⟨ω, ξ⟩
  let M := M_steps d l N
  let netS := torusLayeredNet d l N T
  rw [SwitchNetwork.stepPerm_apply]
  have hsw : netS.switchStepFun (torusCfgEquiv d l N (ω, ξ)) (Sum.inl (⟨m, by omega⟩, x)) =
      Sum.inl (⟨m, by omega⟩,
        (if flatCfg d l N ω ⟨m, hm⟩ then
          Equiv.swap (stepEdges d l N ⟨m, hm⟩).1 (stepEdges d l N ⟨m, hm⟩).2 else 1) x) := by
    unfold SwitchNetwork.switchStepFun
    let k₀ : Fin (M + Fintype.card (X d l)) := ⟨m, by omega⟩
    by_cases hx1 : x = (stepEdges d l N ⟨m, hm⟩).1
    · have hps : netS.portSwitch (Sum.inl (⟨m, by omega⟩, x)) = some k₀ := by
        rw [SwitchNetwork.portSwitch_eq_some_iff]
        left; simp [netS, torusLayeredNet, layeredSwitchNetwork, k₀, hm, hx1]
      rw [hps]
      simp only [torusCfgEquiv, Equiv.coe_fn_mk, k₀, hm, ↓reduceDIte]
      by_cases hb : flatCfg d l N ω ⟨m, hm⟩ = true
      · simp [hb, hx1, SwitchNetwork.otherPort, netS, torusLayeredNet, layeredSwitchNetwork, hm]
      · simp [hb]
    · by_cases hx2 : x = (stepEdges d l N ⟨m, hm⟩).2
      · have hps : netS.portSwitch (Sum.inl (⟨m, by omega⟩, x)) = some k₀ := by
          rw [SwitchNetwork.portSwitch_eq_some_iff]
          right; simp [netS, torusLayeredNet, layeredSwitchNetwork, k₀, hm, hx2]
        rw [hps]
        simp only [torusCfgEquiv, Equiv.coe_fn_mk, k₀, hm, ↓reduceDIte]
        by_cases hb : flatCfg d l N ω ⟨m, hm⟩ = true
        · simp [hb, hx2, SwitchNetwork.otherPort, netS, torusLayeredNet, layeredSwitchNetwork, hm,
            (stepEdges_ne d l N ⟨m, hm⟩).symm]
        · simp [hb]
      · have hps : netS.portSwitch (Sum.inl (⟨m, by omega⟩, x)) = none := by
          cases h : netS.portSwitch (Sum.inl (⟨m, by omega⟩, x)) with
          | none => rfl
          | some k =>
            exfalso
            have hk := (SwitchNetwork.portSwitch_eq_some_iff netS _ k).mp h
            dsimp only [netS, torusLayeredNet, layeredSwitchNetwork] at hk
            split_ifs at hk with hkm
            · rcases hk with h1 | h2
              · have hm_eq : k.val = m := (congrArg (fun z : Fin (M + 1) × X d l => z.1.val) (Sum.inl.inj h1)).symm
                have hx_eq : (stepEdges d l N ⟨k.val, hkm⟩).1 = x := (congrArg Prod.snd (Sum.inl.inj h1)).symm
                have hfeq : (⟨k.val, hkm⟩ : Fin M) = ⟨m, hm⟩ := Fin.ext hm_eq
                rw [hfeq] at hx_eq; exact hx1 hx_eq.symm
              · have hm_eq : k.val = m := (congrArg (fun z : Fin (M + 1) × X d l => z.1.val) (Sum.inl.inj h2)).symm
                have hx_eq : (stepEdges d l N ⟨k.val, hkm⟩).2 = x := (congrArg Prod.snd (Sum.inl.inj h2)).symm
                have hfeq : (⟨k.val, hkm⟩ : Fin M) = ⟨m, hm⟩ := Fin.ext hm_eq
                rw [hfeq] at hx_eq; exact hx2 hx_eq.symm
            · rcases hk with h1 | h2
              · have hfst := congrArg (fun z : Fin (M + 1) × X d l => z.1.val) (Sum.inl.inj h1)
                simp at hfst; omega
              · cases h2
        rw [hps]
        split_ifs
        · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
        · rfl
  change netS.wire (netS.switchStepFun (torusCfgEquiv d l N (ω, ξ)) (Sum.inl (⟨m, by omega⟩, x))) = _
  rw [hsw]
  simp [netS, torusLayeredNet, layeredSwitchNetwork, hm]

private lemma torusLayered_step_last (d l N : ℕ) (T : Finset (X d l))
    (cfg : SwitchCfg d l N × SoftCfg d l) (x : X d l) :
    (torusLayeredNet d l N T).stepPerm (torusCfgEquiv d l N cfg) (Sum.inl (Fin.last (M_steps d l N), x)) =
      if cfg.2 x then Sum.inr x else Sum.inl (0, x) := by
  rcases cfg with ⟨ω, ξ⟩
  let M := M_steps d l N
  let netS := torusLayeredNet d l N T
  let eX : Fin (Fintype.card (X d l)) ≃ X d l := (Fintype.equivFin (X d l)).symm
  rw [SwitchNetwork.stepPerm_apply]
  let k₀ : Fin (M + Fintype.card (X d l)) := ⟨M + (eX.symm x).val, by omega⟩
  have hnot : ¬ (k₀.val < M_steps d l N) := by dsimp [k₀, M]; omega
  have hsub : k₀.val - M_steps d l N = (eX.symm x).val := by dsimp [k₀, M]; omega
  have hps : netS.portSwitch (Sum.inl (Fin.last M, x)) = some k₀ := by
    rw [SwitchNetwork.portSwitch_eq_some_iff]
    left
    simp only [netS, torusLayeredNet, layeredSwitchNetwork, hnot, ↓reduceDIte]
    have hidx : (⟨k₀.val - M_steps d l N, by omega⟩ : Fin (Fintype.card (X d l))) = eX.symm x := Fin.ext hsub
    change Sum.inl (Fin.last M, x) =
      (Sum.inl (Fin.last M, eX ⟨k₀.val - M_steps d l N, by omega⟩) : (Fin (M + 1) × X d l) ⊕ X d l)
    rw [hidx, Equiv.apply_symm_apply]
  have hsw : netS.switchStepFun (torusCfgEquiv d l N (ω, ξ)) (Sum.inl (Fin.last M, x)) =
      if ξ x then Sum.inr x else Sum.inl (Fin.last M, x) := by
    unfold SwitchNetwork.switchStepFun
    rw [hps]; dsimp only
    have hcfg : torusCfgEquiv d l N (ω, ξ) k₀ = ξ x := by
      simp only [torusCfgEquiv, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
      have hidx : (⟨k₀.val - M_steps d l N, by omega⟩ : Fin (Fintype.card (X d l))) = eX.symm x := Fin.ext hsub
      change ξ (eX ⟨k₀.val - M_steps d l N, by omega⟩) = ξ x
      rw [hidx, Equiv.apply_symm_apply]
    rw [hcfg]
    by_cases hξ : ξ x = true
    · rw [if_pos hξ, if_pos hξ]
      unfold SwitchNetwork.otherPort
      simp only [netS, torusLayeredNet, layeredSwitchNetwork, hnot, ↓reduceDIte]
      have hidx : (⟨k₀.val - M_steps d l N, by omega⟩ : Fin (Fintype.card (X d l))) = eX.symm x := Fin.ext hsub
      have hxeq : (Fintype.equivFin (X d l)).symm ⟨k₀.val - M_steps d l N, by omega⟩ = x := by
        change eX ⟨k₀.val - M_steps d l N, by omega⟩ = x
        rw [hidx, Equiv.apply_symm_apply]
      rw [hxeq, if_pos rfl]
    · simp [hξ]
  change netS.wire (netS.switchStepFun (torusCfgEquiv d l N (ω, ξ)) (Sum.inl (Fin.last M, x))) = _
  rw [hsw]
  by_cases hξ : ξ x = true
  · simp [hξ, M, netS, torusLayeredNet, layeredSwitchNetwork]
  · simp [hξ, M, netS, torusLayeredNet, layeredSwitchNetwork]

private lemma torusLayered_walk_period (d l N : ℕ) (T : Finset (X d l))
    (cfg : SwitchCfg d l N × SoftCfg d l) (x : X d l) :
    (∀ r : ℕ, 0 < r → r ≤ M_steps d l N →
      ((torusLayeredNet d l N T).stepPerm (torusCfgEquiv d l N cfg))^[r] (Sum.inl (0, x)) ∉
        (torusLayeredNet d l N T).pins) ∧
    ((torusLayeredNet d l N T).stepPerm (torusCfgEquiv d l N cfg))^[M_steps d l N] (Sum.inl (0, x)) =
      Sum.inl (Fin.last (M_steps d l N), permOf d l N cfg.1 x) := by
  let M := M_steps d l N
  let netS := torusLayeredNet d l N T
  have hiter_m : ∀ (m : ℕ) (hm : m ≤ M),
      (netS.stepPerm (torusCfgEquiv d l N cfg))^[m] (Sum.inl (0, x)) =
        Sum.inl (⟨m, by omega⟩, initStepPerm d l N cfg.1 m x) := by
    intro m
    induction m with
    | zero => intro _; simp [initStepPerm]
    | succ k ih =>
      intro hk
      have hlt : k < M_steps d l N := hk
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk), torusLayered_step_in d l N T cfg k hlt]
      simp only [initStepPerm, hlt, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply]
  refine ⟨fun r hr0 hrM => ?_, ?_⟩
  · rw [hiter_m r hrM]
    simp only [netS, torusLayeredNet, layeredSwitchNetwork, mem_union, mem_image, mem_univ,
      true_and, not_or]
    constructor
    · rintro ⟨_, h⟩; cases h
    · rintro ⟨_, _, h⟩
      have h0 := congrArg (fun z : Fin (M + 1) × X d l => z.1.val) (Sum.inl.inj h)
      simp at h0; omega
  · rw [hiter_m M le_rfl, initStepPerm_full]
    rfl

private lemma torusLayered_nextPin_iff (d l N : ℕ) (T : Finset (X d l))
    (cfg : SwitchCfg d l N × SoftCfg d l) (x : X d l) (hxT : x ∈ T)
    (hp : Sum.inl (0, x) ∈ (torusLayeredNet d l N T).pins) :
    (torusLayeredNet d l N T).nextPin (torusCfgEquiv d l N cfg) ⟨Sum.inl (0, x), hp⟩ ∉
      layeredAuxPins (stepEdges d l N) (stepEdges_ne d l N)
        (fun _ : Fin (M_steps d l N + 1) => (1 : Equiv.Perm (X d l))) (0 : Fin (M_steps d l N + 1)) T ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ returnTimeTo (permOf d l N cfg.1) T x →
        cfg.2 ((permOf d l N cfg.1 : X d l → X d l)^[j] x) = false := by
  rcases cfg with ⟨ω, ξ⟩
  let M := M_steps d l N
  let netS := torusLayeredNet d l N T
  let E_pins := layeredAuxPins (stepEdges d l N) (stepEdges_ne d l N)
    (fun _ : Fin (M + 1) => (1 : Equiv.Perm (X d l))) (0 : Fin (M + 1)) T
  let p₀ : netS.pins := ⟨Sum.inl (0, x), hp⟩
  let σ := permOf d l N ω
  let rT := returnTimeTo σ T x
  have hrT_pos : 0 < rT := returnTimeTo_pos_of_mem σ hxT
  have hex_ret : ∃ k : ℕ, 0 < k ∧ (σ : X d l → X d l)^[k] x ∈ T :=
    ⟨cycleLen σ x, cycleLen_pos σ x, by unfold cycleLen; rw [Function.iterate_minimalPeriod]; exact hxT⟩
  have hrT_mem : (σ : X d l → X d l)^[rT] x ∈ T := by
    simp only [rT, returnTimeTo, dif_pos hex_ret]; exact (Nat.find_spec hex_ret).2
  have hrT_min : ∀ j : ℕ, 0 < j → j < rT → (σ : X d l → X d l)^[j] x ∉ T := by
    intro j hj0 hjlt
    simp only [rT, returnTimeTo, dif_pos hex_ret] at hjlt
    intro hjT; exact Nat.find_min hex_ret hjlt ⟨hj0, hjT⟩
  have hfull : ∀ y : X d l,
      (netS.stepPerm (torusCfgEquiv d l N (ω, ξ)))^[M + 1] (Sum.inl (0, y)) =
        if ξ (σ y) then Sum.inr (σ y) else Sum.inl (0, σ y) := by
    intro y
    rw [Function.iterate_succ_apply', (torusLayered_walk_period d l N T (ω, ξ) y).2,
      torusLayered_step_last]
  have hperiods : ∀ k : ℕ, (∀ j, 1 ≤ j → j ≤ k → ξ ((σ : X d l → X d l)^[j] x) = false) →
      (netS.stepPerm (torusCfgEquiv d l N (ω, ξ)))^[k * (M + 1)] (Sum.inl (0, x)) =
        Sum.inl (0, (σ : X d l → X d l)^[k] x) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k' ih =>
      intro hall
      rw [show (k' + 1) * (M + 1) = (M + 1) + k' * (M + 1) by ring, Function.iterate_add_apply,
        ih (fun j h1 h2 => hall j h1 (by omega)), hfull]
      have hfalse : ξ (σ ((σ : X d l → X d l)^[k'] x)) = false := by
        rw [← Function.iterate_succ_apply' (σ : X d l → X d l) k' x]
        exact hall (k' + 1) (by omega) le_rfl
      rw [hfalse, if_neg Bool.false_ne_true, Function.iterate_succ_apply']
  have hnotpin_between : ∀ k : ℕ, k < rT →
      (∀ j, 1 ≤ j → j ≤ k → ξ ((σ : X d l → X d l)^[j] x) = false) →
      ∀ step : ℕ, 0 < step → step ≤ k * (M + 1) + M →
        (netS.stepPerm (torusCfgEquiv d l N (ω, ξ)))^[step] (Sum.inl (0, x)) ∉ netS.pins := by
    intro k hk hall step hstep0 hstep_le
    let q_s := step / (M + 1)
    let rem := step % (M + 1)
    have hdecomp : step = rem + q_s * (M + 1) := by
      have hdm := Nat.div_add_mod step (M + 1)
      have hmul : (M + 1) * q_s = q_s * (M + 1) := Nat.mul_comm _ _
      dsimp only [q_s, rem] at hmul ⊢; omega
    have hq_le : q_s ≤ k := by
      have hlt : step < (k + 1) * (M + 1) := by
        have : (k + 1) * (M + 1) = k * (M + 1) + (M + 1) := by ring
        omega
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (Nat.mul_comm _ _)))
    rw [hdecomp, Function.iterate_add_apply,
      hperiods q_s (fun j h1 h2 => hall j h1 (le_trans h2 hq_le))]
    by_cases hrem0 : rem = 0
    · have hq0 : 0 < q_s := by
        by_contra hqle
        have hqz : q_s = 0 := Nat.eq_zero_of_not_pos hqle
        rw [hrem0, hqz] at hdecomp; simp at hdecomp; omega
      have hqlt : q_s < rT := lt_of_le_of_lt hq_le hk
      rw [hrem0, Function.iterate_zero_apply]
      simp only [netS, torusLayeredNet, layeredSwitchNetwork, mem_union, mem_image, mem_univ,
        true_and, not_or]
      constructor
      · rintro ⟨_, h⟩; cases h
      · rintro ⟨y, hyT, h⟩; cases h; exact hrT_min q_s hq0 hqlt hyT
    · have hrem_lt : rem < M + 1 := Nat.mod_lt step (Nat.succ_pos M)
      exact (torusLayered_walk_period d l N T (ω, ξ) ((σ : X d l → X d l)^[q_s] x)).1 rem
        (by omega) (by change rem ≤ M; omega)
  constructor
  · intro hnotE
    by_contra hex_t
    push Not at hex_t
    have hex_nat : ∃ j : ℕ, 1 ≤ j ∧ j ≤ rT ∧ ξ ((σ : X d l → X d l)^[j] x) = true := by
      rcases hex_t with ⟨j, h1, h2, hj⟩
      cases hξ : ξ ((σ : X d l → X d l)^[j] x) with
      | false => exact absurd hξ hj
      | true => exact ⟨j, h1, h2, hξ⟩
    let j₀ := Nat.find hex_nat
    have hj₀_spec := Nat.find_spec hex_nat
    have hprev : ∀ j, 1 ≤ j → j ≤ j₀ - 1 → ξ ((σ : X d l → X d l)^[j] x) = false := by
      intro j h1 h2
      cases hξ : ξ ((σ : X d l → X d l)^[j] x) with
      | false => rfl
      | true =>
        exfalso
        have hlt : j < j₀ := by omega
        exact Nat.find_min hex_nat hlt ⟨h1, by omega, hξ⟩
    have hhit_at : (netS.stepPerm (torusCfgEquiv d l N (ω, ξ)))^[j₀ * (M + 1)] (Sum.inl (0, x)) =
        Sum.inr ((σ : X d l → X d l)^[j₀] x) := by
      have hmul_eq : j₀ * (M + 1) = (M + 1) + (j₀ - 1) * (M + 1) := by
        have h1 : j₀ = (j₀ - 1) + 1 := by omega
        conv_lhs => rw [h1]
        ring
      rw [hmul_eq, Function.iterate_add_apply, hperiods (j₀ - 1) hprev, hfull]
      have hstep_eq : σ ((σ : X d l → X d l)^[j₀ - 1] x) = (σ : X d l → X d l)^[j₀] x := by
        rw [← Function.iterate_succ_apply' (σ : X d l → X d l) (j₀ - 1) x, show (j₀ - 1).succ = j₀ by omega]
      rw [hstep_eq, hj₀_spec.2.2, if_pos rfl]
    have hht_eq : hitTime (netS.stepPerm (torusCfgEquiv d l N (ω, ξ))) netS.pins p₀ = j₀ * (M + 1) := by
      apply hitTime_eq_of_spec
      · exact Nat.mul_pos (by omega) (Nat.succ_pos M)
      · change (netS.stepPerm (torusCfgEquiv d l N (ω, ξ)))^[j₀ * (M + 1)] (Sum.inl (0, x)) ∈ netS.pins
        rw [hhit_at]
        exact mem_union_left _ (mem_image.mpr ⟨_, mem_univ _, rfl⟩)
      · intro k hk0 hklt
        have hkle : k ≤ (j₀ - 1) * (M + 1) + M := by
          have h1 : j₀ = (j₀ - 1) + 1 := by omega
          have h2 : j₀ * (M + 1) = (j₀ - 1) * (M + 1) + (M + 1) := by
            conv_lhs => rw [h1]
            ring
          omega
        exact hnotpin_between (j₀ - 1) (by omega) hprev k hk0 hkle
    have hnext_val : (netS.nextPin (torusCfgEquiv d l N (ω, ξ)) p₀).1 =
        Sum.inr ((σ : X d l → X d l)^[j₀] x) := by
      unfold SwitchNetwork.nextPin
      rw [firstReturnPerm_apply_val, hht_eq]
      exact hhit_at
    apply hnotE
    change (netS.nextPin (torusCfgEquiv d l N (ω, ξ)) p₀) ∈ E_pins
    dsimp only [E_pins, layeredAuxPins]
    rw [Finset.mem_filter]
    exact ⟨mem_univ _, by rw [hnext_val]; rfl⟩
  · intro hall
    change ∀ j : ℕ, 1 ≤ j → j ≤ rT → ξ ((σ : X d l → X d l)^[j] x) = false at hall
    have hhit_at : (netS.stepPerm (torusCfgEquiv d l N (ω, ξ)))^[rT * (M + 1)] (Sum.inl (0, x)) =
        Sum.inl (0, (σ : X d l → X d l)^[rT] x) := hperiods rT hall
    have hht_eq : hitTime (netS.stepPerm (torusCfgEquiv d l N (ω, ξ))) netS.pins p₀ = rT * (M + 1) := by
      apply hitTime_eq_of_spec
      · exact Nat.mul_pos hrT_pos (Nat.succ_pos M)
      · change (netS.stepPerm (torusCfgEquiv d l N (ω, ξ)))^[rT * (M + 1)] (Sum.inl (0, x)) ∈ netS.pins
        rw [hhit_at]
        exact mem_union_right _ (mem_image.mpr ⟨_, hrT_mem, rfl⟩)
      · intro k hk0 hklt
        have hkle : k ≤ (rT - 1) * (M + 1) + M := by
          have h1 : rT = (rT - 1) + 1 := by omega
          have h2 : rT * (M + 1) = (rT - 1) * (M + 1) + (M + 1) := by
            conv_lhs => rw [h1]
            ring
          omega
        exact hnotpin_between (rT - 1) (by omega) (fun j h1 h2 => hall j h1 (by omega)) k hk0 hkle
    have hnext_val : (netS.nextPin (torusCfgEquiv d l N (ω, ξ)) p₀).1 =
        Sum.inl (0, (σ : X d l → X d l)^[rT] x) := by
      unfold SwitchNetwork.nextPin
      rw [firstReturnPerm_apply_val, hht_eq]
      exact hhit_at
    change (netS.nextPin (torusCfgEquiv d l N (ω, ξ)) p₀) ∉ E_pins
    dsimp only [E_pins, layeredAuxPins]
    rw [Finset.mem_filter]
    intro ⟨_, hr⟩
    rw [hnext_val] at hr; exact Bool.false_ne_true hr

private lemma torusLayered_prodWeight_eq (d l N : ℕ) (p q : ℝ)
    (cfg : SwitchCfg d l N × SoftCfg d l) :
    prodWeight (fun k : Fin (M_steps d l N + Fintype.card (X d l)) =>
      if k.val < M_steps d l N then p else q) (torusCfgEquiv d l N cfg) =
      jointWeight d l N p q cfg := by
  rcases cfg with ⟨ω, ξ⟩
  let eX : Fin (Fintype.card (X d l)) ≃ X d l := (Fintype.equivFin (X d l)).symm
  unfold prodWeight jointWeight
  rw [Fin.prod_univ_add]
  congr 1
  · rw [bernWeight_eq_bernProdWeight]
    unfold bernProdWeight
    apply Finset.prod_congr rfl; intro m _
    simp only [Fin.val_castAdd, m.isLt, ↓reduceIte, torusCfgEquiv, Equiv.coe_fn_mk,
      ↓reduceDIte, bitProb]
  · unfold softWeight
    rw [← Equiv.prod_comp eX (fun x => if ξ x then q else 1 - q)]
    apply Finset.prod_congr rfl; intro idx _
    have hnot : ¬ (M_steps d l N + idx.val < M_steps d l N) := by omega
    simp only [Fin.val_natAdd, hnot, ↓reduceIte, torusCfgEquiv, Equiv.coe_fn_mk,
      ↓reduceDIte, bitProb, Nat.add_sub_cancel_left]
    rfl

private lemma softWeight_arc_avoid_eq (d l : ℕ) (σ : Equiv.Perm (X d l)) (T : Finset (X d l))
    (x : X d l) (hxT : x ∈ T) (q : ℝ) :
    (∑ ξ : SoftCfg d l,
        if ∀ j : ℕ, 1 ≤ j → j ≤ returnTimeTo σ T x → ξ ((σ : X d l → X d l)^[j] x) = false
        then softWeight d l q ξ else 0) = (1 - q) ^ returnTimeTo σ T x := by
  let rT := returnTimeTo σ T x
  let S_arc : Finset (X d l) := (Finset.Icc 1 rT).image (fun j => (σ : X d l → X d l)^[j] x)
  have hS_card : S_arc.card = rT := by
    have hex_ret : ∃ k : ℕ, 0 < k ∧ (σ : X d l → X d l)^[k] x ∈ T :=
      ⟨cycleLen σ x, cycleLen_pos σ x, by unfold cycleLen; rw [Function.iterate_minimalPeriod]; exact hxT⟩
    have hrT_le : rT ≤ cycleLen σ x := by
      simp only [rT, returnTimeTo, dif_pos hex_ret]
      exact Nat.find_min' hex_ret ⟨cycleLen_pos σ x, by unfold cycleLen; rw [Function.iterate_minimalPeriod]; exact hxT⟩
    have hinj : Set.InjOn (fun j => (σ : X d l → X d l)^[j] x) (Finset.Icc 1 rT : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
      by_contra hne
      have h1 : (σ : X d l → X d l)^[j₁ - 1] x = (σ : X d l → X d l)^[j₂ - 1] x := by
        apply σ.injective
        rw [← Function.iterate_succ_apply' (σ : X d l → X d l) (j₁ - 1) x,
          ← Function.iterate_succ_apply' (σ : X d l → X d l) (j₂ - 1) x,
          show (j₁ - 1).succ = j₁ by omega, show (j₂ - 1).succ = j₂ by omega]
        exact heq
      have h2 := iterate_injOn_range_cycleLen σ x
        (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) h1
      omega
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
  have hiff_S : ∀ ξ : SoftCfg d l,
      (∀ j : ℕ, 1 ≤ j → j ≤ rT → ξ ((σ : X d l → X d l)^[j] x) = false) ↔
        ∀ y ∈ S_arc, ξ y = false := by
    intro ξ
    constructor
    · intro hall y hy
      rcases mem_image.mp hy with ⟨j, hj, rfl⟩
      exact hall j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
    · intro hall j h1 h2
      exact hall _ (mem_image.mpr ⟨j, mem_Icc.mpr ⟨h1, h2⟩, rfl⟩)
  change (∑ ξ : SoftCfg d l,
      if ∀ j : ℕ, 1 ≤ j → j ≤ rT → ξ ((σ : X d l → X d l)^[j] x) = false
      then softWeight d l q ξ else 0) = (1 - q) ^ rT
  simp_rw [hiff_S]
  have hmatch : ∀ ξ : SoftCfg d l,
      (if ∀ y ∈ S_arc, ξ y = false then softWeight d l q ξ else 0) =
        ∏ y : X d l, (if y ∈ S_arc then (if ξ y = false then 1 - q else 0) else (if ξ y then q else 1 - q)) := by
    intro ξ
    by_cases hall : ∀ y ∈ S_arc, ξ y = false
    · rw [if_pos hall]; unfold softWeight
      apply Finset.prod_congr rfl; intro y _
      by_cases hy : y ∈ S_arc <;> simp [hy, hall]
    · rw [if_neg hall]; push Not at hall; rcases hall with ⟨y, hyS, hyt⟩
      symm; apply Finset.prod_eq_zero (mem_univ y); simp [hyS, hyt]
  simp_rw [hmatch]
  have hprod : ∑ ξ : SoftCfg d l, ∏ y : X d l,
      (if y ∈ S_arc then (if ξ y = false then 1 - q else 0) else (if ξ y then q else 1 - q)) =
      ∏ y : X d l, (if y ∈ S_arc then 1 - q else 1) := by
    rw [← Fintype.prod_sum (fun (y : X d l) (b : Bool) =>
      if y ∈ S_arc then (if b = false then 1 - q else 0) else (if b then q else 1 - q))]
    apply Finset.prod_congr rfl; intro y _
    by_cases hy : y ∈ S_arc
    · simp [hy, Fintype.sum_bool]
    · simp only [hy, ↓reduceIte, Fintype.sum_bool, Bool.false_eq_true]; ring
  rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hfilt : (univ.filter (fun y => y ∈ S_arc)).card = S_arc.card := by
    congr 1; ext y; simp
  rw [hfilt, hS_card]

private lemma torusLayered_hardPin_eq (d l N : ℕ) (T : Finset (X d l))
    (p₀ : (torusLayeredNet d l N T).pins)
    (hp₀ : p₀ ∈ layeredHardPins (stepEdges d l N) (stepEdges_ne d l N)
      (fun _ : Fin (M_steps d l N + 1) => (1 : Equiv.Perm (X d l))) (0 : Fin (M_steps d l N + 1)) T) :
    ∃ x ∈ T, p₀.1 = Sum.inl (0, x) := by
  rcases p₀ with ⟨port, hport⟩
  cases port with
  | inr _ =>
    rw [layeredHardPins, Finset.mem_filter] at hp₀
    exact absurd hp₀.2 Bool.false_ne_true
  | inl sx =>
    simp only [torusLayeredNet, layeredSwitchNetwork, mem_union, mem_image, mem_univ,
      true_and] at hport
    rcases hport with ⟨_, h⟩ | ⟨x, hxT, h⟩
    · cases h
    · exact ⟨x, hxT, h.symm⟩

/-- Section 1 Eq (5) on the `N`-slice torus switch network:
For any nonempty `T : Finset (X d l)`, `0 ≤ p ≤ 1`, `0 ≤ q ≤ 1`:
`P(T ⊆ blockedSeam) ≤ ((1 / |T|) * ∑ i ∈ T, E[a ^ returnTimeTo (permOf ω) T i]) ^ |T|`. -/
theorem prob_subset_blockedSeam_le_eq5 (d l N : ℕ) (T : Finset (X d l)) (hT : T.Nonempty)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∑ cfg : SwitchCfg d l N × SoftCfg d l,
        if T ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 then jointWeight d l N p q cfg else 0) ≤
      ((1 / (T.card : ℝ)) *
        ∑ i ∈ T, ∑ ω : SwitchCfg d l N,
          bernWeight d l N p ω * (1 - q) ^ returnTimeTo (permOf d l N ω) T i) ^ T.card := by
  let probVec : Fin (M_steps d l N + Fintype.card (X d l)) → ℝ :=
    fun k => if k.val < M_steps d l N then p else q
  have hprob : ∀ k, 0 ≤ probVec k ∧ probVec k ≤ 1 := fun k => by
    dsimp only [probVec]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  have hcardT : (layeredHardPins (stepEdges d l N) (stepEdges_ne d l N)
      (fun _ : Fin (M_steps d l N + 1) => (1 : Equiv.Perm (X d l)))
      (0 : Fin (M_steps d l N + 1)) T).card = T.card :=
    card_layeredHardPins _ _ _ _ _
  have hTne : (layeredHardPins (stepEdges d l N) (stepEdges_ne d l N)
      (fun _ : Fin (M_steps d l N + 1) => (1 : Equiv.Perm (X d l)))
      (0 : Fin (M_steps d l N + 1)) T).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp; rw [hemp, card_empty] at hcardT
    have := hT.card_pos; omega
  have h5 := (torusLayeredNet d l N T).prob_avoid_disjoint_pins_le
    (layeredAuxPins (stepEdges d l N) (stepEdges_ne d l N)
      (fun _ : Fin (M_steps d l N + 1) => (1 : Equiv.Perm (X d l))) (0 : Fin (M_steps d l N + 1)) T)
    (layeredHardPins (stepEdges d l N) (stepEdges_ne d l N)
      (fun _ : Fin (M_steps d l N + 1) => (1 : Equiv.Perm (X d l))) (0 : Fin (M_steps d l N + 1)) T)
    (layeredAuxPins_disjoint_hardPins _ _ _ _ _)
    (layeredAuxPins_union_hardPins _ _ _ _ _)
    hTne hprob
  refine le_trans ?_ (le_trans h5 (le_of_eq ?_))
  · rw [← Equiv.sum_comp (torusCfgEquiv d l N)]
    apply Finset.sum_le_sum
    rintro ⟨ω, ξ⟩ _
    rw [torusLayered_prodWeight_eq]
    split_ifs with hsub hall hall
    · exact le_rfl
    · exfalso
      apply hall
      intro p₀ hp₀
      rcases torusLayered_hardPin_eq d l N T p₀ hp₀ with ⟨x, hxT, hval⟩
      have hp_eq : p₀ = ⟨Sum.inl (0, x), hval ▸ p₀.2⟩ := Subtype.ext hval
      rw [hp_eq, torusLayered_nextPin_iff d l N T (ω, ξ) x hxT]
      intro j _ _
      exact ((mem_blockedSeam_iff _ _ _ _ x).mp (hsub hxT)) _
        ((mem_cycleFinset_iff_exists_iterate _ _ _).mpr ⟨j, rfl⟩)
    · exact jointWeight_nonneg d l N hp0 hp1 hq0 hq1 (ω, ξ)
    · exact le_rfl
  · rw [hcardT]
    congr 2
    refine Finset.sum_bij
      (fun (p₀ : (torusLayeredNet d l N T).pins) _ => match p₀.1 with | Sum.inl (_, x) => x | Sum.inr x => x)
      ?_ ?_ ?_ ?_
    · intro p₀ hmem
      rcases torusLayered_hardPin_eq d l N T p₀ hmem with ⟨x, hxT, hval⟩
      rw [hval]; exact hxT
    · intro p₁ h1 p₂ h2 heq
      rcases torusLayered_hardPin_eq d l N T p₁ h1 with ⟨x₁, _, hv1⟩
      rcases torusLayered_hardPin_eq d l N T p₂ h2 with ⟨x₂, _, hv2⟩
      rw [hv1, hv2] at heq; dsimp only at heq; subst heq
      exact Subtype.ext (hv1.trans hv2.symm)
    · intro x hxT
      refine ⟨⟨Sum.inl (0, x), mem_union_right _ (mem_image.mpr ⟨x, hxT, rfl⟩)⟩, ?_, rfl⟩
      rw [layeredHardPins, Finset.mem_filter]
      exact ⟨mem_univ _, rfl⟩
    · intro p₀ hmem
      rcases torusLayered_hardPin_eq d l N T p₀ hmem with ⟨x, hxT, hval⟩
      have hp_eq : p₀ = ⟨Sum.inl (0, x), hval ▸ p₀.2⟩ := Subtype.ext hval
      rw [hval]; dsimp only; rw [hp_eq]
      rw [← Equiv.sum_comp (torusCfgEquiv d l N), Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro ω _
      have hterm : ∀ ξ : SoftCfg d l,
          (if (torusLayeredNet d l N T).nextPin (torusCfgEquiv d l N (ω, ξ))
            ⟨Sum.inl (0, x), hval ▸ p₀.2⟩ ∉
              layeredAuxPins (stepEdges d l N) (stepEdges_ne d l N)
                (fun _ : Fin (M_steps d l N + 1) => (1 : Equiv.Perm (X d l))) (0 : Fin (M_steps d l N + 1)) T
          then prodWeight probVec (torusCfgEquiv d l N (ω, ξ)) else 0) =
          bernWeight d l N p ω *
            (if ∀ j : ℕ, 1 ≤ j → j ≤ returnTimeTo (permOf d l N ω) T x →
              ξ ((permOf d l N ω : X d l → X d l)^[j] x) = false
             then softWeight d l q ξ else 0) := by
        intro ξ
        rw [torusLayered_prodWeight_eq]
        have hiff := torusLayered_nextPin_iff d l N T (ω, ξ) x hxT (hval ▸ p₀.2)
        unfold jointWeight
        split_ifs with h1 h2 h2
        · exact absurd h1 (hiff.mpr h2)
        · ring
        · rfl
        · exact absurd (hiff.mp h1) h2
      trans (∑ ξ : SoftCfg d l, bernWeight d l N p ω *
          (if ∀ j : ℕ, 1 ≤ j → j ≤ returnTimeTo (permOf d l N ω) T x →
            ξ ((permOf d l N ω : X d l → X d l)^[j] x) = false
           then softWeight d l q ξ else 0))
      · exact Finset.sum_congr rfl (fun ξ _ => hterm ξ)
      rw [← Finset.mul_sum, softWeight_arc_avoid_eq d l (permOf d l N ω) T x hxT q]

end SoftPinsAndEq5

section Eq31AndVariance

/-- Expected soft-pin survival hitting probability `s_{ij} = E[hitWeightTo (permOf ω) {j} (1 - q) i]`. -/
noncomputable def sHit (d l N : ℕ) (p q : ℝ) (i j : X d l) : ℝ :=
  ∑ ω : SwitchCfg d l N, bernWeight d l N p ω * hitWeightTo (permOf d l N ω) {j} (1 - q) i

/-- Vertex-wise blocked probability `b_i = P(i ∈ blockedSeam) = E[(1 - q) ^ cycleLen (permOf ω) i]`. -/
noncomputable def bVertex (d l N : ℕ) (p q : ℝ) (i : X d l) : ℝ :=
  ∑ ω : SwitchCfg d l N, bernWeight d l N p ω * (1 - q) ^ cycleLen (permOf d l N ω) i

/-- Expected blocked fraction `b_L(q) = E[|blockedSeam| / V]`. -/
noncomputable def bL (d l N : ℕ) (p q : ℝ) : ℝ :=
  (1 / (V d l : ℝ)) *
    ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg * ((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ)

theorem prob_single_blocked_eq_bVertex (d l N : ℕ) (p q : ℝ) (x : X d l) :
    (∑ cfg : SwitchCfg d l N × SoftCfg d l,
        if x ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 then jointWeight d l N p q cfg else 0) =
      bVertex d l N p q x := by
  rw [Fintype.sum_prod_type]
  unfold bVertex
  apply Finset.sum_congr rfl; intro ω _
  have hmul_ite : ∀ ξ : SoftCfg d l,
      (if x ∈ blockedSeam d l (permOf d l N ω) ξ then jointWeight d l N p q (ω, ξ) else 0) =
        bernWeight d l N p ω *
          (if ({x} : Finset (X d l)) ⊆ blockedSeam d l (permOf d l N ω) ξ then softWeight d l q ξ else 0) := by
    intro ξ; unfold jointWeight
    by_cases hx : x ∈ blockedSeam d l (permOf d l N ω) ξ <;> simp [hx]
  simp_rw [hmul_ite, ← Finset.mul_sum, sum_softWeight_subset_blockedSeam]
  congr 1
  have hfilt : (permCycles (permOf d l N ω)).filter
      (fun C => ¬ Disjoint C ({x} : Finset (X d l))) = {cycleFinset (permOf d l N ω) x} := by
    ext C
    simp only [mem_filter, mem_singleton, Finset.not_disjoint_iff]
    constructor
    · rintro ⟨hC, ⟨y, hyC, hyx⟩⟩
      subst hyx
      rcases mem_image.mp hC with ⟨r, _, rfl⟩
      exact (cycleFinset_eq_of_mem _ hyC).symm
    · rintro rfl
      exact ⟨mem_image.mpr ⟨x, mem_univ x, rfl⟩,
        ⟨x, mem_cycleFinset_self _ x, rfl⟩⟩
  rw [hfilt, prod_singleton, card_cycleFinset]

theorem bL_eq_avg_bVertex (d l N : ℕ) (p q : ℝ) :
    bL d l N p q = (1 / (V d l : ℝ)) * ∑ x : X d l, bVertex d l N p q x := by
  unfold bL
  congr 1
  simp_rw [← prob_single_blocked_eq_bVertex]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro cfg _
  simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, mul_zero, add_zero]
  have hfilt : (univ.filter (fun x : X d l =>
      x ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2)) =
      blockedSeam d l (permOf d l N cfg.1) cfg.2 := by
    ext x; simp
  rw [hfilt, mul_comm]

theorem bVertex_bounds (d l N : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : X d l) :
    0 ≤ bVertex d l N p q x ∧ bVertex d l N p q x ≤ 1 := by
  unfold bVertex
  have ha0 : 0 ≤ 1 - q := by linarith
  have ha1 : 1 - q ≤ 1 := by linarith
  constructor
  · exact Finset.sum_nonneg fun ω _ =>
      mul_nonneg (bernWeight_nonneg d l N p hp0 hp1 ω) (pow_nonneg ha0 _)
  · calc ∑ ω : SwitchCfg d l N, bernWeight d l N p ω * (1 - q) ^ cycleLen (permOf d l N ω) x
        ≤ ∑ ω : SwitchCfg d l N, bernWeight d l N p ω * 1 :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (pow_le_one₀ ha0 ha1) (bernWeight_nonneg d l N p hp0 hp1 ω)
      _ = 1 := by simp [sum_bernWeight_eq_one]

/-- A discrete configuration is single-switch-per-slice if at most 1 edge fires in each slice. -/
def isSingleSwitchCfg (d l N : ℕ) (ω : SwitchCfg d l N) : Prop :=
  ∀ s : Fin N, (univ.filter (fun j : Fin (d * V d l) => ω s j = true)).card ≤ 1

instance (d l N : ℕ) : DecidablePred (isSingleSwitchCfg d l N) := fun _ =>
  Fintype.decidableForallFintype

/-- Probability that some slice has `≥ 2` active switches is at most `N * (d * V * p)^2`. -/
theorem prob_not_singleSwitch_le (d l N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ ω : SwitchCfg d l N, if ¬ isSingleSwitchCfg d l N ω then bernWeight d l N p ω else 0) ≤
      (N : ℝ) * ((d * V d l : ℝ) * p) ^ 2 := by
  let K := d * V d l
  -- For any fixed slice `s` and distinct `j₁ ≠ j₂`, `P(ω s j₁ = true ∧ ω s j₂ = true) = p^2`.
  have hpair : ∀ (s : Fin N) (j₁ j₂ : Fin K), j₁ ≠ j₂ →
      (∑ ω : SwitchCfg d l N,
        if ω s j₁ = true ∧ ω s j₂ = true then bernWeight d l N p ω else 0) = p ^ 2 := by
    intro s j₁ j₂ hne
    have hmatch : ∀ ω : SwitchCfg d l N,
        (if ω s j₁ = true ∧ ω s j₂ = true then bernWeight d l N p ω else 0) =
          ∏ s' : Fin N, ∏ j : Fin K,
            if s' = s ∧ (j = j₁ ∨ j = j₂) then (if ω s' j then p else 0)
            else (if ω s' j then p else 1 - p) := by
      intro ω
      by_cases h12 : ω s j₁ = true ∧ ω s j₂ = true
      · rw [if_pos h12]
        unfold bernWeight
        apply Finset.prod_congr rfl; intro s' _
        apply Finset.prod_congr rfl; intro j _
        by_cases hcond : s' = s ∧ (j = j₁ ∨ j = j₂)
        · rw [if_pos hcond]
          have htrue : ω s' j = true := by
            rcases hcond with ⟨rfl, rfl | rfl⟩ <;> [exact h12.1; exact h12.2]
          simp [htrue]
        · rw [if_neg hcond]
      · rw [if_neg h12]
        push Not at h12
        symm
        by_cases h1 : ω s j₁ = true
        · have h2 : ω s j₂ = false := by
            cases h : ω s j₂ with | false => rfl | true => exact absurd h (h12 h1)
          apply Finset.prod_eq_zero (mem_univ s)
          apply Finset.prod_eq_zero (mem_univ j₂)
          simp [h2]
        · have h1f : ω s j₁ = false := by
            cases h : ω s j₁ with | false => rfl | true => exact absurd h h1
          apply Finset.prod_eq_zero (mem_univ s)
          apply Finset.prod_eq_zero (mem_univ j₁)
          simp [h1f]
    simp_rw [hmatch]
    rw [← Fintype.prod_sum (fun (s' : Fin N) (row : Fin K → Bool) =>
      ∏ j : Fin K, if s' = s ∧ (j = j₁ ∨ j = j₂) then (if row j then p else 0)
        else (if row j then p else 1 - p))]
    have hslice : ∀ s' : Fin N,
        (∑ row : Fin K → Bool, ∏ j : Fin K,
          if s' = s ∧ (j = j₁ ∨ j = j₂) then (if row j then p else 0)
          else (if row j then p else 1 - p)) =
          if s' = s then p ^ 2 else 1 := by
      intro s'
      rw [← Fintype.prod_sum (fun (j : Fin K) (b : Bool) =>
        if s' = s ∧ (j = j₁ ∨ j = j₂) then (if b then p else 0) else (if b then p else 1 - p))]
      by_cases hs : s' = s
      · subst hs
        rw [if_pos rfl]
        have hterm : ∀ j : Fin K,
            (∑ b : Bool, if s' = s' ∧ (j = j₁ ∨ j = j₂) then (if b then p else 0)
              else (if b then p else 1 - p)) =
              if j = j₁ ∨ j = j₂ then p else 1 := by
          intro j
          by_cases hj : j = j₁ ∨ j = j₂
          · simp [hj]
          · simp only [hj, and_false, ↓reduceIte, Fintype.sum_bool, Bool.false_eq_true]; ring
        trans (∏ j : Fin K, if j = j₁ ∨ j = j₂ then p else 1)
        · exact Finset.prod_congr rfl (fun j _ => hterm j)
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        have hpair_set : univ.filter (fun j : Fin K => j = j₁ ∨ j = j₂) = {j₁, j₂} := by
          ext j; simp
        rw [hpair_set, Finset.card_pair hne]
      · rw [if_neg hs]
        apply Finset.prod_eq_one; intro j _; simp [hs]
    simp_rw [hslice]
    rw [Finset.prod_ite_eq']
    simp
  -- Union bound over `(s, j₁, j₂)` with `j₁ ≠ j₂`!
  have hpoint : ∀ ω : SwitchCfg d l N,
      (if ¬ isSingleSwitchCfg d l N ω then bernWeight d l N p ω else 0) ≤
        ∑ s : Fin N, ∑ j₁ : Fin K, ∑ j₂ : Fin K,
          if j₁ ≠ j₂ ∧ ω s j₁ = true ∧ ω s j₂ = true then bernWeight d l N p ω else 0 := by
    intro ω
    have hbw := bernWeight_nonneg d l N p hp0 hp1 ω
    by_cases hgood : isSingleSwitchCfg d l N ω
    · rw [if_neg (not_not.mpr hgood)]
      exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun j₁ _ =>
        Finset.sum_nonneg fun j₂ _ => by split_ifs <;> linarith
    · rw [if_pos hgood]
      unfold isSingleSwitchCfg at hgood
      push Not at hgood
      rcases hgood with ⟨s₀, hgt⟩
      have h2 : 1 < (univ.filter (fun j : Fin K => ω s₀ j = true)).card := hgt
      obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp h2
      have hj₁t : ω s₀ j₁ = true := (mem_filter.mp hj₁).2
      have hj₂t : ω s₀ j₂ = true := (mem_filter.mp hj₂).2
      have hle_inner : bernWeight d l N p ω ≤
          ∑ j₂' : Fin K, if j₁ ≠ j₂' ∧ ω s₀ j₁ = true ∧ ω s₀ j₂' = true then bernWeight d l N p ω else 0 := by
        have := Finset.single_le_sum (f := fun j₂' : Fin K =>
            if j₁ ≠ j₂' ∧ ω s₀ j₁ = true ∧ ω s₀ j₂' = true then bernWeight d l N p ω else 0)
          (fun j _ => by split_ifs <;> linarith) (mem_univ j₂)
        simpa [hne, hj₁t, hj₂t] using this
      have hle_mid : bernWeight d l N p ω ≤
          ∑ j₁' : Fin K, ∑ j₂' : Fin K,
            if j₁' ≠ j₂' ∧ ω s₀ j₁' = true ∧ ω s₀ j₂' = true then bernWeight d l N p ω else 0 :=
        le_trans hle_inner (Finset.single_le_sum (f := fun j₁' : Fin K =>
            ∑ j₂' : Fin K, if j₁' ≠ j₂' ∧ ω s₀ j₁' = true ∧ ω s₀ j₂' = true then bernWeight d l N p ω else 0)
          (fun j _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith) (mem_univ j₁))
      exact le_trans hle_mid (Finset.single_le_sum (f := fun s' : Fin N =>
          ∑ j₁' : Fin K, ∑ j₂' : Fin K,
            if j₁' ≠ j₂' ∧ ω s' j₁' = true ∧ ω s' j₂' = true then bernWeight d l N p ω else 0)
        (fun s' _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith)
        (mem_univ s₀))
  calc (∑ ω : SwitchCfg d l N, if ¬ isSingleSwitchCfg d l N ω then bernWeight d l N p ω else 0)
      ≤ ∑ ω : SwitchCfg d l N, ∑ s : Fin N, ∑ j₁ : Fin K, ∑ j₂ : Fin K,
          if j₁ ≠ j₂ ∧ ω s j₁ = true ∧ ω s j₂ = true then bernWeight d l N p ω else 0 :=
        Finset.sum_le_sum fun ω _ => hpoint ω
    _ = ∑ s : Fin N, ∑ j₁ : Fin K, ∑ j₂ : Fin K,
          (if j₁ ≠ j₂ then ∑ ω : SwitchCfg d l N,
            if ω s j₁ = true ∧ ω s j₂ = true then bernWeight d l N p ω else 0 else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j₁ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j₂ _
        by_cases hne : j₁ ≠ j₂
        · simp [hne]
        · simp [hne]
    _ = ∑ s : Fin N, ∑ j₁ : Fin K, ∑ j₂ : Fin K, if j₁ ≠ j₂ then p ^ 2 else 0 := by
        apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro j₁ _
        apply Finset.sum_congr rfl; intro j₂ _
        split_ifs with hne
        · exact hpair s j₁ j₂ hne
        · rfl
    _ ≤ ∑ s : Fin N, ∑ j₁ : Fin K, ∑ j₂ : Fin K, p ^ 2 := by
        apply Finset.sum_le_sum; intro s _
        apply Finset.sum_le_sum; intro j₁ _
        apply Finset.sum_le_sum; intro j₂ _
        split_ifs <;> [exact le_rfl; exact sq_nonneg p]
    _ = (N : ℝ) * ((d * V d l : ℝ) * p) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, K, Nat.cast_mul]
        ring

/-- Almost translation invariance of `bVertex` on the discrete `N`-slice network:
`|bVertex x - bVertex y| ≤ 2 * N * (d * V * p)^2` (vanishes as `O(1/N)` for `p = β / N`!). -/
theorem abs_bVertex_sub_le (d l N : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x y : X d l) :
    |bVertex d l N p q x - bVertex d l N p q y| ≤ 2 * (N : ℝ) * ((d * V d l : ℝ) * p) ^ 2 := by
  let z : X d l := x - y
  let eShiftE : E d l ≃ E d l :=
    { toFun := fun e => (e.1 + z, e.2)
      invFun := fun e => (e.1 - z, e.2)
      left_inv := fun ⟨u, j⟩ => by simp
      right_inv := fun ⟨u, j⟩ => by simp }
  let eShiftJ : Fin (d * V d l) ≃ Fin (d * V d l) :=
    (edgeEnum d l).trans (eShiftE.trans (edgeEnum d l).symm)
  let eCfg : SwitchCfg d l N ≃ SwitchCfg d l N :=
    { toFun := fun ω s j => ω s (eShiftJ.symm j)
      invFun := fun ω s j => ω s (eShiftJ j)
      left_inv := fun ω => by funext s j; simp
      right_inv := fun ω => by funext s j; simp }
  have hbw : ∀ ω, bernWeight d l N p (eCfg ω) = bernWeight d l N p ω := by
    intro ω; unfold bernWeight
    apply Finset.prod_congr rfl; intro s _
    exact Equiv.prod_comp eShiftJ.symm (fun j => if ω s j then p else 1 - p)
  have hgood_iff : ∀ ω, isSingleSwitchCfg d l N (eCfg ω) ↔ isSingleSwitchCfg d l N ω := by
    intro ω
    apply forall_congr'; intro s
    have hcard : (univ.filter (fun j : Fin (d * V d l) => eCfg ω s j = true)).card =
        (univ.filter (fun j : Fin (d * V d l) => ω s j = true)).card := by
      refine Finset.card_bij (fun j _ => eShiftJ.symm j) ?_ ?_ ?_
      · intro j hj; simp only [mem_filter, mem_univ, true_and, eCfg, Equiv.coe_fn_mk] at hj ⊢; exact hj
      · intro j₁ _ j₂ _ h; exact eShiftJ.symm.injective h
      · intro j hj; exact ⟨eShiftJ j, by simp [eCfg, (mem_filter.mp hj).2], by simp⟩
    rw [hcard]
  have hstep_conj : ∀ e : E d l,
      step d l (eShiftE e) = shiftPerm d l z * step d l e * (shiftPerm d l z)⁻¹ := by
    intro ⟨u, j⟩
    apply Equiv.ext; intro w
    simp only [eShiftE, Equiv.coe_fn_mk, step, shiftPerm, Equiv.Perm.coe_mul,
      Function.comp_apply, Equiv.coe_addRight]
    have hinv_add : (Equiv.addRight z)⁻¹ w = w - z := by
      change (Equiv.addRight z).symm w = w - z
      simp [sub_eq_add_neg]
    rw [hinv_add]
    have heq1 : (fun i => (u + z) i + if i = j then 1 else 0) =
        (fun i => u i + if i = j then 1 else 0) + z := by funext i; simp; ring
    rw [heq1]
    by_cases h1 : w = u + z
    · subst h1; simp
    · by_cases h2 : w = (fun i => u i + if i = j then 1 else 0) + z
      · subst h2; simp
      · have h1' : w - z ≠ u := fun h => h1 (by rw [← h, sub_add_cancel])
        have h2' : w - z ≠ (fun i => u i + if i = j then 1 else 0) :=
          fun h => h2 (by rw [← h, sub_add_cancel])
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2', sub_add_cancel]
  -- On `isSingleSwitchCfg ω`, `slicePerm (eCfg ω) s = shiftPerm z * slicePerm ω s * (shiftPerm z)⁻¹`!
  have hslice_conj : ∀ ω, isSingleSwitchCfg d l N ω → ∀ s : Fin N,
      slicePerm d l N (eCfg ω) s =
        shiftPerm d l z * slicePerm d l N ω s * (shiftPerm d l z)⁻¹ := by
    intro ω hgood s
    have hle := hgood s
    have hprod_single : ∀ (f : Fin (d * V d l) → Bool) (j₀ : Fin (d * V d l)),
        f j₀ = true → (∀ j, f j = true → j = j₀) →
        ((List.finRange (d * V d l)).map (fun j => if f j then step d l (edgeEnum d l j) else 1)).prod =
          step d l (edgeEnum d l j₀) := by
      intro f j₀ hj₀ huniq
      have hgen : ∀ (L : List (Fin (d * V d l))), L.Nodup → j₀ ∈ L →
          (L.map (fun j => if f j then step d l (edgeEnum d l j) else 1)).prod =
            step d l (edgeEnum d l j₀) := by
        intro L hnd hmem
        induction L with
        | nil => simp at hmem
        | cons a rest ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.prod_cons]
          by_cases ha : a = j₀
          · subst ha; rw [if_pos hj₀]
            have hrest : (rest.map (fun j => if f j then step d l (edgeEnum d l j) else 1)).prod = 1 := by
              apply List.prod_eq_one; intro g hg
              rcases List.mem_map.mp hg with ⟨b, hb, rfl⟩
              split_ifs with hbt
              · exact absurd (huniq b hbt ▸ hb) hnd.1
              · rfl
            rw [hrest, mul_one]
          · have haf : f a = false := by
              cases h : f a with | false => rfl | true => exact absurd (huniq a h) ha
            rw [haf, if_neg Bool.false_ne_true, one_mul]
            exact ih hnd.2 ((List.mem_cons.mp hmem).resolve_left (Ne.symm ha))
      exact hgen (List.finRange _) (List.nodup_finRange _) (List.mem_finRange j₀)
    have hprod_zero : ∀ (f : Fin (d * V d l) → Bool), (∀ j, f j = false) →
        ((List.finRange (d * V d l)).map (fun j => if f j then step d l (edgeEnum d l j) else 1)).prod = 1 := by
      intro f hf
      apply List.prod_eq_one; intro g hg
      rcases List.mem_map.mp hg with ⟨b, _, rfl⟩
      simp [hf b]
    by_cases hex : ∃ j₀ : Fin (d * V d l), ω s j₀ = true
    · rcases hex with ⟨j₀, hj₀⟩
      have huniq : ∀ j, ω s j = true → j = j₀ := by
        intro j hj
        by_contra hne
        have hsub : ({j, j₀} : Finset _) ⊆ univ.filter (fun k => ω s k = true) := by
          intro k hk; simp only [mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl <;> simp [hj, hj₀]
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at h2; omega
      have h1 : slicePerm d l N ω s = step d l (edgeEnum d l j₀) :=
        hprod_single (ω s) j₀ hj₀ huniq
      have h2 : slicePerm d l N (eCfg ω) s = step d l (edgeEnum d l (eShiftJ j₀)) :=
        hprod_single (eCfg ω s) (eShiftJ j₀) (by simp [eCfg, hj₀]) (fun j hj => by
          have : eShiftJ.symm j = j₀ := huniq _ hj
          rw [← this, Equiv.apply_symm_apply])
      rw [h1, h2]
      have hedge : edgeEnum d l (eShiftJ j₀) = eShiftE (edgeEnum d l j₀) := by simp [eShiftJ]
      rw [hedge, hstep_conj]
    · push Not at hex
      have hf1 : ∀ j, ω s j = false := fun j => by cases h : ω s j with | false => rfl | true => exact absurd h (hex j)
      have hf2 : ∀ j, eCfg ω s j = false := fun j => hf1 (eShiftJ.symm j)
      rw [show slicePerm d l N ω s = 1 from hprod_zero _ hf1,
          show slicePerm d l N (eCfg ω) s = 1 from hprod_zero _ hf2]
      group
  have hperm_conj : ∀ ω, isSingleSwitchCfg d l N ω →
      permOf d l N (eCfg ω) = shiftPerm d l z * permOf d l N ω * (shiftPerm d l z)⁻¹ := by
    intro ω hgood
    unfold permOf
    have hgen : ∀ (L : List (Fin N)),
        (L.map (slicePerm d l N (eCfg ω))).prod =
          shiftPerm d l z * (L.map (slicePerm d l N ω)).prod * (shiftPerm d l z)⁻¹ := by
      intro L
      induction L with
      | nil => simp
      | cons s rest ih =>
        simp only [List.map_cons, List.prod_cons, hslice_conj ω hgood s, ih]
        group
    exact hgen (List.finRange N)
  have hcyc_eq : ∀ ω, isSingleSwitchCfg d l N ω →
      cycleLen (permOf d l N (eCfg ω)) x = cycleLen (permOf d l N ω) y := by
    intro ω hgood
    rw [← len_eq_cycleLen, ← len_eq_cycleLen, hperm_conj ω hgood]
    have hxy : y + z = x := by simp [z]
    rw [← hxy]
    exact len_conj_shift d l z (permOf d l N ω) y
  -- Now compare `bVertex x` (reindexed by `eCfg`) with `bVertex y`!
  unfold bVertex
  conv_lhs => rw [← Equiv.sum_comp eCfg]
  rw [← Finset.sum_sub_distrib]
  have ha0 : 0 ≤ 1 - q := by linarith
  have ha1 : 1 - q ≤ 1 := by linarith
  calc |∑ ω : SwitchCfg d l N,
          (bernWeight d l N p (eCfg ω) * (1 - q) ^ cycleLen (permOf d l N (eCfg ω)) x -
           bernWeight d l N p ω * (1 - q) ^ cycleLen (permOf d l N ω) y)|
      ≤ ∑ ω : SwitchCfg d l N,
          |bernWeight d l N p (eCfg ω) * (1 - q) ^ cycleLen (permOf d l N (eCfg ω)) x -
           bernWeight d l N p ω * (1 - q) ^ cycleLen (permOf d l N ω) y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω : SwitchCfg d l N,
          if ¬ isSingleSwitchCfg d l N ω then 2 * bernWeight d l N p ω else 0 := by
        apply Finset.sum_le_sum; intro ω _
        rw [hbw ω]
        by_cases hgood : isSingleSwitchCfg d l N ω
        · rw [hcyc_eq ω hgood, sub_self, abs_zero, if_neg (not_not.mpr hgood)]
        · rw [if_pos hgood]
          have h1 : 0 ≤ (1 - q) ^ cycleLen (permOf d l N (eCfg ω)) x := pow_nonneg ha0 _
          have h2 : (1 - q) ^ cycleLen (permOf d l N (eCfg ω)) x ≤ 1 := pow_le_one₀ ha0 ha1
          have h3 : 0 ≤ (1 - q) ^ cycleLen (permOf d l N ω) y := pow_nonneg ha0 _
          have h4 : (1 - q) ^ cycleLen (permOf d l N ω) y ≤ 1 := pow_le_one₀ ha0 ha1
          have hbw0 := bernWeight_nonneg d l N p hp0 hp1 ω
          rw [← mul_sub, abs_mul, abs_of_nonneg hbw0]
          have habs : |(1 - q) ^ cycleLen (permOf d l N (eCfg ω)) x -
              (1 - q) ^ cycleLen (permOf d l N ω) y| ≤ 2 := by
            rw [abs_le]; constructor <;> linarith
          nlinarith
    _ = 2 * ∑ ω : SwitchCfg d l N,
          if ¬ isSingleSwitchCfg d l N ω then bernWeight d l N p ω else 0 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _; split_ifs <;> ring
    _ ≤ 2 * ((N : ℝ) * ((d * V d l : ℝ) * p) ^ 2) :=
        mul_le_mul_of_nonneg_left (prob_not_singleSwitch_le d l N hp0 hp1) (by norm_num)
    _ = 2 * (N : ℝ) * ((d * V d l : ℝ) * p) ^ 2 := by ring

theorem abs_bVertex_sub_bL_le (d l N : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : X d l) :
    |bVertex d l N p q x - bL d l N p q| ≤ 2 * (N : ℝ) * ((d * V d l : ℝ) * p) ^ 2 := by
  rw [bL_eq_avg_bVertex]
  have hVpos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hrew : bVertex d l N p q x - (1 / (V d l : ℝ)) * ∑ y : X d l, bVertex d l N p q y =
      (1 / (V d l : ℝ)) * ∑ y : X d l, (bVertex d l N p q x - bVertex d l N p q y) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul]
    field_simp [hVpos.ne']
  rw [hrew, abs_mul, abs_of_pos (one_div_pos.mpr hVpos)]
  calc (1 / (V d l : ℝ)) * |∑ y : X d l, (bVertex d l N p q x - bVertex d l N p q y)|
      ≤ (1 / (V d l : ℝ)) * ∑ y : X d l, |bVertex d l N p q x - bVertex d l N p q y| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_nonneg.mpr hVpos.le)
    _ ≤ (1 / (V d l : ℝ)) * ∑ _y : X d l, (2 * (N : ℝ) * ((d * V d l : ℝ) * p) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun y _ => abs_bVertex_sub_le d l N hp0 hp1 hq0 hq1 x y)
          (one_div_nonneg.mpr hVpos.le)
    _ = 2 * (N : ℝ) * ((d * V d l : ℝ) * p) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul]
        field_simp [hVpos.ne']

/-- Section 10.2 eq (31) (exact finite-`N` version):
For `i ≠ j`: `P({i, j} ⊆ blockedSeam) ≤ ((b_i + b_j)/2 + (s_{ij} + s_{ji})/2)^2`. -/
theorem eq31_two_point_blocked (d l N : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {i j : X d l} (hij : i ≠ j) :
    (∑ cfg : SwitchCfg d l N × SoftCfg d l,
        if ({i, j} : Finset (X d l)) ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2
        then jointWeight d l N p q cfg else 0) ≤
      ((bVertex d l N p q i + bVertex d l N p q j) / 2 +
        (sHit d l N p q i j + sHit d l N p q j i) / 2) ^ 2 := by
  have h5 := prob_subset_blockedSeam_le_eq5 d l N {i, j} (by simp) hp0 hp1 hq0 hq1
  rw [Finset.card_pair hij, Finset.sum_pair hij] at h5
  have ha0 : 0 ≤ 1 - q := by linarith
  have hpt : ∀ (σ : Equiv.Perm (X d l)) (u v : X d l), u ≠ v →
      (1 - q) ^ returnTimeTo σ {u, v} u ≤ (1 - q) ^ cycleLen σ u + hitWeightTo σ {v} (1 - q) u := by
    intro σ u v huv
    have hex_ret : ∃ k : ℕ, 0 < k ∧ (σ : X d l → X d l)^[k] u ∈ ({u, v} : Finset (X d l)) :=
      ⟨cycleLen σ u, cycleLen_pos σ u, by unfold cycleLen; rw [Function.iterate_minimalPeriod]; simp⟩
    have hr_spec := Nat.find_spec hex_ret
    have hr_eq : returnTimeTo σ {u, v} u = Nat.find hex_ret := by simp [returnTimeTo, dif_pos hex_ret]
    rw [hr_eq]
    have hmem : (σ : X d l → X d l)^[Nat.find hex_ret] u = u ∨
        (σ : X d l → X d l)^[Nat.find hex_ret] u = v :=
      (mem_insert.mp hr_spec.2).imp id mem_singleton.mp
    rcases hmem with hret_u | hret_v
    · have hge : cycleLen σ u ≤ Nat.find hex_ret :=
        Function.IsPeriodicPt.minimalPeriod_le hr_spec.1 (show Function.IsPeriodicPt (σ : X d l → X d l) (Nat.find hex_ret) u from hret_u)
      have hle : Nat.find hex_ret ≤ cycleLen σ u :=
        Nat.find_min' hex_ret ⟨cycleLen_pos σ u, by unfold cycleLen; rw [Function.iterate_minimalPeriod]; simp⟩
      have heq : Nat.find hex_ret = cycleLen σ u := le_antisymm hle hge
      rw [heq]
      have hnn : 0 ≤ hitWeightTo σ {v} (1 - q) u := by
        unfold hitWeightTo; split_ifs <;> [exact pow_nonneg ha0 _; exact le_rfl]
      linarith
    · have hex_v : ∃ k : ℕ, (σ : X d l → X d l)^[k] u ∈ ({v} : Finset (X d l)) :=
        ⟨Nat.find hex_ret, mem_singleton.mpr hret_v⟩
      have hfind_v : Nat.find hex_v = Nat.find hex_ret := by
        apply le_antisymm
        · exact Nat.find_min' hex_v (mem_singleton.mpr hret_v)
        · have hpos_v : 0 < Nat.find hex_v := by
            by_contra h0; have hz : Nat.find hex_v = 0 := by omega
            have hsp := Nat.find_spec hex_v
            rw [hz, Function.iterate_zero_apply, mem_singleton] at hsp
            exact huv hsp
          exact Nat.find_min' hex_ret ⟨hpos_v, mem_insert_of_mem (Nat.find_spec hex_v)⟩
      have hhit : hitWeightTo σ {v} (1 - q) u = (1 - q) ^ Nat.find hex_ret := by
        simp only [hitWeightTo, hitStepsTo, if_pos hex_v, dif_pos hex_v, hfind_v]
      rw [hhit]
      linarith [pow_nonneg ha0 (cycleLen σ u)]
  have h1 : (∑ ω : SwitchCfg d l N, bernWeight d l N p ω * (1 - q) ^ returnTimeTo (permOf d l N ω) {i, j} i) ≤
      bVertex d l N p q i + sHit d l N p q i j := by
    unfold bVertex sHit
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro ω _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hpt _ i j hij) (bernWeight_nonneg d l N p hp0 hp1 ω)
  have h2 : (∑ ω : SwitchCfg d l N, bernWeight d l N p ω * (1 - q) ^ returnTimeTo (permOf d l N ω) {i, j} j) ≤
      bVertex d l N p q j + sHit d l N p q j i := by
    unfold bVertex sHit
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro ω _
    rw [← mul_add]
    have hset : ({i, j} : Finset (X d l)) = {j, i} := Finset.pair_comm i j
    rw [hset]
    exact mul_le_mul_of_nonneg_left (hpt _ j i hij.symm) (bernWeight_nonneg d l N p hp0 hp1 ω)
  have hbase_nn : 0 ≤ (1 / (2 : ℝ)) *
      ((∑ ω : SwitchCfg d l N, bernWeight d l N p ω * (1 - q) ^ returnTimeTo (permOf d l N ω) {i, j} i) +
       (∑ ω : SwitchCfg d l N, bernWeight d l N p ω * (1 - q) ^ returnTimeTo (permOf d l N ω) {i, j} j)) :=
    mul_nonneg (by norm_num) (add_nonneg
      (Finset.sum_nonneg fun ω _ => mul_nonneg (bernWeight_nonneg d l N p hp0 hp1 ω) (pow_nonneg ha0 _))
      (Finset.sum_nonneg fun ω _ => mul_nonneg (bernWeight_nonneg d l N p hp0 hp1 ω) (pow_nonneg ha0 _)))
  have hbase_le : (1 / (2 : ℝ)) *
      ((∑ ω : SwitchCfg d l N, bernWeight d l N p ω * (1 - q) ^ returnTimeTo (permOf d l N ω) {i, j} i) +
       (∑ ω : SwitchCfg d l N, bernWeight d l N p ω * (1 - q) ^ returnTimeTo (permOf d l N ω) {i, j} j)) ≤
      (bVertex d l N p q i + bVertex d l N p q j) / 2 +
        (sHit d l N p q i j + sHit d l N p q j i) / 2 := by
    linarith
  calc _ ≤ ((1 / ((2 : ℕ) : ℝ)) * _) ^ 2 := h5
    _ ≤ _ := by
      push_cast
      exact pow_le_pow_left₀ hbase_nn hbase_le 2

/-- Row sum bound: for fixed `σ` and `i`, `∑ j ≠ i, hitWeightTo σ {j} (1 - q) i ≤ 1 / q`. -/
theorem sum_hitWeightTo_erase_le (d l : ℕ) (σ : Equiv.Perm (X d l)) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (i : X d l) :
    ∑ j ∈ univ.erase i, hitWeightTo σ {j} (1 - q) i ≤ 1 / q := by
  let a := 1 - q
  have ha0 : 0 ≤ a := by linarith
  have ha1 : a < 1 := by linarith
  let C := cycleFinset σ i
  -- Only `j ∈ C.erase i` have nonzero `hitWeightTo σ {j} a i`
  have hzero : ∀ j ∈ univ.erase i, j ∉ C.erase i → hitWeightTo σ {j} a i = 0 := by
    intro j _ hjnot
    have hjnotC : j ∉ C := fun hC => hjnot (mem_erase.mpr ⟨(mem_erase.mp ‹_›).1, hC⟩)
    unfold hitWeightTo
    have hnot : ¬ ∃ k : ℕ, (σ : X d l → X d l)^[k] i ∈ ({j} : Finset (X d l)) := by
      rintro ⟨k, hk⟩
      rw [mem_singleton] at hk
      exact hjnotC ((mem_cycleFinset_iff_exists_iterate σ i j).mpr ⟨k, hk⟩)
    rw [if_neg hnot]
  rw [← Finset.sum_subset (Finset.erase_subset_erase i (subset_univ C)) hzero]
  -- Map `k ∈ Ico 1 (cycleLen σ i)` bijectively to `j = σ^[k] i ∈ C.erase i` with `hitSteps = k`!
  have hbij : ∑ j ∈ C.erase i, hitWeightTo σ {j} a i =
      ∑ k ∈ Finset.Ico 1 (cycleLen σ i), a ^ k := by
    symm
    refine Finset.sum_bij (fun k _ => (σ : X d l → X d l)^[k] i) ?_ ?_ ?_ ?_
    · intro k hk
      rw [mem_Ico] at hk
      refine mem_erase.mpr ⟨?_, (mem_cycleFinset_iff_exists_iterate σ i _).mpr ⟨k, rfl⟩⟩
      intro heq
      have := iterate_injOn_range_cycleLen σ i (mem_range.mpr hk.2) (mem_range.mpr (cycleLen_pos σ i)) heq
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [mem_Ico] at hk₁ hk₂
      exact iterate_injOn_range_cycleLen σ i (mem_range.mpr hk₁.2) (mem_range.mpr hk₂.2) heq
    · intro j hj
      rw [mem_erase] at hj
      rcases mem_image.mp hj.2 with ⟨k, hk, rfl⟩
      rw [mem_range] at hk
      have hk0 : 0 < k := by
        by_contra h0; have hz : k = 0 := by omega
        exact hj.1 (by simp [hz])
      exact ⟨k, mem_Ico.mpr ⟨hk0, hk⟩, rfl⟩
    · intro k hk
      rw [mem_Ico] at hk
      have hex : ∃ m : ℕ, (σ : X d l → X d l)^[m] i ∈ ({(σ : X d l → X d l)^[k] i} : Finset (X d l)) :=
        ⟨k, mem_singleton_self _⟩
      have hfind : Nat.find hex = k := by
        apply le_antisymm
        · exact Nat.find_min' hex (mem_singleton_self _)
        · by_contra hlt
          push Not at hlt
          have hspec := mem_singleton.mp (Nat.find_spec hex)
          have := iterate_injOn_range_cycleLen σ i
            (mem_range.mpr (lt_trans hlt hk.2)) (mem_range.mpr hk.2) hspec
          omega
      simp only [hitWeightTo, hitStepsTo, if_pos hex, dif_pos hex, hfind]
  rw [hbij]
  -- Geometric series bound `∑ k ∈ Ico 1 L, a ^ k ≤ ∑ k ∈ range L, a ^ k ≤ 1 / (1 - a) = 1 / q`
  have hsub : ∑ k ∈ Finset.Ico 1 (cycleLen σ i), a ^ k ≤ ∑ k ∈ Finset.range (cycleLen σ i), a ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.mpr (mem_Ico.mp hk).2)
      (fun k _ _ => pow_nonneg ha0 k)
  have hgeom : ∑ k ∈ Finset.range (cycleLen σ i), a ^ k = (1 - a ^ cycleLen σ i) / (1 - a) := by
    rw [geom_sum_eq ha1.ne]
    field_simp [show a - 1 ≠ 0 by linarith, show 1 - a ≠ 0 by linarith]
    ring
  have hpow0 : 0 ≤ a ^ cycleLen σ i := pow_nonneg ha0 _
  have hdiv : (1 - a ^ cycleLen σ i) / (1 - a) ≤ 1 / q := by
    have h1a : 1 - a = q := by ring
    rw [h1a]
    exact div_le_div_of_nonneg_right (by linarith) hq0.le
  exact le_trans hsub (hgeom ▸ hdiv)

theorem sum_sHit_erase_le (d l N : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (i : X d l) :
    ∑ j ∈ univ.erase i, sHit d l N p q i j ≤ 1 / q := by
  unfold sHit
  rw [Finset.sum_comm]
  calc ∑ ω : SwitchCfg d l N, ∑ j ∈ univ.erase i,
          bernWeight d l N p ω * hitWeightTo (permOf d l N ω) {j} (1 - q) i
      = ∑ ω : SwitchCfg d l N, bernWeight d l N p ω *
          ∑ j ∈ univ.erase i, hitWeightTo (permOf d l N ω) {j} (1 - q) i := by
        apply Finset.sum_congr rfl; intro ω _; rw [← Finset.mul_sum]
    _ ≤ ∑ ω : SwitchCfg d l N, bernWeight d l N p ω * (1 / q) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (sum_hitWeightTo_erase_le d l _ hq0 hq1 i)
            (bernWeight_nonneg d l N p hp0 hp1 ω)
    _ = 1 / q := by rw [← Finset.sum_mul, sum_bernWeight_eq_one, one_mul]

/-- General box variance bound for `Z_B = |blockedSeam ∩ B| / |B|` against `b_L(q)`:
used for both global `B = univ` (`Var(Z_q) ≤ C/t`) and §15.8 (`Q18`). -/
theorem box_var_blockedFrac_le (d l N : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (B : Finset (X d l)) (hB : B.Nonempty) :
    (∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          ((((blockedSeam d l (permOf d l N cfg.1) cfg.2 ∩ B).card : ℝ) / (B.card : ℝ)) -
            bL d l N p q) ^ 2) ≤
      1 / (B.card : ℝ) +
        (3 / ((B.card : ℝ) ^ 2)) * ∑ i ∈ B, ∑ j ∈ B.erase i, sHit d l N p q i j +
        8 * (N : ℝ) * ((d * V d l : ℝ) * p) ^ 2 := by
  let ε := 2 * (N : ℝ) * ((d * V d l : ℝ) * p) ^ 2
  have hε0 : 0 ≤ ε := by positivity
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  -- Expand `(Z_B - bL)^2 = (1/|B|^2) * ∑ i ∈ B, ∑ j ∈ B, (1_{i ∈ B_E} - bL)(1_{j ∈ B_E} - bL)`
  have hexp : ∀ cfg : SwitchCfg d l N × SoftCfg d l,
      ((((blockedSeam d l (permOf d l N cfg.1) cfg.2 ∩ B).card : ℝ) / (B.card : ℝ)) -
        bL d l N p q) ^ 2 =
      (1 / ((B.card : ℝ) ^ 2)) * ∑ i ∈ B, ∑ j ∈ B,
        ((if i ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0) - bL d l N p q) *
        ((if j ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0) - bL d l N p q) := by
    intro cfg
    have hcard : ((blockedSeam d l (permOf d l N cfg.1) cfg.2 ∩ B).card : ℝ) =
        ∑ i ∈ B, if i ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole, Finset.inter_comm]
      rfl
    have hlin : ((blockedSeam d l (permOf d l N cfg.1) cfg.2 ∩ B).card : ℝ) / (B.card : ℝ) -
        bL d l N p q =
        (1 / (B.card : ℝ)) * ∑ i ∈ B,
          ((if i ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0) - bL d l N p q) := by
      rw [hcard, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      field_simp [hBpos.ne']
    rw [hlin, mul_pow, div_pow, one_pow, sq (∑ i ∈ B, _), Finset.sum_mul_sum]
  simp_rw [hexp, ← mul_assoc]
  -- Pull `(1 / |B|^2)` out and swap sums!
  have hswap : (∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg * (1 / (B.card : ℝ) ^ 2) *
        ∑ i ∈ B, ∑ j ∈ B,
          ((if i ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0) - bL d l N p q) *
          ((if j ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0) - bL d l N p q)) =
      (1 / (B.card : ℝ) ^ 2) * ∑ i ∈ B, ∑ j ∈ B,
        ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg *
          (((if i ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0) - bL d l N p q) *
           ((if j ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0) - bL d l N p q)) := by
    rw [Finset.mul_sum]
    trans ∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ i ∈ B, ∑ j ∈ B,
        (1 / (B.card : ℝ) ^ 2) * (jointWeight d l N p q cfg *
          (((if i ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0) - bL d l N p q) *
           ((if j ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0) - bL d l N p q)))
    · apply Finset.sum_congr rfl; intro cfg _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]
  rw [hswap]
  -- Bound each `(i, j)` covariance term!
  have hbL_bounds : 0 ≤ bL d l N p q ∧ bL d l N p q ≤ 1 := by
    rw [bL_eq_avg_bVertex]
    have hVpos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
    constructor
    · exact mul_nonneg (one_div_nonneg.mpr hVpos.le)
        (Finset.sum_nonneg fun x _ => (bVertex_bounds d l N hp0 hp1 hq0.le hq1 x).1)
    · calc (1 / (V d l : ℝ)) * ∑ x : X d l, bVertex d l N p q x
          ≤ (1 / (V d l : ℝ)) * ∑ _x : X d l, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun x _ => (bVertex_bounds d l N hp0 hp1 hq0.le hq1 x).2)
              (one_div_nonneg.mpr hVpos.le)
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, mul_one,
              one_div_mul_cancel hVpos.ne']
  have hdiag : ∀ i : X d l,
      (∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg *
        (((if i ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0) - bL d l N p q) *
         ((if i ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0) - bL d l N p q))) ≤ 1 := by
    intro i
    calc _ ≤ ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * 1 := by
          apply Finset.sum_le_sum; intro cfg _
          apply mul_le_mul_of_nonneg_left _ (jointWeight_nonneg d l N hp0 hp1 hq0.le hq1 cfg)
          split_ifs <;> nlinarith [hbL_bounds.1, hbL_bounds.2]
      _ = 1 := by simp [sum_jointWeight_eq_one]
  have hoff : ∀ i j : X d l, i ≠ j →
      (∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg *
        (((if i ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0) - bL d l N p q) *
         ((if j ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0) - bL d l N p q))) ≤
      (3 / 2 : ℝ) * (sHit d l N p q i j + sHit d l N p q j i) + 4 * ε := by
    intro i j hij
    -- Expand `E[(1_i - bL)(1_j - bL)] = P({i,j} ⊆ B_E) - bL * b_i - bL * b_j + bL^2`
    have hexpand : (∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg *
        (((if i ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0) - bL d l N p q) *
         ((if j ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0) - bL d l N p q))) =
        (∑ cfg : SwitchCfg d l N × SoftCfg d l,
          if ({i, j} : Finset (X d l)) ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2
          then jointWeight d l N p q cfg else 0) -
        bL d l N p q * bVertex d l N p q i - bL d l N p q * bVertex d l N p q j +
        (bL d l N p q) ^ 2 := by
      have hterm : ∀ cfg : SwitchCfg d l N × SoftCfg d l,
          jointWeight d l N p q cfg *
            (((if i ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0) - bL d l N p q) *
             ((if j ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0) - bL d l N p q)) =
          (if ({i, j} : Finset (X d l)) ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2
            then jointWeight d l N p q cfg else 0) -
          bL d l N p q * (if i ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2
            then jointWeight d l N p q cfg else 0) -
          bL d l N p q * (if j ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2
            then jointWeight d l N p q cfg else 0) +
          (bL d l N p q) ^ 2 * jointWeight d l N p q cfg := by
        intro cfg
        by_cases hi : i ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2
        · by_cases hj : j ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2
          · have hsub : ({i, j} : Finset (X d l)) ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 := by
              intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
            simp [hi, hj, hsub]; ring
          · have hnsub : ¬ ({i, j} : Finset (X d l)) ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 :=
              fun h => hj (h (mem_insert_of_mem (mem_singleton_self j)))
            simp [hi, hj, hnsub]; ring
        · have hnsub : ¬ ({i, j} : Finset (X d l)) ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 :=
            fun h => hi (h (mem_insert_self i _))
          by_cases hj : j ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 <;>
            simp [hi, hj, hnsub] <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        prob_single_blocked_eq_bVertex, sum_jointWeight_eq_one, mul_one]
    rw [hexpand]
    have h31 := eq31_two_point_blocked d l N hp0 hp1 hq0.le hq1 hij
    have hbi := bVertex_bounds d l N hp0 hp1 hq0.le hq1 i
    have hbj := bVertex_bounds d l N hp0 hp1 hq0.le hq1 j
    have hdi := abs_bVertex_sub_bL_le d l N hp0 hp1 hq0.le hq1 i
    have hdj := abs_bVertex_sub_bL_le d l N hp0 hp1 hq0.le hq1 j
    have hsij_nn : 0 ≤ sHit d l N p q i j := Finset.sum_nonneg fun ω _ =>
      mul_nonneg (bernWeight_nonneg d l N p hp0 hp1 ω)
        (by unfold hitWeightTo; split_ifs <;> [exact pow_nonneg (by linarith) _; exact le_rfl])
    have hsji_nn : 0 ≤ sHit d l N p q j i := Finset.sum_nonneg fun ω _ =>
      mul_nonneg (bernWeight_nonneg d l N p hp0 hp1 ω)
        (by unfold hitWeightTo; split_ifs <;> [exact pow_nonneg (by linarith) _; exact le_rfl])
    have hsij_le : sHit d l N p q i j ≤ 1 := by
      calc sHit d l N p q i j ≤ ∑ ω, bernWeight d l N p ω * 1 :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
              (by unfold hitWeightTo; split_ifs <;> [exact pow_le_one₀ (by linarith) (by linarith); norm_num])
              (bernWeight_nonneg d l N p hp0 hp1 ω)
        _ = 1 := by simp [sum_bernWeight_eq_one]
    have hsji_le : sHit d l N p q j i ≤ 1 := by
      calc sHit d l N p q j i ≤ ∑ ω, bernWeight d l N p ω * 1 :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
              (by unfold hitWeightTo; split_ifs <;> [exact pow_le_one₀ (by linarith) (by linarith); norm_num])
              (bernWeight_nonneg d l N p hp0 hp1 ω)
        _ = 1 := by simp [sum_bernWeight_eq_one]
    -- Algebra: let `m = (b_i + b_j)/2`, `s = (s_{ij} + s_{ji})/2`.
    -- `(m + s)^2 - 2 bL m + bL^2 = (m - bL)^2 + 2 m s + s^2 ≤ |m - bL| * 2 + 3 s` (Wait: `|m - bL| ≤ ε` AND `|m - bL| ≤ 1` so `(m - bL)^2 ≤ |m - bL| ≤ ε`!)
    let m := (bVertex d l N p q i + bVertex d l N p q j) / 2
    let s := (sHit d l N p q i j + sHit d l N p q j i) / 2
    have hm_eq : bVertex d l N p q i + bVertex d l N p q j = 2 * m := by dsimp [m]; ring
    have hs_eq : sHit d l N p q i j + sHit d l N p q j i = 2 * s := by dsimp [s]; ring
    have hm_bounds : 0 ≤ m ∧ m ≤ 1 := ⟨by dsimp [m]; linarith [hbi.1, hbj.1], by dsimp [m]; linarith [hbi.2, hbj.2]⟩
    have hs_bounds : 0 ≤ s ∧ s ≤ 1 := ⟨by dsimp [s]; linarith [hsij_nn, hsji_nn], by dsimp [s]; linarith [hsij_le, hsji_le]⟩
    have hmdiff : |m - bL d l N p q| ≤ ε := by
      rw [abs_le] at hdi hdj ⊢
      dsimp only [m, ε]
      constructor <;> linarith [hdi.1, hdi.2, hdj.1, hdj.2]
    have hmdiff1 : |m - bL d l N p q| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hm_bounds.1, hm_bounds.2, hbL_bounds.1, hbL_bounds.2]
    have hmsq : (m - bL d l N p q) ^ 2 ≤ ε := by
      calc (m - bL d l N p q) ^ 2 = |m - bL d l N p q| * |m - bL d l N p q| := by rw [← sq, sq_abs]
        _ ≤ 1 * ε := mul_le_mul hmdiff1 hmdiff (abs_nonneg _) zero_le_one
        _ = ε := one_mul ε
    have h31' : (∑ cfg : SwitchCfg d l N × SoftCfg d l,
        if ({i, j} : Finset (X d l)) ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2
        then jointWeight d l N p q cfg else 0) ≤ (m + s) ^ 2 := h31
    have hcomb : (m + s) ^ 2 - bL d l N p q * bVertex d l N p q i - bL d l N p q * bVertex d l N p q j +
        (bL d l N p q) ^ 2 = (m - bL d l N p q) ^ 2 + 2 * m * s + s ^ 2 := by
      have hbm : bL d l N p q * bVertex d l N p q i + bL d l N p q * bVertex d l N p q j =
          2 * bL d l N p q * m := by
        calc bL d l N p q * bVertex d l N p q i + bL d l N p q * bVertex d l N p q j
            = bL d l N p q * (bVertex d l N p q i + bVertex d l N p q j) := by ring
          _ = bL d l N p q * (2 * m) := by rw [hm_eq]
          _ = 2 * bL d l N p q * m := by ring
      linarith [hbm, show (m + s) ^ 2 - 2 * bL d l N p q * m + (bL d l N p q) ^ 2 =
        (m - bL d l N p q) ^ 2 + 2 * m * s + s ^ 2 by ring]
    nlinarith [h31', hcomb, hmsq, hm_bounds.1, hm_bounds.2, hs_bounds.1, hs_bounds.2, hs_eq, hε0]
  -- Sum over `i ∈ B, j ∈ B` splitting `j = i` and `j ∈ B.erase i`!
  have hsum_le : (∑ i ∈ B, ∑ j ∈ B,
        ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg *
          (((if i ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0) - bL d l N p q) *
           ((if j ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0) - bL d l N p q))) ≤
      (B.card : ℝ) +
        3 * (∑ i ∈ B, ∑ j ∈ B.erase i, sHit d l N p q i j) +
        4 * ε * ((B.card : ℝ) ^ 2) := by
    have hsplit : ∀ i ∈ B,
        (∑ j ∈ B, ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg *
          (((if i ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0) - bL d l N p q) *
           ((if j ∈ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0) - bL d l N p q))) ≤
        1 + ∑ j ∈ B.erase i, ((3 / 2 : ℝ) * (sHit d l N p q i j + sHit d l N p q j i) + 4 * ε) := by
      intro i hiB
      rw [← Finset.add_sum_erase _ _ hiB]
      exact add_le_add (hdiag i) (Finset.sum_le_sum fun j hj => hoff i j (ne_of_mem_erase hj).symm)
    calc _ ≤ ∑ i ∈ B, (1 + ∑ j ∈ B.erase i,
              ((3 / 2 : ℝ) * (sHit d l N p q i j + sHit d l N p q j i) + 4 * ε)) :=
          Finset.sum_le_sum hsplit
      _ = (B.card : ℝ) +
            (3 / 2 : ℝ) * (∑ i ∈ B, ∑ j ∈ B.erase i, sHit d l N p q i j) +
            (3 / 2 : ℝ) * (∑ i ∈ B, ∑ j ∈ B.erase i, sHit d l N p q j i) +
            (∑ i ∈ B, ∑ _j ∈ B.erase i, (4 * ε)) := by
          simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          ring
      _ ≤ (B.card : ℝ) +
            3 * (∑ i ∈ B, ∑ j ∈ B.erase i, sHit d l N p q i j) +
            4 * ε * ((B.card : ℝ) ^ 2) := by
          have hsym : ∑ i ∈ B, ∑ j ∈ B.erase i, sHit d l N p q j i =
              ∑ i ∈ B, ∑ j ∈ B.erase i, sHit d l N p q i j := by
            have hfilt : ∀ f : X d l → X d l → ℝ,
                ∑ i ∈ B, ∑ j ∈ B.erase i, f i j = ∑ i ∈ B, ∑ j ∈ B, if j ≠ i then f i j else 0 := by
              intro f; apply Finset.sum_congr rfl; intro i _
              rw [← Finset.sum_filter]
              congr 1; ext j; simp [Finset.mem_erase, and_comm]
            rw [hfilt (fun i j => sHit d l N p q j i), hfilt (fun i j => sHit d l N p q i j),
              Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            by_cases h : i ≠ j <;> simp [h, ne_comm]
          have heps_le : ∑ i ∈ B, ∑ _j ∈ B.erase i, (4 * ε) ≤ 4 * ε * ((B.card : ℝ) ^ 2) := by
            calc ∑ i ∈ B, ∑ _j ∈ B.erase i, (4 * ε)
                ≤ ∑ _i ∈ B, ∑ _j ∈ B, (4 * ε) :=
                  Finset.sum_le_sum fun i _ =>
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i B) (fun _ _ _ => by linarith)
              _ = 4 * ε * ((B.card : ℝ) ^ 2) := by
                  simp only [Finset.sum_const, nsmul_eq_mul]; ring
          linarith [hsym, heps_le]
  calc (1 / (B.card : ℝ) ^ 2) * _
      ≤ (1 / (B.card : ℝ) ^ 2) *
          ((B.card : ℝ) + 3 * (∑ i ∈ B, ∑ j ∈ B.erase i, sHit d l N p q i j) +
            4 * ε * ((B.card : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 1 / (B.card : ℝ) +
          (3 / ((B.card : ℝ) ^ 2)) * ∑ i ∈ B, ∑ j ∈ B.erase i, sHit d l N p q i j +
          8 * (N : ℝ) * ((d * V d l : ℝ) * p) ^ 2 := by
        dsimp only [ε]
        field_simp [hBpos.ne']
        ring

/-- Global variance bound for `Z_q = |blockedSeam| / V` (§10.2):
`Var(Z_q) ≤ 4 / (q * V) + 8 * N * (d * V * p)^2`. -/
theorem var_blockedFrac_le (d l N : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          ((((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) / (V d l : ℝ)) -
            bL d l N p q) ^ 2) ≤
      4 / (q * (V d l : ℝ)) + 8 * (N : ℝ) * ((d * V d l : ℝ) * p) ^ 2 := by
  have huniv_ne : (univ : Finset (X d l)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ, card_X]; exact V_pos d l)
  have hbox := box_var_blockedFrac_le d l N hp0 hp1 hq0 hq1 univ huniv_ne
  simp only [Finset.inter_univ, Finset.card_univ, card_X] at hbox
  have hVpos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hsum_s : ∑ i : X d l, ∑ j ∈ univ.erase i, sHit d l N p q i j ≤ (V d l : ℝ) / q := by
    calc ∑ i : X d l, ∑ j ∈ univ.erase i, sHit d l N p q i j
        ≤ ∑ _i : X d l, (1 / q) := Finset.sum_le_sum fun i _ => sum_sHit_erase_le d l N hp0 hp1 hq0 hq1 i
      _ = (V d l : ℝ) / q := by rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, mul_one_div]
  have h1 : 1 / (V d l : ℝ) ≤ 1 / (q * (V d l : ℝ)) := by
    rw [div_le_div_iff₀ hVpos (mul_pos hq0 hVpos)]
    nlinarith
  have h2 : (3 / ((V d l : ℝ) ^ 2)) * ∑ i : X d l, ∑ j ∈ univ.erase i, sHit d l N p q i j ≤
      3 / (q * (V d l : ℝ)) := by
    calc (3 / ((V d l : ℝ) ^ 2)) * ∑ i : X d l, ∑ j ∈ univ.erase i, sHit d l N p q i j
        ≤ (3 / ((V d l : ℝ) ^ 2)) * ((V d l : ℝ) / q) :=
          mul_le_mul_of_nonneg_left hsum_s (by positivity)
      _ = 3 / (q * (V d l : ℝ)) := by field_simp [hVpos.ne', hq0.ne']
  have h4 : 1 / (q * (V d l : ℝ)) + 3 / (q * (V d l : ℝ)) = 4 / (q * (V d l : ℝ)) := by ring
  linarith [hbox, h1, h2, h4]

end Eq31AndVariance

end Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
