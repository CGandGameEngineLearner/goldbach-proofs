import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RoundWalkMartingale

/-!
# Section 16.7.1 Displacement Moments `(D8)` via Forced-Transport Bootstrap

Proves `(D8)` on any fixed `GoodExposureD7` exposure (simultaneously for forward and backward
directions) by combining:
1. The round-walk exponential martingale bound `martingale_Lp_le` from `RoundWalkMartingale`,
2. The `k`-fold ordered product bound `ordered_prod_aRound_le` (by Markov splitting at `T.min'`),
3. The first-moment bound `exp_sum_aRound_le_of_hyp` from `(D7)` + `goodExposureD7_nash_decay` +
   Markov tail outside `r_{l+1} = β^ν (β^(1/4) + √(l + 2))`,
   `P! (1 + b)^P` higher-moment bound AND its discrete bootstrap closure lemma!).

Exports:
- `displacement_moments_D8`: `E[(rhoZ (liftT x₀ X_R) (liftT x₀ u))^P] ≤ (C_P (β^(1/4) + √t))^P`
- `extSegBoxSeq_tail_le_D8`: Markov spatial tail bound on `extSegBoxSeq` (forward & backward)
- `extSegBoxSeq_weighted_l1_le_D8`: weighted `L¹` moment bound for arbitrary layer slices `m`
  (peeling `< 2 * d` leading and `< 2 * d` trailing layers!)
-/

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section

/-! ## Section 1: Metric & Modular Shift Helpers -/

/-- `liftT x₀` is an exact isometry from `rhoT` to `rhoZ` on vertices within `< L / 4` of `redT x₀`. -/
lemma rhoZ_liftT_eq_rhoT {d L : ℕ} [NeZero L] {x₀ : Fin d → ℤ} {u v : Tor d L}
    (hu : rhoT u (redT x₀) < (L : ℝ) / 4) (hv : rhoT v (redT x₀) < (L : ℝ) / 4) :
    rhoZ (liftT x₀ u) (liftT x₀ v) = rhoT u v := by
  have h1 : rhoZ (liftT x₀ u) (liftT x₀ v) < (L : ℝ) / 2 := by
    calc rhoZ (liftT x₀ u) (liftT x₀ v)
        ≤ rhoZ (liftT x₀ u) x₀ + rhoZ x₀ (liftT x₀ v) := rhoZ_tri _ _ _
      _ = rhoZ (liftT x₀ u) x₀ + rhoZ (liftT x₀ v) x₀ := by rw [rhoZ_symm x₀]
      _ = rhoT u (redT x₀) + rhoT v (redT x₀) := by rw [rhoZ_liftT, rhoZ_liftT]
      _ < (L : ℝ) / 2 := by linarith
  have h2 := rhoT_redT_eq_rhoZ (L := L) (x₀ := liftT x₀ v) (y := liftT x₀ u) h1
  rw [redT_liftT, redT_liftT] at h2
  exact h2.symm

/-- `rhoZ` bound from coordinatewise `|·|` bounds. -/
lemma rhoZ_pow_le_sum_coord_pow {d : ℕ} (x y : Fin d → ℤ) {p : ℕ} (hp : 1 ≤ p) :
    rhoZ x y ^ p ≤ ∑ i : Fin d, |(x i : ℝ) - (y i : ℝ)| ^ p := by
  by_cases hd0 : d = 0
  · subst hd0; have h0 : (fun j : Fin 0 => ((x j : ℝ) - (y j : ℝ))) = 0 := Subsingleton.elim _ _
    rw [rhoZ, h0, norm_zero, zero_pow (by omega : p ≠ 0)]; simp
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d => |(x i : ℝ) - (y i : ℝ)|) hne
    have hrho : rhoZ x y ≤ |(x i₀ : ℝ) - (y i₀ : ℝ)| := by
      unfold rhoZ
      rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro i; rw [Real.norm_eq_abs]; exact hi₀ i (Finset.mem_univ i)
    calc rhoZ x y ^ p ≤ |(x i₀ : ℝ) - (y i₀ : ℝ)| ^ p := pow_le_pow_left₀ (rhoZ_nonneg _ _) hrho p
      _ ≤ ∑ i : Fin d, |(x i : ℝ) - (y i : ℝ)| ^ p :=
        Finset.single_le_sum (f := fun i : Fin d => |(x i : ℝ) - (y i : ℝ)| ^ p) (fun i _ => pow_nonneg (abs_nonneg _) p) (Finset.mem_univ i₀)

/-- Round-shifted `holeLayerDir` is always of the form `cycLayer s₀ (2 * d * r'.val)`. -/
lemma holeLayerDir_round_eq_cycLayer {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    (dir : Bool) (s₀ : Fin (numLayers d N)) (r₀ : Fin N) (m : ℕ) :
    ∃ r' : Fin N,
      holeLayerDir dir (cycLayer s₀ (2 * d * r₀.val)) (2 * d * m) = cycLayer s₀ (2 * d * r'.val) := by
  let S := numLayers d N
  have hS : 0 < S := numLayers_pos hd hN
  cases dir
  · refine ⟨⟨(r₀.val + m) % N, Nat.mod_lt _ hN⟩, ?_⟩
    apply Fin.ext; simp only [holeLayerDir, Bool.false_eq_true, ↓reduceIte, cycLayer]
    have h1 : (s₀.val + 2 * d * r₀.val) % S + 2 * d * m ≡ s₀.val + 2 * d * (r₀.val + m) [MOD S] := by
      have hm := Nat.mod_modEq (s₀.val + 2 * d * r₀.val) S
      simpa [Nat.mul_add, Nat.add_assoc] using hm.add_right (2 * d * m)
    have h2 : 2 * d * (r₀.val + m) ≡ 2 * d * ((r₀.val + m) % N) [MOD S] := by
      have hq : r₀.val + m = N * ((r₀.val + m) / N) + (r₀.val + m) % N := (Nat.div_add_mod _ _).symm
      rw [Nat.ModEq]
      conv_lhs => rw [hq, Nat.mul_add]
      rw [show 2 * d * (N * ((r₀.val + m) / N)) = S * ((r₀.val + m) / N) by dsimp only [S, numLayers]; ring,
        Nat.mul_add_mod]
    exact h1.trans (h2.add_left s₀.val)
  · refine ⟨⟨(r₀.val + N - m % N) % N, Nat.mod_lt _ hN⟩, ?_⟩
    apply Fin.ext; simp only [holeLayerDir, ↓reduceIte, cycLayerBack, cycLayer]
    have hmN : m % N < N := Nat.mod_lt _ hN
    have hmul_mod : (2 * d * m) % S = 2 * d * (m % N) := by
      dsimp only [S, numLayers]; exact Nat.mul_mod_mul_left (2 * d) m N
    rw [hmul_mod]
    have h1 : (s₀.val + 2 * d * r₀.val) % S + S - 2 * d * (m % N) ≡
        s₀.val + 2 * d * r₀.val + (S - 2 * d * (m % N)) [MOD S] := by
      have hlt : 2 * d * (m % N) ≤ S := by dsimp only [S, numLayers]; exact Nat.mul_le_mul_left _ hmN.le
      rw [show (s₀.val + 2 * d * r₀.val) % S + S - 2 * d * (m % N) =
            (s₀.val + 2 * d * r₀.val) % S + (S - 2 * d * (m % N)) by omega]
      exact (Nat.mod_modEq _ S).add_right _
    have h2 : s₀.val + 2 * d * r₀.val + (S - 2 * d * (m % N)) =
        s₀.val + 2 * d * (r₀.val + N - m % N) := by
      dsimp only [S, numLayers]
      have hle : 2 * d * (m % N) ≤ 2 * d * N := Nat.mul_le_mul_left _ hmN.le
      rw [Nat.mul_sub_left_distrib, Nat.mul_add]; omega
    have h3 : 2 * d * (r₀.val + N - m % N) ≡ 2 * d * ((r₀.val + N - m % N) % N) [MOD S] := by
      have hq := (Nat.div_add_mod (r₀.val + N - m % N) N).symm
      rw [Nat.ModEq]
      conv_lhs => rw [hq, Nat.mul_add]
      rw [show 2 * d * (N * ((r₀.val + N - m % N) / N)) = S * ((r₀.val + N - m % N) / N) by
        dsimp only [S, numLayers]; ring, Nat.mul_add_mod]
    exact h1.trans (h2 ▸ h3.add_left s₀.val)

/-- Any block of `R_u` rounds along `layDir dir` is a permutation of `2 * d * R_u` consecutive forward layers
starting at some `cycLayer s₀ (2 * d * r_blk.val)`. -/
lemma layDir_block_equiv_fwd {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    (dir : Bool) (s₀ : Fin (numLayers d N)) (r₀ : Fin N) (r_off R_u : ℕ) :
    ∃ (r_blk : Fin N) (e : (Fin R_u × Fin (2 * d)) ≃ Fin (2 * d * R_u)),
      ∀ (m : Fin R_u) (j : Fin (2 * d)),
        layDir dir (cycLayer s₀ (2 * d * r₀.val)) (2 * d * (r_off + m.val) + j.val) =
          cycLayer (cycLayer s₀ (2 * d * r_blk.val)) (e (m, j)).val := by
  cases dir
  · obtain ⟨r_blk, hr_blk⟩ := holeLayerDir_round_eq_cycLayer hd hN false s₀ r₀ r_off
    let e : (Fin R_u × Fin (2 * d)) ≃ Fin (2 * d * R_u) :=
      { toFun := fun p => ⟨2 * d * p.1.val + p.2.val, by
          have h1 := p.1.isLt; have h2 := p.2.isLt
          have h3 : 2 * d * (p.1.val + 1) ≤ 2 * d * R_u := Nat.mul_le_mul_left _ h1
          rw [Nat.mul_add, mul_one] at h3; omega⟩
        invFun := fun i => (⟨i.val / (2 * d), Nat.div_lt_of_lt_mul i.isLt⟩,
          ⟨i.val % (2 * d), Nat.mod_lt _ (by omega)⟩)
        left_inv := fun ⟨m, j⟩ => Prod.ext
          (Fin.ext (by
            dsimp only
            rw [Nat.mul_add_div (by omega : 0 < 2 * d), Nat.div_eq_of_lt j.isLt, add_zero]))
          (Fin.ext (by dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]))
        right_inv := fun i => Fin.ext (by dsimp only; exact Nat.div_add_mod i.val (2 * d)) }
    refine ⟨r_blk, e, fun m j => ?_⟩
    have hsh := layDir_shift_round false (cycLayer s₀ (2 * d * r₀.val)) r_off (2 * d * m.val + j.val)
    rw [hr_blk] at hsh
    simpa [layDir, e, Nat.mul_add, Nat.add_assoc] using hsh
  · obtain ⟨r_blk, hr_blk⟩ := holeLayerDir_round_eq_cycLayer hd hN true s₀ r₀ (r_off + R_u)
    let e : (Fin R_u × Fin (2 * d)) ≃ Fin (2 * d * R_u) :=
      { toFun := fun p => ⟨2 * d * R_u - 1 - (2 * d * p.1.val + p.2.val), by
          have h1 := p.1.isLt; have h2 := p.2.isLt
          have h3 : 2 * d * (p.1.val + 1) ≤ 2 * d * R_u := Nat.mul_le_mul_left _ h1
          rw [Nat.mul_add, mul_one] at h3; omega⟩
        invFun := fun i =>
          let t := 2 * d * R_u - 1 - i.val
          (⟨t / (2 * d), Nat.div_lt_of_lt_mul (by
            have hi := i.isLt
            dsimp only [t]; omega)⟩,
           ⟨t % (2 * d), Nat.mod_lt _ (by omega)⟩)
        left_inv := fun ⟨m, j⟩ => by
          have h1 := m.isLt; have h2 := j.isLt
          have h3 : 2 * d * (m.val + 1) ≤ 2 * d * R_u := Nat.mul_le_mul_left _ h1
          rw [Nat.mul_add, mul_one] at h3
          have ht : 2 * d * R_u - 1 - (2 * d * R_u - 1 - (2 * d * m.val + j.val)) = 2 * d * m.val + j.val := by omega
          refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
          · dsimp only; rw [ht, Nat.mul_add_div (by omega : 0 < 2 * d), Nat.div_eq_of_lt h2, add_zero]
          · dsimp only; rw [ht, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
        right_inv := fun i => Fin.ext (by
          dsimp only
          have hdiv := Nat.div_add_mod (2 * d * R_u - 1 - i.val) (2 * d)
          have hi := i.isLt
          omega) }
    refine ⟨r_blk, e, fun m j => ?_⟩
    set s_start := cycLayer s₀ (2 * d * r₀.val)
    set s_base := cycLayer s₀ (2 * d * r_blk.val)
    have hstep : cycLayer s_base (2 * d * R_u) = holeLayerDir true s_start (2 * d * r_off) := by
      have hiter : ∀ t : ℕ, cycLayer (cycLayerBack s_start (2 * d * r_off + t)) t = cycLayerBack s_start (2 * d * r_off) := by
        intro t
        induction t with
        | zero => simp [cycLayer_zero]
        | succ t ih =>
          have h1 : cycLayer (cycLayerBack s_start (2 * d * r_off + (t + 1))) (t + 1) =
              cycLayer (nextLayer (cycLayerBack s_start (2 * d * r_off + t + 1))) t := by
            have hnext : cycLayer (cycLayerBack s_start (2 * d * r_off + (t + 1))) 1 =
                nextLayer (cycLayerBack s_start (2 * d * r_off + t + 1)) := by
              rw [show 2 * d * r_off + (t + 1) = 2 * d * r_off + t + 1 by omega]
              exact (cycLayer_succ _ 0).trans (by rw [cycLayer_zero])
            have hadd : cycLayer (cycLayerBack s_start (2 * d * r_off + (t + 1))) (1 + t) =
                cycLayer (cycLayer (cycLayerBack s_start (2 * d * r_off + (t + 1))) 1) t := by
              apply Fin.ext; simp [cycLayer, Nat.mod_add_mod, Nat.add_assoc]
            rw [Nat.add_comm 1 t] at hadd; rw [hadd, hnext]
          rw [h1, nextLayer_cycLayerBack_succ, ih]
      have hsb : s_base = cycLayerBack s_start (2 * d * r_off + 2 * d * R_u) := by
        rw [← Nat.mul_add]; exact hr_blk.symm
      rw [hsb]; exact hiter (2 * d * R_u)
    have hlt : 2 * d * m.val + j.val < 2 * d * R_u := by
      have h1 := m.isLt; have h2 := j.isLt
      have h3 : 2 * d * (m.val + 1) ≤ 2 * d * R_u := Nat.mul_le_mul_left _ h1
      rw [Nat.mul_add, mul_one] at h3; omega
    have hsub := cycLayer_sub_eq_cycLayerBack s_base (K := 2 * d * R_u) (k := 2 * d * m.val + j.val) hlt
    rw [hstep] at hsub
    have hsh := layDir_shift_round true s_start r_off (2 * d * m.val + j.val)
    rw [show 2 * d * (r_off + m.val) + j.val = 2 * d * r_off + (2 * d * m.val + j.val) by ring, hsh]
    dsimp only [layDir, holeLayerDir, e] at hsub ⊢
    exact hsub.symm

/-- `extSegBoxSeq` along `layDir dir` matches `extSegBox` (forward) or `(extSegBox)ᵀ` (backward), hence
inherits the exact `goodExposureD7_nash_decay` pointwise bound! -/
lemma extSegBoxSeq_layDir_nash_le {d L N : ℕ} [NeZero L] (bt : BootToolkit d)
    (hL : Even L) (hN : 0 < N) {β A_big C_d7 : ℝ} (hβ1 : 1 ≤ β)
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (hA : bt.A₀_nash ≤ A_big) (hLA : 100 * (A_big + 1) ≤ (L : ℝ))
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (x₀ : Fin d → ℤ)
    (ω : SwCfg d L N bt.hd) (hGood : GoodExposureD7 bt hL hN β s₀ T₀ x₀ A_big C_d7 ω)
    (dir : Bool) (r₀ : Fin N) {R : ℕ} (hR : 2 ≤ R) (ht1 : 1 ≤ (R : ℝ) * β / (N : ℝ))
    {u v : Tor d L} (hu : u ∈ boxT x₀ A_big) (hv : v ∈ boxT x₀ A_big)
    (hu_nb : u ∉ blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀)
      (holeLayerDir dir (cycLayer s₀ (2 * d * r₀.val)) 0) ω)
    (hv_nb : v ∉ blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀)
      (holeLayerDir dir (cycLayer s₀ (2 * d * r₀.val)) (2 * d * R)) ω) :
    extSegBoxSeq hL bt.hd hN β (softPins d L N ∪ testPins s₀ T₀) ω x₀ A_big
      (layDir dir (cycLayer s₀ (2 * d * r₀.val))) (2 * d * R) v u ≤
      bt.C_pt * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by
  set P := softPins d L N ∪ testPins s₀ T₀
  cases dir
  · -- Forward: `extSegBoxSeq (cycLayer s_start) (2*d*R) = extSegBox s_start (2*d*R)`
    have hseq : extSegBoxSeq hL bt.hd hN β P ω x₀ A_big
        (layDir false (cycLayer s₀ (2 * d * r₀.val))) (2 * d * R) =
        extSegBox hL bt.hd hN β P ω x₀ A_big (cycLayer s₀ (2 * d * r₀.val)) (2 * d * R) :=
      (extSegBox_eq_seq hL bt.hd hN β P ω x₀ A_big (cycLayer s₀ (2 * d * r₀.val)) (2 * d * R)).symm
    rw [hseq]
    have h0 : holeLayerDir false (cycLayer s₀ (2 * d * r₀.val)) 0 = cycLayer s₀ (2 * d * r₀.val) := by
      simp [holeLayerDir, cycLayer_zero]
    rw [h0] at hu_nb
    exact (goodExposureD7_nash_decay bt hL hN hβ1 hN_big hA hLA s₀ T₀ x₀ ω hGood r₀ hR ht1
      u hu v hv hu_nb hv_nb).1
  · -- Backward: `extSegBoxSeq (layDir true s_end) (2*d*R) = (extSegBox s_a (2*d*R))ᵀ` where `s_a = cycLayerBack s_end (2*d*R)`!
    obtain ⟨r_a, hr_a⟩ := holeLayerDir_round_eq_cycLayer bt.hd hN true s₀ r₀ R
    set s_end := cycLayer s₀ (2 * d * r₀.val)
    set s_a := cycLayer s₀ (2 * d * r_a.val)
    have hstep_a : cycLayer s_a (2 * d * R) = s_end := by
      have hiter : ∀ t : ℕ, cycLayer (cycLayerBack s_end t) t = s_end := by
        intro t; induction t with
        | zero => simp [cycLayerBack_zero, cycLayer_zero]
        | succ t ih =>
          have h1 : cycLayer (cycLayerBack s_end (t + 1)) (t + 1) =
              cycLayer (nextLayer (cycLayerBack s_end (t + 1))) t := by
            have hnext : cycLayer (cycLayerBack s_end (t + 1)) 1 = nextLayer (cycLayerBack s_end (t + 1)) := by
              rw [show (1 : ℕ) = 0 + 1 from rfl, cycLayer_succ, cycLayer_zero]
            have hadd : cycLayer (cycLayerBack s_end (t + 1)) (1 + t) =
                cycLayer (cycLayer (cycLayerBack s_end (t + 1)) 1) t := by
              apply Fin.ext; simp [cycLayer, Nat.mod_add_mod, Nat.add_assoc]
            rw [Nat.add_comm 1 t] at hadd; rw [hadd, hnext]
          rw [h1, nextLayer_cycLayerBack_succ, ih]
      have hsa : s_a = cycLayerBack s_end (2 * d * R) := hr_a.symm
      rw [hsa]; exact hiter (2 * d * R)
    have hseq : extSegBoxSeq hL bt.hd hN β P ω x₀ A_big (layDir true s_end) (2 * d * R) =
        (extSegBox hL bt.hd hN β P ω x₀ A_big s_a (2 * d * R))ᵀ := by
      rw [extSegBox_transpose_eq_seq]
      have hgen : ∀ m ≤ 2 * d * R,
          extSegBoxSeq hL bt.hd hN β P ω x₀ A_big (layDir true s_end) m =
          extSegBoxSeq hL bt.hd hN β P ω x₀ A_big (fun k => cycLayer s_a (2 * d * R - 1 - k)) m := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm; dsimp only [extSegBoxSeq]; rw [ih (by omega)]
          have hlay : layDir true s_end m = cycLayer s_a (2 * d * R - 1 - m) := by
            have hsub := cycLayer_sub_eq_cycLayerBack s_a (K := 2 * d * R) (k := m) hm
            rw [hstep_a] at hsub; exact hsub.symm
          rw [hlay]
      exact hgen (2 * d * R) le_rfl
    rw [hseq]
    have hu_nb' : u ∉ blockedAtLayer hL bt.hd hN P (cycLayer s_a (2 * d * R)) ω := by
      rw [hstep_a]; simpa [holeLayerDir, cycLayerBack_zero] using hu_nb
    have hv_nb' : v ∉ blockedAtLayer hL bt.hd hN P s_a ω := by
      simpa [s_a, ← hr_a] using hv_nb
    exact (goodExposureD7_nash_decay bt hL hN hβ1 hN_big hA hLA s₀ T₀ x₀ ω hGood r_a hR ht1
      v hv u hu hv_nb' hu_nb').2


/-- Uniform Markov `k`-fold ordered product bound on `aRound`:
if `sup E[∑ a_r] ≤ b`, then `E[∑_{|T| = k} ∏_{r ∈ T} a_r] ≤ b^k` for all `k ≥ 1`! -/
lemma ordered_prod_aRound_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β b : ℝ} (hβ : 0 < β) (hb0 : 0 ≤ b)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (dir : Bool) (R_lim : ℕ)
    (h1 : ∀ (r₀ : Fin N) (u : Tor d L), u ∈ boxT x₀ A →
      u ∉ blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀)
        (holeLayerDir dir (cycLayer s₀ (2 * d * r₀.val)) 0) ω →
      ∀ R' ≤ R_lim,
        ∑ ξ : BitWalk d R', wWalk (pEdge β N) R' ξ *
          ∑ r : Fin R', aRound hL hd hN β (softPins d L N ∪ testPins s₀ T₀) ω x₀ A
            (layDir dir (cycLayer s₀ (2 * d * r₀.val))) r.val
            (roundWalkPos hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω x₀ A
              (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ u r.val r.isLt.le) ≤ b) :
    ∀ k : ℕ, 1 ≤ k →
      ∀ (r₀ : Fin N) (u : Tor d L), u ∈ boxT x₀ A →
        u ∉ blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀)
          (holeLayerDir dir (cycLayer s₀ (2 * d * r₀.val)) 0) ω →
        ∀ R' ≤ R_lim,
          ∑ ξ : BitWalk d R', wWalk (pEdge β N) R' ξ *
            ∑ T ∈ (Finset.univ : Finset (Fin R')).powersetCard k,
              ∏ r ∈ T, aRound hL hd hN β (softPins d L N ∪ testPins s₀ T₀) ω x₀ A
                (layDir dir (cycLayer s₀ (2 * d * r₀.val))) r.val
                (roundWalkPos hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω x₀ A
                  (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ u r.val r.isLt.le) ≤ b ^ k := by
  set P := softPins d L N ∪ testPins s₀ T₀
  set p := pEdge β N
  have hp0 : 0 ≤ p := (pEdge_pos hβ hN).le
  have hp1 : p ≤ 1 := pEdge_lt_one.le
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero =>
    intro r₀ u hu hu_nb R' hR'
    rw [pow_one]
    have hpow1 : ∀ (ξ : BitWalk d R'),
        (∑ T ∈ (Finset.univ : Finset (Fin R')).powersetCard 1,
          ∏ r ∈ T, aRound hL hd hN β P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) r.val
            (roundWalkPos hL hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ u r.val r.isLt.le)) =
        ∑ r : Fin R', aRound hL hd hN β P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) r.val
          (roundWalkPos hL hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ u r.val r.isLt.le) := by
      intro ξ
      rw [Finset.powersetCard_one, Finset.sum_map]
      apply Finset.sum_congr rfl; intro r _; simp
    simp_rw [hpow1]
    exact h1 r₀ u hu hu_nb R' hR'
  | succ m ih =>
    intro r₀ u hu hu_nb R' hR'
    set s_start := cycLayer s₀ (2 * d * r₀.val)
    set lay := layDir dir s_start
    -- Split every `(m + 2)`-subset `T` by its unique minimum element `r₁ = T.min'`:
    have hsplit_T : ∀ ξ : BitWalk d R',
        (∑ T ∈ (Finset.univ : Finset (Fin R')).powersetCard (m + 2),
          ∏ r ∈ T, aRound hL hd hN β P ω x₀ A lay r.val (roundWalkPos hL hd hN P ω x₀ A lay ξ u r.val r.isLt.le)) =
        ∑ r₁ : Fin R',
          aRound hL hd hN β P ω x₀ A lay r₁.val (roundWalkPos hL hd hN P ω x₀ A lay ξ u r₁.val r₁.isLt.le) *
          ∑ T' ∈ ((Finset.univ : Finset (Fin R')).filter (fun r => r₁ < r)).powersetCard (m + 1),
            ∏ r ∈ T', aRound hL hd hN β P ω x₀ A lay r.val (roundWalkPos hL hd hN P ω x₀ A lay ξ u r.val r.isLt.le) := by
      intro ξ
      set f : Fin R' → ℝ := fun r => aRound hL hd hN β P ω x₀ A lay r.val
        (roundWalkPos hL hd hN P ω x₀ A lay ξ u r.val r.isLt.le)
      let S_big : Finset (Σ r₁ : Fin R', Finset (Fin R')) :=
        Finset.univ.sigma (fun r₁ : Fin R' => ((Finset.univ : Finset (Fin R')).filter (fun r => r₁ < r)).powersetCard (m + 1))
      have hbij : ∑ T ∈ (Finset.univ : Finset (Fin R')).powersetCard (m + 2), ∏ r ∈ T, f r =
          ∑ q ∈ S_big, f q.1 * ∏ r ∈ q.2, f r := by
        symm
        refine Finset.sum_bij (fun q _ => insert q.1 q.2) ?_ ?_ ?_ ?_
        · intro ⟨r₁, T'⟩ hq
          have hT' := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hq).2
          have hnot : r₁ ∉ T' := fun hm => lt_irrefl r₁ (Finset.mem_filter.mp (hT'.1 hm)).2
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_insert_of_notMem hnot, hT'.2]⟩
        · intro ⟨r₁, T₁⟩ hq1 ⟨r₂, T₂⟩ hq2 heq
          have hT1 := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hq1).2
          have hT2 := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hq2).2
          have hmin1 : (insert r₁ T₁).min' (Finset.insert_nonempty _ _) = r₁ := by
            apply le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
            apply Finset.le_min'; intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact le_rfl
            · exact (Finset.mem_filter.mp (hT1.1 hy')).2.le
          have hmin2 : (insert r₂ T₂).min' (Finset.insert_nonempty _ _) = r₂ := by
            apply le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
            apply Finset.le_min'; intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact le_rfl
            · exact (Finset.mem_filter.mp (hT2.1 hy')).2.le
          have hr : r₁ = r₂ := by rw [← hmin1, ← hmin2]; simp_rw [heq]
          subst hr
          have hnot1 : r₁ ∉ T₁ := fun hm => lt_irrefl r₁ (Finset.mem_filter.mp (hT1.1 hm)).2
          have hnot2 : r₁ ∉ T₂ := fun hm => lt_irrefl r₁ (Finset.mem_filter.mp (hT2.1 hm)).2
          have hT : T₁ = T₂ := by
            have := congrArg (fun S => S.erase r₁) heq
            rwa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] at this
          subst hT; rfl
        · intro T hT
          have hcard := (Finset.mem_powersetCard.mp hT).2
          have hne : T.Nonempty := Finset.card_pos.mp (by omega)
          let r₁ := T.min' hne
          let T' := T.erase r₁
          refine ⟨⟨r₁, T'⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩, ?_⟩
          · intro y hy
            have hmem := Finset.mem_erase.mp hy
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (Finset.min'_le T y hmem.2) (Ne.symm hmem.1)⟩
          · rw [Finset.card_erase_of_mem (Finset.min'_mem T hne), hcard]; omega
          · exact Finset.insert_erase (Finset.min'_mem T hne)
        · intro ⟨r₁, T'⟩ hq
          have hT' := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hq).2
          have hnot : r₁ ∉ T' := fun hm => lt_irrefl r₁ (Finset.mem_filter.mp (hT'.1 hm)).2
          exact (Finset.prod_insert hnot).symm
      rw [hbij, Finset.sum_sigma]
      apply Finset.sum_congr rfl; intro r₁ _; dsimp only; rw [← Finset.mul_sum]
    simp_rw [hsplit_T]
    have hmul_out : ∀ ξ : BitWalk d R',
        wWalk p R' ξ * (∑ r₁ : Fin R',
          aRound hL hd hN β P ω x₀ A lay r₁.val (roundWalkPos hL hd hN P ω x₀ A lay ξ u r₁.val r₁.isLt.le) *
          ∑ T' ∈ ((Finset.univ : Finset (Fin R')).filter (fun r => r₁ < r)).powersetCard (m + 1),
            ∏ r ∈ T', aRound hL hd hN β P ω x₀ A lay r.val (roundWalkPos hL hd hN P ω x₀ A lay ξ u r.val r.isLt.le)) =
        ∑ r₁ : Fin R', wWalk p R' ξ *
          (aRound hL hd hN β P ω x₀ A lay r₁.val (roundWalkPos hL hd hN P ω x₀ A lay ξ u r₁.val r₁.isLt.le) *
          ∑ T' ∈ ((Finset.univ : Finset (Fin R')).filter (fun r => r₁ < r)).powersetCard (m + 1),
            ∏ r ∈ T', aRound hL hd hN β P ω x₀ A lay r.val (roundWalkPos hL hd hN P ω x₀ A lay ξ u r.val r.isLt.le)) :=
      fun ξ => Finset.mul_sum _ _ _
    simp_rw [hmul_out]
    rw [Finset.sum_comm]
    -- Fix `r₁ : Fin R'`, split `BitWalk d R'` into initial segment `r₁ + 1` and suffix `R' - (r₁ + 1)`!
    have hterm_r1 : ∀ r₁ : Fin R',
        (∑ ξ : BitWalk d R', wWalk p R' ξ *
          (aRound hL hd hN β P ω x₀ A lay r₁.val (roundWalkPos hL hd hN P ω x₀ A lay ξ u r₁.val r₁.isLt.le) *
           ∑ T' ∈ ((Finset.univ : Finset (Fin R')).filter (fun r => r₁ < r)).powersetCard (m + 1),
             ∏ r ∈ T', aRound hL hd hN β P ω x₀ A lay r.val (roundWalkPos hL hd hN P ω x₀ A lay ξ u r.val r.isLt.le))) ≤
        (∑ ξ : BitWalk d R', wWalk p R' ξ *
          aRound hL hd hN β P ω x₀ A lay r₁.val (roundWalkPos hL hd hN P ω x₀ A lay ξ u r₁.val r₁.isLt.le)) *
        b ^ (m + 1) := by
      intro r₁
      let R₁ : ℕ := r₁.val + 1
      let R₂ : ℕ := R' - R₁
      have hR_eq : R₁ + R₂ = R' := by have := r₁.isLt; dsimp only [R₁, R₂]; omega
      let eW : BitWalk d (R₁ + R₂) ≃ BitWalk d R' := Equiv.piCongrLeft (fun _ => BitRound d) (finCongr hR_eq)
      have heW_apply : ∀ (ζ : BitWalk d (R₁ + R₂)) (k : Fin R'),
          eW ζ k = ζ ⟨k.val, by omega⟩ := fun ζ k => by
        dsimp only [eW]; rw [Equiv.piCongrLeft_apply_eq_cast]; rfl
      have heW_wt : ∀ ζ : BitWalk d (R₁ + R₂), wWalk p R' (eW ζ) = wWalk p (R₁ + R₂) ζ := fun ζ => by
        unfold wWalk
        symm
        refine Fintype.prod_equiv (finCongr hR_eq) _ _ (fun k => ?_)
        rw [heW_apply]; rfl
      have heW_pos : ∀ (ζ : BitWalk d (R₁ + R₂)) (t : ℕ) (ht : t ≤ R'),
          roundWalkPos hL hd hN P ω x₀ A lay (eW ζ) u t ht =
            roundWalkPos hL hd hN P ω x₀ A lay ζ u t (by omega) := by
        intro ζ t; induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro ht; dsimp only [roundWalkPos]
          rw [heW_apply, iht (by omega)]
      rw [← Fintype.sum_equiv eW _ _ (fun _ => rfl), ← Fintype.sum_equiv eW _ _ (fun _ => rfl)]
      simp_rw [heW_wt, heW_pos]
      conv_lhs => rw [sum_wWalk_append]
      conv_rhs => arg 1; rw [sum_wWalk_append]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum; intro ξ₁ _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (wWalk_nonneg hp0 hp1 R₁ ξ₁)
      -- Pull `aRound r₁ (X_{r₁})` out of the `ξ₂` sum (it depends ONLY on `ξ₁`!):
      set xr1 := roundWalkPos hL hd hN P ω x₀ A lay ξ₁ u r₁.val (by dsimp only [R₁]; omega)
      have ha1_indep : ∀ ξ₂ : BitWalk d R₂,
          roundWalkPos hL hd hN P ω x₀ A lay (Fin.append ξ₁ ξ₂) u r₁.val (by dsimp only [R₁]; omega) = xr1 :=
        fun ξ₂ => roundWalkPos_append_left hL hd hN P ω x₀ A lay ξ₁ ξ₂ u r₁.val (by dsimp only [R₁]; omega)
      simp_rw [ha1_indep, ← mul_assoc, mul_comm (wWalk p R₂ _), mul_assoc, ← Finset.mul_sum]
      have ha1_nn : 0 ≤ aRound hL hd hN β P ω x₀ A lay r₁.val xr1 := by
        unfold aRound; split_ifs <;> linarith
      rw [wWalk_sum_eq_one, mul_one]
      apply mul_le_mul_of_nonneg_left _ ha1_nn
      -- Now bound the suffix expectation over `ξ₂ : BitWalk d R₂` by `b ^ (m + 1)`!
      set z₁ := roundWalkPos hL hd hN P ω x₀ A lay ξ₁ u R₁ le_rfl
      -- Check if walk was alive up to `R₁`:
      by_cases halive : ∀ t (ht : t ≤ R₁), roundWalkPos hL hd hN P ω x₀ A lay ξ₁ u t ht ∈ boxT x₀ A
      · -- Walk is alive at `R₁`: `z₁ ∈ boxT x₀ A` and `z₁ ∉ B_{holeLayerDir (2*d*R₁)}`!
        have hz1_in : z₁ ∈ boxT x₀ A := halive R₁ le_rfl
        have hz1_nb : z₁ ∉ blockedAtLayer hL hd hN P (holeLayerDir dir s_start (2 * d * R₁)) ω :=
          roundWalkPos_hole_of_alive hL hd hN s₀ T₀ ω x₀ A dir s_start ξ₁ hu_nb R₁ le_rfl
            (fun t ht => halive t (by omega))
        obtain ⟨r₁', hr₁'⟩ := holeLayerDir_round_eq_cycLayer hd hN dir s₀ r₀ R₁
        have hlay_sh : (fun k => lay (2 * d * R₁ + k)) = layDir dir (cycLayer s₀ (2 * d * r₁'.val)) := by
          funext k; rw [← hr₁']; exact layDir_shift_round dir s_start R₁ k
        have hrew_suf : ∀ ξ₂ : BitWalk d R₂,
            (∑ T' ∈ ((Finset.univ : Finset (Fin R')).filter (fun r => r₁ < r)).powersetCard (m + 1),
              ∏ r ∈ T', aRound hL hd hN β P ω x₀ A lay r.val
                (roundWalkPos hL hd hN P ω x₀ A lay (Fin.append ξ₁ ξ₂) u r.val (by omega))) =
            ∑ U ∈ (Finset.univ : Finset (Fin R₂)).powersetCard (m + 1),
              ∏ q ∈ U, aRound hL hd hN β P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₁'.val))) q.val
                (roundWalkPos hL hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₁'.val))) ξ₂ z₁ q.val q.isLt.le) := by
          intro ξ₂
          let shiftR : Fin R₂ → Fin R' := fun q => ⟨R₁ + q.val, by have := q.isLt; omega⟩
          have hshift_inj : Function.Injective shiftR := fun a b h => Fin.ext (by
            have := congrArg Fin.val h; dsimp [shiftR] at this; omega)
          have hfilt_eq : (Finset.univ : Finset (Fin R')).filter (fun r => r₁ < r) =
              (Finset.univ : Finset (Fin R₂)).image shiftR := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, shiftR, Fin.lt_def]
            constructor
            · intro hr; refine ⟨⟨r.val - R₁, by have := r.isLt; dsimp only [R₁, R₂]; omega⟩, ?_⟩
              exact Fin.ext (by dsimp only [R₁]; omega)
            · rintro ⟨q, rfl⟩; dsimp only [R₁]; omega
          have hpc : ((Finset.univ : Finset (Fin R₂)).image shiftR).powersetCard (m + 1) =
              ((Finset.univ : Finset (Fin R₂)).powersetCard (m + 1)).image (Finset.image shiftR) := by
            ext T; simp only [Finset.mem_powersetCard, Finset.mem_image, Finset.subset_iff]
            constructor
            · rintro ⟨hsub, hcard⟩
              refine ⟨(Finset.univ : Finset (Fin R₂)).filter (fun q => shiftR q ∈ T), ?_, ?_⟩
              · refine ⟨fun _ _ => Finset.mem_univ _, ?_⟩
                have himg : ((Finset.univ : Finset (Fin R₂)).filter (fun q => shiftR q ∈ T)).image shiftR = T := by
                  ext r; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨q, hq, rfl⟩; exact hq
                  · intro hr; obtain ⟨q, _, rfl⟩ := hsub hr; exact ⟨q, hr, rfl⟩
                rw [← himg, Finset.card_image_of_injective _ hshift_inj] at hcard; exact hcard
              · ext r; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨q, hq, rfl⟩; exact hq
                · intro hr; obtain ⟨q, _, rfl⟩ := hsub hr; exact ⟨q, hr, rfl⟩
            · rintro ⟨U, ⟨_, hUcard⟩, rfl⟩
              refine ⟨fun r hr => ?_, by rw [Finset.card_image_of_injective _ hshift_inj]; exact hUcard⟩
              obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hr
              exact ⟨q, Finset.mem_univ q, rfl⟩
          have himg_inj : ∀ U₁ ∈ (Finset.univ : Finset (Fin R₂)).powersetCard (m + 1),
              ∀ U₂ ∈ (Finset.univ : Finset (Fin R₂)).powersetCard (m + 1),
              U₁.image shiftR = U₂.image shiftR → U₁ = U₂ := by
            intro U₁ _ U₂ _ h
            ext q; have hq := congrArg (fun S => shiftR q ∈ S) h
            simpa [Finset.mem_image, hshift_inj.eq_iff] using hq
          rw [hfilt_eq, hpc, Finset.sum_image himg_inj]
          apply Finset.sum_congr rfl; intro U _
          rw [Finset.prod_image (fun a _ b _ h => hshift_inj h)]
          apply Finset.prod_congr rfl; intro q _
          have hpos_r := roundWalkPos_append_right hL hd hN P ω x₀ A lay ξ₁ ξ₂ u q.val q.isLt.le
          rw [hlay_sh] at hpos_r
          dsimp only [shiftR]
          rw [hpos_r]
          -- Show `aRound lay (R₁ + q.val) z = aRound (layDir ... r₁') q.val z`:
          have ha_eq : ∀ z, aRound hL hd hN β P ω x₀ A lay (R₁ + q.val) z =
              aRound hL hd hN β P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₁'.val))) q.val z := by
            intro z
            have hnb_iff : nearBlocked hL hd hN P ω lay (R₁ + q.val) z ↔
                nearBlocked hL hd hN P ω (layDir dir (cycLayer s₀ (2 * d * r₁'.val))) q.val z := by
              unfold nearBlocked; constructor <;>
                rintro ⟨j, w, hw1, hw2⟩ <;> refine ⟨j, w, hw1, ?_⟩ <;>
                [rw [← hlay_sh]; rw [← hlay_sh] at hw2] <;>
                simpa [Nat.mul_add, Nat.add_assoc] using hw2
            have hnf_iff : nearForced hL hd hN P ω lay (R₁ + q.val) z ↔
                nearForced hL hd hN P ω (layDir dir (cycLayer s₀ (2 * d * r₁'.val))) q.val z := by
              unfold nearForced; constructor <;>
                rintro ⟨j, w, hw1, hw2, hw3⟩ <;> refine ⟨j, w, hw1, ?_, ?_⟩ <;>
                [rw [← hlay_sh]; rw [← hlay_sh]; rw [← hlay_sh] at hw2; rw [← hlay_sh] at hw3] <;>
                first | simpa [Nat.mul_add, Nat.add_assoc] using hw2 | simpa [Nat.mul_add, Nat.add_assoc] using hw3
            unfold aRound
            by_cases hz : z ∉ boxT x₀ A
            · simp [hz]
            · simp only [hz, ↓reduceIte]
              by_cases hnf : nearForced hL hd hN P ω lay (R₁ + q.val) z
              · simp [hnf, hnf_iff.mp hnf]
              · simp only [hnf, hnf_iff.not.mp hnf, ↓reduceIte]
                by_cases hnb : nearBlocked hL hd hN P ω lay (R₁ + q.val) z
                · simp [hnb, hnb_iff.mp hnb]
                · simp [hnb, hnb_iff.not.mp hnb]
          exact ha_eq _
        simp_rw [hrew_suf]
        have hz1_nb' : z₁ ∉ blockedAtLayer hL hd hN P (holeLayerDir dir (cycLayer s₀ (2 * d * r₁'.val)) 0) ω := by
          have h0 : holeLayerDir dir (cycLayer s₀ (2 * d * r₁'.val)) 0 = cycLayer s₀ (2 * d * r₁'.val) := by
            cases dir <;> simp [holeLayerDir, cycLayer_zero, cycLayerBack_zero]
          rw [h0, ← hr₁']; exact hz1_nb
        exact ih (Nat.succ_pos m) r₁' z₁ hz1_in hz1_nb' R₂ (by omega)
      · -- Walk exited `boxT x₀ A` at some `t₀ ≤ R₁`! Then at all `r > r₁`, `X_r ∉ boxT x₀ A`, so `aRound = 0`!
        push Not at halive
        obtain ⟨t₀, ht₀, hnot_in⟩ := halive
        have hstuck : ∀ (ξ₂ : BitWalk d R₂) (t : ℕ) (ht : t ≤ R₁ + R₂), t₀ ≤ t →
            roundWalkPos hL hd hN P ω x₀ A lay (Fin.append ξ₁ ξ₂) u t ht ∉ boxT x₀ A := by
          intro ξ₂ t
          induction t with
          | zero =>
            intro ht hle
            have : t₀ = 0 := by omega
            subst this; simpa [roundWalkPos_append_left] using hnot_in
          | succ t iht =>
            intro ht hle
            rcases Nat.eq_or_lt_of_le hle with rfl | hlt
            · rwa [roundWalkPos_append_left hL hd hN P ω x₀ A lay ξ₁ ξ₂ u (t + 1) ht₀]
            · have hprev := iht (by omega) (by omega)
              dsimp only [roundWalkPos, stepRound]; rwa [if_neg hprev]
        have hzero_suf : ∀ ξ₂ : BitWalk d R₂,
            (∑ T' ∈ ((Finset.univ : Finset (Fin R')).filter (fun r => r₁ < r)).powersetCard (m + 1),
              ∏ r ∈ T', aRound hL hd hN β P ω x₀ A lay r.val
                (roundWalkPos hL hd hN P ω x₀ A lay (Fin.append ξ₁ ξ₂) u r.val (by omega))) = 0 := by
          intro ξ₂
          apply Finset.sum_eq_zero; intro T' hT'
          have hT'p := Finset.mem_powersetCard.mp hT'
          obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < T'.card)
          apply Finset.prod_eq_zero hr
          have hr_gt : r₁ < r := (Finset.mem_filter.mp (hT'p.1 hr)).2
          have hnout := hstuck ξ₂ r.val (by omega) (by have : r₁.val < r.val := hr_gt; dsimp only [R₁] at ht₀; omega)
          unfold aRound; rw [if_pos hnout]
        simp_rw [hzero_suf, mul_zero, Finset.sum_const_zero]
        exact pow_nonneg hb0 _
    calc ∑ r₁ : Fin R', ∑ ξ : BitWalk d R', wWalk p R' ξ *
          (aRound hL hd hN β P ω x₀ A lay r₁.val (roundWalkPos hL hd hN P ω x₀ A lay ξ u r₁.val r₁.isLt.le) *
           ∑ T' ∈ ((Finset.univ : Finset (Fin R')).filter (fun r => r₁ < r)).powersetCard (m + 1),
             ∏ r ∈ T', aRound hL hd hN β P ω x₀ A lay r.val (roundWalkPos hL hd hN P ω x₀ A lay ξ u r.val r.isLt.le))
        ≤ ∑ r₁ : Fin R', (∑ ξ : BitWalk d R', wWalk p R' ξ *
            aRound hL hd hN β P ω x₀ A lay r₁.val (roundWalkPos hL hd hN P ω x₀ A lay ξ u r₁.val r₁.isLt.le)) *
            b ^ (m + 1) := Finset.sum_le_sum (fun r₁ _ => hterm_r1 r₁)
      _ = (∑ ξ : BitWalk d R', wWalk p R' ξ *
            ∑ r₁ : Fin R', aRound hL hd hN β P ω x₀ A lay r₁.val
              (roundWalkPos hL hd hN P ω x₀ A lay ξ u r₁.val r₁.isLt.le)) * b ^ (m + 1) := by
          rw [← Finset.sum_mul, Finset.sum_comm]; congr 1
          apply Finset.sum_congr rfl; intro ξ _; rw [Finset.mul_sum]
      _ ≤ b * b ^ (m + 1) := mul_le_mul_of_nonneg_right (h1 r₀ u hu hu_nb R' hR') (pow_nonneg hb0 _)
      _ = b ^ (m + 2) := by ring

end
end TothOCW
