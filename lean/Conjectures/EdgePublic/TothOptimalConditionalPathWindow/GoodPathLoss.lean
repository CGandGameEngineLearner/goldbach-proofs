import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothSpatialWeightAndCollisions
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RWIncrements

namespace TothOCW

open MeasureTheory Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

/-! ## Section 3: Good-Path RW Event & Sharp Loss Bound (`G x y - H(GoodRW) ≤ C * G x y * err`) -/

/-- Total number of directional jumps of `Nproc` on `(a, b]`. -/
def totalJumps {d : ℕ} {Ξ : Type} (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ) (a b : ℝ) (ξ : Ξ) : ℕ :=
  ∑ dir : Fin d × Bool, (Nproc dir b ξ - Nproc dir a ξ)

/-- Total jumps from a count tuple. -/
def jumpsOfCnt {d : ℕ} (k : (Fin d × Bool) → ℕ) : ℕ :=
  ∑ dir : Fin d × Bool, k dir

lemma totalJumps_eq_jumpsOfCnt {d : ℕ} {Ξ : Type} (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (a b : ℝ) (ξ : Ξ) : totalJumps Nproc a b ξ = jumpsOfCnt (dirCnt Nproc a b ξ) := rfl

/-- `L^∞` distance between two lattice sites in `ℤ^d`. -/
def lInfDist {d : ℕ} (u v : Fin d → ℤ) : ℕ :=
  Finset.univ.sup (fun i : Fin d => (u i - v i).natAbs)

/-- Strong measurable unit-interval good-path event for lap count `j` on `Ξ`:
1. `1 ≤ j ≤ 2 * n`
2. Total jumps on `[0, j * β]` is `≤ K_jump`
3. No internal seam `k ∈ (0, j)` hits `{x, y}`
4. On every unit-scale subinterval `[r * h, (r+1) * h]` (`m = ⌊β⌋₊`, `h = β / m`), for every pair of
   distinct strands `a < b < j`, the `L^∞` distance at the left endpoint `r * h` exceeds
   `M' + J_a(r) + J_b(r)`. By monotonicity of `Nproc`, this deterministically implies
   `M' < lInfDist (rw x ξ (a*β + t)) (rw x ξ (b*β + t))` for EVERY real `t ∈ [0, β]`! -/
def GoodRW {d : ℕ} {Ξ : Type} (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (x y : Fin d → ℤ) (β : ℝ) (n M' K_jump j : ℕ) (ξ : Ξ) : Prop :=
  let m : ℕ := Nat.floor β
  let h : ℝ := β / (m : ℝ)
  let rwPt : ℝ → Fin d → ℤ := fun t i => x i + (Nproc (i, true) t ξ : ℤ) - (Nproc (i, false) t ξ : ℤ)
  1 ≤ j ∧ j ≤ 2 * n ∧
  totalJumps Nproc 0 ((j : ℝ) * β) ξ ≤ K_jump ∧
  (∀ k : ℕ, 0 < k → k < j → rwPt ((k : ℝ) * β) ∉ ({x, y} : Finset (Fin d → ℤ))) ∧
  (∀ r : Fin m, ∀ a b : ℕ, a < b → b < j →
    M' + totalJumps Nproc ((a : ℝ) * β + (r.val : ℝ) * h) ((a : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h) ξ +
      totalJumps Nproc ((b : ℝ) * β + (r.val : ℝ) * h) ((b : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h) ξ <
    lInfDist (rwPt ((a : ℝ) * β + (r.val : ℝ) * h)) (rwPt ((b : ℝ) * β + (r.val : ℝ) * h)))

lemma goodRW_implies_all_real_sep {d : ℕ} {Ξ : Type} (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hMono : ∀ dir ξ, Monotone (fun t => Nproc dir t ξ))
    {x y : Fin d → ℤ} {β : ℝ} (hβ1 : 1 ≤ β) {n M' K_jump j : ℕ} {ξ : Ξ}
    (hG : GoodRW Nproc x y β n M' K_jump j ξ) :
    ∀ a b : ℕ, a < b → b < j → ∀ t : ℝ, 0 ≤ t → t ≤ β →
      M' < lInfDist
        (fun i : Fin d => x i + (Nproc (i, true) ((a : ℝ) * β + t) ξ : ℤ) - (Nproc (i, false) ((a : ℝ) * β + t) ξ : ℤ))
        (fun i : Fin d => x i + (Nproc (i, true) ((b : ℝ) * β + t) ξ : ℤ) - (Nproc (i, false) ((b : ℝ) * β + t) ξ : ℤ)) := by
  intro a b hab hbj t ht0 htβ
  let m : ℕ := Nat.floor β
  have hm1 : 1 ≤ m := Nat.le_floor hβ1
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let h : ℝ := β / (m : ℝ)
  have hh0 : 0 < h := div_pos (by linarith) hm0
  -- Choose `r : Fin m` with `r * h ≤ t ≤ (r + 1) * h`:
  let rIdx : ℕ := min (m - 1) (Nat.floor (t / h))
  have hr_lt : rIdx < m := lt_of_le_of_lt (min_le_left _ _) (by omega)
  let r : Fin m := ⟨rIdx, hr_lt⟩
  have hrt_lo : (r.val : ℝ) * h ≤ t := by
    have h1 : (r.val : ℝ) ≤ (Nat.floor (t / h) : ℝ) := by exact_mod_cast min_le_right (m - 1) (Nat.floor (t / h))
    have h2 : (Nat.floor (t / h) : ℝ) ≤ t / h := Nat.floor_le (div_nonneg ht0 hh0.le)
    exact (le_div_iff₀ hh0).mp (h1.trans h2)
  have hrt_hi : t ≤ ((r.val + 1 : ℕ) : ℝ) * h := by
    by_cases hfl : Nat.floor (t / h) < m - 1
    · have heq : r.val = Nat.floor (t / h) := min_eq_right hfl.le
      rw [heq]; push_cast
      have hlt : t / h < (Nat.floor (t / h) : ℝ) + 1 := Nat.lt_floor_add_one (t / h)
      exact ((div_lt_iff₀ hh0).mp hlt).le
    · have heq : r.val = m - 1 := min_eq_left (by omega)
      have h1 : r.val + 1 = m := by omega
      rw [h1]; dsimp only [h]; rw [mul_div_cancel₀ _ hm0.ne']; exact htβ
  have hsep := hG.2.2.2.2 r a b hab hbj
  -- Pick the maximizing coordinate `i₀` for `lInfDist` at `r * h`:
  have hd_pos : 0 < d ∨ d = 0 := Nat.eq_zero_or_pos d |>.symm
  rcases hd_pos with hd | rfl
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne
      (fun i : Fin d => ((x i + (Nproc (i, true) ((a : ℝ) * β + (r.val : ℝ) * h) ξ : ℤ) -
          (Nproc (i, false) ((a : ℝ) * β + (r.val : ℝ) * h) ξ : ℤ)) -
        (x i + (Nproc (i, true) ((b : ℝ) * β + (r.val : ℝ) * h) ξ : ℤ) -
          (Nproc (i, false) ((b : ℝ) * β + (r.val : ℝ) * h) ξ : ℤ))).natAbs)
    have hdrift : ∀ c : ℕ,
        (((x i₀ + (Nproc (i₀, true) ((c : ℝ) * β + t) ξ : ℤ) - (Nproc (i₀, false) ((c : ℝ) * β + t) ξ : ℤ)) -
          (x i₀ + (Nproc (i₀, true) ((c : ℝ) * β + (r.val : ℝ) * h) ξ : ℤ) -
            (Nproc (i₀, false) ((c : ℝ) * β + (r.val : ℝ) * h) ξ : ℤ))).natAbs) ≤
        totalJumps Nproc ((c : ℝ) * β + (r.val : ℝ) * h) ((c : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h) ξ := by
      intro c
      have ht1 := hMono (i₀, true) ξ (by linarith : (c : ℝ) * β + (r.val : ℝ) * h ≤ (c : ℝ) * β + t)
      have ht2 := hMono (i₀, true) ξ (by linarith : (c : ℝ) * β + t ≤ (c : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h)
      have hf1 := hMono (i₀, false) ξ (by linarith : (c : ℝ) * β + (r.val : ℝ) * h ≤ (c : ℝ) * β + t)
      have hf2 := hMono (i₀, false) ξ (by linarith : (c : ℝ) * β + t ≤ (c : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h)
      have hpair : (Nproc (i₀, true) ((c : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h) ξ -
            Nproc (i₀, true) ((c : ℝ) * β + (r.val : ℝ) * h) ξ) +
          (Nproc (i₀, false) ((c : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h) ξ -
            Nproc (i₀, false) ((c : ℝ) * β + (r.val : ℝ) * h) ξ) ≤
          totalJumps Nproc ((c : ℝ) * β + (r.val : ℝ) * h) ((c : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h) ξ := by
        unfold totalJumps
        have hsub : ({(i₀, true), (i₀, false)} : Finset (Fin d × Bool)) ⊆ Finset.univ := Finset.subset_univ _
        have hne_pair : ((i₀, true) : Fin d × Bool) ≠ (i₀, false) := by simp
        calc _ = ∑ dir ∈ ({(i₀, true), (i₀, false)} : Finset (Fin d × Bool)),
                (Nproc dir ((c : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h) ξ -
                 Nproc dir ((c : ℝ) * β + (r.val : ℝ) * h) ξ) := by
              rw [Finset.sum_pair hne_pair]
          _ ≤ _ := Finset.sum_le_sum_of_subset hsub
      dsimp only at ht1 ht2 hf1 hf2
      omega
    have hda := hdrift a
    have hdb := hdrift b
    have hle_sup : ((x i₀ + (Nproc (i₀, true) ((a : ℝ) * β + t) ξ : ℤ) - (Nproc (i₀, false) ((a : ℝ) * β + t) ξ : ℤ)) -
        (x i₀ + (Nproc (i₀, true) ((b : ℝ) * β + t) ξ : ℤ) - (Nproc (i₀, false) ((b : ℝ) * β + t) ξ : ℤ))).natAbs ≤
        lInfDist
          (fun i : Fin d => x i + (Nproc (i, true) ((a : ℝ) * β + t) ξ : ℤ) - (Nproc (i, false) ((a : ℝ) * β + t) ξ : ℤ))
          (fun i : Fin d => x i + (Nproc (i, true) ((b : ℝ) * β + t) ξ : ℤ) - (Nproc (i, false) ((b : ℝ) * β + t) ξ : ℤ)) :=
      Finset.le_sup (f := fun i : Fin d => ((x i + (Nproc (i, true) ((a : ℝ) * β + t) ξ : ℤ) -
          (Nproc (i, false) ((a : ℝ) * β + t) ξ : ℤ)) -
        (x i + (Nproc (i, true) ((b : ℝ) * β + t) ξ : ℤ) - (Nproc (i, false) ((b : ℝ) * β + t) ξ : ℤ))).natAbs)
        (Finset.mem_univ i₀)
    dsimp only [lInfDist, h, m] at hsep hda hdb hi₀
    rw [hi₀] at hsep
    omega
  · -- `d = 0`: impossible since `lInfDist = 0` contradicts `M' + ... < 0`!
    have h0 : lInfDist (fun i : Fin 0 => x i + (Nproc (i, true) ((a : ℝ) * β + (r.val : ℝ) * h) ξ : ℤ) -
          (Nproc (i, false) ((a : ℝ) * β + (r.val : ℝ) * h) ξ : ℤ))
        (fun i : Fin 0 => x i + (Nproc (i, true) ((b : ℝ) * β + (r.val : ℝ) * h) ξ : ℤ) -
          (Nproc (i, false) ((b : ℝ) * β + (r.val : ℝ) * h) ξ : ℤ)) = 0 := by simp [lInfDist]
    dsimp only [h, m] at h0; rw [h0] at hsep; omega

set_option maxHeartbeats 400000 in
/-- Exponential moment / Chernoff tail for total jumps of `Nproc` on `(a, b]`:
`P(totalJumps a b ≥ K) ≤ exp(2 d (b - a) (e - 1) - K)`. -/
lemma totalJumps_chernoff_le {d : ℕ}
    (Ξ : Type) [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hNm : ∀ dir t, Measurable (Nproc dir t))
    (hNlaw : ∀ (n : ℕ) (e : Fin n → (Fin d × Bool)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (K : ℕ) :
    (ν {ξ | K ≤ totalJumps Nproc a b ξ}).toReal ≤
      Real.exp (2 * (d : ℝ) * (b - a) * (Real.exp 1 - 1) - (K : ℝ)) := by
  let t : ℝ := b - a
  have ht : 0 < t := sub_pos.mpr hab
  have h1D_mgf : Summable (fun n : ℕ => Real.exp (n : ℝ) * poisP t n) ∧
      (∑' n : ℕ, Real.exp (n : ℝ) * poisP t n) = Real.exp (t * (Real.exp 1 - 1)) := by
    have hrew : (fun n : ℕ => Real.exp (n : ℝ) * poisP t n) =
        fun n => Real.exp (-t) * ((t * Real.exp 1) ^ n / (Nat.factorial n : ℝ)) := by
      funext n; unfold poisP
      rw [mul_pow, ← Real.exp_nat_mul, mul_one]; ring
    rw [hrew]
    refine ⟨(Real.summable_pow_div_factorial (t * Real.exp 1)).mul_left _, ?_⟩
    rw [tsum_mul_left]
    have hexp : ∑' n : ℕ, (t * Real.exp 1) ^ n / (Nat.factorial n : ℝ) = Real.exp (t * Real.exp 1) := by
      rw [Real.exp_eq_exp_ℝ]; simp [NormedSpace.exp_eq_tsum_div]
    rw [hexp, ← Real.exp_add]; congr 1; ring
  -- Partition `{K ≤ totalJumps}` by exact `dirCnt` tuple `c : (Fin d × Bool) → ℕ`:
  let S : ((Fin d × Bool) → ℕ) → Set Ξ := fun c =>
    if K ≤ jumpsOfCnt c then {ξ | dirCnt Nproc a b ξ = c} else ∅
  have hS_meas : ∀ c, MeasurableSet (S c) := fun c => by
    dsimp only [S]; split_ifs
    · have heq : {ξ | dirCnt Nproc a b ξ = c} =
          ⋂ dir : Fin d × Bool, (fun ξ => Nproc dir b ξ - Nproc dir a ξ) ⁻¹' {c dir} := by
        ext ξ; simp [dirCnt, funext_iff]
      rw [heq]; exact MeasurableSet.iInter (fun dir => ((hNm dir b).sub (hNm dir a)) (MeasurableSet.singleton _))
    · exact MeasurableSet.empty
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro c₁ c₂ hne; rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2
    by_cases hA : K ≤ jumpsOfCnt c₁ <;> by_cases hB : K ≤ jumpsOfCnt c₂ <;> simp [S, hA, hB] at h1 h2
    exact hne (h1.symm.trans h2)
  have hunion : {ξ | K ≤ totalJumps Nproc a b ξ} = ⋃ c, S c := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S, totalJumps_eq_jumpsOfCnt]
    constructor
    · intro h; exact ⟨dirCnt Nproc a b ξ, by simp [h]⟩
    · rintro ⟨c, hc⟩; by_cases hK : K ≤ jumpsOfCnt c
      · simp only [hK, ite_true, Set.mem_ofPred_eq] at hc; rwa [hc]
      · simp [hK] at hc
  have hprod := tsum_fintype_prod (ι := Fin d × Bool) (α := ℕ)
    (f := fun _ n => Real.exp (n : ℝ) * poisP t n)
    (fun _ n => mul_nonneg (Real.exp_pos _).le (poisP_nonneg ht.le n))
    (fun _ => h1D_mgf.1)
  have hterm_eq : ∀ c : (Fin d × Bool) → ℕ, (ν (S c)).toReal =
      if K ≤ jumpsOfCnt c then ∏ dir : Fin d × Bool, poisP t (c dir) else 0 := by
    intro c; dsimp only [S]; split_ifs
    · have h1 := dirCnt_multi_exact (m := 1) Ξ ν Nproc hNlaw (fun _ => a) (fun _ => b)
        (fun _ => ⟨ha, hab⟩) (fun i j hne => (hne (Subsingleton.elim i j)).elim) (fun _ => c)
      rw [Fin.prod_univ_one] at h1
      have hset : {ξ | dirCnt Nproc a b ξ = c} = {ξ | ∀ r : Fin 1, dirCnt Nproc a b ξ = c} := by
        ext ξ; simp
      rw [hset]; exact h1
    · simp
  have hterm_le : ∀ c : (Fin d × Bool) → ℕ, (ν (S c)).toReal ≤
      Real.exp (-(K : ℝ)) * ∏ dir : Fin d × Bool, (Real.exp (c dir : ℝ) * poisP t (c dir)) := by
    intro c; rw [hterm_eq c]; split_ifs with hK
    · rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← mul_assoc, ← Real.exp_add]
      have hge1 : 1 ≤ Real.exp (-(K : ℝ) + ∑ dir : Fin d × Bool, (c dir : ℝ)) := by
        rw [Real.one_le_exp_iff]
        have hK_R : (K : ℝ) ≤ ∑ dir : Fin d × Bool, (c dir : ℝ) := by
          unfold jumpsOfCnt at hK; exact_mod_cast hK
        linarith
      calc ∏ dir : Fin d × Bool, poisP t (c dir)
          = 1 * ∏ dir : Fin d × Bool, poisP t (c dir) := (one_mul _).symm
        _ ≤ Real.exp (-(K : ℝ) + ∑ dir : Fin d × Bool, (c dir : ℝ)) *
            ∏ dir : Fin d × Bool, poisP t (c dir) :=
            mul_le_mul_of_nonneg_right hge1 (Finset.prod_nonneg (fun _ _ => poisP_nonneg ht.le _))
    · exact mul_nonneg (Real.exp_pos _).le
        (Finset.prod_nonneg (fun _ _ => mul_nonneg (Real.exp_pos _).le (poisP_nonneg ht.le _)))
  have hsum_S : Summable (fun c => (ν (S c)).toReal) :=
    (hprod.1.mul_left _).of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) hterm_le
  rw [hunion, MeasureTheory.measure_iUnion hS_disj hS_meas,
    ENNReal.tsum_toReal_eq (fun c => MeasureTheory.measure_ne_top ν _)]
  have hcard : (Finset.univ : Finset (Fin d × Bool)).card = 2 * d := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  have hstep1 : (∑' c : (Fin d × Bool) → ℕ, (ν (S c)).toReal) ≤
      ∑' c : (Fin d × Bool) → ℕ, Real.exp (-(K : ℝ)) *
        ∏ dir : Fin d × Bool, (Real.exp (c dir : ℝ) * poisP t (c dir)) :=
    hsum_S.tsum_le_tsum hterm_le (hprod.1.mul_left _)
  have hstep2 : (∑' c : (Fin d × Bool) → ℕ, Real.exp (-(K : ℝ)) *
        ∏ dir : Fin d × Bool, (Real.exp (c dir : ℝ) * poisP t (c dir))) =
      Real.exp (-(K : ℝ)) * ∏ _dir : Fin d × Bool, Real.exp (t * (Real.exp 1 - 1)) := by
    rw [tsum_mul_left, hprod.2]; apply congrArg; apply Finset.prod_congr rfl; intro _ _; exact h1D_mgf.2
  have hstep3 : Real.exp (-(K : ℝ)) * ∏ _dir : Fin d × Bool, Real.exp (t * (Real.exp 1 - 1)) =
      Real.exp (2 * (d : ℝ) * (b - a) * (Real.exp 1 - 1) - (K : ℝ)) := by
    rw [Finset.prod_const, hcard, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; dsimp only [t]; ring
  exact hstep1.trans_eq (hstep2.trans hstep3)

set_option maxHeartbeats 400000 in
/-- Elementary finite-moment bound for `c ↦ (1 + jumpsOfCnt c)^q` under `dirCnt` on an interval of length `t ≤ 2`. -/
private lemma poisson_poly_moment_le (d q : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    Summable (fun c : (Fin d × Bool) → ℕ => ((1 + jumpsOfCnt c : ℕ) : ℝ) ^ q * ∏ dir, poisP t (c dir)) ∧
    (∑' c : (Fin d × Bool) → ℕ, ((1 + jumpsOfCnt c : ℕ) : ℝ) ^ q * ∏ dir, poisP t (c dir)) ≤
      (Nat.factorial q : ℝ) * Real.exp (1 + 4 * (d : ℝ) * (Real.exp 1 - 1)) := by
  have h1D : Summable (fun n : ℕ => Real.exp (n : ℝ) * poisP t n) ∧
      (∑' n : ℕ, Real.exp (n : ℝ) * poisP t n) = Real.exp (t * (Real.exp 1 - 1)) := by
    have hrew : (fun n : ℕ => Real.exp (n : ℝ) * poisP t n) =
        fun n => Real.exp (-t) * ((t * Real.exp 1) ^ n / (Nat.factorial n : ℝ)) := by
      funext n; unfold poisP; rw [mul_pow, ← Real.exp_nat_mul, mul_one]; ring
    rw [hrew]
    refine ⟨(Real.summable_pow_div_factorial (t * Real.exp 1)).mul_left _, ?_⟩
    rw [tsum_mul_left]
    have hexp : ∑' n : ℕ, (t * Real.exp 1) ^ n / (Nat.factorial n : ℝ) = Real.exp (t * Real.exp 1) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [hexp, ← Real.exp_add]; congr 1; ring
  have hprod := tsum_fintype_prod (ι := Fin d × Bool) (α := ℕ)
    (f := fun _ n => Real.exp (n : ℝ) * poisP t n)
    (fun _ n => mul_nonneg (Real.exp_pos _).le (poisP_nonneg ht0 n))
    (fun _ => h1D.1)
  have hpt : ∀ c : (Fin d × Bool) → ℕ,
      ((1 + jumpsOfCnt c : ℕ) : ℝ) ^ q * ∏ dir, poisP t (c dir) ≤
        ((Nat.factorial q : ℝ) * Real.exp 1) *
          ∏ dir : Fin d × Bool, (Real.exp (c dir : ℝ) * poisP t (c dir)) := by
    intro c
    have hpow0 : ((1 + jumpsOfCnt c : ℕ) : ℝ) ^ q ≤
        (Nat.factorial q : ℝ) * Real.exp ((1 + jumpsOfCnt c : ℕ) : ℝ) := by
      have h1 : ((1 + jumpsOfCnt c : ℕ) : ℝ) ^ q / (Nat.factorial q : ℝ) ≤
          Real.exp ((1 + jumpsOfCnt c : ℕ) : ℝ) := by
        have hsum := Real.sum_le_exp_of_nonneg (x := ((1 + jumpsOfCnt c : ℕ) : ℝ)) (by positivity) (q + 1)
        exact (Finset.single_le_sum (f := fun k => ((1 + jumpsOfCnt c : ℕ) : ℝ) ^ k / (Nat.factorial k : ℝ))
          (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self q))).trans hsum
      have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial q : ℝ))).mp h1
      linarith
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    have hsum_cast : ((1 + jumpsOfCnt c : ℕ) : ℝ) = 1 + ∑ dir : Fin d × Bool, (c dir : ℝ) := by
      unfold jumpsOfCnt; push_cast; rfl
    have hpow : ((1 + jumpsOfCnt c : ℕ) : ℝ) ^ q ≤
        (Nat.factorial q : ℝ) * (Real.exp 1 * Real.exp (∑ dir : Fin d × Bool, (c dir : ℝ))) :=
      hpow0.trans_eq (by rw [hsum_cast, Real.exp_add])
    calc ((1 + jumpsOfCnt c : ℕ) : ℝ) ^ q * ∏ dir, poisP t (c dir)
        ≤ ((Nat.factorial q : ℝ) * (Real.exp 1 * Real.exp (∑ dir, (c dir : ℝ)))) *
          ∏ dir, poisP t (c dir) :=
          mul_le_mul_of_nonneg_right hpow (Finset.prod_nonneg (fun _ _ => poisP_nonneg ht0 _))
      _ = ((Nat.factorial q : ℝ) * Real.exp 1) *
          (Real.exp (∑ dir, (c dir : ℝ)) * ∏ dir, poisP t (c dir)) := by ring
  have hsum : Summable (fun c : (Fin d × Bool) → ℕ => ((1 + jumpsOfCnt c : ℕ) : ℝ) ^ q * ∏ dir, poisP t (c dir)) :=
    (hprod.1.mul_left _).of_nonneg_of_le
      (fun c => mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => poisP_nonneg ht0 _))) hpt
  refine ⟨hsum, ?_⟩
  have hcard : (Finset.univ : Finset (Fin d × Bool)).card = 2 * d := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  have hstep1 : (∑' c : (Fin d × Bool) → ℕ, ((1 + jumpsOfCnt c : ℕ) : ℝ) ^ q * ∏ dir, poisP t (c dir)) ≤
      ∑' c : (Fin d × Bool) → ℕ, ((Nat.factorial q : ℝ) * Real.exp 1) *
        ∏ dir : Fin d × Bool, (Real.exp (c dir : ℝ) * poisP t (c dir)) :=
    hsum.tsum_le_tsum hpt (hprod.1.mul_left _)
  have hstep2 : (∑' c : (Fin d × Bool) → ℕ, ((Nat.factorial q : ℝ) * Real.exp 1) *
        ∏ dir : Fin d × Bool, (Real.exp (c dir : ℝ) * poisP t (c dir))) =
      ((Nat.factorial q : ℝ) * Real.exp 1) * ∏ _dir : Fin d × Bool, Real.exp (t * (Real.exp 1 - 1)) := by
    rw [tsum_mul_left, hprod.2]; apply congrArg; apply Finset.prod_congr rfl; intro _ _; exact h1D.2
  have hstep3 : ((Nat.factorial q : ℝ) * Real.exp 1) * ∏ _dir : Fin d × Bool, Real.exp (t * (Real.exp 1 - 1)) =
      (Nat.factorial q : ℝ) * Real.exp (1 + 2 * (d : ℝ) * t * (Real.exp 1 - 1)) := by
    rw [Finset.prod_const, hcard, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  have hstep4 : (Nat.factorial q : ℝ) * Real.exp (1 + 2 * (d : ℝ) * t * (Real.exp 1 - 1)) ≤
      (Nat.factorial q : ℝ) * Real.exp (1 + 4 * (d : ℝ) * (Real.exp 1 - 1)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have he1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hd_e : 0 ≤ (d : ℝ) * (Real.exp 1 - 1) := by positivity
    nlinarith only [ht2, hd_e]
  exact hstep1.trans (hstep2.trans_le (hstep3.trans_le hstep4))

/-- Elementary convolution sum `∑_{m=1}^{j-1} m^(-s) * (j - m)^(-s) ≤ 2 * 2^s * (1 + 1/(s-1)) * j^(-s)`. -/
private lemma conv_pseries_le {s : ℝ} (hs : 1 < s) (j : ℕ) (hj : 2 ≤ j) :
    ∑ m ∈ Finset.Ioo 0 j, (m : ℝ) ^ (-s) * ((j - m : ℕ) : ℝ) ^ (-s) ≤
      2 * (2 : ℝ) ^ s * (1 + 1 / (s - 1)) * (j : ℝ) ^ (-s) := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by positivity
  have hpser := pseries_tail_from_le hs (M := 1) le_rfl
  have hsum_pos : ∀ S : Finset ℕ, (∀ m ∈ S, 1 ≤ m) →
      ∑ m ∈ S, (m : ℝ) ^ (-s) ≤ 1 + 1 / (s - 1) := by
    intro S hS1
    let S' : Finset ℕ := S.image (fun m => m - 1)
    have hrew : ∑ m ∈ S, (m : ℝ) ^ (-s) = ∑ l ∈ S', ((1 + l : ℕ) : ℝ) ^ (-s) := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl; intro m hm
        have h1 := hS1 m hm; congr 1; exact_mod_cast (by omega : m = 1 + (m - 1))
      · intro a ha b hb hab; have ha1 := hS1 a ha; have hb1 := hS1 b hb; dsimp only at hab; omega
    rw [hrew]
    exact (hpser.1.sum_le_tsum S' (fun _ _ => by positivity)).trans (by simpa using hpser.2)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Ioo 0 j) (fun m => 2 * m ≤ j)
    (fun m => (m : ℝ) ^ (-s) * ((j - m : ℕ) : ℝ) ^ (-s))).symm
  rw [hsplit]
  have hhalf1 : ∑ m ∈ (Finset.Ioo 0 j).filter (fun m => 2 * m ≤ j),
      (m : ℝ) ^ (-s) * ((j - m : ℕ) : ℝ) ^ (-s) ≤
      (2 : ℝ) ^ s * (1 + 1 / (s - 1)) * (j : ℝ) ^ (-s) := by
    have hpt : ∀ m ∈ (Finset.Ioo 0 j).filter (fun m => 2 * m ≤ j),
        (m : ℝ) ^ (-s) * ((j - m : ℕ) : ℝ) ^ (-s) ≤ (2 : ℝ) ^ s * (j : ℝ) ^ (-s) * (m : ℝ) ^ (-s) := by
      intro m hm
      have h2m : 2 * m ≤ j := (Finset.mem_filter.mp hm).2
      have hjm : (j : ℝ) / 2 ≤ ((j - m : ℕ) : ℝ) := by
        have : j ≤ 2 * (j - m) := by omega
        have hR : (j : ℝ) ≤ 2 * ((j - m : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hpow : ((j - m : ℕ) : ℝ) ^ (-s) ≤ (2 : ℝ) ^ s * (j : ℝ) ^ (-s) := by
        calc ((j - m : ℕ) : ℝ) ^ (-s) ≤ ((j : ℝ) / 2) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hjm (by linarith)
          _ = (2 : ℝ) ^ s * (j : ℝ) ^ (-s) := by
              rw [Real.div_rpow hj0.le (by norm_num : (0 : ℝ) ≤ 2),
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]; ring
      calc (m : ℝ) ^ (-s) * ((j - m : ℕ) : ℝ) ^ (-s)
          ≤ (m : ℝ) ^ (-s) * ((2 : ℝ) ^ s * (j : ℝ) ^ (-s)) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (2 : ℝ) ^ s * (j : ℝ) ^ (-s) * (m : ℝ) ^ (-s) := by ring
    calc _ ≤ ∑ m ∈ (Finset.Ioo 0 j).filter (fun m => 2 * m ≤ j), ((2 : ℝ) ^ s * (j : ℝ) ^ (-s) * (m : ℝ) ^ (-s)) :=
          Finset.sum_le_sum hpt
      _ = (2 : ℝ) ^ s * (j : ℝ) ^ (-s) * ∑ m ∈ (Finset.Ioo 0 j).filter (fun m => 2 * m ≤ j), (m : ℝ) ^ (-s) := by
          rw [Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ s * (j : ℝ) ^ (-s) * (1 + 1 / (s - 1)) :=
          mul_le_mul_of_nonneg_left (hsum_pos _ (fun m hm => by have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1).1; omega)) (by positivity)
      _ = (2 : ℝ) ^ s * (1 + 1 / (s - 1)) * (j : ℝ) ^ (-s) := by ring
  have hhalf2 : ∑ m ∈ (Finset.Ioo 0 j).filter (fun m => ¬ 2 * m ≤ j),
      (m : ℝ) ^ (-s) * ((j - m : ℕ) : ℝ) ^ (-s) ≤
      (2 : ℝ) ^ s * (1 + 1 / (s - 1)) * (j : ℝ) ^ (-s) := by
    have hpt : ∀ m ∈ (Finset.Ioo 0 j).filter (fun m => ¬ 2 * m ≤ j),
        (m : ℝ) ^ (-s) * ((j - m : ℕ) : ℝ) ^ (-s) ≤ (2 : ℝ) ^ s * (j : ℝ) ^ (-s) * ((j - m : ℕ) : ℝ) ^ (-s) := by
      intro m hm
      have h2m : ¬ 2 * m ≤ j := (Finset.mem_filter.mp hm).2
      have hm_ge : (j : ℝ) / 2 ≤ (m : ℝ) := by
        have : j ≤ 2 * m := by omega
        have hR : (j : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast this
        linarith
      have hpow : (m : ℝ) ^ (-s) ≤ (2 : ℝ) ^ s * (j : ℝ) ^ (-s) := by
        calc (m : ℝ) ^ (-s) ≤ ((j : ℝ) / 2) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hm_ge (by linarith)
          _ = (2 : ℝ) ^ s * (j : ℝ) ^ (-s) := by
              rw [Real.div_rpow hj0.le (by norm_num : (0 : ℝ) ≤ 2),
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]; ring
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    calc _ ≤ ∑ m ∈ (Finset.Ioo 0 j).filter (fun m => ¬ 2 * m ≤ j),
              ((2 : ℝ) ^ s * (j : ℝ) ^ (-s) * ((j - m : ℕ) : ℝ) ^ (-s)) := Finset.sum_le_sum hpt
      _ = (2 : ℝ) ^ s * (j : ℝ) ^ (-s) *
            ∑ m ∈ (Finset.Ioo 0 j).filter (fun m => ¬ 2 * m ≤ j), ((j - m : ℕ) : ℝ) ^ (-s) := by rw [Finset.mul_sum]
      _ = (2 : ℝ) ^ s * (j : ℝ) ^ (-s) *
            ∑ k ∈ ((Finset.Ioo 0 j).filter (fun m => ¬ 2 * m ≤ j)).image (fun m => j - m), (k : ℝ) ^ (-s) := by
          congr 1; rw [Finset.sum_image]
          intro a ha b hb hab
          have ha' := (Finset.mem_Ioo.mp (Finset.mem_filter.mp ha).1).2
          have hb' := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hb).1).2
          dsimp only at hab; omega
      _ ≤ (2 : ℝ) ^ s * (j : ℝ) ^ (-s) * (1 + 1 / (s - 1)) :=
          mul_le_mul_of_nonneg_left (hsum_pos _ (fun k hk => by
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
            exact Nat.sub_pos_of_lt (Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1).2)) (by positivity)
      _ = (2 : ℝ) ^ s * (1 + 1 / (s - 1)) * (j : ℝ) ^ (-s) := by ring
  linarith only [hhalf1, hhalf2]

/-- Exact factorization of the 5-interval disjoint-increment bridge event used in strand separation. -/
private lemma five_interval_exact_prob {d : ℕ}
    (Ξ : Type) [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hNm : ∀ dir t, Measurable (Nproc dir t))
    (hNlaw : ∀ (n : ℕ) (e : Fin n → (Fin d × Bool)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    {t1 t2 t3 t4 T_tot h : ℝ}
    (ht1_nn : 0 ≤ t1) (ht12 : t1 < t2) (ht23 : t2 < t3) (ht34 : t3 < t4) (ht4T : t4 ≤ T_tot)
    (h21 : t2 - t1 = h) (h43 : t4 - t3 = h) (h15_pos : 0 < t1 + (T_tot - t4))
    (c₂ c₄ : (Fin d × Bool) → ℕ) (u w : Fin d → ℤ) :
    (ν {ξ | dirCnt Nproc t1 t2 ξ = c₂ ∧ dirCnt Nproc t3 t4 ξ = c₄ ∧
      rwInc Nproc t2 t3 ξ = u ∧ rwInc Nproc 0 t1 ξ + rwInc Nproc t4 T_tot ξ = w}).toReal =
      (∏ dir, poisP h (c₂ dir)) * (∏ dir, poisP h (c₄ dir)) *
        TothGreen.kernel (t3 - t2) u * TothGreen.kernel (t1 + (T_tot - t4)) w := by
  have hc2' : (ν {ξ | dirCnt Nproc t1 t2 ξ = c₂}).toReal = ∏ dir, poisP h (c₂ dir) := by
    have h1 := dirCnt_multi_exact (m := 1) Ξ ν Nproc hNlaw (fun _ => t1) (fun _ => t2)
      (fun _ => ⟨ht1_nn, ht12⟩) (fun i₁ i₂ hne => (hne (Subsingleton.elim i₁ i₂)).elim) (fun _ => c₂)
    rw [Fin.prod_univ_one] at h1
    have hset : {ξ | dirCnt Nproc t1 t2 ξ = c₂} = {ξ | ∀ r : Fin 1, dirCnt Nproc t1 t2 ξ = c₂} := by
      ext ξ; simp
    rw [hset, h1, h21]
  have hc4' : (ν {ξ | dirCnt Nproc t3 t4 ξ = c₄}).toReal = ∏ dir, poisP h (c₄ dir) := by
    have h1 := dirCnt_multi_exact (m := 1) Ξ ν Nproc hNlaw (fun _ => t3) (fun _ => t4)
      (fun _ => ⟨by linarith, ht34⟩) (fun i₁ i₂ hne => (hne (Subsingleton.elim i₁ i₂)).elim) (fun _ => c₄)
    rw [Fin.prod_univ_one] at h1
    have hset : {ξ | dirCnt Nproc t3 t4 ξ = c₄} = {ξ | ∀ r : Fin 1, dirCnt Nproc t3 t4 ξ = c₄} := by
      ext ξ; simp
    rw [hset, h1, h43]
  by_cases ht1z : t1 = 0
  · have ht4_lt : t4 < T_tot := by linarith
    have hset4 : {ξ | dirCnt Nproc t1 t2 ξ = c₂ ∧ dirCnt Nproc t3 t4 ξ = c₄ ∧
        rwInc Nproc t2 t3 ξ = u ∧ rwInc Nproc 0 t1 ξ + rwInc Nproc t4 T_tot ξ = w} =
        {ξ | ∀ idx : Fin 4,
          (![fun c => c = c₂, fun c => incOfCnt c = u, fun c => c = c₄, fun c => incOfCnt c = w] idx)
          (dirCnt Nproc (![t1, t2, t3, t4] idx) (![t2, t3, t4, T_tot] idx) ξ)} := by
      ext ξ; simp only [Set.mem_ofPred_eq, rwInc_eq_incOfCnt]
      have hz : incOfCnt (dirCnt Nproc 0 t1 ξ) = 0 := by rw [← rwInc_eq_incOfCnt, ht1z]; funext i; simp [rwInc]
      rw [hz, zero_add]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩ idx; fin_cases idx <;> dsimp <;> assumption
      · intro h; exact ⟨by simpa using h 0, by simpa using h 2, by simpa using h 1, by simpa using h 3⟩
    rw [hset4]
    have hind := dirCnt_disjoint_indep (m := 4) Ξ ν Nproc hNm hNlaw
      ![t1, t2, t3, t4] ![t2, t3, t4, T_tot]
      (fun idx => by fin_cases idx <;> dsimp <;> first
        | exact ⟨ht1_nn, ht12⟩ | exact ⟨by linarith, ht23⟩
        | exact ⟨by linarith, ht34⟩ | exact ⟨by linarith, ht4_lt⟩)
      (fun i₁ i₂ hne => by fin_cases i₁ <;> fin_cases i₂ <;> dsimp at * <;> first
        | exact (hne rfl).elim | exact Or.inl (by linarith) | exact Or.inr (by linarith))
      ![fun c => c = c₂, fun c => incOfCnt c = u, fun c => c = c₄, fun c => incOfCnt c = w]
    rw [hind]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_succ, ← rwInc_eq_incOfCnt]
    rw [hc2', hc4', rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw (by linarith) ht23 u,
      rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw (by linarith) ht4_lt w, ht1z, zero_add]
    ring
  · have ht1_pos : 0 < t1 := lt_of_le_of_ne ht1_nn (Ne.symm ht1z)
    by_cases ht4eq : t4 = T_tot
    · have hset4 : {ξ | dirCnt Nproc t1 t2 ξ = c₂ ∧ dirCnt Nproc t3 t4 ξ = c₄ ∧
          rwInc Nproc t2 t3 ξ = u ∧ rwInc Nproc 0 t1 ξ + rwInc Nproc t4 T_tot ξ = w} =
          {ξ | ∀ idx : Fin 4,
            (![fun c => incOfCnt c = w, fun c => c = c₂, fun c => incOfCnt c = u, fun c => c = c₄] idx)
            (dirCnt Nproc (![0, t1, t2, t3] idx) (![t1, t2, t3, t4] idx) ξ)} := by
        ext ξ; simp only [Set.mem_ofPred_eq, rwInc_eq_incOfCnt]
        have hz : incOfCnt (dirCnt Nproc t4 T_tot ξ) = 0 := by rw [← rwInc_eq_incOfCnt, ht4eq]; funext i; simp [rwInc]
        rw [hz, add_zero]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩ idx; fin_cases idx <;> dsimp <;> assumption
        · intro h; exact ⟨by simpa using h 1, by simpa using h 3, by simpa using h 2, by simpa using h 0⟩
      rw [hset4]
      have hind := dirCnt_disjoint_indep (m := 4) Ξ ν Nproc hNm hNlaw
        ![0, t1, t2, t3] ![t1, t2, t3, t4]
        (fun idx => by fin_cases idx <;> dsimp <;> first
          | exact ⟨le_rfl, ht1_pos⟩ | exact ⟨ht1_nn, ht12⟩
          | exact ⟨by linarith, ht23⟩ | exact ⟨by linarith, ht34⟩)
        (fun i₁ i₂ hne => by fin_cases i₁ <;> fin_cases i₂ <;> dsimp at * <;> first
          | exact (hne rfl).elim | exact Or.inl (by linarith) | exact Or.inr (by linarith))
        ![fun c => incOfCnt c = w, fun c => c = c₂, fun c => incOfCnt c = u, fun c => c = c₄]
      rw [hind]
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Matrix.cons_val_zero,
        Matrix.cons_val_succ, ← rwInc_eq_incOfCnt]
      rw [hc2', hc4', rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw le_rfl ht1_pos w,
        rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw (by linarith) ht23 u, sub_zero, ht4eq, sub_self, add_zero]
      ring
    · have ht4_lt : t4 < T_tot := lt_of_le_of_ne ht4T ht4eq
      let Sv : (Fin d → ℤ) → Set Ξ := fun v =>
        {ξ | rwInc Nproc 0 t1 ξ = v ∧ dirCnt Nproc t1 t2 ξ = c₂ ∧
          rwInc Nproc t2 t3 ξ = u ∧ dirCnt Nproc t3 t4 ξ = c₄ ∧
          rwInc Nproc t4 T_tot ξ = w - v}
      have hSv_m : ∀ v, MeasurableSet (Sv v) := fun v => by
        have hm_cnt : ∀ a' b' c, MeasurableSet {ξ | dirCnt Nproc a' b' ξ = c} := fun a' b' c => by
          have heq : {ξ | dirCnt Nproc a' b' ξ = c} =
              ⋂ dir : Fin d × Bool, (fun ξ => Nproc dir b' ξ - Nproc dir a' ξ) ⁻¹' {c dir} := by
            ext ξ; simp [dirCnt, funext_iff]
          rw [heq]; exact MeasurableSet.iInter (fun dir => ((hNm dir b').sub (hNm dir a')) (MeasurableSet.singleton _))
        exact (measurableSet_rwInc_eq Nproc hNm 0 t1 v).inter
          ((hm_cnt t1 t2 c₂).inter ((measurableSet_rwInc_eq Nproc hNm t2 t3 u).inter
            ((hm_cnt t3 t4 c₄).inter (measurableSet_rwInc_eq Nproc hNm t4 T_tot (w - v)))))
      have hSv_d : Pairwise (Function.onFun Disjoint Sv) := by
        intro v₁ v₂ hne; rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2
        exact hne (h1.1.symm.trans h2.1)
      have hSv_u : {ξ | dirCnt Nproc t1 t2 ξ = c₂ ∧ dirCnt Nproc t3 t4 ξ = c₄ ∧
          rwInc Nproc t2 t3 ξ = u ∧ rwInc Nproc 0 t1 ξ + rwInc Nproc t4 T_tot ξ = w} = ⋃ v, Sv v := by
        ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Sv]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩; exact ⟨rwInc Nproc 0 t1 ξ, rfl, h1, h3, h2, by rw [← h4]; abel⟩
        · rintro ⟨v, hv, h1, h3, h2, h4⟩; exact ⟨h1, h2, h3, by rw [hv, h4]; abel⟩
      rw [hSv_u, MeasureTheory.measure_iUnion hSv_d hSv_m,
        ENNReal.tsum_toReal_eq (fun v => MeasureTheory.measure_ne_top ν _)]
      have hSv_p : ∀ v : Fin d → ℤ, (ν (Sv v)).toReal =
          ((∏ dir, poisP h (c₂ dir)) * (∏ dir, poisP h (c₄ dir)) * TothGreen.kernel (t3 - t2) u) *
          (TothGreen.kernel t1 v * TothGreen.kernel (T_tot - t4) (w - v)) := by
        intro v
        have hset5 : Sv v = {ξ | ∀ idx : Fin 5,
            (![fun c => incOfCnt c = v, fun c => c = c₂, fun c => incOfCnt c = u,
               fun c => c = c₄, fun c => incOfCnt c = w - v] idx)
            (dirCnt Nproc (![0, t1, t2, t3, t4] idx) (![t1, t2, t3, t4, T_tot] idx) ξ)} := by
          ext ξ; simp only [Sv, Set.mem_ofPred_eq, rwInc_eq_incOfCnt]
          constructor
          · rintro ⟨h1, h2, h3, h4, h5⟩ idx; fin_cases idx <;> dsimp <;> assumption
          · intro h; exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2, by simpa using h 3, by simpa using h 4⟩
        rw [hset5]
        have hind := dirCnt_disjoint_indep (m := 5) Ξ ν Nproc hNm hNlaw
          ![0, t1, t2, t3, t4] ![t1, t2, t3, t4, T_tot]
          (fun idx => by fin_cases idx <;> dsimp <;> first
            | exact ⟨le_rfl, ht1_pos⟩ | exact ⟨ht1_nn, ht12⟩
            | exact ⟨by linarith, ht23⟩ | exact ⟨by linarith, ht34⟩ | exact ⟨by linarith, ht4_lt⟩)
          (fun i₁ i₂ hne => by fin_cases i₁ <;> fin_cases i₂ <;> dsimp at * <;> first
            | exact (hne rfl).elim | exact Or.inl (by linarith) | exact Or.inr (by linarith))
          ![fun c => incOfCnt c = v, fun c => c = c₂, fun c => incOfCnt c = u,
            fun c => c = c₄, fun c => incOfCnt c = w - v]
        rw [hind]
        simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Matrix.cons_val_zero,
          Matrix.cons_val_succ, ← rwInc_eq_incOfCnt]
        rw [hc2', hc4', rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw le_rfl ht1_pos v,
          rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw (by linarith) ht23 u,
          rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw (by linarith) ht4_lt (w - v), sub_zero]
        ring
      simp_rw [hSv_p]
      rw [tsum_mul_left, (kernel_conv_eq ht1_nn (by linarith) w).2]

/-- Single `(r, a, b)` triple bound for bad strand separation via 5 disjoint intervals. -/
private lemma sep_triple_bound {d : ℕ} (hd3 : 3 ≤ d) (M' : ℕ)
    (Ξ : Type) [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hNm : ∀ dir t, Measurable (Nproc dir t))
    (hMono : ∀ dir ξ, Monotone (fun t => Nproc dir t ξ))
    (hNlaw : ∀ (n : ℕ) (e : Fin n → (Fin d × Bool)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    {β h : ℝ} (hβ8 : 8 ≤ β) (hh_ge1 : 1 ≤ h) (hh_le2 : h ≤ 2)
    {m : ℕ} (hm0 : (0 : ℝ) < (m : ℝ)) (hh_eq : h = β / (m : ℝ))
    (x y : Fin d → ℤ) {j : ℕ} (hj1 : 1 ≤ j) (r : Fin m) {a b : ℕ} (hab : a < b) (hbj : b < j) :
    let s : ℝ := (d : ℝ) / 2
    let P : ℕ := d
    let C_wtP : ℝ := Real.exp (d + 1 / 2) * (2 ^ P * (Nat.factorial P : ℝ))
    let C_pm : ℝ := (Nat.factorial (d + P) : ℝ) * Real.exp (1 + 4 * (d : ℝ) * (Real.exp 1 - 1))
    (ν ({ξ | rwInc Nproc 0 ((j : ℝ) * β) ξ = y - x} ∩
      {ξ | lInfDist (x + rwInc Nproc 0 ((a : ℝ) * β + (r.val : ℝ) * h) ξ)
        (x + rwInc Nproc 0 ((b : ℝ) * β + (r.val : ℝ) * h) ξ) ≤
        M' + totalJumps Nproc ((a : ℝ) * β + (r.val : ℝ) * h) ((a : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h) ξ +
          totalJumps Nproc ((b : ℝ) * β + (r.val : ℝ) * h) ((b : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h) ξ})).toReal ≤
      (2 * (M' : ℝ) + 6) ^ d * (1 + Real.sqrt (d : ℝ) * ((M' : ℝ) + 5)) ^ P * C_pm ^ 2 *
        2 ^ (2 * s) * C_wtP * β ^ (-2 * s) *
        (((b - a : ℕ) : ℝ) ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s)) *
        (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)) := by
  intro s P C_wtP C_pm
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hβ0 : 0 < β := by linarith
  have hs0 : 0 < s := by dsimp only [s]; linarith
  have hba_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hjba_pos : (0 : ℝ) < ((j - (b - a) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCwtP_pos : 0 < C_wtP := by dsimp only [C_wtP]; positivity
  have hCpm_pos : 0 < C_pm := by dsimp only [C_pm]; positivity
  have hrad_nn : ∀ z : Fin d → ℤ, 0 ≤ TothGreen.radius z := fun z => Real.sqrt_nonneg _
  let t1 : ℝ := (a : ℝ) * β + (r.val : ℝ) * h
  let t2 : ℝ := (a : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h
  let t3 : ℝ := (b : ℝ) * β + (r.val : ℝ) * h
  let t4 : ℝ := (b : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h
  let T_tot : ℝ := (j : ℝ) * β
  have ht1_nn : 0 ≤ t1 := by dsimp only [t1]; positivity
  have ht12 : t1 < t2 := by dsimp only [t1, t2]; push_cast; linarith [hh_ge1]
  have ht23 : t2 < t3 := by
    have hba : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
    dsimp only [t2, t3]; push_cast; nlinarith [hh_le2, hβ8]
  have ht34 : t3 < t4 := by dsimp only [t3, t4]; push_cast; linarith [hh_ge1]
  have ht2_nn : 0 ≤ t2 := by linarith only [ht1_nn, ht12]
  have ht3_nn : 0 ≤ t3 := by linarith only [ht2_nn, ht23]
  have ht4_nn : 0 ≤ t4 := by linarith only [ht3_nn, ht34]
  have ht4T : t4 ≤ T_tot := by
    have hrm : ((r.val + 1 : ℕ) : ℝ) * h ≤ β := by
      rw [hh_eq]
      calc ((r.val + 1 : ℕ) : ℝ) * (β / (m : ℝ)) = (((r.val + 1 : ℕ) : ℝ) / (m : ℝ)) * β := by ring
        _ ≤ 1 * β := mul_le_mul_of_nonneg_right ((div_le_one hm0).mpr (by exact_mod_cast r.isLt)) hβ0.le
        _ = β := one_mul β
    have hbj' : (b : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hbj
    dsimp only [t4, T_tot]; nlinarith
  have hτ3_ge : ((b - a : ℕ) : ℝ) * β / 2 ≤ t3 - t2 := by
    have hba : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab.le
    have h1 : (1 : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ b - a by omega)
    have hsub : t3 - t2 = ((b - a : ℕ) : ℝ) * β - h := by
      dsimp only [t2, t3]; push_cast; rw [hba]; ring
    rw [hsub]
    have h2 : h ≤ ((b - a : ℕ) : ℝ) * β / 2 := by nlinarith only [hh_le2, hβ8, h1]
    linarith only [h2]
  have hτ15_ge : ((j - (b - a) : ℕ) : ℝ) * β / 2 ≤ t1 + (T_tot - t4) := by
    have hdiff : ((j - (b - a) : ℕ) : ℝ) = (j : ℝ) - ((b : ℝ) - (a : ℝ)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hab.le]
    have h1 : (1 : ℝ) ≤ ((j - (b - a) : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j - (b - a) by omega)
    have hsub : t1 + (T_tot - t4) = ((j - (b - a) : ℕ) : ℝ) * β - h := by
      dsimp only [t1, t4, T_tot]; push_cast; rw [hdiff]; ring
    rw [hsub]
    have h2 : h ≤ ((j - (b - a) : ℕ) : ℝ) * β / 2 := by nlinarith only [hh_le2, hβ8, h1]
    linarith only [h2]
  let Sc : (((Fin d × Bool) → ℕ) × ((Fin d × Bool) → ℕ) × (Fin d → ℤ)) → Set Ξ := fun q =>
    let (c₂, c₄, u) := q
    if lInfDist 0 (incOfCnt c₂ + u) ≤ M' + jumpsOfCnt c₂ + jumpsOfCnt c₄ then
      {ξ | dirCnt Nproc t1 t2 ξ = c₂ ∧ dirCnt Nproc t3 t4 ξ = c₄ ∧
        rwInc Nproc t2 t3 ξ = u ∧
        rwInc Nproc 0 t1 ξ + rwInc Nproc t4 T_tot ξ = (y - x) - (incOfCnt c₂ + u + incOfCnt c₄)}
    else ∅
  have hSc_meas : ∀ q, MeasurableSet (Sc q) := fun ⟨c₂, c₄, u⟩ => by
    dsimp only [Sc]; split_ifs
    · have hm_cnt : ∀ a' b' c, MeasurableSet {ξ | dirCnt Nproc a' b' ξ = c} := fun a' b' c => by
        have heq : {ξ | dirCnt Nproc a' b' ξ = c} =
            ⋂ dir : Fin d × Bool, (fun ξ => Nproc dir b' ξ - Nproc dir a' ξ) ⁻¹' {c dir} := by
          ext ξ; simp [dirCnt, funext_iff]
        rw [heq]; exact MeasurableSet.iInter (fun dir => ((hNm dir b').sub (hNm dir a')) (MeasurableSet.singleton _))
      have hm_sum : MeasurableSet {ξ | rwInc Nproc 0 t1 ξ + rwInc Nproc t4 T_tot ξ =
          (y - x) - (incOfCnt c₂ + u + incOfCnt c₄)} := by
        have heq : {ξ | rwInc Nproc 0 t1 ξ + rwInc Nproc t4 T_tot ξ =
            (y - x) - (incOfCnt c₂ + u + incOfCnt c₄)} =
            ⋃ v : Fin d → ℤ, ({ξ | rwInc Nproc 0 t1 ξ = v} ∩
              {ξ | rwInc Nproc t4 T_tot ξ = ((y - x) - (incOfCnt c₂ + u + incOfCnt c₄)) - v}) := by
          ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
          constructor
          · intro h'; exact ⟨rwInc Nproc 0 t1 ξ, rfl, by rw [← h']; abel⟩
          · rintro ⟨v, h1, h2⟩; rw [h1, h2]; abel
        rw [heq]
        exact MeasurableSet.iUnion (fun v =>
          (measurableSet_rwInc_eq Nproc hNm 0 t1 v).inter (measurableSet_rwInc_eq Nproc hNm t4 T_tot _))
      exact (hm_cnt t1 t2 c₂).inter ((hm_cnt t3 t4 c₄).inter ((measurableSet_rwInc_eq Nproc hNm t2 t3 u).inter hm_sum))
    · exact MeasurableSet.empty
  have hSc_disj : Pairwise (Function.onFun Disjoint Sc) := by
    intro ⟨c₂, c₄, u⟩ ⟨c₂', c₄', u'⟩ hne; rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2
    by_cases hA : lInfDist 0 (incOfCnt c₂ + u) ≤ M' + jumpsOfCnt c₂ + jumpsOfCnt c₄ <;>
    by_cases hB : lInfDist 0 (incOfCnt c₂' + u') ≤ M' + jumpsOfCnt c₂' + jumpsOfCnt c₄' <;>
      simp [Sc, hA, hB] at h1 h2
    exact hne (Prod.ext (h1.1.symm.trans h2.1) (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.1.symm.trans h2.2.2.1)))
  have hSc_cov : {ξ | rwInc Nproc 0 T_tot ξ = y - x} ∩
      {ξ | lInfDist (x + rwInc Nproc 0 t1 ξ) (x + rwInc Nproc 0 t3 ξ) ≤
      M' + totalJumps Nproc t1 t2 ξ + totalJumps Nproc t3 t4 ξ} ⊆ ⋃ q, Sc q := by
    rintro ξ ⟨hbr, hdist⟩
    dsimp only [Set.mem_ofPred_eq] at hbr hdist
    refine Set.mem_iUnion.mpr ⟨(dirCnt Nproc t1 t2 ξ, dirCnt Nproc t3 t4 ξ, rwInc Nproc t2 t3 ξ), ?_⟩
    have h13 : rwInc Nproc 0 t3 ξ = rwInc Nproc 0 t1 ξ + rwInc Nproc t1 t2 ξ + rwInc Nproc t2 t3 ξ := by
      rw [rwInc_add Nproc hMono ht1_nn ht12.le ξ, rwInc_add Nproc hMono ht2_nn ht23.le ξ]
    have hdist_eq : lInfDist (x + rwInc Nproc 0 t1 ξ) (x + rwInc Nproc 0 t3 ξ) =
        lInfDist 0 (incOfCnt (dirCnt Nproc t1 t2 ξ) + rwInc Nproc t2 t3 ξ) := by
      unfold lInfDist; apply Finset.sup_congr rfl; intro i _
      have hi := congrFun h13 i
      simp only [Pi.add_apply, Pi.zero_apply, zero_sub, Int.natAbs_neg, ← rwInc_eq_incOfCnt] at hi ⊢
      have hsub : x i + rwInc Nproc 0 t1 ξ i - (x i + rwInc Nproc 0 t3 ξ i) =
          -(rwInc Nproc t1 t2 ξ i + rwInc Nproc t2 t3 ξ i) := by omega
      rw [hsub, Int.natAbs_neg]
    have hcond : lInfDist 0 (incOfCnt (dirCnt Nproc t1 t2 ξ) + rwInc Nproc t2 t3 ξ) ≤
        M' + jumpsOfCnt (dirCnt Nproc t1 t2 ξ) + jumpsOfCnt (dirCnt Nproc t3 t4 ξ) := by
      rwa [← hdist_eq, ← totalJumps_eq_jumpsOfCnt, ← totalJumps_eq_jumpsOfCnt]
    simp only [Sc, hcond, ite_true, Set.mem_ofPred_eq, true_and]
    have hfull : rwInc Nproc 0 T_tot ξ =
        (rwInc Nproc 0 t1 ξ + rwInc Nproc t4 T_tot ξ) +
        (rwInc Nproc t1 t2 ξ + rwInc Nproc t2 t3 ξ + rwInc Nproc t3 t4 ξ) := by
      have e1 := rwInc_add Nproc hMono ht1_nn ht12.le ξ
      have e2 := rwInc_add Nproc hMono ht2_nn ht23.le ξ
      have e3 := rwInc_add Nproc hMono ht3_nn ht34.le ξ
      have e4 := rwInc_add Nproc hMono ht4_nn ht4T ξ
      rw [← e4, ← e3, ← e2, ← e1]; abel
    rw [hfull] at hbr
    rw [← rwInc_eq_incOfCnt, ← rwInc_eq_incOfCnt, ← hbr]; abel
  have hSc_prob : ∀ c₂ c₄ u,
      (ν (Sc (c₂, c₄, u))).toReal =
        if lInfDist 0 (incOfCnt c₂ + u) ≤ M' + jumpsOfCnt c₂ + jumpsOfCnt c₄ then
          (∏ dir, poisP h (c₂ dir)) * (∏ dir, poisP h (c₄ dir)) *
          TothGreen.kernel (t3 - t2) u *
          TothGreen.kernel (t1 + (T_tot - t4)) ((y - x) - (incOfCnt c₂ + u + incOfCnt c₄))
        else 0 := by
    intro c₂ c₄ u; dsimp only [Sc]
    split_ifs with hcond
    · have h21 : t2 - t1 = h := by dsimp only [t1, t2]; push_cast; ring
      have h43 : t4 - t3 = h := by dsimp only [t3, t4]; push_cast; ring
      have h15_pos : 0 < t1 + (T_tot - t4) := by
        have hba1 : (1 : ℝ) ≤ ((j - (b - a) : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
        have hpos : 0 < ((j - (b - a) : ℕ) : ℝ) * β / 2 := by positivity
        linarith only [hτ15_ge, hpos]
      exact five_interval_exact_prob Ξ ν Nproc hNm hNlaw ht1_nn ht12 ht23 ht34 ht4T h21 h43 h15_pos c₂ c₄ u _
    · simp
  have hbound_c2c4 : ∀ c₂ c₄ : (Fin d × Bool) → ℕ,
      (∑' u : Fin d → ℤ, (ν (Sc (c₂, c₄, u))).toReal) ≤
        ((∏ dir, poisP h (c₂ dir)) * (∏ dir, poisP h (c₄ dir))) *
        ((2 * (M' : ℝ) + 6) ^ d * (1 + Real.sqrt (d : ℝ) * ((M' : ℝ) + 5)) ^ P *
          (((1 + jumpsOfCnt c₂ : ℕ) : ℝ) ^ (d + P) * ((1 + jumpsOfCnt c₄ : ℕ) : ℝ) ^ (d + P)) *
          2 ^ (2 * s) * C_wtP * β ^ (-2 * s) *
          (((b - a : ℕ) : ℝ) ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s)) *
          (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ))) := by
    intro c₂ c₄
    let K_box : ℕ := M' + 2 * jumpsOfCnt c₂ + jumpsOfCnt c₄
    let B_u : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(K_box : ℤ)) (K_box : ℤ))
    have hinc_le : ∀ (c : (Fin d × Bool) → ℕ) (i : Fin d), (incOfCnt c i).natAbs ≤ jumpsOfCnt c := by
      intro c i; unfold incOfCnt jumpsOfCnt
      have hpair : c (i, true) + c (i, false) ≤ ∑ dir : Fin d × Bool, c dir := by
        have hsub : ({(i, true), (i, false)} : Finset (Fin d × Bool)) ⊆ Finset.univ := Finset.subset_univ _
        calc c (i, true) + c (i, false) = ∑ dir ∈ ({(i, true), (i, false)} : Finset (Fin d × Bool)), c dir := by
              rw [Finset.sum_pair (by simp)]
          _ ≤ _ := Finset.sum_le_sum_of_subset hsub
      omega
    have hsupp_u : ∀ u : Fin d → ℤ, u ∉ B_u → (ν (Sc (c₂, c₄, u))).toReal = 0 := by
      intro u hu
      rw [hSc_prob c₂ c₄ u]; split_ifs with hcond
      · exfalso; apply hu
        rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
        have hi1 : (0 - (incOfCnt c₂ i + u i)).natAbs ≤ lInfDist 0 (incOfCnt c₂ + u) :=
          Finset.le_sup (f := fun i : Fin d => ((0 : Fin d → ℤ) i - (incOfCnt c₂ + u) i).natAbs) (Finset.mem_univ i)
        have hi2 := hinc_le c₂ i
        dsimp only [K_box]; omega
      · rfl
    rw [tsum_eq_sum hsupp_u]
    have hcard_Bu : (B_u.card : ℝ) ≤ (2 * (M' : ℝ) + 6) ^ d *
        ((1 + jumpsOfCnt c₂ : ℕ) : ℝ) ^ d * ((1 + jumpsOfCnt c₄ : ℕ) : ℝ) ^ d := by
      have hc : B_u.card = (2 * K_box + 1) ^ d := by
        dsimp only [B_u]; rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [Int.card_Icc]; congr 1; omega
      rw [hc]; push_cast
      rw [← mul_pow, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      dsimp only [K_box]; push_cast
      have h1 : (0 : ℝ) ≤ (M' : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ (jumpsOfCnt c₂ : ℝ) := by positivity
      have h3 : (0 : ℝ) ≤ (jumpsOfCnt c₄ : ℝ) := by positivity
      have hprod3 : 0 ≤ (2 * (M' : ℝ) + 6) * (jumpsOfCnt c₂ : ℝ) * (jumpsOfCnt c₄ : ℝ) := by positivity
      nlinarith only [h1, h2, h3, hprod3]
    have hpt_u : ∀ u ∈ B_u, (ν (Sc (c₂, c₄, u))).toReal ≤
        ((∏ dir, poisP h (c₂ dir)) * (∏ dir, poisP h (c₄ dir))) *
        ((1 + Real.sqrt (d : ℝ) * ((M' : ℝ) + 5)) ^ P *
          (((1 + jumpsOfCnt c₂ : ℕ) : ℝ) ^ P * ((1 + jumpsOfCnt c₄ : ℕ) : ℝ) ^ P) *
          2 ^ (2 * s) * C_wtP * β ^ (-2 * s) *
          (((b - a : ℕ) : ℝ) ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s)) *
          (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ))) := by
      intro u hu
      rw [hSc_prob c₂ c₄ u]; split_ifs with hcond
      · set v : Fin d → ℤ := incOfCnt c₂ + u + incOfCnt c₄
        have hk1 : TothGreen.kernel (t3 - t2) u ≤
            2 ^ s * β ^ (-s) * ((b - a : ℕ) : ℝ) ^ (-s) := by
          have hge1 : 1 ≤ t3 - t2 := by
            have : (1 : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ b - a by omega)
            nlinarith only [hτ3_ge, hβ8, this]
          calc TothGreen.kernel (t3 - t2) u ≤ (t3 - t2) ^ (-s) := by
                simpa [s, neg_div] using TothGreen.kernel_le hge1 u
            _ ≤ (((b - a : ℕ) : ℝ) * β / 2) ^ (-s) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hτ3_ge (by linarith)
            _ = 2 ^ s * β ^ (-s) * ((b - a : ℕ) : ℝ) ^ (-s) := by
                rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
                  Real.mul_rpow (by positivity) hβ0.le,
                  Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]; ring
        have hge15 : 1 ≤ t1 + (T_tot - t4) := by
          have : (1 : ℝ) ≤ ((j - (b - a) : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j - (b - a) by omega)
          nlinarith only [hτ15_ge, hβ8, this]
        have hk2_raw := kernel_weighted_le P hge15 ((y - x) - v)
        have hpow15 : (t1 + (T_tot - t4)) ^ (-(d : ℝ) / 2) ≤
            2 ^ s * β ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s) := by
          rw [show -(d : ℝ) / 2 = -s by dsimp only [s]; ring]
          calc (t1 + (T_tot - t4)) ^ (-s) ≤ (((j - (b - a) : ℕ) : ℝ) * β / 2) ^ (-s) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hτ15_ge (by linarith)
            _ = 2 ^ s * β ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s) := by
                rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
                  Real.mul_rpow (by positivity) hβ0.le,
                  Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]; ring
        have hrad_v : TothGreen.radius v ≤ Real.sqrt (d : ℝ) *
            ((M' : ℝ) + 3 * (jumpsOfCnt c₂ : ℝ) + 2 * (jumpsOfCnt c₄ : ℝ)) := by
          have hcoord : ∀ i : Fin d, ((v i : ℝ)) ^ 2 ≤
              ((M' : ℝ) + 3 * (jumpsOfCnt c₂ : ℝ) + 2 * (jumpsOfCnt c₄ : ℝ)) ^ 2 := by
            intro i
            have hu_i := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu i)
            have h2_i := hinc_le c₂ i; have h4_i := hinc_le c₄ i
            have habs : |(v i : ℝ)| ≤ (M' : ℝ) + 3 * (jumpsOfCnt c₂ : ℝ) + 2 * (jumpsOfCnt c₄ : ℝ) := by
              have hv_int : (v i).natAbs ≤ M' + 3 * jumpsOfCnt c₂ + 2 * jumpsOfCnt c₄ := by
                dsimp only [v, K_box] at hu_i ⊢; simp only [Pi.add_apply]; omega
              have hR : ((v i).natAbs : ℝ) ≤ (M' : ℝ) + 3 * (jumpsOfCnt c₂ : ℝ) + 2 * (jumpsOfCnt c₄ : ℝ) := by
                exact_mod_cast hv_int
              rwa [Nat.cast_natAbs, Int.cast_abs] at hR
            calc (v i : ℝ) ^ 2 = |(v i : ℝ)| ^ 2 := (sq_abs _).symm
              _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) habs 2
          have hsum_v : TothGreen.radius v ^ 2 ≤ (d : ℝ) *
              ((M' : ℝ) + 3 * (jumpsOfCnt c₂ : ℝ) + 2 * (jumpsOfCnt c₄ : ℝ)) ^ 2 := by
            rw [TothGreen.r_sq]
            calc ∑ i : Fin d, (v i : ℝ) ^ 2
                ≤ ∑ _i : Fin d, ((M' : ℝ) + 3 * (jumpsOfCnt c₂ : ℝ) + 2 * (jumpsOfCnt c₄ : ℝ)) ^ 2 :=
                  Finset.sum_le_sum (fun i _ => hcoord i)
              _ = _ := by simp
          have hsq := Real.sqrt_le_sqrt hsum_v
          rw [Real.sqrt_sq (hrad_nn v), Real.sqrt_mul (Nat.cast_nonneg d),
            Real.sqrt_sq (by positivity)] at hsq
          exact hsq
        have htri_rad : TothGreen.radius (y - x) ≤ TothGreen.radius ((y - x) - v) + TothGreen.radius v := by
          have hsq_le : TothGreen.radius (y - x) ^ 2 ≤ (TothGreen.radius ((y - x) - v) + TothGreen.radius v) ^ 2 := by
            rw [add_sq, TothGreen.r_sq, TothGreen.r_sq, TothGreen.r_sq]
            have hsplit_s : ∑ i : Fin d, (((y - x) i : ℝ)) ^ 2 =
                (∑ i : Fin d, ((((y - x) - v) i : ℝ)) ^ 2) +
                2 * (∑ i : Fin d, ((((y - x) - v) i : ℝ) * (v i : ℝ))) +
                (∑ i : Fin d, (v i : ℝ) ^ 2) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro i _
              simp only [Pi.sub_apply, Int.cast_sub]; ring
            have hcs : ∑ i : Fin d, ((((y - x) - v) i : ℝ) * (v i : ℝ)) ≤
                TothGreen.radius ((y - x) - v) * TothGreen.radius v := by
              have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
                (fun i => (((y - x) - v) i : ℝ)) (fun i => (v i : ℝ))
              rw [← TothGreen.r_sq, ← TothGreen.r_sq] at hcs2
              have h1 := Real.sqrt_le_sqrt hcs2
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hrad_nn _),
                Real.sqrt_sq (hrad_nn _)] at h1
              exact (le_abs_self _).trans (by rwa [Real.sqrt_sq_eq_abs] at h1)
            linarith only [hsplit_s, hcs]
          have h1 := Real.sqrt_le_sqrt hsq_le
          rwa [Real.sqrt_sq (hrad_nn _),
            Real.sqrt_sq (add_nonneg (hrad_nn _) (hrad_nn _))] at h1
        have hwt_shift : (1 + TothGreen.radius ((y - x) - v) / Real.sqrt (t1 + (T_tot - t4))) ^ (-(P : ℝ)) ≤
            (1 + TothGreen.radius v) ^ P *
              (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)) := by
          have ht_le : t1 + (T_tot - t4) ≤ (j : ℝ) * β := by
            dsimp only [T_tot]; linarith only [ht12, ht23, ht34]
          have hden_ge1 : 1 ≤ Real.sqrt ((j : ℝ) * β) := by
            rw [Real.le_sqrt (by norm_num) (by positivity)]
            have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
            nlinarith only [hβ8, this]
          have hrv_nn : 0 ≤ TothGreen.radius v := hrad_nn v
          have hryxv_nn : 0 ≤ TothGreen.radius ((y - x) - v) := hrad_nn ((y - x) - v)
          have hryx_nn : 0 ≤ TothGreen.radius (y - x) := hrad_nn (y - x)
          have hbase : 1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β) ≤
              (1 + TothGreen.radius v) * (1 + TothGreen.radius ((y - x) - v) / Real.sqrt (t1 + (T_tot - t4))) := by
            have hdiv1 : TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β) ≤
                TothGreen.radius ((y - x) - v) / Real.sqrt (t1 + (T_tot - t4)) + TothGreen.radius v := by
              have ha : TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β) ≤
                  TothGreen.radius ((y - x) - v) / Real.sqrt ((j : ℝ) * β) +
                  TothGreen.radius v / Real.sqrt ((j : ℝ) * β) := by
                rw [← add_div]; exact div_le_div_of_nonneg_right htri_rad (by positivity)
              have hb : TothGreen.radius ((y - x) - v) / Real.sqrt ((j : ℝ) * β) ≤
                  TothGreen.radius ((y - x) - v) / Real.sqrt (t1 + (T_tot - t4)) :=
                div_le_div_of_nonneg_left hryxv_nn (by positivity) (Real.sqrt_le_sqrt ht_le)
              have hc : TothGreen.radius v / Real.sqrt ((j : ℝ) * β) ≤ TothGreen.radius v :=
                div_le_self hrv_nn hden_ge1
              linarith only [ha, hb, hc]
            have hnn2 : 0 ≤ TothGreen.radius ((y - x) - v) / Real.sqrt (t1 + (T_tot - t4)) := by positivity
            nlinarith only [hdiv1, hrv_nn, hnn2]
          have hinv := Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith : -(P : ℝ) ≤ 0)
          rw [Real.mul_rpow (by positivity) (by positivity)] at hinv
          have hpos : 0 < (1 + TothGreen.radius v) ^ P := by positivity
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast] at hinv
          have hmul := mul_le_mul_of_nonneg_left hinv hpos.le
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast] at hmul ⊢
          exact hmul
        have hv_poly : (1 + TothGreen.radius v) ^ P ≤
            (1 + Real.sqrt (d : ℝ) * ((M' : ℝ) + 5)) ^ P *
              (((1 + jumpsOfCnt c₂ : ℕ) : ℝ) ^ P * ((1 + jumpsOfCnt c₄ : ℕ) : ℝ) ^ P) := by
          have hrv_nn : 0 ≤ TothGreen.radius v := hrad_nn v
          rw [← mul_pow, ← mul_pow]
          apply pow_le_pow_left₀ (by positivity)
          push_cast
          have h0 : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
          have h1 : (0 : ℝ) ≤ (M' : ℝ) := by positivity
          have h2 : (0 : ℝ) ≤ (jumpsOfCnt c₂ : ℝ) := by positivity
          have h3 : (0 : ℝ) ≤ (jumpsOfCnt c₄ : ℝ) := by positivity
          have hp4 : 0 ≤ (1 + Real.sqrt (d : ℝ) * ((M' : ℝ) + 5)) * (jumpsOfCnt c₂ : ℝ) * (jumpsOfCnt c₄ : ℝ) := by positivity
          have hp2 : 0 ≤ Real.sqrt (d : ℝ) * (M' : ℝ) * (jumpsOfCnt c₂ : ℝ) := by positivity
          have hp3 : 0 ≤ Real.sqrt (d : ℝ) * (M' : ℝ) * (jumpsOfCnt c₄ : ℝ) := by positivity
          nlinarith only [hrad_v, h0, h1, h2, h3, hp4, hp2, hp3]
        have hβ2s : β ^ (-s) * β ^ (-s) = β ^ (-2 * s) := by rw [← Real.rpow_add hβ0]; congr 1; ring
        have h2s2 : (2 : ℝ) ^ s * (2 : ℝ) ^ s = (2 : ℝ) ^ (2 * s) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        have hryx_nn : 0 ≤ TothGreen.radius (y - x) := hrad_nn (y - x)
        have h15_nn : 0 ≤ t1 + (T_tot - t4) := by linarith only [ht1_nn, ht4T]
        have hh_nn : 0 ≤ h := by linarith only [hh_ge1]
        have hk2 : TothGreen.kernel (t1 + (T_tot - t4)) ((y - x) - v) ≤
            C_wtP * (2 ^ s * β ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s)) *
            ((1 + Real.sqrt (d : ℝ) * ((M' : ℝ) + 5)) ^ P *
              (((1 + jumpsOfCnt c₂ : ℕ) : ℝ) ^ P * ((1 + jumpsOfCnt c₄ : ℕ) : ℝ) ^ P) *
              (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ))) := by
          refine hk2_raw.trans ?_
          have h1 : C_wtP * (t1 + (T_tot - t4)) ^ (-(d : ℝ) / 2) ≤
              C_wtP * (2 ^ s * β ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s)) :=
            mul_le_mul_of_nonneg_left hpow15 (by positivity)
          have h2 := hwt_shift.trans (mul_le_mul_of_nonneg_right hv_poly (by positivity))
          have hryxv_nn : 0 ≤ TothGreen.radius ((y - x) - v) := hrad_nn _
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
        have hprod_k := mul_le_mul hk1 hk2 (TothGreen.kernel_nn h15_nn _) (by positivity)
        have hp_nn : 0 ≤ (∏ dir, poisP h (c₂ dir)) * (∏ dir, poisP h (c₄ dir)) :=
          mul_nonneg (Finset.prod_nonneg (fun _ _ => poisP_nonneg hh_nn _))
            (Finset.prod_nonneg (fun _ _ => poisP_nonneg hh_nn _))
        have hmul_p := mul_le_mul_of_nonneg_left hprod_k hp_nn
        calc (∏ dir, poisP h (c₂ dir)) * (∏ dir, poisP h (c₄ dir)) *
              TothGreen.kernel (t3 - t2) u * TothGreen.kernel (t1 + (T_tot - t4)) ((y - x) - v)
            = ((∏ dir, poisP h (c₂ dir)) * (∏ dir, poisP h (c₄ dir))) *
              (TothGreen.kernel (t3 - t2) u * TothGreen.kernel (t1 + (T_tot - t4)) ((y - x) - v)) := by ring
          _ ≤ ((∏ dir, poisP h (c₂ dir)) * (∏ dir, poisP h (c₄ dir))) *
              ((2 ^ s * β ^ (-s) * ((b - a : ℕ) : ℝ) ^ (-s)) *
                (C_wtP * (2 ^ s * β ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s)) *
                  ((1 + Real.sqrt (d : ℝ) * ((M' : ℝ) + 5)) ^ P *
                    (((1 + jumpsOfCnt c₂ : ℕ) : ℝ) ^ P * ((1 + jumpsOfCnt c₄ : ℕ) : ℝ) ^ P) *
                    (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ))))) := hmul_p
          _ = ((∏ dir, poisP h (c₂ dir)) * (∏ dir, poisP h (c₄ dir))) *
              ((1 + Real.sqrt (d : ℝ) * ((M' : ℝ) + 5)) ^ P *
                (((1 + jumpsOfCnt c₂ : ℕ) : ℝ) ^ P * ((1 + jumpsOfCnt c₄ : ℕ) : ℝ) ^ P) *
                (2 ^ s * 2 ^ s) * C_wtP * (β ^ (-s) * β ^ (-s)) *
                (((b - a : ℕ) : ℝ) ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s)) *
                (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ))) := by ring
          _ = _ := by rw [h2s2, hβ2s]
      · have hryx_nn : 0 ≤ TothGreen.radius (y - x) := hrad_nn (y - x)
        have hh_nn : 0 ≤ h := by linarith only [hh_ge1]
        have hp_nn : 0 ≤ (∏ dir, poisP h (c₂ dir)) * (∏ dir, poisP h (c₄ dir)) :=
          mul_nonneg (Finset.prod_nonneg (fun _ _ => poisP_nonneg hh_nn _))
            (Finset.prod_nonneg (fun _ _ => poisP_nonneg hh_nn _))
        positivity
    have hryx_nn : 0 ≤ TothGreen.radius (y - x) := hrad_nn (y - x)
    have hh_nn : 0 ≤ h := by linarith only [hh_ge1]
    calc ∑ u ∈ B_u, (ν (Sc (c₂, c₄, u))).toReal
        ≤ ∑ _u ∈ B_u, (((∏ dir, poisP h (c₂ dir)) * (∏ dir, poisP h (c₄ dir))) *
            ((1 + Real.sqrt (d : ℝ) * ((M' : ℝ) + 5)) ^ P *
              (((1 + jumpsOfCnt c₂ : ℕ) : ℝ) ^ P * ((1 + jumpsOfCnt c₄ : ℕ) : ℝ) ^ P) *
              2 ^ (2 * s) * C_wtP * β ^ (-2 * s) *
              (((b - a : ℕ) : ℝ) ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s)) *
              (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)))) :=
          Finset.sum_le_sum hpt_u
      _ = (B_u.card : ℝ) * (((∏ dir, poisP h (c₂ dir)) * (∏ dir, poisP h (c₄ dir))) *
            ((1 + Real.sqrt (d : ℝ) * ((M' : ℝ) + 5)) ^ P *
              (((1 + jumpsOfCnt c₂ : ℕ) : ℝ) ^ P * ((1 + jumpsOfCnt c₄ : ℕ) : ℝ) ^ P) *
              2 ^ (2 * s) * C_wtP * β ^ (-2 * s) *
              (((b - a : ℕ) : ℝ) ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s)) *
              (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * (M' : ℝ) + 6) ^ d * ((1 + jumpsOfCnt c₂ : ℕ) : ℝ) ^ d * ((1 + jumpsOfCnt c₄ : ℕ) : ℝ) ^ d) *
            (((∏ dir, poisP h (c₂ dir)) * (∏ dir, poisP h (c₄ dir))) *
            ((1 + Real.sqrt (d : ℝ) * ((M' : ℝ) + 5)) ^ P *
              (((1 + jumpsOfCnt c₂ : ℕ) : ℝ) ^ P * ((1 + jumpsOfCnt c₄ : ℕ) : ℝ) ^ P) *
              2 ^ (2 * s) * C_wtP * β ^ (-2 * s) *
              (((b - a : ℕ) : ℝ) ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s)) *
              (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)))) :=
          mul_le_mul_of_nonneg_right hcard_Bu (by
            apply mul_nonneg
            · exact mul_nonneg (Finset.prod_nonneg (fun _ _ => poisP_nonneg hh_nn _))
                (Finset.prod_nonneg (fun _ _ => poisP_nonneg hh_nn _))
            · positivity)
      _ = _ := by rw [pow_add, pow_add]; ring
  have hpm := poisson_poly_moment_le d (d + P) (by linarith : 0 ≤ h) hh_le2
  have hmono := ENNReal.toReal_mono (MeasureTheory.measure_ne_top ν _) (measure_mono hSc_cov)
  rw [MeasureTheory.measure_iUnion hSc_disj hSc_meas,
    ENNReal.tsum_toReal_eq (fun q => MeasureTheory.measure_ne_top ν _)] at hmono
  have hSc_sum : Summable (fun q => (ν (Sc q)).toReal) :=
    ENNReal.summable_toReal (by
      rw [← MeasureTheory.measure_iUnion hSc_disj hSc_meas]; exact MeasureTheory.measure_ne_top ν _)
  have hprod_split : (∑' q, (ν (Sc q)).toReal) =
      ∑' c₂, ∑' c₄, ∑' u, (ν (Sc (c₂, c₄, u))).toReal := by
    rw [hSc_sum.tsum_prod]
    apply tsum_congr; intro c₂
    exact (hSc_sum.prod_factor c₂).tsum_prod
  refine hmono.trans ?_; rw [hprod_split]
  have hryx_nn : 0 ≤ TothGreen.radius (y - x) := hrad_nn (y - x)
  let W_fac : ℝ := (2 * (M' : ℝ) + 6) ^ d * (1 + Real.sqrt (d : ℝ) * ((M' : ℝ) + 5)) ^ P *
    2 ^ (2 * s) * C_wtP * β ^ (-2 * s) *
    (((b - a : ℕ) : ℝ) ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s)) *
    (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ))
  have hW_nn : 0 ≤ W_fac := by dsimp only [W_fac]; positivity
  let g : ((Fin d × Bool) → ℕ) → ℝ := fun c =>
    ((1 + jumpsOfCnt c : ℕ) : ℝ) ^ (d + P) * ∏ dir, poisP h (c dir)
  have hg_nn : ∀ c, 0 ≤ g c := fun c =>
    mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => poisP_nonneg (by linarith) _))
  have hinner_le : ∀ c₂, (∑' c₄, ∑' u, (ν (Sc (c₂, c₄, u))).toReal) ≤ g c₂ * C_pm * W_fac := by
    intro c₂
    have hsc4 : Summable (fun c₄ => ∑' u, (ν (Sc (c₂, c₄, u))).toReal) :=
      ((hSc_sum.prod_factor c₂).tsum_prod' |> fun _ => (hpm.1.mul_left (g c₂ * W_fac)).of_nonneg_of_le
        (fun c₄ => tsum_nonneg (fun _ => ENNReal.toReal_nonneg))
        (fun c₄ => (hbound_c2c4 c₂ c₄).trans_eq (by dsimp only [g, W_fac]; ring)))
    calc ∑' c₄, ∑' u, (ν (Sc (c₂, c₄, u))).toReal
        ≤ ∑' c₄, (g c₂ * W_fac) * g c₄ :=
          hsc4.tsum_le_tsum (fun c₄ => (hbound_c2c4 c₂ c₄).trans_eq (by dsimp only [g, W_fac]; ring))
            (hpm.1.mul_left _)
      _ = (g c₂ * W_fac) * ∑' c₄, g c₄ := tsum_mul_left
      _ ≤ (g c₂ * W_fac) * C_pm := mul_le_mul_of_nonneg_left hpm.2 (mul_nonneg (hg_nn c₂) hW_nn)
      _ = g c₂ * C_pm * W_fac := by ring
  have houter_sum : Summable (fun c₂ => ∑' c₄, ∑' u, (ν (Sc (c₂, c₄, u))).toReal) :=
    (hpm.1.mul_right (C_pm * W_fac)).of_nonneg_of_le
      (fun c₂ => tsum_nonneg (fun _ => tsum_nonneg (fun _ => ENNReal.toReal_nonneg)))
      (fun c₂ => (hinner_le c₂).trans_eq (by ring))
  calc ∑' c₂, ∑' c₄, ∑' u, (ν (Sc (c₂, c₄, u))).toReal
      ≤ ∑' c₂, g c₂ * (C_pm * W_fac) :=
        houter_sum.tsum_le_tsum (fun c₂ => (hinner_le c₂).trans_eq (by ring)) (hpm.1.mul_right _)
    _ = (∑' c₂, g c₂) * (C_pm * W_fac) := tsum_mul_right
    _ ≤ C_pm * (C_pm * W_fac) := mul_le_mul_of_nonneg_right hpm.2 (by positivity)
    _ = _ := by dsimp only [W_fac]; ring

set_option maxHeartbeats 1600000 in
/-- Single-lap weighted bound on the bad-separation + internal-seam + jump-cap complement of `GoodRW`! -/
theorem refM_compl_goodRW_le {d : ℕ} (hd3 : 3 ≤ d) (M' : ℕ) :
    ∃ b₀ C_bad : ℝ, 1 < b₀ ∧ 0 < C_bad ∧
      ∀ {β : ℝ}, b₀ ≤ β →
      ∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
        (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ),
        (∀ dir t, Measurable (Nproc dir t)) →
        (∀ dir ξ, Nproc dir 0 ξ = 0) →
        (∀ dir ξ, Monotone (fun t => Nproc dir t ξ)) →
        (∀ (n : ℕ) (e : Fin n → (Fin d × Bool)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
          (∀ i, 0 ≤ a i ∧ a i < b i) →
          (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
          (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
            ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) →
        ∀ x y : Fin d → ℤ,
          let s : ℝ := (d : ℝ) / 2
          let D : ℝ := β ^ (s - 1)
          let n_lap : ℕ := Nat.floor D
          let K_jump : ℕ := Nat.ceil ((8 * (d : ℝ) * Real.exp 1) * β ^ s)
          let J : ℝ := 1 + TothGreen.radius (y - x) ^ 2 / β
          let u : ℝ := J / D
          let err : ℝ := if s < 2 then u ^ (s - 1) else if s = 2 then u * (1 - Real.log u) else u
          let Gxy : ℝ := ∑' i : ℕ, (ν {ξ | (fun k : Fin d => x k +
            (Nproc (k, true) (((i : ℝ) + 1) * β) ξ : ℤ) -
            (Nproc (k, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y}).toReal
          J ≤ D →
          (∑' i : ℕ, (ν {ξ | (fun k : Fin d => x k +
            (Nproc (k, true) (((i : ℝ) + 1) * β) ξ : ℤ) -
            (Nproc (k, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y ∧
            ¬ GoodRW Nproc x y β n_lap M' K_jump (i + 1) ξ}).toReal) ≤
            C_bad * Gxy * err := by
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  let s : ℝ := (d : ℝ) / 2
  have hs1 : 1 < s := by dsimp only [s]; linarith
  let P : ℕ := d
  have hP_pos : (0 : ℝ) < (P : ℝ) := by dsimp only [P]; positivity
  have hP_gt : 2 * s - 4 < (P : ℝ) := by dsimp only [P, s]; linarith
  obtain ⟨b₁, c_G, C_G, hb1, hcG, hCG, hGreen⟩ := green_two_sided_bounds hd3
  obtain ⟨_, C_col, _, hCcol, hCol⟩ :=
    Conjectures.EdgePublic.TothSpatialWeightAndCollisions s (P : ℝ) hs1 hP_pos hP_gt
  -- Constants for each of the 4 bad mechanisms:
  let C_tail_lap : ℝ := 2 ^ (s - 1) * (1 + 1 / (s - 1))
  let C_wtP : ℝ := Real.exp (d + 1 / 2) * (2 ^ P * (Nat.factorial P : ℝ))
  let C_seam : ℝ := 2 * 2 * (2 : ℝ) ^ s * (1 + 1 / (s - 1)) * C_wtP
  let C_pm := (Nat.factorial (d + P) : ℝ) * Real.exp (1 + 4 * (d : ℝ) * (Real.exp 1 - 1))
  let C_sep_const : ℝ := (2 * (M' : ℝ) + 6) ^ d * (1 + Real.sqrt (d : ℝ) * ((M' : ℝ) + 5)) ^ P *
    C_pm ^ 2 * 2 ^ (2 * s) * C_wtP * (2 * (2 : ℝ) ^ s * (1 + 1 / (s - 1))) * 2
  -- Exponential decay `2 * D * exp(-β^s) ≤ C_exp * β^(-s) * D^(1 - s)` for `β ≥ 4`:
  let M_exp : ℕ := d * d + 2
  let C_exp : ℝ := 2 * (Nat.factorial M_exp : ℝ)
  let C_tot_num : ℝ := (C_tail_lap + C_exp + C_seam + C_sep_const) * C_col
  let C_bad : ℝ := C_tot_num / c_G
  let b₀ : ℝ := max 8 b₁
  have hb0 : 1 < b₀ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 8) (le_max_left _ _)
  have hCbad : 0 < C_bad := by
    dsimp only [C_bad, C_tot_num, C_tail_lap, C_exp, C_seam, C_sep_const, C_wtP, C_pm]
    positivity
  refine ⟨b₀, C_bad, hb0, hCbad, ?_⟩
  intro β hβ Ξ _ ν _ Nproc hNm hN0 hMono hNlaw x y _s D n_lap K_jump J u err Gxy hJD
  have hβ8 : 8 ≤ β := (le_max_left _ _).trans hβ
  have hβ1 : b₁ ≤ β := (le_max_right _ _).trans hβ
  have hβ_ge1 : 1 ≤ β := by linarith
  have hβ0 : 0 < β := by linarith
  have hD_ge2 : 2 ≤ D := by
    dsimp only [D]
    have h1 : (8 : ℝ) ^ ((1 : ℝ) / 2) ≤ β ^ (s - 1) :=
      (Real.rpow_le_rpow (by norm_num) hβ8 (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hβ_ge1 (by dsimp only [s]; linarith))
    have h2 : (2 : ℝ) ≤ (8 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hD0 : 0 < D := by linarith
  have hJ1 : 1 ≤ J := by
    dsimp only [J]
    have hnn : 0 ≤ TothGreen.radius (y - x) ^ 2 / β := by positivity
    linarith
  have hJ0 : 0 < J := by linarith
  have hn_ge2 : 2 ≤ n_lap := Nat.le_floor hD_ge2
  have hn_le : (n_lap : ℝ) ≤ D := Nat.floor_le hD0.le
  have h2n_geD : D ≤ ((2 * n_lap : ℕ) : ℝ) := by
    have h1 : D - 1 < (n_lap : ℝ) := Nat.sub_one_lt_floor D
    have h2 : (2 : ℝ) ≤ (n_lap : ℝ) := by exact_mod_cast hn_ge2
    push_cast; linarith
  have h2n_le : 2 * n_lap ≤ Nat.floor (2 * D) := Nat.le_floor (by push_cast; linarith)
  have hG_eq : Gxy = ∑' i : ℕ, TothGreen.kernel (((i : ℝ) + 1) * β) (y - x) := by
    dsimp only [Gxy]; apply tsum_congr; intro i
    have hset : {ξ | (fun k : Fin d => x k + (Nproc (k, true) (((i : ℝ) + 1) * β) ξ : ℤ) -
        (Nproc (k, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y} =
        {ξ | rwInc Nproc 0 (((i : ℝ) + 1) * β) ξ = y - x} := by
      ext ξ; simp only [Set.mem_ofPred_eq, rwInc_zero_eq_sub Nproc hN0]
      constructor <;> intro h <;> funext k <;> [have := congrFun h k; have := congrFun h k] <;>
        simp only [Pi.add_apply, Pi.sub_apply] at * <;> omega
    rw [hset, rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw le_rfl (by positivity) (y - x), sub_zero]
  obtain ⟨hG_pos, hG_lo, _⟩ := hGreen hβ1 (y - x)
  rw [← hG_eq] at hG_pos hG_lo
  -- Summability of the full `G` series and the bad sub-series:
  have hG_sum : Summable (fun i : ℕ => TothGreen.kernel (((i : ℝ) + 1) * β) (y - x)) := by
    have hp : Summable (fun i : ℕ => ((i : ℝ) + 1) ^ (-s) * β ^ (-s)) :=
      (TothGreen.powers (by linarith : -s < -1)).mul_right _
    refine hp.of_nonneg_of_le (fun i => TothGreen.kernel_nn (by positivity) _) (fun i => ?_)
    have h1 := TothGreen.kernel_le (TothGreen.mesh_lower hβ_ge1 i) (y - x)
    rwa [Real.mul_rpow (by positivity) hβ0.le, show -(d : ℝ) / 2 = -s by dsimp only [s]; ring] at h1
  let badTerm : ℕ → ℝ := fun i =>
    (ν {ξ | (fun k : Fin d => x k + (Nproc (k, true) (((i : ℝ) + 1) * β) ξ : ℤ) -
      (Nproc (k, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y ∧
      ¬ GoodRW Nproc x y β n_lap M' K_jump (i + 1) ξ}).toReal
  have hbad_le_k : ∀ i : ℕ, badTerm i ≤ TothGreen.kernel (((i : ℝ) + 1) * β) (y - x) := by
    intro i
    have h1 : badTerm i ≤ (ν {ξ | (fun k : Fin d => x k + (Nproc (k, true) (((i : ℝ) + 1) * β) ξ : ℤ) -
        (Nproc (k, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y}).toReal :=
      ENNReal.toReal_mono (MeasureTheory.measure_ne_top ν _) (measure_mono (fun _ h => h.1))
    have hset : {ξ | (fun k : Fin d => x k + (Nproc (k, true) (((i : ℝ) + 1) * β) ξ : ℤ) -
        (Nproc (k, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y} =
        {ξ | rwInc Nproc 0 (((i : ℝ) + 1) * β) ξ = y - x} := by
      ext ξ; simp only [Set.mem_ofPred_eq, rwInc_zero_eq_sub Nproc hN0]
      constructor <;> intro h <;> funext k <;> [have := congrFun h k; have := congrFun h k] <;>
        simp only [Pi.add_apply, Pi.sub_apply] at * <;> omega
    rw [hset, rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw le_rfl (by positivity) (y - x), sub_zero] at h1
    exact h1
  have hbad_sum : Summable badTerm := hG_sum.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) hbad_le_k
  -- Split `∑' i, badTerm i` into `i < 2 * n_lap` (`j = i + 1 ≤ 2 * n_lap`) and `i ≥ 2 * n_lap`:
  rw [show (∑' i : ℕ, badTerm i) = (∑ i ∈ Finset.range (2 * n_lap), badTerm i) +
      ∑' i : ℕ, badTerm (i + 2 * n_lap) from (hbad_sum.sum_add_tsum_nat_add (2 * n_lap)).symm]
  -- 1. Tail `i ≥ 2 * n_lap` (i.e., `j ≥ 2 * n_lap + 1 > D`):
  have htail_le : ∑' i : ℕ, badTerm (i + 2 * n_lap) ≤ C_tail_lap * β ^ (-s) * D ^ (1 - s) := by
    have hpser := pseries_tail_from_le hs1 (M := 2 * n_lap + 1) (by omega)
    have hshift_sum : Summable (fun i : ℕ => badTerm (i + 2 * n_lap)) :=
      (summable_nat_add_iff (2 * n_lap)).mpr hbad_sum
    have hle_pt : ∀ i : ℕ, badTerm (i + 2 * n_lap) ≤ β ^ (-s) * ((2 * n_lap + 1 + i : ℕ) : ℝ) ^ (-s) := by
      intro i
      refine (hbad_le_k (i + 2 * n_lap)).trans ?_
      have heq : ((i + 2 * n_lap : ℕ) : ℝ) + 1 = ((2 * n_lap + 1 + i : ℕ) : ℝ) := by push_cast; ring
      rw [heq]
      have h1 := TothGreen.kernel_le
        (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (by omega : 1 ≤ 2 * n_lap + 1 + i)) hβ_ge1) (y - x)
      rw [Real.mul_rpow (by positivity) hβ0.le, show -(d : ℝ) / 2 = -s by dsimp only [s]; ring] at h1
      linarith only [h1]
    calc ∑' i : ℕ, badTerm (i + 2 * n_lap)
        ≤ ∑' i : ℕ, β ^ (-s) * ((2 * n_lap + 1 + i : ℕ) : ℝ) ^ (-s) :=
          hshift_sum.tsum_le_tsum hle_pt (hpser.1.mul_left _)
      _ = β ^ (-s) * ∑' i : ℕ, ((2 * n_lap + 1 + i : ℕ) : ℝ) ^ (-s) := tsum_mul_left
      _ ≤ β ^ (-s) * ((1 + 1 / (s - 1)) * ((2 * n_lap + 1 : ℕ) : ℝ) ^ (1 - s)) :=
          mul_le_mul_of_nonneg_left hpser.2 (by positivity)
      _ ≤ β ^ (-s) * ((1 + 1 / (s - 1)) * D ^ (1 - s)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_nonpos hD0 (by push_cast at h2n_geD ⊢; linarith) (by linarith)
      _ ≤ C_tail_lap * β ^ (-s) * D ^ (1 - s) := by
          have h2ge : (1 : ℝ) ≤ 2 ^ (s - 1) := Real.one_le_rpow (by norm_num) (by linarith)
          dsimp only [C_tail_lap]
          have : 0 ≤ (1 + 1 / (s - 1)) * β ^ (-s) * D ^ (1 - s) := by positivity
          nlinarith
  -- 2. For `j = i + 1 ∈ [1, 2 * n_lap]`, bound `badTerm i` by union of:
  --    (a) `totalJumps > K_jump`
  --    (b) internal seam hits `{x, y}`
  --    (c) strong unit-interval separation failure!
  have hwt_r : ∀ j : ℕ, 1 ≤ j →
      (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)) =
        (1 + Real.sqrt ((J - 1) / (j : ℝ))) ^ (-(P : ℝ)) := by
    intro j hj
    have hj0 : (0 : ℝ) < (j : ℝ) := by positivity
    congr 2
    have hJ1_eq : J - 1 = TothGreen.radius (y - x) ^ 2 / β := by dsimp only [J]; ring
    have hrad_nn : 0 ≤ TothGreen.radius (y - x) := by unfold TothGreen.radius; exact Real.sqrt_nonneg _
    rw [hJ1_eq, div_div, mul_comm β (j : ℝ), Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hrad_nn]
  have hnear_le : ∑ i ∈ Finset.range (2 * n_lap), badTerm i ≤
      C_exp * β ^ (-s) * D ^ (1 - s) +
      (C_seam + C_sep_const) * β ^ (-s) *
        ∑ j ∈ Finset.Icc 1 (Nat.floor (2 * D)),
          ((j : ℝ) ^ (1 - s) / D) * (1 + Real.sqrt ((J - 1) / (j : ℝ))) ^ (-(P : ℝ)) := by
    -- Reindex `i ∈ range (2 * n_lap)` to `j = i + 1 ∈ Icc 1 (2 * n_lap)`:
    have hterm_j : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * n_lap →
        badTerm (j - 1) ≤
          Real.exp (-β ^ s) +
          (C_seam + C_sep_const) * β ^ (-s) *
            ((j : ℝ) ^ (1 - s) / D) * (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)) := by
      intro j hj1 hj2n
      have hj0 : (0 : ℝ) < (j : ℝ) := by positivity
      have hj_le2D : (j : ℝ) ≤ 2 * D := (by exact_mod_cast hj2n : (j : ℝ) ≤ ((2 * n_lap : ℕ) : ℝ)).trans (by push_cast; linarith)
      have hcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by rw [Nat.cast_sub hj1]; push_cast; ring
      have hnat : j - 1 + 1 = j := Nat.sub_add_cancel hj1
      let m : ℕ := Nat.floor β
      have hm8 : 8 ≤ m := Nat.le_floor hβ8
      have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_le : (m : ℝ) ≤ β := Nat.floor_le hβ0.le
      let h : ℝ := β / (m : ℝ)
      have hh_ge1 : 1 ≤ h := (one_le_div hm0).mpr hm_le
      have hh_le2 : h ≤ 2 := (div_le_iff₀ hm0).mpr (by
        have hsub : β < (m : ℝ) + 1 := Nat.lt_floor_add_one β
        have hmR : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
        linarith)
      have hrad_nn : 0 ≤ TothGreen.radius (y - x) := by unfold TothGreen.radius; exact Real.sqrt_nonneg _
      have hwt_nn : 0 ≤ (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)) :=
        Real.rpow_nonneg (by positivity) _
      let E_br : Set Ξ := {ξ | rwInc Nproc 0 ((j : ℝ) * β) ξ = y - x}
      let E_jmp : Set Ξ := {ξ | K_jump < totalJumps Nproc 0 ((j : ℝ) * β) ξ}
      let E_seam : Set Ξ := ⋃ k ∈ Finset.Ioo 0 j,
        (E_br ∩ ({ξ | rwInc Nproc 0 ((k : ℝ) * β) ξ = 0} ∪ {ξ | rwInc Nproc 0 ((k : ℝ) * β) ξ = y - x}))
      let E_sep : Set Ξ := ⋃ r : Fin m, ⋃ a ∈ Finset.range j, ⋃ b ∈ Finset.Ioo a j,
        (E_br ∩ {ξ | lInfDist (x + rwInc Nproc 0 ((a : ℝ) * β + (r.val : ℝ) * h) ξ)
          (x + rwInc Nproc 0 ((b : ℝ) * β + (r.val : ℝ) * h) ξ) ≤
          M' + totalJumps Nproc ((a : ℝ) * β + (r.val : ℝ) * h) ((a : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h) ξ +
            totalJumps Nproc ((b : ℝ) * β + (r.val : ℝ) * h) ((b : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h) ξ})
      have hcov : {ξ | (fun k : Fin d => x k + (Nproc (k, true) ((((j - 1 : ℕ) : ℝ) + 1) * β) ξ : ℤ) -
          (Nproc (k, false) ((((j - 1 : ℕ) : ℝ) + 1) * β) ξ : ℤ)) = y ∧
          ¬ GoodRW Nproc x y β n_lap M' K_jump (j - 1 + 1) ξ} ⊆ E_jmp ∪ (E_seam ∪ E_sep) := by
        rintro ξ ⟨hbr, hng⟩
        rw [hcast] at hbr; rw [hnat] at hng
        have hbr' : ξ ∈ E_br := by
          dsimp only [E_br]; rw [Set.mem_ofPred_eq]
          have h0 := rwInc_zero_eq_sub Nproc hN0 x ((j : ℝ) * β) ξ
          rw [h0] at hbr; funext k; have hk := congrFun hbr k; simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢; omega
        unfold GoodRW at hng
        by_cases hJ_ok : totalJumps Nproc 0 ((j : ℝ) * β) ξ ≤ K_jump
        · right
          by_cases hS_ok : ∀ k : ℕ, 0 < k → k < j →
              (fun i => x i + (Nproc (i, true) ((k : ℝ) * β) ξ : ℤ) - (Nproc (i, false) ((k : ℝ) * β) ξ : ℤ)) ∉
                ({x, y} : Finset (Fin d → ℤ))
          · right
            have hnot_sep : ¬ (∀ r : Fin m, ∀ a b : ℕ, a < b → b < j →
                M' + totalJumps Nproc ((a : ℝ) * β + (r.val : ℝ) * h) ((a : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h) ξ +
                  totalJumps Nproc ((b : ℝ) * β + (r.val : ℝ) * h) ((b : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h) ξ <
                lInfDist (fun i => x i + (Nproc (i, true) ((a : ℝ) * β + (r.val : ℝ) * h) ξ : ℤ) -
                    (Nproc (i, false) ((a : ℝ) * β + (r.val : ℝ) * h) ξ : ℤ))
                  (fun i => x i + (Nproc (i, true) ((b : ℝ) * β + (r.val : ℝ) * h) ξ : ℤ) -
                    (Nproc (i, false) ((b : ℝ) * β + (r.val : ℝ) * h) ξ : ℤ))) :=
              fun hok => hng ⟨hj1, hj2n, hJ_ok, hS_ok, hok⟩
            push Not at hnot_sep
            obtain ⟨r, a, b, hab, hbj, hle⟩ := hnot_sep
            refine Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion₂.mpr ⟨a, Finset.mem_range.mpr (by omega),
              Set.mem_iUnion₂.mpr ⟨b, Finset.mem_Ioo.mpr ⟨hab, hbj⟩, hbr', ?_⟩⟩⟩
            dsimp only [Set.mem_ofPred_eq]
            rw [← rwInc_zero_eq_sub Nproc hN0, ← rwInc_zero_eq_sub Nproc hN0]
            exact hle
          · left
            push Not at hS_ok
            obtain ⟨k, hk0, hkj, hmem⟩ := hS_ok
            refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Ioo.mpr ⟨hk0, hkj⟩, hbr', ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rw [rwInc_zero_eq_sub Nproc hN0] at hmem
            rcases hmem with h1 | h2
            · left; funext i; have hi := congrFun h1 i; simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢; omega
            · right; funext i; have hi := congrFun h2 i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; omega
        · left; dsimp only [E_jmp]; rw [Set.mem_ofPred_eq]; omega
      -- Bound (a): jump-cap failure `≤ exp(-β^s)`:
      have hbd_jmp : (ν E_jmp).toReal ≤ Real.exp (-β ^ s) := by
        have hsub : E_jmp ⊆ {ξ | K_jump ≤ totalJumps Nproc 0 ((j : ℝ) * β) ξ} := fun ξ h => by
          dsimp only [E_jmp] at h; rw [Set.mem_ofPred_eq] at h ⊢; omega
        refine (ENNReal.toReal_mono (MeasureTheory.measure_ne_top ν _) (measure_mono hsub)).trans ?_
        refine (totalJumps_chernoff_le Ξ ν Nproc hNm hNlaw le_rfl (by positivity) K_jump).trans ?_
        apply Real.exp_le_exp.mpr
        have hK_ge : 8 * (d : ℝ) * Real.exp 1 * β ^ s ≤ (K_jump : ℝ) := Nat.le_ceil _
        have hjβ_le : (j : ℝ) * β ≤ 2 * β ^ s := by
          have h1 : D * β = β ^ s := by dsimp only [D]; rw [← Real.rpow_add_one hβ0.ne']; congr 1; ring
          nlinarith
        have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hβs_nn : 0 ≤ β ^ s := by positivity
        have h1 : 2 * (d : ℝ) * ((j : ℝ) * β - 0) * (Real.exp 1 - 1) ≤ 4 * (d : ℝ) * Real.exp 1 * β ^ s := by
          have ha : 2 * (d : ℝ) * ((j : ℝ) * β - 0) ≤ 2 * (d : ℝ) * (2 * β ^ s) := by nlinarith
          calc 2 * (d : ℝ) * ((j : ℝ) * β - 0) * (Real.exp 1 - 1)
              ≤ 2 * (d : ℝ) * (2 * β ^ s) * Real.exp 1 :=
                mul_le_mul ha (by linarith) (by linarith) (by positivity)
            _ = 4 * (d : ℝ) * Real.exp 1 * β ^ s := by ring
        have h2 : β ^ s ≤ 4 * (d : ℝ) * Real.exp 1 * β ^ s := by
          have h4d : (1 : ℝ) ≤ 4 * (d : ℝ) * Real.exp 1 := by nlinarith [hdR, he1]
          nlinarith
        linarith
      -- Bound (b): internal seam hits `{x, y}`:
      have hbd_seam : (ν E_seam).toReal ≤
          C_seam * β ^ (-s) * ((j : ℝ) ^ (1 - s) / D) *
            (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)) := by
        have hmeas_union : (ν E_seam).toReal ≤ ∑ k ∈ Finset.Ioo 0 j,
            ((ν (E_br ∩ {ξ | rwInc Nproc 0 ((k : ℝ) * β) ξ = 0})).toReal +
             (ν (E_br ∩ {ξ | rwInc Nproc 0 ((k : ℝ) * β) ξ = y - x})).toReal) := by
          have h1 := measure_biUnion_finset_le (μ := ν) (Finset.Ioo 0 j)
            (fun k => E_br ∩ ({ξ | rwInc Nproc 0 ((k : ℝ) * β) ξ = 0} ∪ {ξ | rwInc Nproc 0 ((k : ℝ) * β) ξ = y - x}))
          have hfin : ∑ k ∈ Finset.Ioo 0 j,
              ν (E_br ∩ ({ξ | rwInc Nproc 0 ((k : ℝ) * β) ξ = 0} ∪ {ξ | rwInc Nproc 0 ((k : ℝ) * β) ξ = y - x})) ≠ ⊤ :=
            ENNReal.sum_ne_top.mpr (fun _ _ => MeasureTheory.measure_ne_top ν _)
          have hto := ENNReal.toReal_mono hfin h1
          rw [ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top ν _)] at hto
          refine hto.trans (Finset.sum_le_sum (fun k _ => ?_))
          rw [Set.inter_union_distrib_left]
          have hu := measure_union_le (μ := ν) (E_br ∩ {ξ | rwInc Nproc 0 ((k : ℝ) * β) ξ = 0})
            (E_br ∩ {ξ | rwInc Nproc 0 ((k : ℝ) * β) ξ = y - x})
          have hto2 := ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨MeasureTheory.measure_ne_top ν _, MeasureTheory.measure_ne_top ν _⟩) hu
          rwa [ENNReal.toReal_add (MeasureTheory.measure_ne_top ν _) (MeasureTheory.measure_ne_top ν _)] at hto2
        by_cases hj2 : j < 2
        · have hemp : Finset.Ioo 0 j = ∅ := by ext k; simp; omega
          rw [hemp, Finset.sum_empty] at hmeas_union
          exact hmeas_union.trans (by dsimp only [C_seam, C_wtP, D]; positivity)
        · push Not at hj2
          have hterm_k : ∀ k ∈ Finset.Ioo 0 j,
              (ν (E_br ∩ {ξ | rwInc Nproc 0 ((k : ℝ) * β) ξ = 0})).toReal +
              (ν (E_br ∩ {ξ | rwInc Nproc 0 ((k : ℝ) * β) ξ = y - x})).toReal ≤
              2 * C_wtP * β ^ (-2 * s) * ((k : ℝ) ^ (-s) * ((j - k : ℕ) : ℝ) ^ (-s)) *
                (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)) := by
            intro k hk
            have hk0 : 0 < k := (Finset.mem_Ioo.mp hk).1
            have hkj : k < j := (Finset.mem_Ioo.mp hk).2
            have hfactor : ∀ z : Fin d → ℤ,
                (ν (E_br ∩ {ξ | rwInc Nproc 0 ((k : ℝ) * β) ξ = z})).toReal =
                  TothGreen.kernel ((k : ℝ) * β) z * TothGreen.kernel (((j - k : ℕ) : ℝ) * β) ((y - x) - z) := by
              intro z
              have hset : E_br ∩ {ξ | rwInc Nproc 0 ((k : ℝ) * β) ξ = z} =
                  {ξ | ∀ r : Fin 2, (![fun c => incOfCnt c = z, fun c => incOfCnt c = (y - x) - z] r)
                    (dirCnt Nproc (![0, (k : ℝ) * β] r) (![(k : ℝ) * β, (j : ℝ) * β] r) ξ)} := by
                ext ξ; simp only [Set.mem_inter_iff, E_br, Set.mem_ofPred_eq, Fin.forall_fin_two,
                  Matrix.cons_val_zero, Matrix.cons_val_one, rwInc_eq_incOfCnt]
                have hadd := rwInc_add Nproc hMono (by positivity : (0 : ℝ) ≤ (k : ℝ) * β)
                  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkj.le) hβ0.le) ξ
                rw [rwInc_eq_incOfCnt, rwInc_eq_incOfCnt, rwInc_eq_incOfCnt] at hadd
                constructor
                · rintro ⟨h1, h2⟩; exact ⟨h2, by rw [← hadd, h2] at h1; rw [← h1]; abel⟩
                · rintro ⟨h1, h2⟩; exact ⟨by rw [← hadd, h1, h2]; abel, h1⟩
              rw [hset]
              have hind := dirCnt_disjoint_indep (m := 2) Ξ ν Nproc hNm hNlaw
                ![0, (k : ℝ) * β] ![(k : ℝ) * β, (j : ℝ) * β]
                (fun r => by fin_cases r <;> dsimp <;> first
                  | exact ⟨le_rfl, by positivity⟩
                  | exact ⟨by positivity, mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hkj) hβ0⟩)
                (fun r₁ r₂ hne => by fin_cases r₁ <;> fin_cases r₂ <;> dsimp at * <;> first
                  | exact (hne rfl).elim | exact Or.inl le_rfl | exact Or.inr le_rfl)
                ![fun c => incOfCnt c = z, fun c => incOfCnt c = (y - x) - z]
              rw [hind, Fin.prod_univ_two]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← rwInc_eq_incOfCnt]
              rw [rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw le_rfl (by positivity) z,
                  rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw (by positivity)
                    (mul_lt_mul_of_pos_right (by exact_mod_cast hkj) hβ0) ((y - x) - z),
                  sub_zero]
              congr 2; rw [Nat.cast_sub hkj.le]; ring
            rw [hfactor 0, hfactor (y - x), sub_zero, sub_self]
            have h1 : TothGreen.kernel (d := d) ((k : ℝ) * β) 0 * TothGreen.kernel (((j - k : ℕ) : ℝ) * β) (y - x) ≤
                C_wtP * β ^ (-2 * s) * ((k : ℝ) ^ (-s) * ((j - k : ℕ) : ℝ) ^ (-s)) *
                  (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)) := by
              have ha := TothGreen.kernel_le (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hk0) hβ_ge1) (0 : Fin d → ℤ)
              have hb := kernel_weighted_le P
                (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (show 1 ≤ j - k by omega)) hβ_ge1) (y - x)
              have hrad : (1 + TothGreen.radius (y - x) / Real.sqrt (((j - k : ℕ) : ℝ) * β)) ^ (-(P : ℝ)) ≤
                  (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)) := by
                have hjk_pos : (0 : ℝ) < ((j - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
                have hryx_nn : 0 ≤ TothGreen.radius (y - x) := Real.sqrt_nonneg _
                apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
                exact sum_mono_pair le_rfl (div_le_div_of_nonneg_left hryx_nn (by positivity)
                  (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le j k) hβ0.le)))
              have hneg : -(d : ℝ) / 2 = -s := by dsimp only [s]; ring
              rw [hneg, Real.mul_rpow (by positivity) hβ0.le] at ha hb
              have hβ2s : β ^ (-s) * β ^ (-s) = β ^ (-2 * s) := by rw [← Real.rpow_add hβ0]; congr 1; ring
              have hb' := hb.trans (mul_le_mul_of_nonneg_left hrad (by positivity))
              calc TothGreen.kernel ((k : ℝ) * β) 0 * TothGreen.kernel (((j - k : ℕ) : ℝ) * β) (y - x)
                  ≤ ((k : ℝ) ^ (-s) * β ^ (-s)) *
                    (C_wtP * (((j - k : ℕ) : ℝ) ^ (-s) * β ^ (-s)) *
                      (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ))) :=
                    mul_le_mul ha hb' (TothGreen.kernel_nn (by positivity) _) (by positivity)
                _ = C_wtP * (β ^ (-s) * β ^ (-s)) * ((k : ℝ) ^ (-s) * ((j - k : ℕ) : ℝ) ^ (-s)) *
                    (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)) := by ring
                _ = _ := by rw [hβ2s]
            have h2 : TothGreen.kernel ((k : ℝ) * β) (y - x) * TothGreen.kernel (d := d) (((j - k : ℕ) : ℝ) * β) 0 ≤
                C_wtP * β ^ (-2 * s) * ((k : ℝ) ^ (-s) * ((j - k : ℕ) : ℝ) ^ (-s)) *
                  (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)) := by
              have ha := kernel_weighted_le P
                (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.succ_le_of_lt hk0)) hβ_ge1) (y - x)
              have hb := TothGreen.kernel_le
                (one_le_mul_of_one_le_of_one_le ((Nat.one_le_cast (α := ℝ)).mpr (show 1 ≤ j - k by omega)) hβ_ge1) (0 : Fin d → ℤ)
              have hrad : (1 + TothGreen.radius (y - x) / Real.sqrt ((k : ℝ) * β)) ^ (-(P : ℝ)) ≤
                  (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)) := by
                have hrad_nn : 0 ≤ TothGreen.radius (y - x) := Real.sqrt_nonneg _
                apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
                exact sum_mono_pair le_rfl (div_le_div_of_nonneg_left hrad_nn (by positivity)
                  (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast hkj.le) hβ0.le)))
              have hneg : -(d : ℝ) / 2 = -s := by dsimp only [s]; ring
              rw [hneg, Real.mul_rpow (by positivity) hβ0.le] at ha hb
              have hβ2s : β ^ (-s) * β ^ (-s) = β ^ (-2 * s) := by rw [← Real.rpow_add hβ0]; congr 1; ring
              have ha' := ha.trans (mul_le_mul_of_nonneg_left hrad (by positivity))
              calc TothGreen.kernel ((k : ℝ) * β) (y - x) * TothGreen.kernel (((j - k : ℕ) : ℝ) * β) 0
                  ≤ (C_wtP * ((k : ℝ) ^ (-s) * β ^ (-s)) *
                      (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ))) *
                    (((j - k : ℕ) : ℝ) ^ (-s) * β ^ (-s)) :=
                    mul_le_mul ha' hb (TothGreen.kernel_nn (by positivity) _) (by positivity)
                _ = C_wtP * (β ^ (-s) * β ^ (-s)) * ((k : ℝ) ^ (-s) * ((j - k : ℕ) : ℝ) ^ (-s)) *
                    (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)) := by ring
                _ = _ := by rw [hβ2s]
            linarith only [h1, h2]
          refine hmeas_union.trans ?_
          calc ∑ k ∈ Finset.Ioo 0 j, _
              ≤ ∑ k ∈ Finset.Ioo 0 j,
                  (2 * C_wtP * β ^ (-2 * s) * ((k : ℝ) ^ (-s) * ((j - k : ℕ) : ℝ) ^ (-s)) *
                    (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ))) :=
                Finset.sum_le_sum hterm_k
            _ = (2 * C_wtP * β ^ (-2 * s) * (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ))) *
                  ∑ k ∈ Finset.Ioo 0 j, ((k : ℝ) ^ (-s) * ((j - k : ℕ) : ℝ) ^ (-s)) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
            _ ≤ (2 * C_wtP * β ^ (-2 * s) * (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ))) *
                  (2 * (2 : ℝ) ^ s * (1 + 1 / (s - 1)) * (j : ℝ) ^ (-s)) :=
                mul_le_mul_of_nonneg_left (conv_pseries_le hs1 j hj2) (by dsimp only [C_wtP]; positivity)
            _ ≤ C_seam * β ^ (-s) * ((j : ℝ) ^ (1 - s) / D) *
                  (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)) := by
                have hβ_rel : β ^ (-2 * s) ≤ β ^ (-s) / D := by
                  dsimp only [D]; rw [div_eq_mul_inv, ← Real.rpow_neg hβ0.le, ← Real.rpow_add hβ0]
                  exact Real.rpow_le_rpow_of_exponent_le hβ_ge1 (by linarith)
                have hj_rel : (j : ℝ) ^ (-s) ≤ (j : ℝ) ^ (1 - s) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hj1) (by linarith)
                have hcomb : β ^ (-2 * s) * (j : ℝ) ^ (-s) ≤ β ^ (-s) * ((j : ℝ) ^ (1 - s) / D) := by
                  calc β ^ (-2 * s) * (j : ℝ) ^ (-s)
                      ≤ (β ^ (-s) / D) * (j : ℝ) ^ (1 - s) :=
                        mul_le_mul hβ_rel hj_rel (by positivity) (by positivity)
                    _ = β ^ (-s) * ((j : ℝ) ^ (1 - s) / D) := by ring
                have := mul_le_mul_of_nonneg_left hcomb
                  (by dsimp only [C_seam, C_wtP]; positivity :
                    0 ≤ C_seam * (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)))
                dsimp only [C_seam] at this ⊢; linarith only [this]
      -- Bound (c): strong unit-interval `M'`-strand separation failure (5-interval decomposition!):
      have hbd_sep : (ν E_sep).toReal ≤
          C_sep_const * β ^ (-s) * ((j : ℝ) ^ (1 - s) / D) *
            (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)) := by
        by_cases hj2 : j < 2
        · have hemp : E_sep = ∅ := by
            ext ξ; simp only [E_sep, Set.mem_iUnion, Finset.mem_range, Finset.mem_Ioo, Set.mem_empty_iff_false, iff_false]
            rintro ⟨_, a, ha, b, ⟨hab, hbj⟩, _⟩; omega
          rw [hemp, measure_empty, ENNReal.toReal_zero]
          dsimp only [C_sep_const, C_wtP, C_pm, D]; positivity
        · push Not at hj2
          -- Single `(r, a, b)` triple bound via `sep_triple_bound`:
          have htriple : ∀ (r : Fin m) (a b : ℕ), a < b → b < j →
              (ν (E_br ∩ {ξ | lInfDist (x + rwInc Nproc 0 ((a : ℝ) * β + (r.val : ℝ) * h) ξ)
                (x + rwInc Nproc 0 ((b : ℝ) * β + (r.val : ℝ) * h) ξ) ≤
                M' + totalJumps Nproc ((a : ℝ) * β + (r.val : ℝ) * h) ((a : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h) ξ +
                  totalJumps Nproc ((b : ℝ) * β + (r.val : ℝ) * h) ((b : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h) ξ})).toReal ≤
              (2 * (M' : ℝ) + 6) ^ d * (1 + Real.sqrt (d : ℝ) * ((M' : ℝ) + 5)) ^ P * C_pm ^ 2 *
                2 ^ (2 * s) * C_wtP * β ^ (-2 * s) *
                (((b - a : ℕ) : ℝ) ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s)) *
                (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)) := fun r a b hab hbj =>
            sep_triple_bound hd3 M' Ξ ν Nproc hNm hMono hNlaw hβ8 hh_ge1 hh_le2 hm0 rfl x y hj1 r hab hbj
          -- Union bound over `r : Fin m`, `a ∈ range j`, `b ∈ Ioo a j`:
          have hsep_ub : (ν E_sep).toReal ≤
              ∑ r : Fin m, ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ioo a j,
                (ν (E_br ∩ {ξ | lInfDist (x + rwInc Nproc 0 ((a : ℝ) * β + (r.val : ℝ) * h) ξ)
                  (x + rwInc Nproc 0 ((b : ℝ) * β + (r.val : ℝ) * h) ξ) ≤
                  M' + totalJumps Nproc ((a : ℝ) * β + (r.val : ℝ) * h) ((a : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h) ξ +
                    totalJumps Nproc ((b : ℝ) * β + (r.val : ℝ) * h) ((b : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h) ξ})).toReal := by
            have h1 : ν E_sep ≤ ∑ r : Fin m, ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ioo a j,
                ν (E_br ∩ {ξ | lInfDist (x + rwInc Nproc 0 ((a : ℝ) * β + (r.val : ℝ) * h) ξ)
                  (x + rwInc Nproc 0 ((b : ℝ) * β + (r.val : ℝ) * h) ξ) ≤
                  M' + totalJumps Nproc ((a : ℝ) * β + (r.val : ℝ) * h) ((a : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h) ξ +
                    totalJumps Nproc ((b : ℝ) * β + (r.val : ℝ) * h) ((b : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h) ξ}) := by
              refine (measure_iUnion_fintype_le (μ := ν) _).trans (Finset.sum_le_sum (fun r _ => ?_))
              refine (measure_biUnion_finset_le (μ := ν) _ _).trans (Finset.sum_le_sum (fun a _ => ?_))
              exact measure_biUnion_finset_le (μ := ν) _ _
            have hfin : (∑ r : Fin m, ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ioo a j,
                ν (E_br ∩ {ξ | lInfDist (x + rwInc Nproc 0 ((a : ℝ) * β + (r.val : ℝ) * h) ξ)
                  (x + rwInc Nproc 0 ((b : ℝ) * β + (r.val : ℝ) * h) ξ) ≤
                  M' + totalJumps Nproc ((a : ℝ) * β + (r.val : ℝ) * h) ((a : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h) ξ +
                    totalJumps Nproc ((b : ℝ) * β + (r.val : ℝ) * h) ((b : ℝ) * β + ((r.val + 1 : ℕ) : ℝ) * h) ξ})) ≠ ⊤ :=
              ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ =>
                ENNReal.sum_ne_top.mpr (fun _ _ => MeasureTheory.measure_ne_top ν _)))
            have hto := ENNReal.toReal_mono hfin h1
            rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ =>
              ENNReal.sum_ne_top.mpr (fun _ _ => MeasureTheory.measure_ne_top ν _)))] at hto
            refine hto.trans_eq (Finset.sum_congr rfl (fun r _ => ?_))
            rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => MeasureTheory.measure_ne_top ν _))]
            exact Finset.sum_congr rfl (fun a _ => ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top ν _))
          -- Sum `(((b - a : ℕ) : ℝ)^(-s) * ((j - (b - a) : ℕ) : ℝ)^(-s))` over `a < b < j`:
          have hsum_ab : ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ioo a j,
              (((b - a : ℕ) : ℝ) ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s)) ≤
              (j : ℝ) * (2 * (2 : ℝ) ^ s * (1 + 1 / (s - 1)) * (j : ℝ) ^ (-s)) := by
            have hrow : ∀ a ∈ Finset.range j, ∑ b ∈ Finset.Ioo a j,
                (((b - a : ℕ) : ℝ) ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s)) ≤
                2 * (2 : ℝ) ^ s * (1 + 1 / (s - 1)) * (j : ℝ) ^ (-s) := by
              intro a ha
              have hrew : ∑ b ∈ Finset.Ioo a j, (((b - a : ℕ) : ℝ) ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s)) =
                  ∑ l ∈ (Finset.Ioo a j).image (fun b => b - a), ((l : ℝ) ^ (-s) * ((j - l : ℕ) : ℝ) ^ (-s)) := by
                rw [Finset.sum_image]
                intro b₁ hb₁ b₂ hb₂ heq
                dsimp only at heq
                have h1 := (Finset.mem_Ioo.mp hb₁).1; have h2 := (Finset.mem_Ioo.mp hb₂).1; omega
              rw [hrew]
              have hsub : (Finset.Ioo a j).image (fun b => b - a) ⊆ Finset.Ioo 0 j := by
                intro l hl; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hl
                have h1 := Finset.mem_Ioo.mp hb; have h2 := Finset.mem_range.mp ha
                exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
              exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
                (conv_pseries_le hs1 j hj2)
            calc ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ioo a j, _
                ≤ ∑ _a ∈ Finset.range j, (2 * (2 : ℝ) ^ s * (1 + 1 / (s - 1)) * (j : ℝ) ^ (-s)) :=
                  Finset.sum_le_sum hrow
              _ = _ := by simp
          refine hsep_ub.trans ?_
          let A_c : ℝ := (2 * (M' : ℝ) + 6) ^ d * (1 + Real.sqrt (d : ℝ) * ((M' : ℝ) + 5)) ^ P * C_pm ^ 2 *
            2 ^ (2 * s) * C_wtP * β ^ (-2 * s) *
            (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ))
          have hAc_nn : 0 ≤ A_c := by
            have hryx_nn : 0 ≤ TothGreen.radius (y - x) := Real.sqrt_nonneg _
            dsimp only [A_c, C_pm, C_wtP]; positivity
          calc ∑ r : Fin m, ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ioo a j, _
              ≤ ∑ _r : Fin m, ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ioo a j,
                  (A_c * (((b - a : ℕ) : ℝ) ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s))) := by
                apply Finset.sum_le_sum; intro r _
                apply Finset.sum_le_sum; intro a ha
                apply Finset.sum_le_sum; intro b hb
                have := htriple r a b (Finset.mem_Ioo.mp hb).1 (Finset.mem_Ioo.mp hb).2
                exact this.trans_eq (by dsimp only [A_c]; ring)
            _ = (m : ℝ) * (A_c * ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ioo a j,
                  (((b - a : ℕ) : ℝ) ^ (-s) * ((j - (b - a) : ℕ) : ℝ) ^ (-s))) := by
                simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            _ ≤ β * (A_c * ((j : ℝ) * (2 * (2 : ℝ) ^ s * (1 + 1 / (s - 1)) * (j : ℝ) ^ (-s)))) :=
                mul_le_mul hm_le (mul_le_mul_of_nonneg_left hsum_ab hAc_nn)
                  (by apply mul_nonneg hAc_nn
                      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))) hβ0.le
            _ ≤ C_sep_const * β ^ (-s) * ((j : ℝ) ^ (1 - s) / D) *
                  (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)) := by
                have hβ_eq : β * β ^ (-2 * s) = β ^ (-s) / D := by
                  dsimp only [D]
                  calc β * β ^ (-2 * s) = β ^ (1 : ℝ) * β ^ (-2 * s) := by rw [Real.rpow_one]
                    _ = β ^ (1 + (-2 * s)) := (Real.rpow_add hβ0 1 (-2 * s)).symm
                    _ = β ^ (-s + -(s - 1)) := by congr 1; ring
                    _ = β ^ (-s) * β ^ (-(s - 1)) := Real.rpow_add hβ0 (-s) (-(s - 1))
                    _ = β ^ (-s) / β ^ (s - 1) := by rw [Real.rpow_neg hβ0.le (s - 1), div_eq_mul_inv]
                have hj_eq : (j : ℝ) * (j : ℝ) ^ (-s) = (j : ℝ) ^ (1 - s) := by
                  calc (j : ℝ) * (j : ℝ) ^ (-s) = (j : ℝ) ^ (1 : ℝ) * (j : ℝ) ^ (-s) := by rw [Real.rpow_one]
                    _ = (j : ℝ) ^ (1 + (-s)) := (Real.rpow_add hj0 1 (-s)).symm
                    _ = (j : ℝ) ^ (1 - s) := by rw [sub_eq_add_neg]
                have heq : β * (A_c * ((j : ℝ) * (2 * (2 : ℝ) ^ s * (1 + 1 / (s - 1)) * (j : ℝ) ^ (-s)))) =
                    (C_sep_const / 2) * β ^ (-s) * ((j : ℝ) ^ (1 - s) / D) *
                      (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)) := by
                  dsimp only [A_c, C_sep_const]
                  calc _ = ((2 * (M' : ℝ) + 6) ^ d * (1 + Real.sqrt (d : ℝ) * ((M' : ℝ) + 5)) ^ P * C_pm ^ 2 *
                            2 ^ (2 * s) * C_wtP * (2 * (2 : ℝ) ^ s * (1 + 1 / (s - 1)))) *
                            (β * β ^ (-2 * s)) * ((j : ℝ) * (j : ℝ) ^ (-s)) *
                            (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)) := by ring
                    _ = _ := by rw [hβ_eq, hj_eq]; ring
                rw [heq]
                have hnn : 0 ≤ C_sep_const * β ^ (-s) * ((j : ℝ) ^ (1 - s) / D) *
                    (1 + TothGreen.radius (y - x) / Real.sqrt ((j : ℝ) * β)) ^ (-(P : ℝ)) := by
                  have hryx_nn : 0 ≤ TothGreen.radius (y - x) := Real.sqrt_nonneg _
                  dsimp only [C_sep_const, C_wtP, C_pm, D]; positivity
                linarith
      -- Combine (a) + (b) + (c) for lap `j`:
      have hcov_m : badTerm (j - 1) ≤ (ν E_jmp).toReal + (ν E_seam).toReal + (ν E_sep).toReal := by
        have h1 := (measure_mono (μ := ν) hcov).trans
          ((measure_union_le (μ := ν) E_jmp (E_seam ∪ E_sep)).trans
            (sum_mono_pair le_rfl (measure_union_le (μ := ν) E_seam E_sep)))
        have hfin : ν E_jmp + (ν E_seam + ν E_sep) ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨MeasureTheory.measure_ne_top ν _,
            ENNReal.add_ne_top.mpr ⟨MeasureTheory.measure_ne_top ν _, MeasureTheory.measure_ne_top ν _⟩⟩
        have hto := ENNReal.toReal_mono hfin h1
        rw [ENNReal.toReal_add (MeasureTheory.measure_ne_top ν _)
              (ENNReal.add_ne_top.mpr ⟨MeasureTheory.measure_ne_top ν _, MeasureTheory.measure_ne_top ν _⟩),
            ENNReal.toReal_add (MeasureTheory.measure_ne_top ν _) (MeasureTheory.measure_ne_top ν _)] at hto
        dsimp only [badTerm]; linarith only [hto]
      linarith only [hcov_m, hbd_jmp, hbd_seam, hbd_sep]
    -- Sum `hterm_j` over `j ∈ Icc 1 (2 * n_lap)`:
    have hrew_sum : ∑ i ∈ Finset.range (2 * n_lap), badTerm i =
        ∑ j ∈ Finset.Icc 1 (2 * n_lap), badTerm (j - 1) := by
      refine Finset.sum_bij (fun i _ => i + 1) (fun i hi => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
        (fun _ _ _ _ h => by omega) (fun j hj => ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega), by have := (Finset.mem_Icc.mp hj).1; omega⟩)
        (fun i _ => by simp)
    rw [hrew_sum]
    have hsum_le : ∑ j ∈ Finset.Icc 1 (2 * n_lap), badTerm (j - 1) ≤
        ((2 * n_lap : ℕ) : ℝ) * Real.exp (-β ^ s) +
        (C_seam + C_sep_const) * β ^ (-s) * ∑ j ∈ Finset.Icc 1 (2 * n_lap),
          ((j : ℝ) ^ (1 - s) / D) * (1 + Real.sqrt ((J - 1) / (j : ℝ))) ^ (-(P : ℝ)) := by
      calc ∑ j ∈ Finset.Icc 1 (2 * n_lap), badTerm (j - 1)
          ≤ ∑ j ∈ Finset.Icc 1 (2 * n_lap), (Real.exp (-β ^ s) +
              (C_seam + C_sep_const) * β ^ (-s) * ((j : ℝ) ^ (1 - s) / D) *
                (1 + Real.sqrt ((J - 1) / (j : ℝ))) ^ (-(P : ℝ))) := by
            apply Finset.sum_le_sum; intro j hj
            rw [← hwt_r j (Finset.mem_Icc.mp hj).1]
            exact hterm_j j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
        _ = (∑ _j ∈ Finset.Icc 1 (2 * n_lap), Real.exp (-β ^ s)) +
            (C_seam + C_sep_const) * β ^ (-s) * ∑ j ∈ Finset.Icc 1 (2 * n_lap),
              ((j : ℝ) ^ (1 - s) / D) * (1 + Real.sqrt ((J - 1) / (j : ℝ))) ^ (-(P : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; apply Finset.sum_congr rfl; intro j _; ring
        _ = _ := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hexp_term : ((2 * n_lap : ℕ) : ℝ) * Real.exp (-β ^ s) ≤ C_exp * β ^ (-s) * D ^ (1 - s) := by
      have h1 := Real.pow_div_factorial_le_exp (β ^ s) (by positivity) M_exp
      have h2 : (β ^ s) ^ M_exp ≤ Real.exp (β ^ s) * (Nat.factorial M_exp : ℝ) :=
        (div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial M_exp : ℝ))).mp h1
      have h3 : Real.exp (-β ^ s) ≤ (Nat.factorial M_exp : ℝ) * (β ^ s) ^ (-(M_exp : ℝ)) := by
        rw [Real.exp_neg, Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
          inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        linarith
      have hpow_le : (β ^ s) ^ (-(M_exp : ℝ)) ≤ β ^ (-s) * D ^ (1 - s) / D := by
        dsimp only [D]
        rw [← Real.rpow_mul hβ0.le, ← Real.rpow_mul hβ0.le, div_eq_mul_inv, ← Real.rpow_neg hβ0.le,
          ← Real.rpow_add hβ0, ← Real.rpow_add hβ0]
        apply Real.rpow_le_rpow_of_exponent_le hβ_ge1
        have hM_eq : (M_exp : ℝ) = (d : ℝ) ^ 2 + 2 := by dsimp only [M_exp]; push_cast; ring
        rw [hM_eq]; dsimp only [s]; nlinarith
      calc ((2 * n_lap : ℕ) : ℝ) * Real.exp (-β ^ s)
          ≤ (2 * D) * ((Nat.factorial M_exp : ℝ) * (β ^ (-s) * D ^ (1 - s) / D)) :=
            mul_le_mul (by push_cast; linarith) (h3.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity)))
              (Real.exp_pos _).le (by positivity)
        _ = C_exp * β ^ (-s) * D ^ (1 - s) := by
            dsimp only [C_exp]; have : D ≠ 0 := hD0.ne'; field_simp
    have hsub_icc : Finset.Icc 1 (2 * n_lap) ⊆ Finset.Icc 1 (Nat.floor (2 * D)) :=
      Finset.Icc_subset_Icc_right h2n_le
    have hsum_mono := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun j : ℕ => ((j : ℝ) ^ (1 - s) / D) * (1 + Real.sqrt ((J - 1) / (j : ℝ))) ^ (-(P : ℝ)))
      hsub_icc (fun j _ _ => by positivity)
    exact hsum_le.trans (sum_mono_pair hexp_term (mul_le_mul_of_nonneg_left hsum_mono (by positivity)))
  -- Combine tail + near and apply `TothSpatialWeightAndCollisions`!
  have hcol_up := (hCol D J hJ1 hJD).1
  have hcomb : (∑ i ∈ Finset.range (2 * n_lap), badTerm i) + ∑' i : ℕ, badTerm (i + 2 * n_lap) ≤
      (C_tail_lap + C_exp + C_seam + C_sep_const) * β ^ (-s) *
        (D ^ (1 - s) + ∑ j ∈ Finset.Icc 1 (Nat.floor (2 * D)),
          ((j : ℝ) ^ (1 - s) / D) * (1 + Real.sqrt ((J - 1) / (j : ℝ))) ^ (-(P : ℝ))) := by
    let S_col : ℝ := ∑ j ∈ Finset.Icc 1 (Nat.floor (2 * D)),
      ((j : ℝ) ^ (1 - s) / D) * (1 + Real.sqrt ((J - 1) / (j : ℝ))) ^ (-(P : ℝ))
    have hnn1 : 0 ≤ D ^ (1 - s) := by positivity
    have hnn2 : 0 ≤ S_col := Finset.sum_nonneg (fun _ _ => by positivity)
    have hpos_coef : 0 ≤ β ^ (-s) := by positivity
    have h1 : 0 ≤ C_tail_lap := by dsimp only [C_tail_lap]; positivity
    have h2 : 0 ≤ C_exp := by dsimp only [C_exp]; positivity
    have h3 : 0 ≤ C_seam := by dsimp only [C_seam, C_wtP]; positivity
    have h4 : 0 ≤ C_sep_const := by dsimp only [C_sep_const, C_wtP, C_pm]; positivity
    calc (∑ i ∈ Finset.range (2 * n_lap), badTerm i) + ∑' i : ℕ, badTerm (i + 2 * n_lap)
        ≤ (C_exp * β ^ (-s) * D ^ (1 - s) + (C_seam + C_sep_const) * β ^ (-s) * S_col) +
            C_tail_lap * β ^ (-s) * D ^ (1 - s) := sum_mono_pair hnear_le htail_le
      _ = (C_tail_lap + C_exp) * β ^ (-s) * D ^ (1 - s) + (C_seam + C_sep_const) * β ^ (-s) * S_col := by ring
      _ ≤ (C_tail_lap + C_exp + C_seam + C_sep_const) * β ^ (-s) * D ^ (1 - s) +
          (C_tail_lap + C_exp + C_seam + C_sep_const) * β ^ (-s) * S_col :=
          sum_mono_pair (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hpos_coef) hnn1)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hpos_coef) hnn2)
      _ = _ := by ring
  have hcol_mul := mul_le_mul_of_nonneg_left hcol_up
    (by positivity : 0 ≤ (C_tail_lap + C_exp + C_seam + C_sep_const) * β ^ (-s))
  dsimp only [err, u] at hcol_mul ⊢
  have htot : (∑ i ∈ Finset.range (2 * n_lap), badTerm i) + ∑' i : ℕ, badTerm (i + 2 * n_lap) ≤
      C_tot_num * β ^ (-s) * J ^ (1 - s) * err := by
    dsimp only [C_tot_num]; linarith only [hcomb, hcol_mul]
  refine htot.trans ?_
  have herr_nn : 0 ≤ err := by
    have hu0 : 0 < u := by dsimp only [u, D]; positivity
    have hu1 : u ≤ 1 := (div_le_one hD0).mpr hJD
    dsimp only [err]; split_ifs
    · positivity
    · have : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
      have : 0 ≤ 1 - Real.log u := by linarith
      positivity
    · positivity
  calc C_tot_num * β ^ (-s) * J ^ (1 - s) * err
      = C_bad * (c_G * β ^ (-s) * J ^ (1 - s)) * err := by
          dsimp only [C_bad]; have : c_G ≠ 0 := hcG.ne'; field_simp
    _ ≤ C_bad * Gxy * err :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG_lo hCbad.le) herr_nn

end
end TothOCW
