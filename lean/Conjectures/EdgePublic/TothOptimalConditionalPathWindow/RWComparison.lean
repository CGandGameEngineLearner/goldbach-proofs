import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.LayeredNetwork
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ExposureKernel
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.DelayedTail

/-!
# Continuous-Time RW Return Probability and Discrete Torus RW Comparison

Proves:
1. Exact 1D product formula `(ν {ξ | rw 0 ξ t = 0}).toReal = (q1D t)^d` for the frozen
   continuous-time simple random walk `(Ξ, ν, N)`.
2. Exact `d`-fold product factorization `((rwPeriodMat hd hN β)^j) 0 0 = ((round1D β N)^(j*N) 0 0)^d`.
3. Elementary 1-round `L¹` coupling `‖round1D β N - W1D (β/N)‖_{1→1} ≤ 8*(β/N)^2` and Markov
   wrap-around bound `0 ≤ W1D t 0 0 - q1D t ≤ 2*t/L`, yielding `rwPeriodMat_sum_sub_rw_prob_le`.
-/

namespace TothOCW

open scoped Matrix
open Classical

noncomputable section

/-! ## Section 1: 1D Continuous-Time Return Probability `q1D` -/

/-- 1D continuous-time symmetric rate-1 RW return probability `e^{-2t} ∑_{k=0}^∞ t^{2k}/(k!)^2`. -/
def q1D (t : ℝ) : ℝ :=
  Real.exp (-2 * t) * ∑' k : ℕ, t ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2)

lemma summable_q1D_term (t : ℝ) :
    Summable (fun k : ℕ => t ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun k => div_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg t) k) (sq_nonneg _))
    (fun k => ?_) (Real.summable_pow_div_factorial (t ^ 2))
  have h1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hpow : t ^ (2 * k) = (t ^ 2) ^ k := by rw [pow_mul]
  rw [hpow, sq (Nat.factorial k : ℝ)]
  exact div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg t) k) (by positivity) (by nlinarith)

lemma q1D_nonneg (t : ℝ) : 0 ≤ q1D t :=
  mul_nonneg (Real.exp_pos _).le (tsum_nonneg (fun k => div_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg t) k) (sq_nonneg _)))

lemma q1D_le_one {t : ℝ} (ht : 0 ≤ t) : q1D t ≤ 1 := by
  unfold q1D
  rw [← tsum_mul_left]
  have hle : ∀ k : ℕ, Real.exp (-2 * t) * (t ^ (2 * k) / (Nat.factorial k : ℝ) ^ 2) ≤
      Real.exp (-t) * (t ^ k / (Nat.factorial k : ℝ)) := by
    intro k
    have hexp_ge : t ^ k / (Nat.factorial k : ℝ) ≤ Real.exp t :=
      Real.pow_div_factorial_le_exp t ht k
    have h1 : Real.exp (-t) * (t ^ k / (Nat.factorial k : ℝ)) ≤ 1 := by
      calc Real.exp (-t) * (t ^ k / (Nat.factorial k : ℝ))
          ≤ Real.exp (-t) * Real.exp t := mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hnn : 0 ≤ Real.exp (-t) * (t ^ k / (Nat.factorial k : ℝ)) := by positivity
    have hsq : Real.exp (-2 * t) * (t ^ (2 * k) / (Nat.factorial k : ℝ) ^ 2) =
        (Real.exp (-t) * (t ^ k / (Nat.factorial k : ℝ))) *
        (Real.exp (-t) * (t ^ k / (Nat.factorial k : ℝ))) := by
      rw [show -2 * t = -t + -t by ring, Real.exp_add, mul_comm 2 k, pow_mul, sq (t ^ k), sq (Nat.factorial k : ℝ)]
      ring
    rw [hsq]
    exact mul_le_of_le_one_right hnn h1
  have hsum_rhs : Summable (fun k : ℕ => Real.exp (-t) * (t ^ k / (Nat.factorial k : ℝ))) :=
    (Real.summable_pow_div_factorial t).mul_left _
  calc ∑' k : ℕ, Real.exp (-2 * t) * (t ^ (2 * k) / (Nat.factorial k : ℝ) ^ 2)
      ≤ ∑' k : ℕ, Real.exp (-t) * (t ^ k / (Nat.factorial k : ℝ)) :=
        ((summable_q1D_term t).mul_left _).tsum_le_tsum hle hsum_rhs
    _ = Real.exp (-t) * ∑' k : ℕ, t ^ k / (Nat.factorial k : ℝ) := tsum_mul_left
    _ = Real.exp (-t) * Real.exp t := by rw [Real.exp_eq_exp_ℝ]; simp [NormedSpace.exp_eq_tsum_div]
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma tsum_fin_prod {d : ℕ} {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hfs : Summable f) :
    Summable (fun k : Fin d → ℕ => ∏ i : Fin d, f (k i)) ∧
    (∑' k : Fin d → ℕ, ∏ i : Fin d, f (k i)) = (∑' n : ℕ, f n) ^ d := by
  induction d with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_fintype]; simp
  | succ d ih =>
    let e : ℕ × (Fin d → ℕ) ≃ (Fin (d + 1) → ℕ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun k => (k 0, fun j => k j.succ)
        left_inv := fun p => by
          rcases p with ⟨a, b⟩; apply Prod.ext
          · simp
          · funext j; simp
        right_inv := fun k => by
          funext i; refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp }
    let g : (Fin (d + 1) → ℕ) → ℝ := fun k => ∏ i : Fin (d + 1), f (k i)
    have hcomp : g ∘ e = fun p : ℕ × (Fin d → ℕ) => f p.1 * ∏ j : Fin d, f (p.2 j) := by
      funext p; dsimp only [Function.comp_def, g, e, Equiv.coe_fn_mk]
      rw [Fin.prod_univ_succ]; simp
    have hsum_prod : Summable (fun p : ℕ × (Fin d → ℕ) => f p.1 * ∏ j : Fin d, f (p.2 j)) :=
      (summable_prod_of_nonneg (f := fun p : ℕ × (Fin d → ℕ) => f p.1 * ∏ j : Fin d, f (p.2 j))
        (fun p => mul_nonneg (hf0 p.1) (Finset.prod_nonneg (fun j _ => hf0 (p.2 j))))).mpr
        ⟨fun a => ih.1.mul_left (f a), by simp_rw [tsum_mul_left]; exact hfs.mul_right _⟩
    have hsum_fin : Summable g := by
      have h1 : Summable ((g ∘ e) ∘ e.symm) := (hcomp.symm ▸ hsum_prod).comp_injective e.symm.injective
      exact h1.congr (fun k => by simp)
    refine ⟨hsum_fin, ?_⟩
    calc ∑' k : Fin (d + 1) → ℕ, g k
        = ∑' p : ℕ × (Fin d → ℕ), (g ∘ e) p := (Equiv.tsum_eq e g).symm
      _ = ∑' p : ℕ × (Fin d → ℕ), f p.1 * ∏ j : Fin d, f (p.2 j) := by rw [hcomp]
      _ = ∑' n : ℕ, ∑' k : Fin d → ℕ, f n * ∏ j : Fin d, f (k j) := hsum_prod.tsum_prod
      _ = (∑' n : ℕ, f n) * ∑' k : Fin d → ℕ, ∏ j : Fin d, f (k j) := by
          simp_rw [tsum_mul_left]; rw [tsum_mul_right]
      _ = (∑' n : ℕ, f n) ^ (d + 1) := by rw [ih.2, pow_succ']

/-- Exact product formula `(ν {ξ | rw 0 ξ t = 0}).toReal = (q1D t)^d` from the given laws. -/
theorem rw_return_prob_eq_q1D_pow {d : ℕ} {t : ℝ} (ht : 0 < t)
    (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
    (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hNm : ∀ i s, Measurable (Nproc i s))
    (hN0 : ∀ i ξ, Nproc i 0 ξ = 0)
    (hNlaw : ∀ (n : ℕ) (e : Fin n → (Fin d × Bool)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) :
    (ν {ξ | (fun i : Fin d => (0 : Fin d → ℤ) i + (Nproc (i, true) t ξ : ℤ) -
        (Nproc (i, false) t ξ : ℤ)) = 0}).toReal = (q1D t) ^ d := by
  let S : (Fin d → ℕ) → Set Ξ := fun k =>
    {ξ | ∀ i : Fin d, Nproc (i, true) t ξ = k i ∧ Nproc (i, false) t ξ = k i}
  have hS_meas : ∀ k : Fin d → ℕ, MeasurableSet (S k) := by
    intro k
    have heq : S k = ⋂ i : Fin d,
        ((Nproc (i, true) t ⁻¹' {k i}) ∩ (Nproc (i, false) t ⁻¹' {k i})) := by
      ext ξ; simp [S]
    rw [heq]
    exact MeasurableSet.iInter (fun i =>
      (hNm (i, true) t (MeasurableSet.singleton _)).inter (hNm (i, false) t (MeasurableSet.singleton _)))
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ξ h1 h2
    apply hne; funext i
    rw [← (h1 i).1, (h2 i).1]
  have hunion : {ξ | (fun i : Fin d => (0 : Fin d → ℤ) i + (Nproc (i, true) t ξ : ℤ) -
        (Nproc (i, false) t ξ : ℤ)) = 0} = ⋃ k : Fin d → ℕ, S k := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, funext_iff, Pi.zero_apply, zero_add, sub_eq_zero, S]
    constructor
    · intro h
      refine ⟨fun i => Nproc (i, true) t ξ, fun i => ⟨rfl, ?_⟩⟩
      exact_mod_cast (h i).symm
    · rintro ⟨k, hk⟩ i
      rw [(hk i).1, (hk i).2]
  -- Exact probability of each `S k`:
  let eDir : (Fin d × Bool) ≃ Fin (2 * d) :=
    { toFun := fun p => ⟨2 * p.1.val + if p.2 then 0 else 1, by
        cases p.2
        · simp; omega
        · simp⟩
      invFun := fun m => (⟨m.val / 2, by omega⟩, decide (m.val % 2 = 0))
      left_inv := fun p => by
        rcases p with ⟨i, b⟩
        cases b
        · ext; · dsimp; omega
          · dsimp; simp
        · ext; · dsimp; omega
          · dsimp; simp
      right_inv := fun m => by
        apply Fin.ext; dsimp only
        by_cases h : m.val % 2 = 0
        · simp [h]; omega
        · simp [h]; omega }
  have hS_prob : ∀ k : Fin d → ℕ,
      (ν (S k)).toReal = ∏ i : Fin d, (Real.exp (-2 * t) * (t ^ (2 * k i) / ((Nat.factorial (k i) : ℝ) ^ 2))) := by
    intro k
    have hset : S k = {ξ | ∀ m : Fin (2 * d), Nproc (eDir.symm m) t ξ - Nproc (eDir.symm m) 0 ξ = k (eDir.symm m).1} := by
      ext ξ; simp only [S, Set.mem_ofPred_eq, hN0, Nat.sub_zero]
      constructor
      · intro h m
        rcases hm : eDir.symm m with ⟨i, b⟩
        cases b
        · exact (h i).2
        · exact (h i).1
      · intro h i
        refine ⟨?_, ?_⟩
        · have h1 := h (eDir (i, true)); simpa using h1
        · have h2 := h (eDir (i, false)); simpa using h2
    rw [hset]
    have hlaw := hNlaw (2 * d) (fun m => eDir.symm m) (fun _ => 0) (fun _ => t) (fun m => k (eDir.symm m).1)
      (fun _ => ⟨le_rfl, ht⟩) (fun i j hne heq => False.elim (hne (eDir.symm.injective heq)))
    rw [hlaw, Equiv.prod_comp eDir.symm (fun p : Fin d × Bool =>
      Real.exp (-(t - 0)) * (t - 0) ^ k p.1 / (Nat.factorial (k p.1) : ℝ)),
      Fintype.prod_prod_type]
    apply Finset.prod_congr rfl; intro i _
    simp only [Fintype.prod_bool, sub_zero]
    rw [show -2 * t = -t + -t by ring, Real.exp_add, mul_comm 2 (k i), pow_mul, sq (t ^ k i), sq (Nat.factorial (k i) : ℝ)]
    ring
  rw [hunion, MeasureTheory.measure_iUnion hS_disj hS_meas]
  have hne_top : (∑' k : Fin d → ℕ, ν (S k)) ≠ ⊤ := by
    rw [← MeasureTheory.measure_iUnion hS_disj hS_meas]; exact MeasureTheory.measure_ne_top ν _
  rw [ENNReal.tsum_toReal_eq (fun k => MeasureTheory.measure_ne_top ν (S k))]
  simp_rw [hS_prob]
  let f : ℕ → ℝ := fun m => Real.exp (-2 * t) * (t ^ (2 * m) / ((Nat.factorial m : ℝ) ^ 2))
  have hf0 : ∀ m, 0 ≤ f m := fun m => by positivity
  have hfs : Summable f := (summable_q1D_term t).mul_left _
  rw [(tsum_fin_prod hf0 hfs).2]
  unfold q1D f
  rw [tsum_mul_left]

/-! ## Section 2: Exact `d`-Fold Product Factorization of `rwPeriodMat` -/

/-- 1D matching partner on `ZMod L` for parity `par ∈ {0, 1}`. -/
def mate1D {L : ℕ} [NeZero L] (par : ℕ) (x : ZMod L) : ZMod L :=
  if x.val % 2 = par then x + 1 else x - 1

lemma mate1D_invol {L : ℕ} [NeZero L] (hL : Even L) (par : ℕ) (hpar : par < 2) (x : ZMod L) :
    mate1D par (mate1D par x) = x := by
  unfold mate1D
  by_cases h : x.val % 2 = par
  · simp only [h, ite_true]
    have h1 := zmod_add_one_val_mod_two hL x
    have hne : (x + 1).val % 2 ≠ par := by omega
    simp [hne]
  · simp only [h, ite_false]
    have h1 := zmod_sub_one_val_mod_two hL x
    have hlt : x.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have heq : (x - 1).val % 2 = par := by omega
    simp [heq]

lemma mate1D_ne {L : ℕ} [NeZero L] (hL : Even L) (par : ℕ) (x : ZMod L) :
    mate1D par x ≠ x := by
  unfold mate1D
  have hLpos := NeZero.pos L
  have hL2 : 2 ≤ L := by obtain ⟨k, hk⟩ := hL; omega
  have h1ne : (1 : ZMod L) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this
    omega
  split_ifs
  · intro h; exact h1ne (add_left_cancel (a := x) (by simpa using h))
  · intro h; exact h1ne (sub_eq_zero.mp (by linear_combination -h))

/-- 1D single-layer matching RW transition matrix on `ZMod L`. -/
def m1D {L : ℕ} [NeZero L] (par : ℕ) (p : ℝ) : Matrix (ZMod L) (ZMod L) ℝ :=
  fun y x => if y = x then 1 - p else if y = mate1D par x then p else 0

/-- 1D two-layer full-round RW transition matrix `m1D 1 p * m1D 0 p` on `ZMod L`. -/
def round1D {L : ℕ} [NeZero L] (β : ℝ) (N : ℕ) : Matrix (ZMod L) (ZMod L) ℝ :=
  m1D 1 (pEdge β N) * m1D 0 (pEdge β N)

lemma m1D_col_sum {L : ℕ} [NeZero L] (hL : Even L) (par : ℕ) (p : ℝ) (x : ZMod L) :
    ∑ y : ZMod L, m1D par p y x = 1 := by
  unfold m1D
  have hne : x ≠ mate1D par x := (mate1D_ne hL par x).symm
  rw [← Finset.sum_subset (s₁ := {x, mate1D par x}) (Finset.subset_univ _), Finset.sum_pair hne]
  · simp [hne.symm]
  · intro y _ hy; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    simp [hy.1, hy.2]

lemma m1D_nonneg {L : ℕ} [NeZero L] (par : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y x : ZMod L) :
    0 ≤ m1D par p y x := by
  unfold m1D; split_ifs <;> linarith

lemma round1D_nonneg {L : ℕ} [NeZero L] {β : ℝ} {N : ℕ} (hβ : 0 < β) (hN : 0 < N) (y x : ZMod L) :
    0 ≤ round1D β N y x := by
  unfold round1D; rw [Matrix.mul_apply]
  exact Finset.sum_nonneg (fun z _ =>
    mul_nonneg (m1D_nonneg 1 (pEdge_pos hβ hN).le pEdge_lt_one.le y z)
      (m1D_nonneg 0 (pEdge_pos hβ hN).le pEdge_lt_one.le z x))

lemma round1D_col_sum {L : ℕ} [NeZero L] (hL : Even L) (β : ℝ) (N : ℕ) (x : ZMod L) :
    ∑ y : ZMod L, round1D β N y x = 1 := by
  unfold round1D; simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
  calc ∑ z : ZMod L, ∑ y : ZMod L, m1D 1 (pEdge β N) y z * m1D 0 (pEdge β N) z x
      = ∑ z : ZMod L, (∑ y : ZMod L, m1D 1 (pEdge β N) y z) * m1D 0 (pEdge β N) z x := by
        apply Finset.sum_congr rfl; intro z _; rw [Finset.sum_mul]
    _ = ∑ z : ZMod L, m1D 0 (pEdge β N) z x := by
        apply Finset.sum_congr rfl; intro z _; rw [m1D_col_sum hL, one_mul]
    _ = 1 := m1D_col_sum hL _ _ _

/-- Coordinate-product matrix on `Tor d L` built from `d` 1D matrices. -/
def prodMat {d L : ℕ} (A : Fin d → Matrix (ZMod L) (ZMod L) ℝ) :
    Matrix (Tor d L) (Tor d L) ℝ :=
  fun y x => ∏ i : Fin d, A i (y i) (x i)

private lemma rwLayerMat_mul_prodMat {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (β : ℝ) (s : Fin (numLayers d N)) (A : Fin d → Matrix (ZMod L) (ZMod L) ℝ) :
    let m := layerM hd s
    let i₀ := mdir m
    let par := mpar m
    rwLayerMat hd β s * prodMat A =
      prodMat (fun i => if i = i₀ then m1D par (pEdge β N) * A i else A i) := by
  intro m i₀ par
  ext y x
  rw [Matrix.mul_apply]
  set my := mate m y
  have hne : y ≠ my := (mate_ne hL m y).symm
  have hmy_eq : my = Function.update y i₀ (mate1D par (y i₀)) := by
    funext j
    unfold my mate isAnchor stepT prevT mate1D
    dsimp only [i₀, par]
    by_cases hj : j = mdir m
    · subst hj
      by_cases ha : (y (mdir m)).val % 2 = mpar m <;> simp [ha]
    · by_cases ha : (y (mdir m)).val % 2 = mpar m <;> simp [ha, hj]
  have hrw_pair : ∀ z : Tor d L, z ≠ y → z ≠ my → rwLayerMat hd β s y z = 0 := by
    intro z hzy hzmy
    unfold rwLayerMat
    have h1 : y ≠ z := hzy.symm
    have h2 : y ≠ mate m z := by
      intro heq; apply hzmy
      have := congrArg (mate m) heq; rw [mate_invol hL] at this; exact this.symm
    simp [h1, h2, m]
  have hsum2 : ∑ z : Tor d L, rwLayerMat hd β s y z * prodMat A z x =
      rwLayerMat hd β s y y * prodMat A y x + rwLayerMat hd β s y my * prodMat A my x := by
    rw [← Finset.sum_subset (s₁ := {y, my}) (Finset.subset_univ _), Finset.sum_pair hne]
    intro z _ hz; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    rw [hrw_pair z hz.1 hz.2, zero_mul]
  rw [hsum2]
  have h1 : rwLayerMat hd β s y y = 1 - pEdge β N := by unfold rwLayerMat; simp
  have h2 : rwLayerMat hd β s y my = pEdge β N := by
    unfold rwLayerMat; simp [hne, my, m, mate_invol hL]
  rw [h1, h2]
  have hprod_my : prodMat A my x =
      A i₀ (mate1D par (y i₀)) (x i₀) * ∏ i ∈ Finset.univ.erase i₀, A i (y i) (x i) := by
    unfold prodMat
    rw [← Finset.mul_prod_erase Finset.univ (fun i => A i (my i) (x i)) (Finset.mem_univ i₀)]
    rw [hmy_eq, Function.update_self]
    congr 1; apply Finset.prod_congr rfl; intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have hprod_y : prodMat A y x =
      A i₀ (y i₀) (x i₀) * ∏ i ∈ Finset.univ.erase i₀, A i (y i) (x i) := by
    unfold prodMat
    rw [← Finset.mul_prod_erase Finset.univ (fun i => A i (y i) (x i)) (Finset.mem_univ i₀)]
  rw [hprod_y, hprod_my]
  have hm1D_mul : (m1D (L := L) par (pEdge β N) * A i₀) (y i₀) (x i₀) =
      (1 - pEdge β N) * A i₀ (y i₀) (x i₀) + pEdge β N * A i₀ (mate1D par (y i₀)) (x i₀) := by
    rw [Matrix.mul_apply]
    have hne1 : y i₀ ≠ mate1D par (y i₀) := (mate1D_ne hL par (y i₀)).symm
    have hpar_lt : par < 2 := Nat.mod_lt _ (by norm_num)
    rw [← Finset.sum_subset (s₁ := {y i₀, mate1D par (y i₀)}) (Finset.subset_univ _), Finset.sum_pair hne1]
    · unfold m1D
      simp [hne1, mate1D_invol hL par hpar_lt]
    · intro z _ hz; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      unfold m1D
      have hne_z : y i₀ ≠ z := Ne.symm hz.1
      have hne_m : y i₀ ≠ mate1D par z := by
        intro heq; apply hz.2
        have := congrArg (mate1D par) heq; rw [mate1D_invol hL par hpar_lt] at this; exact this.symm
      simp [hne_z, hne_m]
  unfold prodMat
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i => (if i = i₀ then m1D par (pEdge β N) * A i else A i) (y i) (x i)) (Finset.mem_univ i₀)]
  simp only [ite_true]
  have hrest : ∏ i ∈ Finset.univ.erase i₀, (if i = i₀ then m1D par (pEdge β N) * A i else A i) (y i) (x i) =
      ∏ i ∈ Finset.univ.erase i₀, A i (y i) (x i) := by
    apply Finset.prod_congr rfl; intro i hi; simp [(Finset.mem_erase.mp hi).1]
  rw [hrest, hm1D_mul]; ring

private lemma prodMat_one {d L : ℕ} :
    prodMat (fun _ : Fin d => (1 : Matrix (ZMod L) (ZMod L) ℝ)) = 1 := by
  ext y x; unfold prodMat; simp only [Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · simp only [h, ite_false]
    have hex : ∃ i : Fin d, y i ≠ x i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Exact `d`-fold product factorization of `rwPeriodMat ^ j` on the entire torus. -/
theorem rwPeriodMat_pow_eq_prodMat {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) (β : ℝ) (j : ℕ) :
    (rwPeriodMat (L := L) (N := N) hd hN β) ^ j =
      prodMat (fun _ : Fin d => (round1D (L := L) β N) ^ (j * N)) := by
  rw [rwPeriodMat_pow_eq_rwSegMat hL]
  -- Prove for all `R : ℕ`, `rwSegMat hd β ⟨0, _⟩ (2 * d * R) = prodMat (fun _ => round1D β N ^ R)`!
  have hR_eq : ∀ R : ℕ, rwSegMat (L := L) hd β ⟨0, numLayers_pos hd hN⟩ (2 * d * R) =
      prodMat (fun _ : Fin d => (round1D (L := L) β N) ^ R) := by
    intro R
    induction R with
    | zero =>
      simp only [Nat.mul_zero, rwSegMat, pow_zero]
      exact prodMat_one.symm
    | succ R ih =>
      -- Step across the `2 * d` layers of round `R`:
      have hcyc_R : cycLayer (⟨0, numLayers_pos hd hN⟩ : Fin (numLayers d N)) (2 * d * R) =
          ⟨(2 * d * R) % numLayers d N, Nat.mod_lt _ (numLayers_pos hd hN)⟩ := by
        apply Fin.ext; simp [cycLayer]
      have h1round : ∀ (m : ℕ) (hm : m ≤ 2 * d),
          rwSegMat (L := L) hd β ⟨0, numLayers_pos hd hN⟩ (2 * d * R + m) =
          prodMat (fun i : Fin d =>
            (if 2 * i.val + 1 < m then round1D (L := L) β N
             else if 2 * i.val < m then m1D 0 (pEdge β N)
             else 1) * (round1D (L := L) β N) ^ R) := by
        intro m
        induction m with
        | zero =>
          intro _; simp [ih]
        | succ m ihm =>
          intro hm
          change rwLayerMat hd β (cycLayer ⟨0, numLayers_pos hd hN⟩ (2 * d * R + m)) *
              rwSegMat (L := L) hd β ⟨0, numLayers_pos hd hN⟩ (2 * d * R + m) = _
          rw [ihm (by omega), rwLayerMat_mul_prodMat hL hd β]
          have hmod_m : (cycLayer (⟨0, numLayers_pos hd hN⟩ : Fin (numLayers d N)) (2 * d * R + m)).val % (2 * d) = m := by
            simp only [cycLayer, zero_add]
            have hdvd : (2 * d) ∣ numLayers d N := ⟨N, by unfold numLayers; rfl⟩
            rw [Nat.mod_mod_of_dvd _ hdvd, show 2 * d * R + m = m + (2 * d) * R by ring,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          have hmdir : mdir (layerM hd (cycLayer (⟨0, numLayers_pos hd hN⟩ : Fin (numLayers d N)) (2 * d * R + m))) =
              ⟨m / 2, by omega⟩ := by apply Fin.ext; simp [layerM, mdir, hmod_m]
          have hmpar : mpar (layerM hd (cycLayer (⟨0, numLayers_pos hd hN⟩ : Fin (numLayers d N)) (2 * d * R + m))) =
              m % 2 := by simp [layerM, mpar, hmod_m]
          congr 1; funext i
          rw [hmdir, hmpar]
          by_cases hi : i = ⟨m / 2, by omega⟩
          · subst hi
            simp only [ite_true]
            by_cases hpar : m % 2 = 0
            · have h1 : ¬ 2 * (m / 2) + 1 < m := by omega
              have h2 : ¬ 2 * (m / 2) < m := by omega
              have h3 : ¬ 2 * (m / 2) + 1 < m + 1 := by omega
              have h4 : 2 * (m / 2) < m + 1 := by omega
              simp [hpar, h1, h2, h3, h4]
            · have hpar1 : m % 2 = 1 := by omega
              have h1 : ¬ 2 * (m / 2) + 1 < m := by omega
              have h2 : 2 * (m / 2) < m := by omega
              have h3 : 2 * (m / 2) + 1 < m + 1 := by omega
              simp [hpar1, h1, h2, h3, round1D, Matrix.mul_assoc]
          · have hval_ne : i.val ≠ m / 2 := fun h => hi (Fin.ext h)
            simp only [hi, ite_false]
            have hiff1 : (2 * i.val + 1 < m) ↔ (2 * i.val + 1 < m + 1) := by omega
            have hiff2 : (2 * i.val < m) ↔ (2 * i.val < m + 1) := by omega
            simp only [hiff1, hiff2]
      have hfin := h1round (2 * d) le_rfl
      rw [show 2 * d * R + 2 * d = 2 * d * (R + 1) by ring] at hfin
      rw [hfin]; congr 1; funext i
      have hlt : 2 * i.val + 1 < 2 * d := by omega
      simp [hlt, pow_succ']
  exact hR_eq (j * N)

/-- Exact `d`-fold product factorization of `rwPeriodMat ^ j` at `(0, 0)`. -/
theorem rwPeriodMat_pow_diag_eq_round1D_pow {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) (β : ℝ) (j : ℕ) :
    ((rwPeriodMat (L := L) (N := N) hd hN β) ^ j) 0 0 =
      (((round1D (L := L) β N) ^ (j * N)) 0 0) ^ d := by
  rw [rwPeriodMat_pow_eq_prodMat hL hd hN β j]
  unfold prodMat
  simp

/-! ## Section 3: 1D Poisson-Difference Kernel `W1D`, `L¹` Bound, and Wrap-Around Bound -/

/-- Joint Poisson weight `e^{-2t} (t^a / a!) (t^b / b!)` on `ℕ × ℕ`. -/
def poisW (t : ℝ) (ab : ℕ × ℕ) : ℝ :=
  Real.exp (-2 * t) * (t ^ ab.1 / (Nat.factorial ab.1 : ℝ)) * (t ^ ab.2 / (Nat.factorial ab.2 : ℝ))

lemma poisW_nonneg {t : ℝ} (ht : 0 ≤ t) (ab : ℕ × ℕ) : 0 ≤ poisW t ab := by
  unfold poisW; positivity

lemma summable_poisW {t : ℝ} (ht : 0 ≤ t) : Summable (poisW t) := by
  have h1 : Summable (fun a : ℕ => Real.exp (-t) * (t ^ a / (Nat.factorial a : ℝ))) :=
    (Real.summable_pow_div_factorial t).mul_left _
  have hprod := h1.mul_of_nonneg h1 (fun _ => by positivity) (fun _ => by positivity)
  refine hprod.congr (fun ab => ?_)
  unfold poisW
  rw [show -2 * t = -t + -t by ring, Real.exp_add]; ring

lemma tsum_poisW {t : ℝ} (ht : 0 ≤ t) : (∑' ab : ℕ × ℕ, poisW t ab) = 1 := by
  have h1 : Summable (fun a : ℕ => Real.exp (-t) * (t ^ a / (Nat.factorial a : ℝ))) :=
    (Real.summable_pow_div_factorial t).mul_left _
  have hprod := h1.mul_of_nonneg h1 (fun _ => by positivity) (fun _ => by positivity)
  have hcongr : (∑' ab : ℕ × ℕ, poisW t ab) =
      ∑' ab : ℕ × ℕ, (Real.exp (-t) * (t ^ ab.1 / (Nat.factorial ab.1 : ℝ))) *
        (Real.exp (-t) * (t ^ ab.2 / (Nat.factorial ab.2 : ℝ))) := by
    apply tsum_congr; intro ab; unfold poisW
    rw [show -2 * t = -t + -t by ring, Real.exp_add]; ring
  rw [hcongr, ← h1.tsum_mul_tsum h1 hprod, tsum_mul_left]
  have hexp : ∑' a : ℕ, t ^ a / (Nat.factorial a : ℝ) = Real.exp t := by
    rw [Real.exp_eq_exp_ℝ]; simp [NormedSpace.exp_eq_tsum_div]
  rw [hexp, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- 1D continuous-time Poisson-difference RW transition matrix on `ZMod L`. -/
def W1D {L : ℕ} (t : ℝ) : Matrix (ZMod L) (ZMod L) ℝ :=
  fun y x => ∑' ab : ℕ × ℕ, if x + (ab.1 : ZMod L) - (ab.2 : ZMod L) = y then poisW t ab else 0

lemma W1D_nonneg {L : ℕ} {t : ℝ} (ht : 0 ≤ t) (y x : ZMod L) : 0 ≤ W1D (L := L) t y x :=
  tsum_nonneg (fun ab => by split_ifs <;> [exact poisW_nonneg ht ab; exact le_rfl])

lemma W1D_col_sum {L : ℕ} [NeZero L] {t : ℝ} (ht : 0 ≤ t) (x : ZMod L) :
    ∑ y : ZMod L, W1D (L := L) t y x = 1 := by
  unfold W1D
  have hsum : ∀ y : ZMod L, Summable (fun ab : ℕ × ℕ =>
      if x + (ab.1 : ZMod L) - (ab.2 : ZMod L) = y then poisW t ab else 0) := fun y =>
    (summable_poisW ht).of_nonneg_of_le (fun ab => by split_ifs <;> [exact poisW_nonneg ht ab; exact le_rfl])
      (fun ab => by split_ifs <;> [exact le_rfl; exact poisW_nonneg ht ab])
  rw [← Summable.tsum_finsetSum (fun y _ => hsum y)]
  have hpt : ∀ ab : ℕ × ℕ, (∑ y : ZMod L, if x + (ab.1 : ZMod L) - (ab.2 : ZMod L) = y then poisW t ab else 0) =
      poisW t ab := fun ab => by simp
  simp_rw [hpt]
  exact tsum_poisW ht

/-- Semigroup property `W1D s * W1D t = W1D (s + t)`. -/
lemma W1D_mul {L : ℕ} [NeZero L] {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    W1D (L := L) s * W1D (L := L) t = W1D (L := L) (s + t) := by
  ext y x
  rw [Matrix.mul_apply]
  -- Expand as a double `tsum` over `(ab₁, ab₂) : (ℕ × ℕ) × (ℕ × ℕ)`!
  have hsum_s : ∀ z : ZMod L, Summable (fun ab : ℕ × ℕ =>
      if z + (ab.1 : ZMod L) - (ab.2 : ZMod L) = y then poisW s ab else 0) := fun z =>
    (summable_poisW hs).of_nonneg_of_le (fun ab => by split_ifs <;> [exact poisW_nonneg hs ab; exact le_rfl])
      (fun ab => by split_ifs <;> [exact le_rfl; exact poisW_nonneg hs ab])
  have hsum_t : ∀ z : ZMod L, Summable (fun ab : ℕ × ℕ =>
      if x + (ab.1 : ZMod L) - (ab.2 : ZMod L) = z then poisW t ab else 0) := fun z =>
    (summable_poisW ht).of_nonneg_of_le (fun ab => by split_ifs <;> [exact poisW_nonneg ht ab; exact le_rfl])
      (fun ab => by split_ifs <;> [exact le_rfl; exact poisW_nonneg ht ab])
  have hsum_pair : Summable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => poisW s p.1 * poisW t p.2) :=
    (summable_poisW hs).mul_of_nonneg (summable_poisW ht) (poisW_nonneg hs) (poisW_nonneg ht)
  have hsum_z : ∀ z : ZMod L, Summable (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      (if z + (p.1.1 : ZMod L) - (p.1.2 : ZMod L) = y then poisW s p.1 else 0) *
      (if x + (p.2.1 : ZMod L) - (p.2.2 : ZMod L) = z then poisW t p.2 else 0)) := fun z =>
    hsum_pair.of_nonneg_of_le
      (fun p => mul_nonneg (by split_ifs <;> [exact poisW_nonneg hs p.1; exact le_rfl])
        (by split_ifs <;> [exact poisW_nonneg ht p.2; exact le_rfl]))
      (fun p => mul_le_mul (by split_ifs <;> [exact le_rfl; exact poisW_nonneg hs p.1])
        (by split_ifs <;> [exact le_rfl; exact poisW_nonneg ht p.2])
        (by split_ifs <;> [exact poisW_nonneg ht p.2; exact le_rfl]) (poisW_nonneg hs p.1))
  have hmul_z : ∀ z : ZMod L, W1D (L := L) s y z * W1D (L := L) t z x =
      ∑' p : (ℕ × ℕ) × (ℕ × ℕ),
        (if z + (p.1.1 : ZMod L) - (p.1.2 : ZMod L) = y then poisW s p.1 else 0) *
        (if x + (p.2.1 : ZMod L) - (p.2.2 : ZMod L) = z then poisW t p.2 else 0) := fun z =>
    (hsum_s z).tsum_mul_tsum (hsum_t z) (hsum_z z)
  simp_rw [hmul_z]
  rw [← Summable.tsum_finsetSum (fun z _ => hsum_z z)]
  have hcollapse : ∀ p : (ℕ × ℕ) × (ℕ × ℕ),
      (∑ z : ZMod L,
        (if z + (p.1.1 : ZMod L) - (p.1.2 : ZMod L) = y then poisW s p.1 else 0) *
        (if x + (p.2.1 : ZMod L) - (p.2.2 : ZMod L) = z then poisW t p.2 else 0)) =
      if x + ((p.1.1 + p.2.1 : ℕ) : ZMod L) - ((p.1.2 + p.2.2 : ℕ) : ZMod L) = y then
        poisW s p.1 * poisW t p.2 else 0 := by
    intro p
    rw [Finset.sum_eq_single (x + (p.2.1 : ZMod L) - (p.2.2 : ZMod L))]
    · simp only [ite_true]
      have heq : (x + (p.2.1 : ZMod L) - (p.2.2 : ZMod L) + (p.1.1 : ZMod L) - (p.1.2 : ZMod L) = y) ↔
          (x + ((p.1.1 + p.2.1 : ℕ) : ZMod L) - ((p.1.2 + p.2.2 : ℕ) : ZMod L) = y) := by
        push_cast; constructor <;> (intro h; rw [← h]; ring)
      by_cases h1 : x + (p.2.1 : ZMod L) - (p.2.2 : ZMod L) + (p.1.1 : ZMod L) - (p.1.2 : ZMod L) = y
      · simp only [h1, heq.mp h1, ite_true]
      · have h2 : ¬ (x + ((p.1.1 + p.2.1 : ℕ) : ZMod L) - ((p.1.2 + p.2.2 : ℕ) : ZMod L) = y) := mt heq.mpr h1
        simp only [h1, h2, ite_false, zero_mul]
    · intro z _ hz; simp [Ne.symm hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcollapse]
  -- Group fibers by `(a, b) = (p.1.1 + p.2.1, p.1.2 + p.2.2)` using `HasSum.tsum_fiberwise`!
  let φ : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ := fun p => (p.1.1 + p.2.1, p.1.2 + p.2.2)
  have hsum_coll : Summable (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      if x + ((φ p).1 : ZMod L) - ((φ p).2 : ZMod L) = y then poisW s p.1 * poisW t p.2 else 0) :=
    hsum_pair.of_nonneg_of_le
      (fun p => by split_ifs <;> [exact mul_nonneg (poisW_nonneg hs p.1) (poisW_nonneg ht p.2); exact le_rfl])
      (fun p => by split_ifs <;> [exact le_rfl; exact mul_nonneg (poisW_nonneg hs p.1) (poisW_nonneg ht p.2)])
  rw [← (hsum_coll.hasSum.tsum_fiberwise φ).tsum_eq]
  unfold W1D
  apply tsum_congr; intro ab
  by_cases h : x + (ab.1 : ZMod L) - (ab.2 : ZMod L) = y
  · simp only [h, ite_true]
    -- Fiber `φ⁻¹' {ab}` bijects with `Fin (ab.1 + 1) × Fin (ab.2 + 1)`!
    let eFib : Fin (ab.1 + 1) × Fin (ab.2 + 1) ≃ (φ ⁻¹' {ab}) :=
      { toFun := fun q => ⟨((q.1.val, q.2.val), (ab.1 - q.1.val, ab.2 - q.2.val)), by
          simp only [Set.mem_preimage, Set.mem_singleton_iff, φ]
          exact Prod.ext (by omega) (by omega)⟩
        invFun := fun p => (⟨p.1.1.1, by have := congrArg Prod.fst p.2; dsimp [φ] at this; omega⟩,
          ⟨p.1.1.2, by have := congrArg Prod.snd p.2; dsimp [φ] at this; omega⟩)
        left_inv := fun q => by ext <;> rfl
        right_inv := fun p => by
          apply Subtype.ext; have h1 := congrArg Prod.fst p.2; have h2 := congrArg Prod.snd p.2
          dsimp [φ] at h1 h2
          rcases p with ⟨⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩, _⟩
          dsimp at h1 h2 ⊢
          ext <;> dsimp <;> omega }
    rw [← Equiv.tsum_eq eFib, tsum_fintype, Fintype.sum_prod_type]
    have hsimp : ∀ (i : Fin (ab.1 + 1)) (j : Fin (ab.2 + 1)),
        (if x + ((φ (eFib (i, j)).1).1 : ZMod L) - ((φ (eFib (i, j)).1).2 : ZMod L) = y then
          poisW s (eFib (i, j)).1.1 * poisW t (eFib (i, j)).1.2 else 0) =
        Real.exp (-2 * (s + t)) *
          ((s ^ i.val / (Nat.factorial i.val : ℝ)) * (t ^ (ab.1 - i.val) / (Nat.factorial (ab.1 - i.val) : ℝ))) *
          ((s ^ j.val / (Nat.factorial j.val : ℝ)) * (t ^ (ab.2 - j.val) / (Nat.factorial (ab.2 - j.val) : ℝ))) := by
      intro i j
      have hφ : φ (eFib (i, j)).1 = ab := (eFib (i, j)).2
      rw [hφ]; simp only [h, ite_true, eFib, Equiv.coe_fn_mk, poisW]
      rw [show -2 * (s + t) = -2 * s + -2 * t by ring, Real.exp_add]; ring
    simp_rw [hsimp]
    have hbinom : ∀ (n : ℕ), ∑ i : Fin (n + 1),
        (s ^ i.val / (Nat.factorial i.val : ℝ)) * (t ^ (n - i.val) / (Nat.factorial (n - i.val) : ℝ)) =
        (s + t) ^ n / (Nat.factorial n : ℝ) := by
      intro n
      rw [add_pow, Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro i _
      have hch : (Nat.choose n i.val : ℝ) * (Nat.factorial i.val : ℝ) * (Nat.factorial (n - i.val) : ℝ) =
          (Nat.factorial n : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : i.val ≤ n)
      have hf1 : (Nat.factorial i.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : (Nat.factorial (n - i.val) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf3 : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp; rw [← hch]; ring
    calc ∑ i : Fin (ab.1 + 1), ∑ j : Fin (ab.2 + 1),
          Real.exp (-2 * (s + t)) *
            ((s ^ i.val / (Nat.factorial i.val : ℝ)) * (t ^ (ab.1 - i.val) / (Nat.factorial (ab.1 - i.val) : ℝ))) *
            ((s ^ j.val / (Nat.factorial j.val : ℝ)) * (t ^ (ab.2 - j.val) / (Nat.factorial (ab.2 - j.val) : ℝ)))
        = Real.exp (-2 * (s + t)) *
            (∑ i : Fin (ab.1 + 1), (s ^ i.val / (Nat.factorial i.val : ℝ)) * (t ^ (ab.1 - i.val) / (Nat.factorial (ab.1 - i.val) : ℝ))) *
            (∑ j : Fin (ab.2 + 1), (s ^ j.val / (Nat.factorial j.val : ℝ)) * (t ^ (ab.2 - j.val) / (Nat.factorial (ab.2 - j.val) : ℝ))) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = poisW (s + t) ab := by rw [hbinom ab.1, hbinom ab.2]; rfl
  · simp only [h, ite_false]
    have hzero : ∀ p : (φ ⁻¹' {ab}),
        (if x + ((φ p.1).1 : ZMod L) - ((φ p.1).2 : ZMod L) = y then poisW s p.1.1 * poisW t p.1.2 else 0) = 0 := by
      intro p; have hφ : φ p.1 = ab := p.2; rw [hφ]; simp [h]
    simp_rw [hzero]; exact tsum_zero

lemma W1D_pow {L : ℕ} [NeZero L] {h : ℝ} (hh : 0 ≤ h) (R : ℕ) :
    (W1D (L := L) h) ^ R = W1D (L := L) ((R : ℝ) * h) := by
  induction R with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    ext y x; unfold W1D; simp only [Matrix.one_apply]
    rw [tsum_eq_single ((0, 0) : ℕ × ℕ)]
    · by_cases hxy : y = x <;> simp [hxy, poisW, eq_comm]
    · intro ab hab
      have h0 : poisW 0 ab = 0 := by
        unfold poisW
        rcases ab with ⟨a, b⟩
        have : a ≠ 0 ∨ b ≠ 0 := by
          by_contra h; push Not at h; exact hab (Prod.ext h.1 h.2)
        rcases this with ha | hb
        · simp [zero_pow ha]
        · simp [zero_pow hb]
      simp [h0]
  | succ R ih =>
    rw [pow_succ', ih, W1D_mul hh (by positivity)]
    congr 1; push_cast; ring

/-- Elementary 1-round `L¹` bound `∑ y, |round1D β N y x - W1D (β/N) y x| ≤ 8 * (β/N)^2`. -/
lemma round1D_sub_W1D_l1_le {L N : ℕ} [NeZero L] (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (x : ZMod L) :
    ∑ y : ZMod L, |round1D (L := L) β N y x - W1D (L := L) (β / (N : ℝ)) y x| ≤
      8 * (β / (N : ℝ)) ^ 2 := by
  set h : ℝ := β / (N : ℝ)
  have hh_pos : 0 < h := div_pos hβ (Nat.cast_pos.mpr hN)
  have h1p : 1 - pEdge β N = Real.exp (-h) := by unfold pEdge h; rw [neg_div]; ring
  have h1p_sq : (1 - pEdge β N) ^ 2 = Real.exp (-2 * h) := by
    rw [h1p, sq, ← Real.exp_add]; congr 1; ring
  have hp_lb : h * Real.exp (-2 * h) ≤ pEdge β N * (1 - pEdge β N) := by
    rw [h1p]
    have h1 : h ≤ Real.exp h - 1 := by have := Real.add_one_le_exp h; linarith
    have h2 : h * Real.exp (-h) ≤ 1 - Real.exp (-h) := by
      have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-h)).le
      have heq : (Real.exp h - 1) * Real.exp (-h) = 1 - Real.exp (-h) := by
        rw [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-h)).le
    have h4 : h * Real.exp (-h) * Real.exp (-h) = h * Real.exp (-2 * h) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have h5 : pEdge β N = 1 - Real.exp (-h) := by unfold pEdge h; rw [neg_div]
    rw [h5]; linarith
  -- Distinctness of `x`, `x + 1`, `x - 1` on `ZMod L` (`L ≥ 4`):
  have h01 : x ≠ x + 1 := by
    intro heq
    have h10 : (1 : ZMod L) = 0 := add_left_cancel (a := x) (by simpa using heq.symm)
    have := congrArg ZMod.val h10; rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this; omega
  have h0m1 : x ≠ x - 1 := by
    intro heq
    have h10 : (1 : ZMod L) = 0 := sub_eq_zero.mp (by linear_combination -heq.symm)
    have := congrArg ZMod.val h10; rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this; omega
  have h1m1 : x + 1 ≠ x - 1 := by
    intro heq
    have h20 : (2 : ZMod L) = 0 := by linear_combination heq
    have := congrArg ZMod.val h20
    have h2val : (2 : ZMod L).val = 2 := by
      change ((2 : ℕ) : ZMod L).val = 2; exact ZMod.val_natCast_of_lt (by omega)
    rw [h2val, ZMod.val_zero] at this; omega
  -- Common sub-probability minorant `ν₀`:
  let ν₀ : ZMod L → ℝ := fun y =>
    Real.exp (-2 * h) * ((if y = x then (1 : ℝ) else 0) + (if y = x + 1 then h else 0) + (if y = x - 1 then h else 0))
  have hν_le_W : ∀ y : ZMod L, ν₀ y ≤ W1D (L := L) h y x := by
    intro y
    unfold W1D
    have hsum : Summable (fun ab : ℕ × ℕ => if x + (ab.1 : ZMod L) - (ab.2 : ZMod L) = y then poisW h ab else 0) :=
      (summable_poisW hh_pos.le).of_nonneg_of_le
        (fun ab => by split_ifs <;> [exact poisW_nonneg hh_pos.le ab; exact le_rfl])
        (fun ab => by split_ifs <;> [exact le_rfl; exact poisW_nonneg hh_pos.le ab])
    let S3 : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (0, 1)}
    have hle := hsum.sum_le_tsum S3 (fun ab _ => by split_ifs <;> [exact poisW_nonneg hh_pos.le ab; exact le_rfl])
    refine le_trans ?_ hle
    have hS3 : ∑ ab ∈ S3, (if x + (ab.1 : ZMod L) - (ab.2 : ZMod L) = y then poisW h ab else 0) = ν₀ y := by
      have hd1 : ((0, 0) : ℕ × ℕ) ∉ ({(1, 0), (0, 1)} : Finset (ℕ × ℕ)) := by decide
      have hd2 : ((1, 0) : ℕ × ℕ) ≠ (0, 1) := by decide
      rw [show S3 = insert (0, 0) {(1, 0), (0, 1)} from rfl, Finset.sum_insert hd1, Finset.sum_pair hd2]
      unfold ν₀ poisW
      have hc0 : (x + (0 : ZMod L) - (0 : ZMod L) = y) ↔ y = x := by simp [eq_comm]
      have hc1 : (x + (1 : ZMod L) - (0 : ZMod L) = y) ↔ y = x + 1 := by simp [eq_comm]
      have hc2 : (x + (0 : ZMod L) - (1 : ZMod L) = y) ↔ y = x - 1 := by simp [eq_comm]
      simp only [Nat.cast_zero, Nat.cast_one, hc0, hc1, hc2, pow_zero, pow_one, Nat.factorial_zero,
        Nat.factorial_one, div_one, mul_one]
      split_ifs <;> ring
    rw [hS3]
  have hν_le_r : ∀ y : ZMod L, ν₀ y ≤ round1D (L := L) β N y x := by
    have hr_ge : ∀ y z : ZMod L, m1D 1 (pEdge β N) y z * m1D 0 (pEdge β N) z x ≤ round1D (L := L) β N y x := fun y z =>
      Finset.single_le_sum (fun w _ =>
        mul_nonneg (m1D_nonneg 1 (pEdge_pos hβ hN).le pEdge_lt_one.le y w)
          (m1D_nonneg 0 (pEdge_pos hβ hN).le pEdge_lt_one.le w x)) (Finset.mem_univ z)
    have hpar_cases : (mate1D 0 x = x + 1 ∧ mate1D 1 x = x - 1) ∨ (mate1D 0 x = x - 1 ∧ mate1D 1 x = x + 1) := by
      unfold mate1D
      have hlt : x.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
      by_cases h0 : x.val % 2 = 0
      · left; simp [h0]
      · right; have h1 : x.val % 2 = 1 := by omega
        simp [h1]
    intro y
    by_cases hy0 : y = x
    · rw [hy0]
      have hνx : ν₀ x = Real.exp (-2 * h) := by simp [ν₀, h01, h0m1]
      rw [hνx, ← h1p_sq, sq]
      have hterm : (1 - pEdge β N) * (1 - pEdge β N) ≤ m1D 1 (pEdge β N) x x * m1D 0 (pEdge β N) x x := by
        unfold m1D; simp
      exact hterm.trans (hr_ge x x)
    · by_cases hy1 : y = x + 1
      · rw [hy1]
        have hν1 : ν₀ (x + 1) = h * Real.exp (-2 * h) := by simp [ν₀, h01.symm, h1m1]; ring
        rw [hν1]
        rcases hpar_cases with ⟨hm0, _⟩ | ⟨_, hm1⟩
        · refine hp_lb.trans (le_trans ?_ (hr_ge (x + 1) (x + 1)))
          unfold m1D; simp [hm0, h01.symm]; ring_nf; exact le_rfl
        · refine hp_lb.trans (le_trans ?_ (hr_ge (x + 1) x))
          unfold m1D; simp [hm1, h01.symm]
      · by_cases hy2 : y = x - 1
        · rw [hy2]
          have hν2 : ν₀ (x - 1) = h * Real.exp (-2 * h) := by simp [ν₀, h0m1.symm, h1m1.symm]; ring
          rw [hν2]
          rcases hpar_cases with ⟨_, hm1⟩ | ⟨hm0, _⟩
          · refine hp_lb.trans (le_trans ?_ (hr_ge (x - 1) x))
            unfold m1D; simp [hm1, h0m1.symm]
          · refine hp_lb.trans (le_trans ?_ (hr_ge (x - 1) (x - 1)))
            unfold m1D; simp [hm0, h0m1.symm]; ring_nf; exact le_rfl
        · have hν0 : ν₀ y = 0 := by simp [ν₀, hy0, hy1, hy2]
          rw [hν0]; exact round1D_nonneg hβ hN y x
  have hsum_ν : ∑ y : ZMod L, ν₀ y = Real.exp (-2 * h) * (1 + 2 * h) := by
    unfold ν₀
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have htri : ∑ y : ZMod L, |round1D (L := L) β N y x - W1D (L := L) h y x| ≤
      ∑ y : ZMod L, (round1D (L := L) β N y x - ν₀ y) + ∑ y : ZMod L, (W1D (L := L) h y x - ν₀ y) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro y _
    have h1 := hν_le_r y; have h2 := hν_le_W y
    rw [abs_le]; constructor <;> linarith
  refine htri.trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, round1D_col_sum hL, W1D_col_sum hh_pos.le, hsum_ν]
  have hexp_lb : 1 - 2 * h ≤ Real.exp (-2 * h) := by have := Real.add_one_le_exp (-2 * h); linarith
  have hprod_lb : (1 - 2 * h) * (1 + 2 * h) ≤ Real.exp (-2 * h) * (1 + 2 * h) :=
    mul_le_mul_of_nonneg_right hexp_lb (by positivity)
  nlinarith

/-- Telescoping `R` rounds of `round1D β N` vs `W1D (R * β / N)` in `L¹`. -/
lemma round1D_pow_sub_W1D_l1_le {L N : ℕ} [NeZero L] (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (R : ℕ) (x : ZMod L) :
    ∑ y : ZMod L, |((round1D (L := L) β N) ^ R) y x - W1D (L := L) ((R : ℝ) * (β / (N : ℝ))) y x| ≤
      (R : ℝ) * (8 * (β / (N : ℝ)) ^ 2) := by
  have hh_nn : 0 ≤ β / (N : ℝ) := (div_pos hβ (Nat.cast_pos.mpr hN)).le
  rw [← W1D_pow hh_nn R]
  induction R generalizing x with
  | zero => simp
  | succ R ih =>
    set A := round1D (L := L) β N
    set B := W1D (L := L) (β / (N : ℝ))
    have hsplit : ∀ y, (A ^ (R + 1)) y x - (B ^ (R + 1)) y x =
        ∑ z : ZMod L, A y z * ((A ^ R) z x - (B ^ R) z x) +
        ∑ z : ZMod L, (A y z - B y z) * (B ^ R) z x := by
      intro y
      rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro z _; ring
    have h1 : ∑ y : ZMod L, |(A ^ (R + 1)) y x - (B ^ (R + 1)) y x| ≤
        ∑ y : ZMod L, ∑ z : ZMod L, A y z * |(A ^ R) z x - (B ^ R) z x| +
        ∑ y : ZMod L, ∑ z : ZMod L, |A y z - B y z| * (B ^ R) z x := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro y _
      rw [hsplit y]
      refine (abs_add_le _ _).trans (sum_mono_pair ?_ ?_)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun z _ => ?_))
        rw [abs_mul, abs_of_nonneg (round1D_nonneg hβ hN y z)]
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun z _ => ?_))
        have hBnn : 0 ≤ (B ^ R) z x := by rw [W1D_pow hh_nn]; exact W1D_nonneg (by positivity) z x
        rw [abs_mul, abs_of_nonneg hBnn]
    have hT1 : ∑ y : ZMod L, ∑ z : ZMod L, A y z * |(A ^ R) z x - (B ^ R) z x| ≤
        (R : ℝ) * (8 * (β / (N : ℝ)) ^ 2) := by
      rw [Finset.sum_comm]
      calc ∑ z : ZMod L, ∑ y : ZMod L, A y z * |(A ^ R) z x - (B ^ R) z x|
          = ∑ z : ZMod L, (∑ y : ZMod L, A y z) * |(A ^ R) z x - (B ^ R) z x| := by
            apply Finset.sum_congr rfl; intro z _; rw [← Finset.sum_mul]
        _ = ∑ z : ZMod L, |(A ^ R) z x - (B ^ R) z x| := by
            apply Finset.sum_congr rfl; intro z _; rw [round1D_col_sum hL, one_mul]
        _ ≤ _ := ih x
    have hT2 : ∑ y : ZMod L, ∑ z : ZMod L, |A y z - B y z| * (B ^ R) z x ≤ 8 * (β / (N : ℝ)) ^ 2 := by
      rw [Finset.sum_comm]
      have hBnn : ∀ z, 0 ≤ (B ^ R) z x := fun z => by rw [W1D_pow hh_nn]; exact W1D_nonneg (by positivity) z x
      have hBsum : ∑ z : ZMod L, (B ^ R) z x = 1 := by rw [W1D_pow hh_nn]; exact W1D_col_sum (by positivity) x
      calc ∑ z : ZMod L, ∑ y : ZMod L, |A y z - B y z| * (B ^ R) z x
          = ∑ z : ZMod L, (∑ y : ZMod L, |A y z - B y z|) * (B ^ R) z x := by
            apply Finset.sum_congr rfl; intro z _; rw [← Finset.sum_mul]
        _ ≤ ∑ z : ZMod L, (8 * (β / (N : ℝ)) ^ 2) * (B ^ R) z x :=
            Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_right (round1D_sub_W1D_l1_le hL hL4 hN hβ z) (hBnn z))
        _ = 8 * (β / (N : ℝ)) ^ 2 := by rw [← Finset.mul_sum, hBsum, mul_one]
    refine h1.trans ?_
    push_cast; linarith [hT1, hT2]

/-- Elementary Markov wrap-around bound `0 ≤ W1D t 0 0 - q1D t ≤ 2 * t / L`. -/
lemma W1D_zero_sub_q1D_le {L : ℕ} [NeZero L] {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ W1D (L := L) t 0 0 - q1D t ∧ W1D (L := L) t 0 0 - q1D t ≤ 2 * t / (L : ℝ) := by
  have hq_eq : q1D t = ∑' ab : ℕ × ℕ, if ab.1 = ab.2 then poisW t ab else 0 := by
    have hsum_d : Summable (fun ab : ℕ × ℕ => if ab.1 = ab.2 then poisW t ab else 0) :=
      (summable_poisW ht).of_nonneg_of_le (fun ab => by split_ifs <;> [exact poisW_nonneg ht ab; exact le_rfl])
        (fun ab => by split_ifs <;> [exact le_rfl; exact poisW_nonneg ht ab])
    rw [hsum_d.tsum_prod]
    have hinner : ∀ a : ℕ, (∑' b : ℕ, if a = b then poisW t (a, b) else 0) = poisW t (a, a) := by
      intro a; rw [tsum_eq_single a (fun b hb => by simp [Ne.symm hb])]; simp
    simp_rw [hinner]
    unfold q1D; rw [← tsum_mul_left]
    apply tsum_congr; intro k; unfold poisW
    rw [mul_comm 2 k, pow_mul, sq (t ^ k), sq (Nat.factorial k : ℝ)]; ring
  have hW_eq : W1D (L := L) t 0 0 = ∑' ab : ℕ × ℕ, if (ab.1 : ZMod L) = (ab.2 : ZMod L) then poisW t ab else 0 := by
    unfold W1D; apply tsum_congr; intro ab
    have hiff : ((0 : ZMod L) + (ab.1 : ZMod L) - (ab.2 : ZMod L) = 0) ↔ ((ab.1 : ZMod L) = (ab.2 : ZMod L)) := by
      simp [sub_eq_zero]
    exact ite_eq_ite_of_iff hiff (fun _ => rfl) (fun _ => rfl)
  have hsum_W : Summable (fun ab : ℕ × ℕ => if (ab.1 : ZMod L) = (ab.2 : ZMod L) then poisW t ab else 0) :=
    (summable_poisW ht).of_nonneg_of_le (fun ab => by split_ifs <;> [exact poisW_nonneg ht ab; exact le_rfl])
      (fun ab => by split_ifs <;> [exact le_rfl; exact poisW_nonneg ht ab])
  have hsum_q : Summable (fun ab : ℕ × ℕ => if ab.1 = ab.2 then poisW t ab else 0) :=
    (summable_poisW ht).of_nonneg_of_le (fun ab => by split_ifs <;> [exact poisW_nonneg ht ab; exact le_rfl])
      (fun ab => by split_ifs <;> [exact le_rfl; exact poisW_nonneg ht ab])
  rw [hW_eq, hq_eq, ← hsum_W.tsum_sub hsum_q]
  constructor
  · apply tsum_nonneg; intro ab
    by_cases he : ab.1 = ab.2
    · simp [he]
    · simp only [he, ite_false, sub_zero]
      split_ifs <;> [exact poisW_nonneg ht ab; exact le_rfl]
  · have hmean_1 : Summable (fun a : ℕ => (a : ℝ) * (Real.exp (-t) * (t ^ a / (Nat.factorial a : ℝ)))) ∧
        (∑' a : ℕ, (a : ℝ) * (Real.exp (-t) * (t ^ a / (Nat.factorial a : ℝ)))) = t := by
      have hterm_eq : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * (Real.exp (-t) * (t ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))) =
          t * (Real.exp (-t) * (t ^ k / (Nat.factorial k : ℝ))) := by
        intro k
        have hfac : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hne1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        rw [hfac, pow_succ', Nat.cast_add, Nat.cast_one]
        have hcancel : ((k : ℝ) + 1) * (t * t ^ k / (((k : ℝ) + 1) * (Nat.factorial k : ℝ))) =
            t * (t ^ k / (Nat.factorial k : ℝ)) := by
          rw [← mul_div_assoc, mul_div_mul_left _ _ hne1, mul_div_assoc]
        calc ((k : ℝ) + 1) * (Real.exp (-t) * (t * t ^ k / (((k : ℝ) + 1) * (Nat.factorial k : ℝ))))
            = Real.exp (-t) * (((k : ℝ) + 1) * (t * t ^ k / (((k : ℝ) + 1) * (Nat.factorial k : ℝ)))) := by ring
          _ = Real.exp (-t) * (t * (t ^ k / (Nat.factorial k : ℝ))) := by rw [hcancel]
          _ = t * (Real.exp (-t) * (t ^ k / (Nat.factorial k : ℝ))) := by ring
      have hs_shift : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (Real.exp (-t) * (t ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)))) := by
        simp_rw [hterm_eq]
        exact ((Real.summable_pow_div_factorial t).mul_left _).mul_left _
      have hs : Summable (fun k : ℕ => (k : ℝ) * (Real.exp (-t) * (t ^ k / (Nat.factorial k : ℝ)))) :=
        (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) * (Real.exp (-t) * (t ^ k / (Nat.factorial k : ℝ)))) 1).mp hs_shift
      refine ⟨hs, ?_⟩
      rw [hs.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      simp_rw [hterm_eq]
      rw [tsum_mul_left, tsum_mul_left]
      have hexp : ∑' k : ℕ, t ^ k / (Nat.factorial k : ℝ) = Real.exp t := by
        rw [Real.exp_eq_exp_ℝ]; simp [NormedSpace.exp_eq_tsum_div]
      rw [hexp, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have h1_sum : Summable (fun a : ℕ => Real.exp (-t) * (t ^ a / (Nat.factorial a : ℝ))) :=
      (Real.summable_pow_div_factorial t).mul_left _
    have h1_tsum : ∑' a : ℕ, Real.exp (-t) * (t ^ a / (Nat.factorial a : ℝ)) = 1 := by
      rw [tsum_mul_left]
      have hexp : ∑' k : ℕ, t ^ k / (Nat.factorial k : ℝ) = Real.exp t := by
        rw [Real.exp_eq_exp_ℝ]; simp [NormedSpace.exp_eq_tsum_div]
      rw [hexp, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hsum_a : Summable (fun ab : ℕ × ℕ => (ab.1 : ℝ) * poisW t ab) := by
      have h := hmean_1.1.mul_of_nonneg h1_sum (fun _ => by positivity) (fun _ => by positivity)
      refine h.congr (fun ab => ?_); unfold poisW
      rw [show -2 * t = -t + -t by ring, Real.exp_add]; ring
    have hsum_b : Summable (fun ab : ℕ × ℕ => (ab.2 : ℝ) * poisW t ab) := by
      have h := h1_sum.mul_of_nonneg hmean_1.1 (fun _ => by positivity) (fun _ => by positivity)
      refine h.congr (fun ab => ?_); unfold poisW
      rw [show -2 * t = -t + -t by ring, Real.exp_add]; ring
    have htsum_a : ∑' ab : ℕ × ℕ, (ab.1 : ℝ) * poisW t ab = t := by
      rw [hsum_a.tsum_prod]
      have hrow : ∀ a : ℕ, (∑' b : ℕ, (a : ℝ) * poisW t (a, b)) =
          (a : ℝ) * (Real.exp (-t) * (t ^ a / (Nat.factorial a : ℝ))) := by
        intro a
        have heq : (fun b : ℕ => (a : ℝ) * poisW t (a, b)) =
            fun b : ℕ => ((a : ℝ) * (Real.exp (-t) * (t ^ a / (Nat.factorial a : ℝ)))) *
              (Real.exp (-t) * (t ^ b / (Nat.factorial b : ℝ))) := by
          funext b; unfold poisW; rw [show -2 * t = -t + -t by ring, Real.exp_add]; ring
        rw [heq, tsum_mul_left, h1_tsum, mul_one]
      simp_rw [hrow]; exact hmean_1.2
    have htsum_b : ∑' ab : ℕ × ℕ, (ab.2 : ℝ) * poisW t ab = t := by
      rw [hsum_b.tsum_prod]
      have hrow : ∀ a : ℕ, (∑' b : ℕ, (b : ℝ) * poisW t (a, b)) =
          (Real.exp (-t) * (t ^ a / (Nat.factorial a : ℝ))) * t := by
        intro a
        have heq : (fun b : ℕ => (b : ℝ) * poisW t (a, b)) =
            fun b : ℕ => (Real.exp (-t) * (t ^ a / (Nat.factorial a : ℝ))) *
              ((b : ℝ) * (Real.exp (-t) * (t ^ b / (Nat.factorial b : ℝ)))) := by
          funext b; unfold poisW; rw [show -2 * t = -t + -t by ring, Real.exp_add]; ring
        rw [heq, tsum_mul_left, hmean_1.2]
      simp_rw [hrow]; rw [tsum_mul_right, h1_tsum, one_mul]
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
    have hpt : ∀ ab : ℕ × ℕ,
        ((if (ab.1 : ZMod L) = (ab.2 : ZMod L) then poisW t ab else 0) -
         (if ab.1 = ab.2 then poisW t ab else 0)) ≤
        ((ab.1 : ℝ) * poisW t ab + (ab.2 : ℝ) * poisW t ab) / (L : ℝ) := by
      intro ab
      by_cases he : ab.1 = ab.2
      · simp only [he, ite_true, sub_self]
        exact div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (poisW_nonneg ht ab))
          (mul_nonneg (Nat.cast_nonneg _) (poisW_nonneg ht ab))) hLpos.le
      · simp only [he, ite_false, sub_zero]
        by_cases hmod : (ab.1 : ZMod L) = (ab.2 : ZMod L)
        · simp only [hmod, ite_true]
          have hgeL : L ≤ ab.1 + ab.2 := by
            rcases lt_or_gt_of_ne he with hlt | hgt
            · have hsub : ((ab.2 - ab.1 : ℕ) : ZMod L) = 0 := by
                rw [Nat.cast_sub hlt.le, hmod, sub_self]
              have hdvd := (ZMod.natCast_eq_zero_iff (ab.2 - ab.1) L).mp hsub
              exact (Nat.le_of_dvd (by omega) hdvd).trans (by omega)
            · have hsub : ((ab.1 - ab.2 : ℕ) : ZMod L) = 0 := by
                rw [Nat.cast_sub hgt.le, hmod, sub_self]
              have hdvd := (ZMod.natCast_eq_zero_iff (ab.1 - ab.2) L).mp hsub
              exact (Nat.le_of_dvd (by omega) hdvd).trans (by omega)
          have hcast : (L : ℝ) ≤ (ab.1 : ℝ) + (ab.2 : ℝ) := by exact_mod_cast hgeL
          rw [le_div_iff₀ hLpos]
          calc poisW t ab * (L : ℝ) ≤ poisW t ab * ((ab.1 : ℝ) + (ab.2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hcast (poisW_nonneg ht ab)
            _ = (ab.1 : ℝ) * poisW t ab + (ab.2 : ℝ) * poisW t ab := by ring
        · simp only [hmod, ite_false]
          exact div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (poisW_nonneg ht ab))
            (mul_nonneg (Nat.cast_nonneg _) (poisW_nonneg ht ab))) hLpos.le
    have hsum_rhs : Summable (fun ab : ℕ × ℕ => ((ab.1 : ℝ) * poisW t ab + (ab.2 : ℝ) * poisW t ab) / (L : ℝ)) :=
      (hsum_a.add hsum_b).div_const _
    calc ∑' ab : ℕ × ℕ, ((if (ab.1 : ZMod L) = (ab.2 : ZMod L) then poisW t ab else 0) -
            (if ab.1 = ab.2 then poisW t ab else 0))
        ≤ ∑' ab : ℕ × ℕ, ((ab.1 : ℝ) * poisW t ab + (ab.2 : ℝ) * poisW t ab) / (L : ℝ) :=
          (hsum_W.sub hsum_q).tsum_le_tsum hpt hsum_rhs
      _ = (∑' ab : ℕ × ℕ, ((ab.1 : ℝ) * poisW t ab + (ab.2 : ℝ) * poisW t ab)) / (L : ℝ) := tsum_div_const
      _ = ((∑' ab : ℕ × ℕ, (ab.1 : ℝ) * poisW t ab) + (∑' ab : ℕ × ℕ, (ab.2 : ℝ) * poisW t ab)) / (L : ℝ) := by
          rw [hsum_a.tsum_add hsum_b]
      _ = 2 * t / (L : ℝ) := by rw [htsum_a, htsum_b]; ring

private lemma abs_pow_sub_pow_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (d : ℕ) :
    |a ^ d - b ^ d| ≤ (d : ℝ) * |a - b| := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : a ^ (d + 1) - b ^ (d + 1) = a * (a ^ d - b ^ d) + (a - b) * b ^ d := by
      rw [pow_succ', pow_succ']; ring
    rw [hsplit]
    have h1 : |a * (a ^ d - b ^ d)| ≤ |a ^ d - b ^ d| := by
      rw [abs_mul, abs_of_nonneg ha0]; exact mul_le_of_le_one_left (abs_nonneg _) ha1
    have h2 : |(a - b) * b ^ d| ≤ |a - b| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hb0 d)]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hb0 hb1)
    have htri := abs_add_le (a * (a ^ d - b ^ d)) ((a - b) * b ^ d)
    push_cast; linarith [htri, h1, h2, ih]

/-- Master discrete-vs-continuous RW return-probability comparison summed over `j ∈ Icc 1 n`. -/
theorem rwPeriodMat_sum_sub_rw_prob_le {d L N : ℕ} [NeZero L] (hL : Even L) (hL4 : 4 ≤ L)
    (hd : 0 < d) (hN : 0 < N) {β : ℝ} (hβ : 0 < β) (n : ℕ)
    (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
    (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hNm : ∀ i s, Measurable (Nproc i s))
    (hN0 : ∀ i ξ, Nproc i 0 ξ = 0)
    (hNlaw : ∀ (m : ℕ) (e : Fin m → (Fin d × Bool)) (a b : Fin m → ℝ) (k : Fin m → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) :
    |∑ j ∈ Finset.Icc 1 n, ((rwPeriodMat (L := L) (N := N) hd hN β) ^ j) 0 0 -
     ∑ j ∈ Finset.Icc 1 n, (ν {ξ | (fun i : Fin d => (0 : Fin d → ℤ) i +
       (Nproc (i, true) ((j : ℝ) * β) ξ : ℤ) - (Nproc (i, false) ((j : ℝ) * β) ξ : ℤ)) = 0}).toReal| ≤
    (n : ℝ) ^ 2 * (d : ℝ) * (8 * β ^ 2 / (N : ℝ) + 2 * β / (L : ℝ)) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ Finset.Icc 1 n,
      |((rwPeriodMat (L := L) (N := N) hd hN β) ^ j) 0 0 -
       (ν {ξ | (fun i : Fin d => (0 : Fin d → ℤ) i +
         (Nproc (i, true) ((j : ℝ) * β) ξ : ℤ) - (Nproc (i, false) ((j : ℝ) * β) ξ : ℤ)) = 0}).toReal| ≤
      (n : ℝ) * (d : ℝ) * (8 * β ^ 2 / (N : ℝ) + 2 * β / (L : ℝ)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [rwPeriodMat_pow_diag_eq_round1D_pow hL hd hN β j,
      rw_return_prob_eq_q1D_pow (mul_pos hjpos hβ) Ξ ν Nproc hNm hN0 hNlaw]
    -- Bounds `0 ≤ ((round1D β N)^(j*N)) 0 0 ≤ 1`:
    have hr_nn : 0 ≤ ((round1D (L := L) β N) ^ (j * N)) 0 0 := by
      have aux : ∀ k y x, 0 ≤ ((round1D (L := L) β N) ^ k) y x := by
        intro k; induction k with
        | zero => intro y x; by_cases h : y = x <;> simp [h]
        | succ k ih =>
          intro y x; rw [pow_succ', Matrix.mul_apply]
          exact Finset.sum_nonneg (fun z _ => mul_nonneg (round1D_nonneg hβ hN y z) (ih z x))
      exact aux (j * N) 0 0
    have hr_le1 : ((round1D (L := L) β N) ^ (j * N)) 0 0 ≤ 1 := by
      have hcol : ∀ k x, ∑ y : ZMod L, ((round1D (L := L) β N) ^ k) y x = 1 := by
        intro k; induction k with
        | zero => intro x; simp [Matrix.one_apply]
        | succ k ih =>
          intro x; simp_rw [pow_succ', Matrix.mul_apply]; rw [Finset.sum_comm]
          calc ∑ z : ZMod L, ∑ y : ZMod L, round1D (L := L) β N y z * ((round1D (L := L) β N) ^ k) z x
              = ∑ z : ZMod L, (∑ y : ZMod L, round1D (L := L) β N y z) * ((round1D (L := L) β N) ^ k) z x := by
                apply Finset.sum_congr rfl; intro z _; rw [Finset.sum_mul]
            _ = ∑ z : ZMod L, ((round1D (L := L) β N) ^ k) z x := by
                apply Finset.sum_congr rfl; intro z _; rw [round1D_col_sum hL, one_mul]
            _ = 1 := ih x
      have hnn_all : ∀ y, 0 ≤ ((round1D (L := L) β N) ^ (j * N)) y 0 := by
        have aux : ∀ k y x, 0 ≤ ((round1D (L := L) β N) ^ k) y x := by
          intro k; induction k with
          | zero => intro y x; by_cases h : y = x <;> simp [h]
          | succ k ih =>
            intro y x; rw [pow_succ', Matrix.mul_apply]
            exact Finset.sum_nonneg (fun z _ => mul_nonneg (round1D_nonneg hβ hN y z) (ih z x))
        exact fun y => aux (j * N) y 0
      have h1 := Finset.single_le_sum (fun y _ => hnn_all y) (Finset.mem_univ (0 : ZMod L))
      rw [hcol (j * N) 0] at h1; exact h1
    have hpow_d := abs_pow_sub_pow_le hr_nn hr_le1 (q1D_nonneg _) (q1D_le_one (mul_pos hjpos hβ).le) d
    refine hpow_d.trans ?_
    have h1D_diff : |((round1D (L := L) β N) ^ (j * N)) 0 0 - q1D ((j : ℝ) * β)| ≤
        (j : ℝ) * (8 * β ^ 2 / (N : ℝ) + 2 * β / (L : ℝ)) := by
      have htri : |((round1D (L := L) β N) ^ (j * N)) 0 0 - q1D ((j : ℝ) * β)| ≤
          |((round1D (L := L) β N) ^ (j * N)) 0 0 - W1D (L := L) ((j : ℝ) * β) 0 0| +
          |W1D (L := L) ((j : ℝ) * β) 0 0 - q1D ((j : ℝ) * β)| := by
        have := abs_add_le (((round1D (L := L) β N) ^ (j * N)) 0 0 - W1D (L := L) ((j : ℝ) * β) 0 0)
          (W1D (L := L) ((j : ℝ) * β) 0 0 - q1D ((j : ℝ) * β))
        simpa using this
      have hA : |((round1D (L := L) β N) ^ (j * N)) 0 0 - W1D (L := L) ((j : ℝ) * β) 0 0| ≤
          (j : ℝ) * (8 * β ^ 2 / (N : ℝ)) := by
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        have ht_eq : ((j * N : ℕ) : ℝ) * (β / (N : ℝ)) = (j : ℝ) * β := by push_cast; field_simp
        have hsingle : |((round1D (L := L) β N) ^ (j * N)) 0 0 - W1D (L := L) ((j * N : ℕ) * (β / (N : ℝ))) 0 0| ≤
            ∑ y : ZMod L, |((round1D (L := L) β N) ^ (j * N)) y 0 - W1D (L := L) ((j * N : ℕ) * (β / (N : ℝ))) y 0| :=
          Finset.single_le_sum (f := fun y : ZMod L =>
            |((round1D (L := L) β N) ^ (j * N)) y 0 - W1D (L := L) ((j * N : ℕ) * (β / (N : ℝ))) y 0|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ (0 : ZMod L))
        have hle := hsingle.trans (round1D_pow_sub_W1D_l1_le hL hL4 hN hβ (j * N) 0)
        rw [ht_eq] at hle
        refine hle.trans (le_of_eq ?_)
        push_cast; field_simp
      have hB : |W1D (L := L) ((j : ℝ) * β) 0 0 - q1D ((j : ℝ) * β)| ≤ (j : ℝ) * (2 * β / (L : ℝ)) := by
        have hW := W1D_zero_sub_q1D_le (L := L) (mul_pos hjpos hβ).le
        rw [abs_of_nonneg hW.1]
        exact hW.2.trans (by ring_nf; exact le_rfl)
      linarith [htri, hA, hB]
    have hjnR : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
    calc (d : ℝ) * |((round1D (L := L) β N) ^ (j * N)) 0 0 - q1D ((j : ℝ) * β)|
        ≤ (d : ℝ) * ((j : ℝ) * (8 * β ^ 2 / (N : ℝ) + 2 * β / (L : ℝ))) :=
          mul_le_mul_of_nonneg_left h1D_diff (Nat.cast_nonneg d)
      _ ≤ (d : ℝ) * ((n : ℝ) * (8 * β ^ 2 / (N : ℝ) + 2 * β / (L : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hjnR (by positivity)) (Nat.cast_nonneg d)
      _ = _ := by ring
  calc ∑ j ∈ Finset.Icc 1 n, _ ≤ ∑ _j ∈ Finset.Icc 1 n,
          ((n : ℝ) * (d : ℝ) * (8 * β ^ 2 / (N : ℝ) + 2 * β / (L : ℝ))) := Finset.sum_le_sum hterm
    _ = (n : ℝ) ^ 2 * (d : ℝ) * (8 * β ^ 2 / (N : ℝ) + 2 * β / (L : ℝ)) := by
        simp [Nat.card_Icc]; ring

end
end TothOCW
