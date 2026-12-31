import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.LayeredNetwork
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RWComparison

open scoped BigOperators
open MeasureTheory

namespace TothOCW

noncomputable section

private lemma summable_q_shift_term (t : ℝ) (m : ℕ) :
    Summable (fun k : ℕ => t ^ (2 * k + m) / ((Nat.factorial k : ℝ) * (Nat.factorial (k + m) : ℝ))) := by
  have hdom : Summable (fun k : ℕ => |t| ^ m * ((t ^ 2) ^ k / (Nat.factorial k : ℝ))) :=
    (Real.summable_pow_div_factorial (t ^ 2)).mul_left _
  refine Summable.of_norm_bounded hdom (fun k => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul,
    abs_of_nonneg (a := (Nat.factorial k : ℝ)) (Nat.cast_nonneg _),
    abs_of_nonneg (a := (Nat.factorial (k + m) : ℝ)) (Nat.cast_nonneg _)]
  have h1 : (1 : ℝ) ≤ (Nat.factorial (k + m) : ℝ) := by exact_mod_cast Nat.factorial_pos (k + m)
  have hpow : |t| ^ (2 * k + m) = |t| ^ m * (t ^ 2) ^ k := by
    rw [pow_add, pow_mul, sq_abs, mul_comm]
  rw [hpow, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (abs_nonneg t) m)
  exact div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg t) k) (by positivity) (by nlinarith)

private lemma tsum_fin_prod_family {d : ℕ} {f : Fin d → ℕ → ℝ}
    (hf0 : ∀ i n, 0 ≤ f i n) (hfs : ∀ i, Summable (f i)) :
    Summable (fun k : Fin d → ℕ => ∏ i : Fin d, f i (k i)) ∧
    (∑' k : Fin d → ℕ, ∏ i : Fin d, f i (k i)) = ∏ i : Fin d, ∑' n : ℕ, f i n := by
  induction d with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_fintype]; simp
  | succ d ih =>
    let e : ℕ × (Fin d → ℕ) ≃ (Fin (d + 1) → ℕ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun k => (k 0, fun j => k j.succ)
        left_inv := fun p => by
          rcases p with ⟨a, b⟩; apply Prod.ext <;> [simp; (funext j; simp)]
        right_inv := fun k => by
          funext i; refine Fin.cases ?_ ?_ i <;> [simp; (intro j; simp)] }
    have ih' := ih (f := fun j => f j.succ) (fun j n => hf0 j.succ n) (fun j => hfs j.succ)
    let g : (Fin (d + 1) → ℕ) → ℝ := fun k => ∏ i : Fin (d + 1), f i (k i)
    have hcomp : g ∘ e = fun p : ℕ × (Fin d → ℕ) => f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j) := by
      funext p; dsimp only [Function.comp_def, g, e, Equiv.coe_fn_mk]
      rw [Fin.prod_univ_succ]; simp
    have hsum_prod : Summable (fun p : ℕ × (Fin d → ℕ) => f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j)) :=
      (summable_prod_of_nonneg (f := fun p : ℕ × (Fin d → ℕ) => f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j))
        (fun p => mul_nonneg (hf0 0 p.1) (Finset.prod_nonneg (fun j _ => hf0 j.succ (p.2 j))))).mpr
        ⟨fun a => ih'.1.mul_left (f 0 a), by simp_rw [tsum_mul_left]; exact (hfs 0).mul_right _⟩
    have hsum_fin : Summable g := by
      have h1 : Summable ((g ∘ e) ∘ e.symm) := (hcomp.symm ▸ hsum_prod).comp_injective e.symm.injective
      exact h1.congr (fun k => by simp)
    refine ⟨hsum_fin, ?_⟩
    calc ∑' k : Fin (d + 1) → ℕ, g k
        = ∑' p : ℕ × (Fin d → ℕ), (g ∘ e) p := (Equiv.tsum_eq e g).symm
      _ = ∑' p : ℕ × (Fin d → ℕ), f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j) := by rw [hcomp]
      _ = ∑' n : ℕ, ∑' k : Fin d → ℕ, f 0 n * ∏ j : Fin d, f j.succ (k j) := hsum_prod.tsum_prod
      _ = (∑' n : ℕ, f 0 n) * ∑' k : Fin d → ℕ, ∏ j : Fin d, f j.succ (k j) := by
          simp_rw [tsum_mul_left]; rw [tsum_mul_right]
      _ = (∑' n : ℕ, f 0 n) * ∏ j : Fin d, ∑' n : ℕ, f j.succ n := by rw [ih'.2]
      _ = ∏ i : Fin (d + 1), ∑' n : ℕ, f i n := (Fin.prod_univ_succ (fun i : Fin (d + 1) => ∑' n : ℕ, f i n)).symm

/-- Exact off-diagonal product formula `(ν {ξ | rw x ξ t = y}).toReal = ∏ i, TothHeatLine.q t (y i - x i).natAbs`. -/
theorem rw_prob_eq_prod_q {d : ℕ} {t : ℝ} (ht : 0 < t)
    (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
    (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hNm : ∀ i s, Measurable (Nproc i s))
    (hN0 : ∀ i ξ, Nproc i 0 ξ = 0)
    (hNlaw : ∀ (n : ℕ) (e : Fin n → (Fin d × Bool)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    (x y : Fin d → ℤ) :
    (ν {ξ | (fun i : Fin d => x i + (Nproc (i, true) t ξ : ℤ) -
        (Nproc (i, false) t ξ : ℤ)) = y}).toReal =
      ∏ i : Fin d, TothHeatLine.q t (y i - x i).natAbs := by
  let diff : Fin d → ℤ := fun i => y i - x i
  let kTrue : (Fin d → ℕ) → Fin d → ℕ := fun k i => if 0 ≤ diff i then k i + (diff i).natAbs else k i
  let kFalse : (Fin d → ℕ) → Fin d → ℕ := fun k i => if 0 ≤ diff i then k i else k i + (diff i).natAbs
  let S : (Fin d → ℕ) → Set Ξ := fun k =>
    {ξ | ∀ i : Fin d, Nproc (i, true) t ξ = kTrue k i ∧ Nproc (i, false) t ξ = kFalse k i}
  have hS_meas : ∀ k : Fin d → ℕ, MeasurableSet (S k) := by
    intro k
    have heq : S k = ⋂ i : Fin d,
        ((Nproc (i, true) t ⁻¹' {kTrue k i}) ∩ (Nproc (i, false) t ⁻¹' {kFalse k i})) := by
      ext ξ; simp [S]
    rw [heq]
    exact MeasurableSet.iInter (fun i =>
      (hNm (i, true) t (MeasurableSet.singleton _)).inter (hNm (i, false) t (MeasurableSet.singleton _)))
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ξ h1 h2
    apply hne; funext i
    have ht1 := (h1 i).1; have hf1 := (h1 i).2
    have ht2 := (h2 i).1; have hf2 := (h2 i).2
    dsimp only [kTrue, kFalse] at ht1 hf1 ht2 hf2
    by_cases h0 : 0 ≤ diff i <;> simp only [h0, ite_true, ite_false] at ht1 hf1 ht2 hf2 <;> omega
  have hunion : {ξ | (fun i : Fin d => x i + (Nproc (i, true) t ξ : ℤ) -
        (Nproc (i, false) t ξ : ℤ)) = y} = ⋃ k : Fin d → ℕ, S k := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, funext_iff, S]
    constructor
    · intro h
      refine ⟨fun i => if 0 ≤ diff i then Nproc (i, false) t ξ else Nproc (i, true) t ξ, fun i => ?_⟩
      have hi := h i
      dsimp only [kTrue, kFalse, diff] at hi ⊢
      by_cases h0 : 0 ≤ y i - x i
      · simp only [h0, ite_true]
        have hnat : ((y i - x i).natAbs : ℤ) = y i - x i := Int.natAbs_of_nonneg h0
        have heq : Nproc (i, true) t ξ = Nproc (i, false) t ξ + (y i - x i).natAbs := by omega
        simp [heq]
      · simp only [h0, ite_false]
        have hnat : ((y i - x i).natAbs : ℤ) = -(y i - x i) := Int.ofNat_natAbs_of_nonpos (by omega)
        have heq : Nproc (i, false) t ξ = Nproc (i, true) t ξ + (y i - x i).natAbs := by omega
        simp [heq]
    · rintro ⟨k, hk⟩ i
      have ⟨h1, h2⟩ := hk i
      dsimp only [kTrue, kFalse, diff] at h1 h2
      by_cases h0 : 0 ≤ y i - x i
      · simp only [h0, ite_true] at h1 h2
        have hnat : ((y i - x i).natAbs : ℤ) = y i - x i := Int.natAbs_of_nonneg h0
        omega
      · simp only [h0, ite_false] at h1 h2
        have hnat : ((y i - x i).natAbs : ℤ) = -(y i - x i) := Int.ofNat_natAbs_of_nonpos (by omega)
        omega
  let eDir : (Fin d × Bool) ≃ Fin (2 * d) :=
    { toFun := fun p => ⟨2 * p.1.val + if p.2 then 0 else 1, by cases p.2 <;> simp <;> omega⟩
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
        by_cases h : m.val % 2 = 0 <;> simp [h] <;> omega }
  have hS_prob : ∀ k : Fin d → ℕ,
      (ν (S k)).toReal = ∏ i : Fin d,
        (Real.exp (-2 * t) * (t ^ (2 * k i + (diff i).natAbs) /
          ((Nat.factorial (k i) : ℝ) * (Nat.factorial (k i + (diff i).natAbs) : ℝ)))) := by
    intro k
    let kDir : Fin d × Bool → ℕ := fun p => if p.2 then kTrue k p.1 else kFalse k p.1
    have hset : S k = {ξ | ∀ m : Fin (2 * d), Nproc (eDir.symm m) t ξ - Nproc (eDir.symm m) 0 ξ = kDir (eDir.symm m)} := by
      ext ξ; simp only [S, Set.mem_ofPred_eq, hN0, Nat.sub_zero]
      constructor
      · intro h m
        rcases hm : eDir.symm m with ⟨i, b⟩
        cases b
        · exact (h i).2
        · exact (h i).1
      · intro h i
        refine ⟨?_, ?_⟩
        · have h1 := h (eDir (i, true)); simpa [kDir] using h1
        · have h2 := h (eDir (i, false)); simpa [kDir] using h2
    rw [hset]
    have hlaw := hNlaw (2 * d) (fun m => eDir.symm m) (fun _ => 0) (fun _ => t) (fun m => kDir (eDir.symm m))
      (fun _ => ⟨le_rfl, ht⟩) (fun i j hne heq => False.elim (hne (eDir.symm.injective heq)))
    rw [hlaw, Equiv.prod_comp eDir.symm (fun p : Fin d × Bool =>
      Real.exp (-(t - 0)) * (t - 0) ^ kDir p / (Nat.factorial (kDir p) : ℝ)),
      Fintype.prod_prod_type]
    apply Finset.prod_congr rfl; intro i _
    simp only [Fintype.prod_bool, sub_zero, kDir, kTrue, kFalse, ite_true, Bool.false_eq_true, ite_false]
    by_cases h0 : 0 ≤ diff i <;> simp only [h0, ite_true, ite_false]
    · rw [show -2 * t = -t + -t by ring, Real.exp_add,
        show 2 * k i + (diff i).natAbs = (k i + (diff i).natAbs) + k i by omega, pow_add]; ring
    · rw [show -2 * t = -t + -t by ring, Real.exp_add,
        show 2 * k i + (diff i).natAbs = k i + (k i + (diff i).natAbs) by omega, pow_add]; ring
  rw [hunion, MeasureTheory.measure_iUnion hS_disj hS_meas]
  rw [ENNReal.tsum_toReal_eq (fun k => MeasureTheory.measure_ne_top ν (S k))]
  simp_rw [hS_prob]
  let f : Fin d → ℕ → ℝ := fun i m =>
    Real.exp (-2 * t) * (t ^ (2 * m + (diff i).natAbs) /
      ((Nat.factorial m : ℝ) * (Nat.factorial (m + (diff i).natAbs) : ℝ)))
  have hf0 : ∀ i m, 0 ≤ f i m := fun i m => by unfold f; positivity
  have hfs : ∀ i, Summable (f i) := fun i => (summable_q_shift_term t (diff i).natAbs).mul_left _
  rw [(tsum_fin_prod_family hf0 hfs).2]
  apply Finset.prod_congr rfl; intro i _
  unfold f TothHeatLine.q; rw [tsum_mul_left]

/-! ## Section 1: Off-Diagonal 1D `q` Representation and Wrap-Around Bound -/

/-- Representation of `TothHeatLine.q t (diff.natAbs)` as the sum of `poisW t (a, b)` over
pairs `(a, b) : ℕ × ℕ` with `(a : ℤ) - (b : ℤ) = diff`. -/
lemma q_eq_tsum_poisW {t : ℝ} (ht : 0 ≤ t) (diff : ℤ) :
    TothHeatLine.q t diff.natAbs =
      ∑' ab : ℕ × ℕ, if (ab.1 : ℤ) - (ab.2 : ℤ) = diff then poisW t ab else 0 := by
  have hsum : Summable (fun ab : ℕ × ℕ => if (ab.1 : ℤ) - (ab.2 : ℤ) = diff then poisW t ab else 0) :=
    (summable_poisW ht).of_nonneg_of_le
      (fun ab => by split_ifs <;> [exact poisW_nonneg ht ab; exact le_rfl])
      (fun ab => by split_ifs <;> [exact le_rfl; exact poisW_nonneg ht ab])
  rcases le_or_gt 0 diff with hnn | hneg
  · have hm : (diff.natAbs : ℤ) = diff := Int.natAbs_of_nonneg hnn
    unfold TothHeatLine.q
    rw [← tsum_mul_left]
    let ι : ℕ → ℕ × ℕ := fun k => (k + diff.natAbs, k)
    have hι_inj : Function.Injective ι := fun _ _ h => congrArg Prod.snd h
    have hsupp : Function.support (fun ab : ℕ × ℕ => if (ab.1 : ℤ) - (ab.2 : ℤ) = diff then poisW t ab else 0) ⊆
        Set.range ι := by
      intro ab hab
      simp only [Function.mem_support, ne_eq] at hab
      have heq : (ab.1 : ℤ) - (ab.2 : ℤ) = diff := by by_contra hne; exact hab (by simp [hne])
      exact ⟨ab.2, by dsimp only [ι]; exact Prod.ext (by omega) rfl⟩
    rw [← hι_inj.tsum_eq hsupp]
    apply tsum_congr; intro k
    have heq : ((k + diff.natAbs : ℕ) : ℤ) - (k : ℤ) = diff := by omega
    dsimp only [ι]; simp only [heq, ite_true]; unfold poisW
    rw [show 2 * k + diff.natAbs = (k + diff.natAbs) + k by omega, pow_add]; ring
  · have hm : -(diff.natAbs : ℤ) = diff := by omega
    rw [hsum.tsum_prod]
    have hinner : ∀ k : ℕ,
        (∑' b : ℕ, if (k : ℤ) - (b : ℤ) = diff then poisW t (k, b) else 0) =
          poisW t (k, k + diff.natAbs) := by
      intro k
      have huniq : ∀ b : ℕ, ((k : ℤ) - (b : ℤ) = diff) ↔ b = k + diff.natAbs := by
        intro b; omega
      simp_rw [huniq]
      rw [tsum_eq_single (k + diff.natAbs) (fun b hb => by simp [hb])]
      simp
    simp_rw [hinner]
    unfold TothHeatLine.q
    rw [← tsum_mul_left]
    apply tsum_congr; intro k; unfold poisW
    rw [show 2 * k + diff.natAbs = k + (k + diff.natAbs) by omega, pow_add]
    ring

/-- Uniform upper bound `TothHeatLine.q t m ≤ 1` for all `t ≥ 0` and `m : ℕ`. -/
lemma q_le_one {t : ℝ} (ht : 0 ≤ t) (m : ℕ) : TothHeatLine.q t m ≤ 1 := by
  have hm : ((m : ℤ)).natAbs = m := Int.natAbs_natCast m
  rw [← hm, q_eq_tsum_poisW ht (m : ℤ), ← tsum_poisW ht]
  have hsum : Summable (fun ab : ℕ × ℕ => if (ab.1 : ℤ) - (ab.2 : ℤ) = (m : ℤ) then poisW t ab else 0) :=
    (summable_poisW ht).of_nonneg_of_le
      (fun ab => by split_ifs <;> [exact poisW_nonneg ht ab; exact le_rfl])
      (fun ab => by split_ifs <;> [exact le_rfl; exact poisW_nonneg ht ab])
  exact hsum.tsum_le_tsum (fun ab => by split_ifs <;> [exact le_rfl; exact poisW_nonneg ht ab]) (summable_poisW ht)

/-- Off-diagonal 1D wrap-around bound: when `2 * (b - a).natAbs ≤ L`,
`0 ≤ W1D t b a - TothHeatLine.q t (b - a).natAbs ≤ 4 * t / L`. -/
lemma W1D_shift_sub_q_le {L : ℕ} [NeZero L] {t : ℝ} (ht : 0 ≤ t) (a b : ℤ)
    (hba : 2 * (b - a).natAbs ≤ L) :
    0 ≤ W1D (L := L) t (b : ZMod L) (a : ZMod L) - TothHeatLine.q t (b - a).natAbs ∧
    W1D (L := L) t (b : ZMod L) (a : ZMod L) - TothHeatLine.q t (b - a).natAbs ≤ 4 * t / (L : ℝ) := by
  set diff : ℤ := b - a
  have hW_eq : W1D (L := L) t (b : ZMod L) (a : ZMod L) =
      ∑' ab : ℕ × ℕ, if (((ab.1 : ℤ) - (ab.2 : ℤ) : ℤ) : ZMod L) = (diff : ZMod L) then poisW t ab else 0 := by
    unfold W1D; apply tsum_congr; intro ab
    have hiff : ((a : ZMod L) + (ab.1 : ZMod L) - (ab.2 : ZMod L) = (b : ZMod L)) ↔
        (((ab.1 : ℤ) - (ab.2 : ℤ) : ℤ) : ZMod L) = (diff : ZMod L) := by
      simp only [diff, Int.cast_sub, Int.cast_natCast]
      constructor <;> intro h
      · linear_combination h
      · linear_combination h
    exact ite_eq_ite_of_iff hiff (fun _ => rfl) (fun _ => rfl)
  have hq_eq := q_eq_tsum_poisW ht diff
  have hsum_W : Summable (fun ab : ℕ × ℕ =>
      if (((ab.1 : ℤ) - (ab.2 : ℤ) : ℤ) : ZMod L) = (diff : ZMod L) then poisW t ab else 0) :=
    (summable_poisW ht).of_nonneg_of_le
      (fun ab => by split_ifs <;> [exact poisW_nonneg ht ab; exact le_rfl])
      (fun ab => by split_ifs <;> [exact le_rfl; exact poisW_nonneg ht ab])
  have hsum_q : Summable (fun ab : ℕ × ℕ =>
      if (ab.1 : ℤ) - (ab.2 : ℤ) = diff then poisW t ab else 0) :=
    (summable_poisW ht).of_nonneg_of_le
      (fun ab => by split_ifs <;> [exact poisW_nonneg ht ab; exact le_rfl])
      (fun ab => by split_ifs <;> [exact le_rfl; exact poisW_nonneg ht ab])
  rw [hW_eq, hq_eq, ← hsum_W.tsum_sub hsum_q]
  constructor
  · apply tsum_nonneg; intro ab
    by_cases he : (ab.1 : ℤ) - (ab.2 : ℤ) = diff
    · simp [he]
    · simp only [he, ite_false, sub_zero]
      split_ifs <;> [exact poisW_nonneg ht ab; exact le_rfl]
  · have hmean_1 : Summable (fun k : ℕ => (k : ℝ) * (Real.exp (-t) * (t ^ k / (Nat.factorial k : ℝ)))) ∧
        (∑' k : ℕ, (k : ℝ) * (Real.exp (-t) * (t ^ k / (Nat.factorial k : ℝ)))) = t := by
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
    have h1_sum : Summable (fun k : ℕ => Real.exp (-t) * (t ^ k / (Nat.factorial k : ℝ))) :=
      (Real.summable_pow_div_factorial t).mul_left _
    have h1_tsum : ∑' k : ℕ, Real.exp (-t) * (t ^ k / (Nat.factorial k : ℝ)) = 1 := by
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
      have hrow : ∀ k : ℕ, (∑' j : ℕ, (k : ℝ) * poisW t (k, j)) =
          (k : ℝ) * (Real.exp (-t) * (t ^ k / (Nat.factorial k : ℝ))) := by
        intro k
        have heq : (fun j : ℕ => (k : ℝ) * poisW t (k, j)) =
            fun j : ℕ => ((k : ℝ) * (Real.exp (-t) * (t ^ k / (Nat.factorial k : ℝ)))) *
              (Real.exp (-t) * (t ^ j / (Nat.factorial j : ℝ))) := by
          funext j; unfold poisW; rw [show -2 * t = -t + -t by ring, Real.exp_add]; ring
        rw [heq, tsum_mul_left, h1_tsum, mul_one]
      simp_rw [hrow]; exact hmean_1.2
    have htsum_b : ∑' ab : ℕ × ℕ, (ab.2 : ℝ) * poisW t ab = t := by
      rw [hsum_b.tsum_prod]
      have hrow : ∀ k : ℕ, (∑' j : ℕ, (j : ℝ) * poisW t (k, j)) =
          (Real.exp (-t) * (t ^ k / (Nat.factorial k : ℝ))) * t := by
        intro k
        have heq : (fun j : ℕ => (j : ℝ) * poisW t (k, j)) =
            fun j : ℕ => (Real.exp (-t) * (t ^ k / (Nat.factorial k : ℝ))) *
              ((j : ℝ) * (Real.exp (-t) * (t ^ j / (Nat.factorial j : ℝ)))) := by
          funext j; unfold poisW; rw [show -2 * t = -t + -t by ring, Real.exp_add]; ring
        rw [heq, tsum_mul_left, hmean_1.2]
      simp_rw [hrow]; rw [tsum_mul_right, h1_tsum, one_mul]
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
    have hpt : ∀ ab : ℕ × ℕ,
        ((if (((ab.1 : ℤ) - (ab.2 : ℤ) : ℤ) : ZMod L) = (diff : ZMod L) then poisW t ab else 0) -
         (if (ab.1 : ℤ) - (ab.2 : ℤ) = diff then poisW t ab else 0)) ≤
        (2 * ((ab.1 : ℝ) * poisW t ab + (ab.2 : ℝ) * poisW t ab)) / (L : ℝ) := by
      intro ab
      by_cases he : (ab.1 : ℤ) - (ab.2 : ℤ) = diff
      · simp only [he, ite_true, sub_self]
        exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (poisW_nonneg ht ab))
          (mul_nonneg (Nat.cast_nonneg _) (poisW_nonneg ht ab)))) hLpos.le
      · simp only [he, ite_false, sub_zero]
        by_cases hmod : (((ab.1 : ℤ) - (ab.2 : ℤ) : ℤ) : ZMod L) = (diff : ZMod L)
        · simp only [hmod, ite_true]
          have hsub0 : ((((ab.1 : ℤ) - (ab.2 : ℤ) - diff) : ℤ) : ZMod L) = 0 := by
            rw [Int.cast_sub, sub_eq_zero]; exact hmod
          have hdvd : (L : ℤ) ∣ ((ab.1 : ℤ) - (ab.2 : ℤ) - diff) :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mp hsub0
          have hne0 : ((ab.1 : ℤ) - (ab.2 : ℤ) - diff) ≠ 0 := sub_ne_zero.mpr he
          have hdvd_nat : L ∣ ((ab.1 : ℤ) - (ab.2 : ℤ) - diff).natAbs :=
            Int.natCast_dvd.mp hdvd
          have hpos_nat : 0 < ((ab.1 : ℤ) - (ab.2 : ℤ) - diff).natAbs :=
            Int.natAbs_pos.mpr hne0
          have hgeL_abs : L ≤ ((ab.1 : ℤ) - (ab.2 : ℤ) - diff).natAbs :=
            Nat.le_of_dvd hpos_nat hdvd_nat
          have htri_nat : ((ab.1 : ℤ) - (ab.2 : ℤ) - diff).natAbs ≤ ab.1 + ab.2 + diff.natAbs := by
            omega
          have hgeL : L ≤ 2 * (ab.1 + ab.2) := by omega
          have hcast : (L : ℝ) ≤ 2 * ((ab.1 : ℝ) + (ab.2 : ℝ)) := by exact_mod_cast hgeL
          rw [le_div_iff₀ hLpos]
          calc poisW t ab * (L : ℝ) ≤ poisW t ab * (2 * ((ab.1 : ℝ) + (ab.2 : ℝ))) :=
                mul_le_mul_of_nonneg_left hcast (poisW_nonneg ht ab)
            _ = 2 * ((ab.1 : ℝ) * poisW t ab + (ab.2 : ℝ) * poisW t ab) := by ring
        · simp only [hmod, ite_false]
          exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg
            (mul_nonneg (Nat.cast_nonneg _) (poisW_nonneg ht ab))
            (mul_nonneg (Nat.cast_nonneg _) (poisW_nonneg ht ab)))) hLpos.le
    have hsum_rhs : Summable (fun ab : ℕ × ℕ =>
        (2 * ((ab.1 : ℝ) * poisW t ab + (ab.2 : ℝ) * poisW t ab)) / (L : ℝ)) :=
      ((hsum_a.add hsum_b).mul_left 2).div_const _
    calc ∑' ab : ℕ × ℕ,
          ((if (((ab.1 : ℤ) - (ab.2 : ℤ) : ℤ) : ZMod L) = (diff : ZMod L) then poisW t ab else 0) -
           (if (ab.1 : ℤ) - (ab.2 : ℤ) = diff then poisW t ab else 0))
        ≤ ∑' ab : ℕ × ℕ, (2 * ((ab.1 : ℝ) * poisW t ab + (ab.2 : ℝ) * poisW t ab)) / (L : ℝ) :=
          (hsum_W.sub hsum_q).tsum_le_tsum hpt hsum_rhs
      _ = (2 * ((∑' ab : ℕ × ℕ, (ab.1 : ℝ) * poisW t ab) + (∑' ab : ℕ × ℕ, (ab.2 : ℝ) * poisW t ab))) / (L : ℝ) := by
          rw [tsum_div_const, tsum_mul_left, hsum_a.tsum_add hsum_b]
      _ = 4 * t / (L : ℝ) := by rw [htsum_a, htsum_b]; ring

/-! ## Section 2: General Off-Diagonal Discrete-vs-Continuous RW Comparison -/

private lemma abs_prod_sub_prod_le {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1) :
    |∏ i ∈ S, f i - ∏ i ∈ S, g i| ≤ ∑ i ∈ S, |f i - g i| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hsplit : f a * (∏ i ∈ S, f i) - g a * (∏ i ∈ S, g i) =
        f a * (∏ i ∈ S, f i - ∏ i ∈ S, g i) + (f a - g a) * (∏ i ∈ S, g i) := by ring
    rw [hsplit]
    have hfa := hf a (Finset.mem_insert_self a S)
    have hprod_g_nn : 0 ≤ ∏ i ∈ S, g i :=
      Finset.prod_nonneg (fun i hi => (hg i (Finset.mem_insert_of_mem hi)).1)
    have hprod_g_le1 : ∏ i ∈ S, g i ≤ 1 := by
      have aux : ∀ T : Finset ι, (∀ i ∈ T, 0 ≤ g i ∧ g i ≤ 1) → ∏ i ∈ T, g i ≤ 1 := by
        intro T; induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert b T hb ihT =>
          intro hT; rw [Finset.prod_insert hb]
          have hb' := hT b (Finset.mem_insert_self b T)
          have hT' := ihT (fun i hi => hT i (Finset.mem_insert_of_mem hi))
          have hTnn : 0 ≤ ∏ i ∈ T, g i := Finset.prod_nonneg (fun i hi => (hT i (Finset.mem_insert_of_mem hi)).1)
          nlinarith
      exact aux S (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h1 : |f a * (∏ i ∈ S, f i - ∏ i ∈ S, g i)| ≤ |∏ i ∈ S, f i - ∏ i ∈ S, g i| := by
      rw [abs_mul, abs_of_nonneg hfa.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hfa.2
    have h2 : |(f a - g a) * (∏ i ∈ S, g i)| ≤ |f a - g a| := by
      rw [abs_mul, abs_of_nonneg hprod_g_nn]
      exact mul_le_of_le_one_right (abs_nonneg _) hprod_g_le1
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have htri := abs_add_le (f a * (∏ i ∈ S, f i - ∏ i ∈ S, g i)) ((f a - g a) * (∏ i ∈ S, g i))
    linarith [htri, h1, h2, hih]

/-- General off-diagonal discrete-vs-continuous RW transition-probability comparison summed over
`j ∈ Finset.Icc 1 n`, valid for any `x y : Fin d → ℤ` with `∀ i, 2 * (y i - x i).natAbs ≤ L`. -/
theorem rwPeriodMat_sum_sub_rw_prob_offdiag_le {d L N : ℕ} [NeZero L] (hL : Even L) (hL4 : 4 ≤ L)
    (hd : 0 < d) (hN : 0 < N) {β : ℝ} (hβ : 0 < β) (n : ℕ)
    (x y : Fin d → ℤ) (hxyL : ∀ i : Fin d, 2 * (y i - x i).natAbs ≤ L)
    (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
    (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hNm : ∀ i s, Measurable (Nproc i s))
    (hN0 : ∀ i ξ, Nproc i 0 ξ = 0)
    (hNlaw : ∀ (m : ℕ) (e : Fin m → (Fin d × Bool)) (a b : Fin m → ℝ) (k : Fin m → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) :
    |∑ j ∈ Finset.Icc 1 n, ((rwPeriodMat (L := L) (N := N) hd hN β) ^ j) (redT y) (redT x) -
     ∑ j ∈ Finset.Icc 1 n, (ν {ξ | (fun i : Fin d => x i +
       (Nproc (i, true) ((j : ℝ) * β) ξ : ℤ) - (Nproc (i, false) ((j : ℝ) * β) ξ : ℤ)) = y}).toReal| ≤
    (n : ℝ) ^ 2 * (d : ℝ) * (8 * β ^ 2 / (N : ℝ) + 4 * β / (L : ℝ)) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hround_nn : ∀ k a b, 0 ≤ ((round1D (L := L) β N) ^ k) a b := by
    intro k; induction k with
    | zero => intro a b; by_cases h : a = b <;> simp [h]
    | succ k ih =>
      intro a b; rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg (fun z _ => mul_nonneg (round1D_nonneg hβ hN a z) (ih z b))
  have hround_col : ∀ k b, ∑ a : ZMod L, ((round1D (L := L) β N) ^ k) a b = 1 := by
    intro k; induction k with
    | zero => intro b; simp [Matrix.one_apply]
    | succ k ih =>
      intro b; simp_rw [pow_succ', Matrix.mul_apply]; rw [Finset.sum_comm]
      calc ∑ z : ZMod L, ∑ a : ZMod L, round1D (L := L) β N a z * ((round1D (L := L) β N) ^ k) z b
          = ∑ z : ZMod L, (∑ a : ZMod L, round1D (L := L) β N a z) * ((round1D (L := L) β N) ^ k) z b := by
            apply Finset.sum_congr rfl; intro z _; rw [Finset.sum_mul]
        _ = ∑ z : ZMod L, ((round1D (L := L) β N) ^ k) z b := by
            apply Finset.sum_congr rfl; intro z _; rw [round1D_col_sum hL, one_mul]
        _ = 1 := ih b
  have hround_le1 : ∀ k a b, ((round1D (L := L) β N) ^ k) a b ≤ 1 := by
    intro k a b
    have h1 := Finset.single_le_sum (fun u _ => hround_nn k u b) (Finset.mem_univ a)
    rwa [hround_col k b] at h1
  have hterm : ∀ j ∈ Finset.Icc 1 n,
      |((rwPeriodMat (L := L) (N := N) hd hN β) ^ j) (redT y) (redT x) -
       (ν {ξ | (fun i : Fin d => x i +
         (Nproc (i, true) ((j : ℝ) * β) ξ : ℤ) - (Nproc (i, false) ((j : ℝ) * β) ξ : ℤ)) = y}).toReal| ≤
      (n : ℝ) * (d : ℝ) * (8 * β ^ 2 / (N : ℝ) + 4 * β / (L : ℝ)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_pos : 0 < (j : ℝ) * β := mul_pos hjpos hβ
    rw [rwPeriodMat_pow_eq_prodMat hL hd hN β j,
      rw_prob_eq_prod_q ht_pos Ξ ν Nproc hNm hN0 hNlaw x y]
    unfold prodMat
    have hprod := abs_prod_sub_prod_le Finset.univ
      (fun i : Fin d => ((round1D (L := L) β N) ^ (j * N)) (redT y i) (redT x i))
      (fun i : Fin d => TothHeatLine.q ((j : ℝ) * β) (y i - x i).natAbs)
      (fun i _ => ⟨hround_nn _ _ _, hround_le1 _ _ _⟩)
      (fun i _ => ⟨TothHeatLine.q_nonneg ht_pos.le _, q_le_one ht_pos.le _⟩)
    refine hprod.trans ?_
    have hcoord : ∀ i : Fin d,
        |((round1D (L := L) β N) ^ (j * N)) (redT y i) (redT x i) -
          TothHeatLine.q ((j : ℝ) * β) (y i - x i).natAbs| ≤
        (j : ℝ) * (8 * β ^ 2 / (N : ℝ) + 4 * β / (L : ℝ)) := by
      intro i
      have htri : |((round1D (L := L) β N) ^ (j * N)) (redT y i) (redT x i) -
            TothHeatLine.q ((j : ℝ) * β) (y i - x i).natAbs| ≤
          |((round1D (L := L) β N) ^ (j * N)) (redT y i) (redT x i) -
            W1D (L := L) ((j : ℝ) * β) (redT y i) (redT x i)| +
          |W1D (L := L) ((j : ℝ) * β) (redT y i) (redT x i) -
            TothHeatLine.q ((j : ℝ) * β) (y i - x i).natAbs| := by
        have := abs_add_le
          (((round1D (L := L) β N) ^ (j * N)) (redT y i) (redT x i) -
            W1D (L := L) ((j : ℝ) * β) (redT y i) (redT x i))
          (W1D (L := L) ((j : ℝ) * β) (redT y i) (redT x i) -
            TothHeatLine.q ((j : ℝ) * β) (y i - x i).natAbs)
        simpa using this
      have hA : |((round1D (L := L) β N) ^ (j * N)) (redT y i) (redT x i) -
            W1D (L := L) ((j : ℝ) * β) (redT y i) (redT x i)| ≤
          (j : ℝ) * (8 * β ^ 2 / (N : ℝ)) := by
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        have ht_eq : ((j * N : ℕ) : ℝ) * (β / (N : ℝ)) = (j : ℝ) * β := by push_cast; field_simp
        have hsingle : |((round1D (L := L) β N) ^ (j * N)) (redT y i) (redT x i) -
              W1D (L := L) ((j * N : ℕ) * (β / (N : ℝ))) (redT y i) (redT x i)| ≤
            ∑ u : ZMod L, |((round1D (L := L) β N) ^ (j * N)) u (redT x i) -
              W1D (L := L) ((j * N : ℕ) * (β / (N : ℝ))) u (redT x i)| :=
          Finset.single_le_sum (f := fun u : ZMod L =>
            |((round1D (L := L) β N) ^ (j * N)) u (redT x i) -
              W1D (L := L) ((j * N : ℕ) * (β / (N : ℝ))) u (redT x i)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ (redT y i))
        have hle := hsingle.trans (round1D_pow_sub_W1D_l1_le hL hL4 hN hβ (j * N) (redT x i))
        rw [ht_eq] at hle
        refine hle.trans (le_of_eq ?_)
        push_cast; field_simp
      have hB : |W1D (L := L) ((j : ℝ) * β) (redT y i) (redT x i) -
            TothHeatLine.q ((j : ℝ) * β) (y i - x i).natAbs| ≤
          (j : ℝ) * (4 * β / (L : ℝ)) := by
        have hW := W1D_shift_sub_q_le (L := L) ht_pos.le (x i) (y i) (hxyL i)
        change |W1D (L := L) ((j : ℝ) * β) (y i : ZMod L) (x i : ZMod L) -
          TothHeatLine.q ((j : ℝ) * β) (y i - x i).natAbs| ≤ _
        rw [abs_of_nonneg hW.1]
        exact hW.2.trans (by ring_nf; exact le_rfl)
      linarith [htri, hA, hB]
    have hjnR : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
    calc ∑ i : Fin d, |((round1D (L := L) β N) ^ (j * N)) (redT y i) (redT x i) -
            TothHeatLine.q ((j : ℝ) * β) (y i - x i).natAbs|
        ≤ ∑ _i : Fin d, ((j : ℝ) * (8 * β ^ 2 / (N : ℝ) + 4 * β / (L : ℝ))) :=
          Finset.sum_le_sum (fun i _ => hcoord i)
      _ = (d : ℝ) * ((j : ℝ) * (8 * β ^ 2 / (N : ℝ) + 4 * β / (L : ℝ))) := by simp
      _ ≤ (d : ℝ) * ((n : ℝ) * (8 * β ^ 2 / (N : ℝ) + 4 * β / (L : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hjnR (by positivity)) (Nat.cast_nonneg d)
      _ = (n : ℝ) * (d : ℝ) * (8 * β ^ 2 / (N : ℝ) + 4 * β / (L : ℝ)) := by ring
  calc ∑ j ∈ Finset.Icc 1 n,
        |((rwPeriodMat (L := L) (N := N) hd hN β) ^ j) (redT y) (redT x) -
         (ν {ξ | (fun i : Fin d => x i +
           (Nproc (i, true) ((j : ℝ) * β) ξ : ℤ) - (Nproc (i, false) ((j : ℝ) * β) ξ : ℤ)) = y}).toReal|
      ≤ ∑ _j ∈ Finset.Icc 1 n, ((n : ℝ) * (d : ℝ) * (8 * β ^ 2 / (N : ℝ) + 4 * β / (L : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc 1 n).card : ℝ) * ((n : ℝ) * (d : ℝ) * (8 * β ^ 2 / (N : ℝ) + 4 * β / (L : ℝ))) := by simp
    _ = (n : ℝ) ^ 2 * (d : ℝ) * (8 * β ^ 2 / (N : ℝ) + 4 * β / (L : ℝ)) := by
        rw [Nat.card_Icc]; simp; ring

end
end TothOCW
