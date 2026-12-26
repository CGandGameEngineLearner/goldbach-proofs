import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Moment

noncomputable section
namespace BH04
open Finset
open scoped Classical

private lemma etaE_update_ne {E : Type*} [Fintype E] [DecidableEq E] (q : E → ℝ) {i j : E} (h : i ≠ j)
    (ω : E → Bool) (b : Bool) : etaE q i (Function.update ω j b) = etaE q i ω := by
  simp [etaE, Function.update_of_ne h]

/-- Fubini factorization of `probE` along a predicate `p : E → Prop`. -/
lemma probE_split {E : Type*} [Fintype E] (q : E → ℝ) (p : E → Prop) [DecidablePred p]
    (f : (↥(Finset.univ.filter p) → Bool) → (↥(Finset.univ.filter (fun e => ¬p e)) → Bool) → ℝ) :
    probE q (fun ω => f (fun e => ω e.1) (fun e => ω e.1)) =
      probE (fun e : ↥(Finset.univ.filter p) => q e.1) fun ω1 =>
        probE (fun e : ↥(Finset.univ.filter (fun e => ¬p e)) => q e.1) fun ω2 => f ω1 ω2 := by
  let S1 : Finset E := Finset.univ.filter p
  let S2 : Finset E := Finset.univ.filter (fun e => ¬p e)
  let eEquiv : (E → Bool) ≃ (↥S1 → Bool) × (↥S2 → Bool) :=
    { toFun := fun ω => (fun e => ω e.1, fun e => ω e.1)
      invFun := fun pair e =>
        if h : p e then pair.1 ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩⟩
        else pair.2 ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩⟩
      left_inv := fun ω => by funext e; by_cases h : p e <;> simp [h]
      right_inv := fun ⟨ω1, ω2⟩ => Prod.ext
        (funext fun ⟨e, he⟩ => by simp [(Finset.mem_filter.mp he).2])
        (funext fun ⟨e, he⟩ => by simp [(Finset.mem_filter.mp he).2]) }
  have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun e h1 h2 =>
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : S1 ∪ S2 = Finset.univ := by
    ext e; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (p e)
  have hw : ∀ ω : E → Bool,
      (∏ e : E, if ω e then q e else 1 - q e) =
      (∏ e : ↥S1, if ω e.1 then q e.1 else 1 - q e.1) *
      (∏ e : ↥S2, if ω e.1 then q e.1 else 1 - q e.1) := fun ω => by
    rw [Finset.prod_coe_sort S1 (fun e => if ω e then q e else 1 - q e),
      Finset.prod_coe_sort S2 (fun e => if ω e then q e else 1 - q e),
      ← Finset.prod_union hdisj, hunion]
  unfold probE
  have hstep1 : ∑ ω : E → Bool, (∏ e : E, if ω e then q e else 1 - q e) * f (fun e => ω e.1) (fun e => ω e.1) =
      ∑ pair : (↥S1 → Bool) × (↥S2 → Bool),
        ((∏ e : ↥S1, if pair.1 e then q e.1 else 1 - q e.1) *
         (∏ e : ↥S2, if pair.2 e then q e.1 else 1 - q e.1)) * f pair.1 pair.2 :=
    Fintype.sum_equiv eEquiv _ _ fun ω => by
      have h1 : (eEquiv ω).1 = fun e : ↥S1 => ω e.1 := rfl
      have h2 : (eEquiv ω).2 = fun e : ↥S2 => ω e.1 := rfl
      rw [h1, h2, hw ω]
  rw [hstep1, Fintype.sum_prod_type]
  convert (show ∑ ω1 : ↥S1 → Bool, ∑ ω2 : ↥S2 → Bool,
      ((∏ e : ↥S1, if ω1 e then q e.1 else 1 - q e.1) *
       (∏ e : ↥S2, if ω2 e then q e.1 else 1 - q e.1)) * f ω1 ω2 =
    ∑ ω1 : ↥S1 → Bool, (∏ e : ↥S1, if ω1 e then q e.1 else 1 - q e.1) *
      ∑ ω2 : ↥S2 → Bool, (∏ e : ↥S2, if ω2 e then q e.1 else 1 - q e.1) * f ω1 ω2 from
    Finset.sum_congr rfl fun ω1 _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω2 _ => by ring)

/-- `g` independent of coordinate `i` is orthogonal to `etaE q i`. -/
lemma probE_mul_eta_eq_zero {E : Type*} [Fintype E] (q : E → ℝ) (i : E)
    (g : (E → Bool) → ℝ) (hg : ∀ ω b, g (Function.update ω i b) = g ω) :
    probE q (fun ω => g ω * etaE q i ω) = 0 := by
  let p : E → Prop := fun e => e ≠ i
  let g1 : (↥(Finset.univ.filter p) → Bool) → ℝ := fun ω1 =>
    g (fun e => if h : p e then ω1 ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩⟩ else false)
  have hg_eq : ∀ ω : E → Bool, g ω = g1 (fun e => ω e.1) := fun ω => by
    dsimp only [g1]
    have hupd : (fun e : E => if h : p e then ω e else false) = Function.update ω i false := by
      funext e; by_cases h : e = i
      · subst h; simp [p]
      · simp [p, h]
    rw [hupd, hg ω false]
  let ii : ↥(Finset.univ.filter (fun e => ¬p e)) :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_not.mpr rfl⟩⟩
  let hfn : (↥(Finset.univ.filter p) → Bool) → (↥(Finset.univ.filter (fun e => ¬p e)) → Bool) → ℝ :=
    fun ω1 ω2 => g1 ω1 * ((if ω2 ii then (1:ℝ) else 0) - q i)
  have hLHS : (fun ω : E → Bool => g ω * etaE q i ω) =
      (fun ω => hfn (fun e => ω e.1) (fun e => ω e.1)) := by
    funext ω; rw [hg_eq ω]; rfl
  rw [hLHS, probE_split q p hfn]
  refine Finset.sum_eq_zero fun ω1 _ => ?_
  dsimp only [hfn]
  rw [probE_const_mul]
  have hmean : probE (fun e : ↥(Finset.univ.filter (fun e => ¬p e)) => q e.1)
      (fun ω2 => (if ω2 ii then (1:ℝ) else 0) - q i) = 0 := by
    have hprod := probE_prod_indep (fun e : ↥(Finset.univ.filter (fun e => ¬p e)) => q e.1)
      (fun e b => if e = ii then (if b then (1:ℝ) else 0) - q i else 1)
    have hfeq : (fun ω2 : ↥(Finset.univ.filter (fun e => ¬p e)) → Bool => (if ω2 ii then (1:ℝ) else 0) - q i) =
        (fun ω2 => ∏ e, if e = ii then (if ω2 e then (1:ℝ) else 0) - q i else 1) := by
      funext ω2; rw [Finset.prod_ite_eq']; simp
    rw [hfeq, hprod]
    exact Finset.prod_eq_zero (Finset.mem_univ ii) (by simp; ring)
  rw [hmean, mul_zero, mul_zero]

/-- Variance bound for a weighted sum of centered Bernoullis. -/
lemma probE_sq_sum_eta {E : Type*} [Fintype E] {q : E → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (S : Finset E) (a : E → ℝ) :
    probE q (fun ω => (∑ i ∈ S, a i * etaE q i ω) ^ 2) ≤ ∑ i ∈ S, q i * (a i) ^ 2 := by
  have hexp : ∀ ω, (∑ i ∈ S, a i * etaE q i ω) ^ 2 =
      ∑ i ∈ S, ∑ j ∈ S, (a i * a j) * (etaE q i ω * etaE q j ω) := fun ω => by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp, probE_sum, probE_const_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.sum_eq_single i (fun j _ hne => by
    have hz := probE_mul_eta_eq_zero q j (fun ω => etaE q i ω) fun ω b => etaE_update_ne q hne.symm ω b
    rw [hz, mul_zero]) (fun h => absurd hi h)]
  have hsq : probE q (fun ω => etaE q i ω * etaE q i ω) = q i * (1 - q i) := by
    have hval := probE_prod_indep q (fun e b => if e = i then ((if b then (1:ℝ) else 0) - q e) ^ 2 else 1)
    have hfun : (fun ω => etaE q i ω * etaE q i ω) =
        (fun ω => ∏ e : E, if e = i then ((if ω e then (1:ℝ) else 0) - q e) ^ 2 else 1) := by
      funext ω; rw [Finset.prod_ite_eq']; simp [etaE, sq]
    rw [hfun, hval]
    trans ∏ e : E, if e = i then q e * (1 - q e) else 1
    · refine Finset.prod_congr rfl fun e _ => by by_cases h : e = i <;> simp [h]; ring
    · rw [Finset.prod_ite_eq']; simp
  rw [hsq]
  have hqle : q i * (1 - q i) ≤ q i := by nlinarith [(hq i).1, (hq i).2]
  have h := mul_le_mul_of_nonneg_left hqle (sq_nonneg (a i))
  linarith [show a i * a i * (q i * (1 - q i)) = a i ^ 2 * (q i * (1 - q i)) by ring]

/-- Kolmogorov's maximal inequality for initial sums of independent centered Bernoullis. -/
lemma kolmogorov_max_ineq {n : ℕ} {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (a : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    probE q (fun ω =>
      if ∃ k : Fin n, lam ≤ |∑ i ∈ Finset.univ.filter (· ≤ k), a i * etaE q i ω|
      then 1 else 0) ≤ (∑ i : Fin n, q i * (a i) ^ 2) / lam ^ 2 := by
  cases n with
  | zero => simp [probE]
  | succ m =>
    let S : Fin (m + 1) → (Fin (m + 1) → Bool) → ℝ :=
      fun k ω => ∑ i ∈ Finset.univ.filter (· ≤ k), a i * etaE q i ω
    let F : Fin (m + 1) → (Fin (m + 1) → Bool) → ℝ :=
      fun k ω => if lam ≤ |S k ω| ∧ ∀ j : Fin (m + 1), j < k → |S j ω| < lam then 1 else 0
    have hhit_eq : ∀ ω : Fin (m + 1) → Bool,
        (if ∃ k : Fin (m + 1), lam ≤ |S k ω| then (1 : ℝ) else 0) = ∑ k : Fin (m + 1), F k ω := fun ω => by
      by_cases hex : ∃ k : Fin (m + 1), lam ≤ |S k ω|
      · rw [ite_eq_left hex]
        let A : Finset (Fin (m + 1)) := Finset.univ.filter fun k : Fin (m + 1) => lam ≤ |S k ω|
        have hAne : A.Nonempty := by obtain ⟨k, hk⟩ := hex; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
        let k0 : Fin (m + 1) := A.min' hAne
        have hk0_ge : lam ≤ |S k0 ω| := (Finset.mem_filter.mp (Finset.min'_mem A hAne)).2
        have hk0_min : ∀ j : Fin (m + 1), j < k0 → |S j ω| < lam := fun j hj => by
          by_contra hc; push Not at hc
          exact not_le_of_gt hj (Finset.min'_le A j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩))
        symm
        rw [Finset.sum_eq_single k0 (fun k _ hne => by
          dsimp only [F]; rw [ite_eq_right]
          rintro ⟨hkge, hkmin⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · linarith [hk0_min k hlt]
          · linarith [hkmin k0 hgt]) (fun h => absurd (Finset.mem_univ k0) h)]
        dsimp only [F]; exact ite_eq_left ⟨hk0_ge, hk0_min⟩
      · rw [ite_eq_right hex]; symm
        refine Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => hex ⟨k, hk.1⟩
    have hcross : ∀ k : Fin (m + 1),
        probE q (fun ω => F k ω * S k ω * (S (Fin.last m) ω - S k ω)) = 0 := fun k => by
      have hdiff : ∀ ω, S (Fin.last m) ω - S k ω =
          ∑ i ∈ Finset.univ.filter (k < ·), a i * etaE q i ω := fun ω => by
        dsimp only [S]
        have hsub : Finset.univ.filter (· ≤ k) ⊆ Finset.univ.filter (· ≤ Fin.last m) :=
          fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ i, Fin.le_last i⟩
        rw [← Finset.sum_sdiff hsub]
        have hsdiff : Finset.univ.filter (· ≤ Fin.last m) \ Finset.univ.filter (· ≤ k) =
            Finset.univ.filter (k < ·) := by
          ext i; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_last, not_le]
        rw [hsdiff]; ring
      have hsum : (fun ω => F k ω * S k ω * (S (Fin.last m) ω - S k ω)) =
          (fun ω => ∑ i ∈ Finset.univ.filter (k < ·), (F k ω * S k ω * a i) * etaE q i ω) := by
        funext ω; rw [hdiff ω, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, probE_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hki : k < i := (Finset.mem_filter.mp hi).2
      have hind_S : ∀ j : Fin (m + 1), j ≤ k → ∀ ω b, S j (Function.update ω i b) = S j ω := fun j hjk ω b => by
        dsimp only [S]; refine Finset.sum_congr rfl fun r hr => ?_
        have hri : r ≠ i := ne_of_lt (lt_of_le_of_lt ((Finset.mem_filter.mp hr).2.trans hjk) hki)
        exact congrArg (a r * ·) (by simp [etaE, Function.update_of_ne hri])
      refine probE_mul_eta_eq_zero q i (fun ω => F k ω * S k ω * a i) fun ω b => ?_
      have hFk : F k (Function.update ω i b) = F k ω := by
        dsimp only [F]
        congr 1; simp only [eq_iff_iff]
        exact and_congr (by rw [hind_S k le_rfl ω b])
          (forall_congr' fun j => imp_congr_right fun hj => by rw [hind_S j hj.le ω b])
      have hupd_eq : @Function.update (Fin (m + 1)) (fun _ => Bool) (Classical.decEq _) ω i b =
          Function.update ω i b := by funext x; by_cases hx : x = i <;> simp [Function.update, hx]
      rw [hupd_eq]
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·) hFk (hind_S k le_rfl ω b)) rfl
    have hstep : ∀ k : Fin (m + 1), lam ^ 2 * probE q (F k) ≤
        probE q (fun ω => F k ω * (S (Fin.last m) ω) ^ 2) := fun k => by
      have h1 : lam ^ 2 * probE q (F k) ≤ probE q (fun ω => F k ω * (S k ω) ^ 2) := by
        rw [← probE_const_mul]; refine probE_mono hq fun ω => ?_
        dsimp only [F]; split_ifs with h
        · rw [mul_one, one_mul, ← sq_abs (S k ω)]; exact pow_le_pow_left₀ hlam.le h.1 2
        · simp
      have h2 : probE q (fun ω => F k ω * (S k ω) ^ 2) ≤
          probE q (fun ω => F k ω * (S (Fin.last m) ω) ^ 2) := by
        have hle : probE q (fun ω => F k ω * (S k ω) ^ 2 + 2 * (F k ω * S k ω * (S (Fin.last m) ω - S k ω))) ≤
            probE q (fun ω => F k ω * (S (Fin.last m) ω) ^ 2) :=
          probE_mono hq fun ω => by
            have hFnn : 0 ≤ F k ω := by dsimp only [F]; split_ifs <;> norm_num
            nlinarith [sq_nonneg (S (Fin.last m) ω - S k ω)]
        rw [probE_add, probE_const_mul, hcross k, mul_zero, add_zero] at hle
        exact hle
      exact h1.trans h2
    have hsum_le : lam ^ 2 * probE q (fun ω => if ∃ k : Fin (m + 1), lam ≤ |S k ω| then 1 else 0) ≤
        probE q (fun ω => (S (Fin.last m) ω) ^ 2) := by
      have hrew : probE q (fun ω => if ∃ k : Fin (m + 1), lam ≤ |S k ω| then 1 else 0) =
          ∑ k : Fin (m + 1), probE q (F k) := by
        simp_rw [hhit_eq]; exact probE_sum q Finset.univ F
      rw [hrew, Finset.mul_sum]
      calc ∑ k : Fin (m + 1), lam ^ 2 * probE q (F k)
          ≤ ∑ k : Fin (m + 1), probE q (fun ω => F k ω * (S (Fin.last m) ω) ^ 2) :=
            Finset.sum_le_sum fun k _ => hstep k
        _ = probE q (fun ω => (∑ k : Fin (m + 1), F k ω) * (S (Fin.last m) ω) ^ 2) := by
            rw [← probE_sum]; congr 1; funext ω; rw [Finset.sum_mul]
        _ ≤ probE q (fun ω => (S (Fin.last m) ω) ^ 2) :=
            probE_mono hq fun ω => by
              rw [← hhit_eq ω]; split_ifs <;> nlinarith [sq_nonneg (S (Fin.last m) ω)]
    have hvar : probE q (fun ω => (S (Fin.last m) ω) ^ 2) ≤ ∑ i : Fin (m + 1), q i * (a i) ^ 2 := by
      have hS_eq : ∀ ω, S (Fin.last m) ω = ∑ i : Fin (m + 1), a i * etaE q i ω := fun ω => by
        dsimp only [S]; congr 1; ext i; simp [Fin.le_last]
      simp_rw [hS_eq]
      exact probE_sq_sum_eta hq Finset.univ a
    rw [le_div_iff₀ (sq_pos_of_pos hlam)]; linarith

/-- Standalone Bernstein upper tail for centered Bernoullis. -/
private lemma bernstein_upper {E : Type*} [Fintype E] {q : E → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (w : E → ℝ) {lam t : ℝ}
    (hlam : 0 < lam) (hbd : ∀ e, |lam * w e| ≤ 1) :
    probE q (fun ω => if t ≤ ∑ e : E, w e * etaE q e ω then 1 else 0) ≤
      Real.exp (lam ^ 2 * (∑ e : E, q e * (w e) ^ 2) - lam * t) := by
  have h1 : probE q (fun ω => if t ≤ ∑ e : E, w e * etaE q e ω then 1 else 0) ≤
      probE q (fun ω => Real.exp (lam * ∑ e : E, w e * etaE q e ω)) / Real.exp (lam * t) :=
    (probE_mono hq fun ω => by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 hlam.le)) h2
      · norm_num
      · exact le_rfl).trans
      (probE_markov hq (fun _ => (Real.exp_pos _).le) (Real.exp_pos _))
  have hmgf : probE q (fun ω => Real.exp (lam * ∑ e : E, w e * etaE q e ω)) ≤
      Real.exp (lam ^ 2 * ∑ e : E, q e * (w e) ^ 2) := by
    have hrew : (fun ω : E → Bool => Real.exp (lam * ∑ e : E, w e * etaE q e ω)) =
        (fun ω => ∏ e : E, Real.exp (lam * w e * ((if ω e then (1:ℝ) else 0) - q e))) := by
      funext ω; rw [← Real.exp_sum, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun e _ => by dsimp only [etaE]; ring
    rw [hrew, probE_prod_indep q (fun e b => Real.exp (lam * w e * ((if b then (1:ℝ) else 0) - q e))),
      Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun e _ => add_nonneg (mul_nonneg (hq e).1 (Real.exp_pos _).le)
      (mul_nonneg (by linarith [(hq e).2]) (Real.exp_pos _).le)) fun e _ => ?_
    set x : ℝ := lam * w e
    have hx : |x| ≤ 1 := hbd e
    have hfact : q e * Real.exp (x * (1 - q e)) + (1 - q e) * Real.exp (x * (0 - q e)) =
        Real.exp (-x * q e) * (1 + q e * (Real.exp x - 1)) := by
      rw [show x * (1 - q e) = -x * q e + x by ring, Real.exp_add,
        show x * (0 - q e) = -x * q e by ring]; ring
    have heq1 : q e * Real.exp (lam * w e * ((if true then (1:ℝ) else 0) - q e)) +
        (1 - q e) * Real.exp (lam * w e * ((if false then (1:ℝ) else 0) - q e)) =
        Real.exp (-x * q e) * (1 + q e * (Real.exp x - 1)) := by
      simpa [x] using hfact
    rw [heq1]
    have h1u : 1 + q e * (Real.exp x - 1) ≤ Real.exp (q e * (Real.exp x - 1)) := by
      linarith [Real.add_one_le_exp (q e * (Real.exp x - 1))]
    have hquad : Real.exp x - 1 - x ≤ x ^ 2 := by
      have hb := Real.exp_bound hx (n := 2) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
        div_one] at hb
      have h2 := (abs_le.mp hb).2
      have habs : |x| ^ 2 = x ^ 2 := sq_abs x
      rw [habs] at h2
      norm_num at h2
      nlinarith [sq_nonneg x]
    calc Real.exp (-x * q e) * (1 + q e * (Real.exp x - 1))
        ≤ Real.exp (-x * q e) * Real.exp (q e * (Real.exp x - 1)) :=
          mul_le_mul_of_nonneg_left h1u (Real.exp_pos _).le
      _ = Real.exp (q e * (Real.exp x - 1 - x)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (lam ^ 2 * (q e * (w e) ^ 2)) :=
          Real.exp_le_exp.mpr (by
            have := mul_le_mul_of_nonneg_left hquad (hq e).1
            dsimp only [x] at this; linarith)
  exact (h1.trans (div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le)).trans_eq (Real.exp_sub _ _).symm

/-- Two-sided Bernstein inequality for centered Bernoullis. -/
lemma bernstein_abs_tail {E : Type*} [Fintype E] {q : E → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (w : E → ℝ) {b V t : ℝ}
    (hb : 0 < b) (hw : ∀ e, |w e| ≤ b) (hV : 0 ≤ V) (hsum : ∑ e : E, q e * (w e) ^ 2 ≤ V)
    (ht : 0 ≤ t) :
    probE q (fun ω => if t ≤ |∑ e : E, w e * etaE q e ω| then 1 else 0) ≤
      2 * Real.exp (-min (t ^ 2 / (4 * V)) (t / (2 * b))) := by
  have hside : ∀ f : E → ℝ, (∀ e, |f e| ≤ b) → (∑ e : E, q e * (f e) ^ 2 ≤ V) →
      probE q (fun ω => if t ≤ ∑ e : E, f e * etaE q e ω then 1 else 0) ≤
        Real.exp (-min (t ^ 2 / (4 * V)) (t / (2 * b))) := fun f hf hVf => by
    by_cases ht0 : t = 0
    · subst ht0; simp; exact probE_mono hq (fun ω => by split_ifs <;> norm_num) |>.trans_eq (probE_one q)
    have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    by_cases hV0 : V = 0
    · subst hV0
      have hlam := bernstein_upper hq f (lam := 1 / b) (t := t) (by positivity) fun e => by
        rw [abs_mul, abs_of_pos (by positivity), one_div_mul_eq_div]; exact (div_le_one hb).mpr (hf e)
      refine hlam.trans (Real.exp_le_exp.mpr ?_)
      have hs0 : ∑ e : E, q e * (f e) ^ 2 = 0 := le_antisymm hVf (Finset.sum_nonneg fun e _ => mul_nonneg (hq e).1 (sq_nonneg _))
      rw [hs0, mul_zero, zero_sub, show t ^ 2 / (4 * 0) = 0 by simp, min_eq_left (by positivity)]
      linarith [show 0 ≤ (1 / b) * t by positivity]
    have hV_pos : 0 < V := lt_of_le_of_ne hV (Ne.symm hV0)
    set lam : ℝ := min (1 / b) (t / (2 * V))
    have hlam_pos : 0 < lam := lt_min (by positivity) (by positivity)
    have hbd : ∀ e, |lam * f e| ≤ 1 := fun e => by
      rw [abs_mul, abs_of_pos hlam_pos]
      exact (mul_le_mul (min_le_left _ _) (hf e) (abs_nonneg _) (by positivity)).trans_eq (one_div_mul_cancel hb.ne')
    refine (bernstein_upper hq f hlam_pos hbd).trans (Real.exp_le_exp.mpr ?_)
    have hlamV : lam ^ 2 * ∑ e : E, q e * (f e) ^ 2 ≤ lam ^ 2 * V := mul_le_mul_of_nonneg_left hVf (sq_nonneg _)
    rcases le_total (t / (2 * V)) (1 / b) with hcase | hcase
    · have hleq : lam = t / (2 * V) := min_eq_right hcase
      have hmin : min (t ^ 2 / (4 * V)) (t / (2 * b)) = t ^ 2 / (4 * V) := min_eq_left (by
        have := mul_le_mul_of_nonneg_left hcase (by linarith : 0 ≤ t / 2)
        have hl : t / 2 * (t / (2 * V)) = t ^ 2 / (4 * V) := by ring
        have hr : t / 2 * (1 / b) = t / (2 * b) := by ring
        linarith)
      rw [hmin]; rw [hleq] at hlamV ⊢
      have : (t / (2 * V)) ^ 2 * V - (t / (2 * V)) * t = -(t ^ 2 / (4 * V)) := by field_simp [hV_pos.ne']; ring
      linarith
    · have hleq : lam = 1 / b := min_eq_left hcase
      have hmin : min (t ^ 2 / (4 * V)) (t / (2 * b)) = t / (2 * b) := min_eq_right (by
        have := mul_le_mul_of_nonneg_left hcase (by linarith : 0 ≤ t / 2)
        have hl : t / 2 * (t / (2 * V)) = t ^ 2 / (4 * V) := by ring
        have hr : t / 2 * (1 / b) = t / (2 * b) := by ring
        linarith)
      rw [hmin]; rw [hleq] at hlamV ⊢
      have hV_le : (1 / b) * V ≤ t / 2 := by
        have h1 := mul_le_mul_of_nonneg_right hcase hV_pos.le
        rw [show t / (2 * V) * V = t / 2 by field_simp [hV_pos.ne']] at h1; exact h1
      have hsqV : (1 / b) ^ 2 * V ≤ (1 / b) * (t / 2) := by
        rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left hV_le (by positivity)
      linarith [show -(t / (2 * b)) = (1 / b) * (t / 2) - (1 / b) * t by ring]
  have h1 := hside w hw hsum
  have h2 := hside (fun e => -w e) (fun e => by simpa using hw e) (by simpa using hsum)
  have hle : probE q (fun ω => if t ≤ |∑ e : E, w e * etaE q e ω| then 1 else 0) ≤
      probE q (fun ω => (if t ≤ ∑ e : E, w e * etaE q e ω then 1 else 0) +
        (if t ≤ ∑ e : E, (-w e) * etaE q e ω then 1 else 0)) :=
    probE_mono hq fun ω => by
      have hneg : ∑ e : E, (-w e) * etaE q e ω = -(∑ e : E, w e * etaE q e ω) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun e _ => by ring
      rw [hneg]
      by_cases h : t ≤ |∑ e : E, w e * etaE q e ω|
      · rcases le_abs.mp h with hpos | hneg'
        · simp [h, hpos]; split_ifs <;> norm_num
        · simp [h, hneg']; split_ifs <;> norm_num
      · simp [h]; positivity
  rw [probE_add] at hle; linarith

/-- `L^{2m}` moment bound for a linear sum of independent centered Bernoullis, from Bernstein. -/
lemma probE_bernstein_Lp {E : Type*} [Fintype E] {q : E → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (w : E → ℝ) {b V : ℝ}
    (hb : 0 ≤ b) (hw : ∀ e, |w e| ≤ b) (hV : 0 ≤ V) (hsum : ∑ e : E, q e * (w e) ^ 2 ≤ V)
    {m : ℕ} (hm : 1 ≤ m) :
    (probE q (fun ω => (∑ e : E, w e * etaE q e ω) ^ (2 * m))) ^ (1 / (2 * (m : ℝ))) ≤
      8 * (Real.sqrt (2 * (m : ℝ) * V) + 2 * (m : ℝ) * b) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set u : ℝ := Real.sqrt (2 * (m : ℝ) * V) + 2 * (m : ℝ) * b
  by_cases hb0 : b = 0
  · subst hb0
    have hw0 : ∀ e, w e = 0 := fun e => abs_nonpos_iff.mp (hw e)
    simp only [hw0, zero_mul, Finset.sum_const_zero, zero_pow (by omega : 2 * m ≠ 0)]
    rw [show probE q (fun _ => (0 : ℝ)) = 0 by simp [probE], Real.zero_rpow (by positivity)]
    positivity
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hu_pos : 0 < u := by dsimp only [u]; linarith [Real.sqrt_nonneg (2 * (m : ℝ) * V), mul_pos (by linarith : 0 < 2 * (m : ℝ)) hb_pos]
  let S : (E → Bool) → ℝ := fun ω => ∑ e : E, w e * etaE q e ω
  let J : ℕ := ⌈(Fintype.card E : ℝ) * b / (4 * u)⌉₊ + 1
  have hS_bd : ∀ ω, |S ω| ≤ 4 * (J : ℝ) * u := fun ω => by
    have h1 : |S ω| ≤ (Fintype.card E : ℝ) * b := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ e : E, |w e * etaE q e ω| ≤ ∑ _e : E, b := Finset.sum_le_sum fun e _ => by
            rw [abs_mul]
            have heta : |etaE q e ω| ≤ 1 := by
              unfold etaE; cases ω e
              · simp [abs_of_nonneg (hq e).1]; exact (hq e).2
              · simp [abs_of_nonneg (by linarith [(hq e).2] : 0 ≤ 1 - q e)]; linarith [(hq e).1]
            exact mul_le_of_le_one_right (abs_nonneg _) heta |>.trans (hw e)
        _ = (Fintype.card E : ℝ) * b := by simp
    have h2 : (Fintype.card E : ℝ) * b ≤ 4 * (J : ℝ) * u := by
      have hc := Nat.le_ceil ((Fintype.card E : ℝ) * b / (4 * u))
      rw [div_le_iff₀ (by positivity)] at hc
      have hJ : (⌈(Fintype.card E : ℝ) * b / (4 * u)⌉₊ : ℝ) ≤ (J : ℝ) := by dsimp only [J]; push_cast; linarith
      nlinarith
    exact h1.trans h2
  have hshell : ∀ ω, (S ω) ^ (2 * m) ≤ (4 * u) ^ (2 * m) +
      ∑ j ∈ Finset.Icc 1 J, (4 * ((j + 1 : ℕ) : ℝ) * u) ^ (2 * m) *
        (if 4 * (j : ℝ) * u ≤ |S ω| then 1 else 0) := fun ω => by
    have heven : (S ω) ^ (2 * m) = |S ω| ^ (2 * m) := by rw [pow_mul, pow_mul, sq_abs]
    rw [heven]
    by_cases h0 : |S ω| < 4 * u
    · calc |S ω| ^ (2 * m) ≤ (4 * u) ^ (2 * m) := pow_le_pow_left₀ (abs_nonneg _) h0.le _
        _ ≤ _ := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => by split_ifs <;> positivity)
    · push Not at h0
      let j : ℕ := ⌊|S ω| / (4 * u)⌋₊
      have hj1 : 1 ≤ j := Nat.le_floor ((one_le_div (by positivity)).mpr h0)
      have hjJ : j ≤ J := Nat.floor_le_of_le ((div_le_iff₀ (by positivity : (0 : ℝ) < 4 * u)).mpr (by linarith [hS_bd ω]))
      have hjl : 4 * (j : ℝ) * u ≤ |S ω| := by
        have := Nat.floor_le (div_nonneg (abs_nonneg (S ω)) (by positivity : 0 ≤ 4 * u))
        rw [le_div_iff₀ (by positivity)] at this; linarith
      have hjr : |S ω| ≤ 4 * ((j + 1 : ℕ) : ℝ) * u := by
        have := (Nat.lt_floor_add_one (|S ω| / (4 * u))).le
        rw [div_le_iff₀ (by positivity)] at this; push_cast at this ⊢; linarith
      have hmem : j ∈ Finset.Icc 1 J := Finset.mem_Icc.mpr ⟨hj1, hjJ⟩
      calc |S ω| ^ (2 * m) ≤ (4 * ((j + 1 : ℕ) : ℝ) * u) ^ (2 * m) * 1 := by
            rw [mul_one]; exact pow_le_pow_left₀ (abs_nonneg _) hjr _
        _ ≤ ∑ k ∈ Finset.Icc 1 J, (4 * ((k + 1 : ℕ) : ℝ) * u) ^ (2 * m) *
              (if 4 * (k : ℝ) * u ≤ |S ω| then 1 else 0) :=
            Finset.single_le_sum (f := fun k : ℕ => (4 * ((k + 1 : ℕ) : ℝ) * u) ^ (2 * m) *
              (if 4 * (k : ℝ) * u ≤ |S ω| then 1 else 0)) (fun k _ => by split_ifs <;> positivity) hmem
              |> fun h => by simpa [hjl] using h
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have htail : ∀ j : ℕ, 1 ≤ j →
      probE q (fun ω => if 4 * (j : ℝ) * u ≤ |S ω| then 1 else 0) ≤ 2 * Real.exp (-4 * (j : ℝ) * (m : ℝ)) :=
    fun j hj => by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      have hb_part : 4 * (j : ℝ) * (m : ℝ) ≤ 4 * (j : ℝ) * u / (2 * b) := by
        rw [le_div_iff₀ (by positivity)]
        have : 2 * (m : ℝ) * b ≤ u := by dsimp only [u]; linarith [Real.sqrt_nonneg (2 * (m : ℝ) * V)]
        nlinarith
      by_cases hV0 : V = 0
      · have hs0 : ∑ e : E, q e * (w e) ^ 2 = 0 :=
          le_antisymm (by rwa [hV0] at hsum) (Finset.sum_nonneg fun e _ => mul_nonneg (hq e).1 (sq_nonneg _))
        have hside0 : ∀ f : E → ℝ, (∀ e, |f e| ≤ b) → ∑ e : E, q e * (f e) ^ 2 = 0 →
            probE q (fun ω => if 4 * (j : ℝ) * u ≤ ∑ e : E, f e * etaE q e ω then 1 else 0) ≤
              Real.exp (-4 * (j : ℝ) * (m : ℝ)) := fun f hf hsf => by
          have hu1 := bernstein_upper hq f (lam := 1 / b) (t := 4 * (j : ℝ) * u) (by positivity) fun e => by
            rw [abs_mul, abs_of_pos (by positivity), one_div_mul_eq_div]
            exact (div_le_one hb_pos).mpr (hf e)
          rw [hsf, mul_zero, zero_sub] at hu1
          refine hu1.trans (Real.exp_le_exp.mpr ?_)
          have : 4 * (j : ℝ) * (m : ℝ) ≤ (1 / b) * (4 * (j : ℝ) * u) := by
            have := mul_le_mul_of_nonneg_left (show 2 * (m : ℝ) * b ≤ u by dsimp only [u]; linarith [Real.sqrt_nonneg (2 * (m : ℝ) * V)]) (by positivity : 0 ≤ 4 * (j : ℝ))
            rw [one_div_mul_eq_div, le_div_iff₀ hb_pos]; nlinarith
          linarith
        have h1 := hside0 w hw hs0
        have h2 := hside0 (fun e => -w e) (fun e => by simpa using hw e) (by simpa using hs0)
        have hle : probE q (fun ω => if 4 * (j : ℝ) * u ≤ |S ω| then 1 else 0) ≤
            probE q (fun ω => (if 4 * (j : ℝ) * u ≤ ∑ e : E, w e * etaE q e ω then 1 else 0) +
              (if 4 * (j : ℝ) * u ≤ ∑ e : E, (-w e) * etaE q e ω then 1 else 0)) :=
          probE_mono hq fun ω => by
            have hneg : ∑ e : E, (-w e) * etaE q e ω = -(S ω) := by
              dsimp only [S]; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun e _ => by ring
            rw [hneg]
            by_cases h : 4 * (j : ℝ) * u ≤ |S ω|
            · rcases le_abs.mp h with hp | hn
              · simp [h]; split_ifs <;> norm_num
              · simp [h, hn]; split_ifs <;> norm_num
            · simp [h]; positivity
        rw [probE_add] at hle; linarith
      · have hV_pos : 0 < V := lt_of_le_of_ne hV (Ne.symm hV0)
        refine (bernstein_abs_tail hq w hb_pos hw hV hsum (by positivity)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
        have hV_part : 4 * (j : ℝ) * (m : ℝ) ≤ (4 * (j : ℝ) * u) ^ 2 / (4 * V) := by
          rw [le_div_iff₀ (by positivity)]
          have hu2 : 2 * (m : ℝ) * V ≤ u ^ 2 := by
            rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 * (m : ℝ) * V)]
            exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp only [u]; linarith [mul_pos (by linarith : 0 < 2 * (m : ℝ)) hb_pos]) 2
          have h16 := mul_le_mul_of_nonneg_left hu2 (by positivity : 0 ≤ 16 * (j : ℝ) ^ 2)
          have hjj : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
          have hmj : 16 * (j : ℝ) * (m : ℝ) * V ≤ 32 * (j : ℝ) ^ 2 * (m : ℝ) * V := by
            have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ 2 * (j : ℝ) ^ 2 by linarith) hm_pos.le) hV_pos.le
            linarith
          linarith [show (4 * (j : ℝ) * u) ^ 2 = 16 * (j : ℝ) ^ 2 * u ^ 2 by ring,
            show 16 * (j : ℝ) ^ 2 * (2 * (m : ℝ) * V) = 32 * (j : ℝ) ^ 2 * (m : ℝ) * V by ring]
        linarith [neg_le_neg (le_min hV_part hb_part)]
  have hmom : probE q (fun ω => (S ω) ^ (2 * m)) ≤ (8 * u) ^ (2 * m) := by
    calc probE q (fun ω => (S ω) ^ (2 * m))
        ≤ (4 * u) ^ (2 * m) + ∑ j ∈ Finset.Icc 1 J, (4 * ((j + 1 : ℕ) : ℝ) * u) ^ (2 * m) *
            (2 * Real.exp (-4 * (j : ℝ) * (m : ℝ))) := by
          refine (probE_mono hq hshell).trans ?_
          rw [probE_add, show probE q (fun _ => (4 * u) ^ (2 * m)) = (4 * u) ^ (2 * m) by
            rw [show (fun _ : E → Bool => (4 * u) ^ (2 * m)) = fun _ => (4 * u) ^ (2 * m) * 1 by simp,
              probE_const_mul, probE_one, mul_one], probE_sum]
          gcongr with j hj
          rw [probE_const_mul]
          exact mul_le_mul_of_nonneg_left (htail j (Finset.mem_Icc.mp hj).1) (by positivity)
      _ ≤ (4 * u) ^ (2 * m) * (1 + 2 * ∑ j ∈ Finset.Icc 1 J, Real.exp (-2 * (j : ℝ))) := by
          have hterm : ∀ j ∈ Finset.Icc 1 J,
              (4 * ((j + 1 : ℕ) : ℝ) * u) ^ (2 * m) * (2 * Real.exp (-4 * (j : ℝ) * (m : ℝ))) ≤
              (4 * u) ^ (2 * m) * (2 * Real.exp (-2 * (j : ℝ))) := fun j hj => by
            have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
            have hjp : ((j + 1 : ℕ) : ℝ) ≤ Real.exp (j : ℝ) := by
              push_cast; linarith [Real.add_one_le_exp (j : ℝ)]
            have hpow_j : (((j + 1 : ℕ) : ℝ)) ^ (2 * m) ≤ Real.exp (2 * (j : ℝ) * (m : ℝ)) := by
              calc _ ≤ (Real.exp (j : ℝ)) ^ (2 * m) := pow_le_pow_left₀ (by positivity) hjp _
                _ = Real.exp (2 * (j : ℝ) * (m : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
            calc (4 * ((j + 1 : ℕ) : ℝ) * u) ^ (2 * m) * (2 * Real.exp (-4 * (j : ℝ) * (m : ℝ)))
                = (4 * u) ^ (2 * m) * 2 * ((((j + 1 : ℕ) : ℝ)) ^ (2 * m) * Real.exp (-4 * (j : ℝ) * (m : ℝ))) := by
                  rw [show 4 * ((j + 1 : ℕ) : ℝ) * u = (4 * u) * ((j + 1 : ℕ) : ℝ) by ring, mul_pow]; ring
              _ ≤ (4 * u) ^ (2 * m) * 2 * (Real.exp (2 * (j : ℝ) * (m : ℝ)) * Real.exp (-4 * (j : ℝ) * (m : ℝ))) := by gcongr
              _ = (4 * u) ^ (2 * m) * (2 * Real.exp (-2 * (j : ℝ) * (m : ℝ))) := by
                  rw [← Real.exp_add]; ring_nf
              _ ≤ (4 * u) ^ (2 * m) * (2 * Real.exp (-2 * (j : ℝ))) := by
                  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
                  have hexp : Real.exp (-2 * (j : ℝ) * (m : ℝ)) ≤ Real.exp (-2 * (j : ℝ)) :=
                    Real.exp_le_exp.mpr (by nlinarith)
                  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by norm_num)) (by positivity)
          have hs := Finset.sum_le_sum hterm
          rw [← Finset.mul_sum, ← Finset.mul_sum] at hs; linarith
      _ ≤ (4 * u) ^ (2 * m) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hr : Real.exp (-2 : ℝ) ≤ 1 / 3 := by
            rw [Real.exp_neg, one_div]; refine inv_anti₀ (by norm_num) ?_
            have h2 := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 2 by norm_num) 3
            norm_num [Finset.sum_range_succ, Nat.factorial] at h2; linarith
          have hgeom : ∑ j ∈ Finset.Icc 1 J, Real.exp (-2 * (j : ℝ)) ≤ 1 / 2 := by
            have hrew : ∑ j ∈ Finset.Icc 1 J, Real.exp (-2 * (j : ℝ)) =
                ∑ i ∈ Finset.range J, (Real.exp (-2 : ℝ)) ^ (i + 1) := by
              rw [show Finset.Icc 1 J = (Finset.range J).image (fun i => i + 1) by
                ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
                exact ⟨fun ⟨h1, h2⟩ => ⟨j - 1, by omega, by omega⟩, fun ⟨i, hi, h⟩ => by omega⟩,
                Finset.sum_image (fun a _ b _ h => by omega)]
              refine Finset.sum_congr rfl fun i _ => by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
            rw [hrew]
            calc ∑ i ∈ Finset.range J, (Real.exp (-2 : ℝ)) ^ (i + 1)
                ≤ ∑ i ∈ Finset.range J, (1 / 3 : ℝ) ^ (i + 1) := Finset.sum_le_sum fun i _ =>
                  pow_le_pow_left₀ (Real.exp_pos _).le hr _
              _ = (1 / 3 : ℝ) * ∑ i ∈ Finset.range J, (1 / 3 : ℝ) ^ i := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
              _ = (1 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ J) := by
                  rw [geom_sum_eq (by norm_num : (1 / 3 : ℝ) ≠ 1)]; ring
              _ ≤ 1 / 2 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) J]
          linarith
      _ ≤ (8 * u) ^ (2 * m) := by
          rw [show 8 * u = 2 * (4 * u) by ring, mul_pow]
          have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
            simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ 2 * m)
          have h4u : 0 ≤ (4 * u) ^ (2 * m) := pow_nonneg (by positivity) _
          calc 4 ^ (2 * m) * u ^ (2 * m) * 2 = (4 * u) ^ (2 * m) * 2 := by rw [← mul_pow]
            _ = 2 * (4 * u) ^ (2 * m) := mul_comm _ _
            _ ≤ (2 : ℝ) ^ (2 * m) * (4 * u) ^ (2 * m) := mul_le_mul_of_nonneg_right h2le h4u
            _ = (2 * (4 * u)) ^ (2 * m) := (mul_pow 2 (4 * u) (2 * m)).symm
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  calc (probE q (fun ω => (S ω) ^ (2 * m))) ^ (1 / (2 * (m : ℝ)))
      ≤ ((8 * u) ^ (2 * m)) ^ (1 / (2 * (m : ℝ))) :=
        Real.rpow_le_rpow (probE_nonneg hq fun ω => by rw [pow_mul]; positivity) hmom (by positivity)
    _ = 8 * u := by
        rw [← Real.rpow_natCast (8 * u) (2 * m), ← Real.rpow_mul (by positivity)]
        push_cast; rw [mul_one_div_cancel h2m_pos.ne', Real.rpow_one]

/-- `L^p` norm on `(E → Bool)` under `probE q`. -/
def lpNorm {E : Type*} [Fintype E] (q : E → ℝ) (m : ℕ) (f : (E → Bool) → ℝ) : ℝ :=
  (probE q (fun ω => (f ω) ^ (2 * m))) ^ (1 / (2 * (m : ℝ)))

lemma lpNorm_nonneg {E : Type*} [Fintype E] {q : E → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (m : ℕ) (f : (E → Bool) → ℝ) : 0 ≤ lpNorm q m f :=
  Real.rpow_nonneg (probE_nonneg hq fun ω => by rw [pow_mul]; positivity) _

lemma lpNorm_const_mul {E : Type*} [Fintype E] {q : E → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) (c : ℝ) (f : (E → Bool) → ℝ) :
    lpNorm q m (fun ω => c * f ω) = |c| * lpNorm q m f := by
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  unfold lpNorm
  have heq : (fun ω => (c * f ω) ^ (2 * m)) = fun ω => |c| ^ (2 * m) * (f ω) ^ (2 * m) := by
    funext ω; rw [mul_pow]; congr 1; rw [pow_mul, pow_mul, sq_abs]
  rw [heq, probE_const_mul, Real.mul_rpow (by positivity) (probE_nonneg hq fun ω => by rw [pow_mul]; positivity),
    ← Real.rpow_natCast |c| (2 * m), ← Real.rpow_mul (abs_nonneg c)]
  push_cast; rw [mul_one_div_cancel hm_pos.ne', Real.rpow_one]

lemma lpNorm_add_le {E : Type*} [Fintype E] {q : E → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) (f g : (E → Bool) → ℝ) :
    lpNorm q m (fun ω => f ω + g ω) ≤ lpNorm q m f + lpNorm q m g := by
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hp1 : (1 : ℝ) < 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  set p : ℝ := 2 * (m : ℝ)
  set r : ℝ := Real.conjExponent p
  have hconj : Real.HolderConjugate p r := Real.HolderConjugate.conjExponent hp1
  have hr_eq : r = p / (p - 1) := rfl
  have hwt_nn : ∀ ω : E → Bool, 0 ≤ ∏ e : E, if ω e then q e else 1 - q e := fun ω =>
    Finset.prod_nonneg fun e _ => by cases ω e; simp; linarith [(hq e).2]; simp; exact (hq e).1
  have hr_pos : 0 < r := by rw [hr_eq]; exact div_pos (by linarith) (by linarith)
  have h1pr : 1 / p + 1 / r = 1 := by
    rw [hr_eq]; field_simp [h2m_pos.ne', show p - 1 ≠ 0 by linarith]; ring
  have hholder : ∀ (u : (E → Bool) → ℝ),
      probE q (fun ω => |u ω| * |f ω + g ω| ^ (2 * m - 1)) ≤
      lpNorm q m u * (probE q (fun ω => (f ω + g ω) ^ (2 * m))) ^ (1 / r) := fun u => by
    let a : (E → Bool) → ℝ := fun ω => (∏ e : E, if ω e then q e else 1 - q e) ^ (1 / p) * |u ω|
    let b : (E → Bool) → ℝ := fun ω => (∏ e : E, if ω e then q e else 1 - q e) ^ (1 / r) * |f ω + g ω| ^ (2 * m - 1)
    have hh := Real.inner_le_Lp_mul_Lq (s := Finset.univ) a b hconj
    have hL : ∑ ω : E → Bool, a ω * b ω = probE q (fun ω => |u ω| * |f ω + g ω| ^ (2 * m - 1)) := by
      unfold probE; refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp only [a, b]
      have hpr : (∏ e : E, if ω e then q e else 1 - q e) ^ (1 / p) *
          (∏ e : E, if ω e then q e else 1 - q e) ^ (1 / r) = ∏ e : E, if ω e then q e else 1 - q e := by
        rw [← Real.rpow_add_of_nonneg (hwt_nn ω) (by positivity) (by positivity), h1pr, Real.rpow_one]
      calc _ = ((∏ e : E, if ω e then q e else 1 - q e) ^ (1 / p) *
              (∏ e : E, if ω e then q e else 1 - q e) ^ (1 / r)) * (|u ω| * |f ω + g ω| ^ (2 * m - 1)) := by ring
        _ = _ := by rw [hpr]
    have hR1 : (∑ ω : E → Bool, |a ω| ^ p) ^ (1 / p) = lpNorm q m u := by
      unfold lpNorm probE; congr 1; refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp only [a]; rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hwt_nn ω) _) (abs_nonneg _)),
        Real.mul_rpow (Real.rpow_nonneg (hwt_nn ω) _) (abs_nonneg _),
        ← Real.rpow_mul (hwt_nn ω), one_div_mul_cancel h2m_pos.ne', Real.rpow_one,
        show p = ((2 * m : ℕ) : ℝ) by dsimp only [p]; push_cast; ring,
        Real.rpow_natCast, pow_mul, pow_mul, sq_abs]
    have hR2 : (∑ ω : E → Bool, |b ω| ^ r) ^ (1 / r) = (probE q (fun ω => (f ω + g ω) ^ (2 * m))) ^ (1 / r) := by
      unfold probE; congr 1; refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp only [b]; rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hwt_nn ω) _) (by positivity)),
        Real.mul_rpow (Real.rpow_nonneg (hwt_nn ω) _) (by positivity),
        ← Real.rpow_mul (hwt_nn ω), one_div_mul_cancel hr_pos.ne', Real.rpow_one,
        ← Real.rpow_natCast |f ω + g ω| (2 * m - 1), ← Real.rpow_mul (abs_nonneg _)]
      have hexp : ((2 * m - 1 : ℕ) : ℝ) * r = ((2 * m : ℕ) : ℝ) := by
        rw [hr_eq]; dsimp only [p]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast
        field_simp [show 2 * (m : ℝ) - 1 ≠ 0 by linarith]
      rw [hexp, Real.rpow_natCast, pow_mul, pow_mul, sq_abs]
    rw [hL, hR1, hR2] at hh; exact hh
  have hmain : probE q (fun ω => (f ω + g ω) ^ (2 * m)) ≤
      (lpNorm q m f + lpNorm q m g) * (probE q (fun ω => (f ω + g ω) ^ (2 * m))) ^ (1 / r) := by
    have hpt : ∀ ω, (f ω + g ω) ^ (2 * m) ≤
        |f ω| * |f ω + g ω| ^ (2 * m - 1) + |g ω| * |f ω + g ω| ^ (2 * m - 1) := fun ω => by
      have h1 : (f ω + g ω) ^ (2 * m) = |f ω + g ω| * |f ω + g ω| ^ (2 * m - 1) := by
        rw [show (f ω + g ω) ^ (2 * m) = |f ω + g ω| ^ (2 * m) by rw [pow_mul, pow_mul, sq_abs],
          ← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega]
      rw [h1, ← add_mul]
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
    calc probE q (fun ω => (f ω + g ω) ^ (2 * m))
        ≤ probE q (fun ω => |f ω| * |f ω + g ω| ^ (2 * m - 1)) +
          probE q (fun ω => |g ω| * |f ω + g ω| ^ (2 * m - 1)) :=
          (probE_mono hq hpt).trans_eq (probE_add _ _ _)
      _ ≤ _ := by linarith [hholder f, hholder g]
  set S : ℝ := probE q (fun ω => (f ω + g ω) ^ (2 * m))
  have hS_nn : 0 ≤ S := probE_nonneg hq fun ω => by rw [pow_mul]; positivity
  by_cases hS0 : S = 0
  · change S ^ (1 / p) ≤ _
    rw [hS0, Real.zero_rpow (by positivity)]
    exact add_nonneg (lpNorm_nonneg hq m f) (lpNorm_nonneg hq m g)
  have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
  have hsplit : S = S ^ (1 / p) * S ^ (1 / r) := by
    rw [← Real.rpow_add hS_pos, h1pr, Real.rpow_one]
  change S ^ (1 / p) ≤ _
  have hmain' : S ^ (1 / p) * S ^ (1 / r) ≤ (lpNorm q m f + lpNorm q m g) * S ^ (1 / r) := by
    rwa [← hsplit]
  exact le_of_mul_le_mul_right hmain' (Real.rpow_pos_of_pos hS_pos _)

lemma lpNorm_sum_le {E ι : Type*} [Fintype E] {q : E → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) (s : Finset ι) (f : ι → (E → Bool) → ℝ) :
    lpNorm q m (fun ω => ∑ i ∈ s, f i ω) ≤ ∑ i ∈ s, lpNorm q m (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    unfold lpNorm; simp only [Finset.sum_empty, zero_pow (by omega : 2 * m ≠ 0)]
    rw [show probE q (fun _ => (0 : ℝ)) = 0 by simp [probE], Real.zero_rpow (by positivity)]
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (lpNorm_add_le hq hm _ _).trans (add_le_add le_rfl ih)

lemma lpNorm_mono_abs {E : Type*} [Fintype E] {q : E → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    {m : ℕ} (f g : (E → Bool) → ℝ) (h : ∀ ω, |f ω| ≤ |g ω|) :
    lpNorm q m f ≤ lpNorm q m g :=
  Real.rpow_le_rpow (probE_nonneg hq fun ω => by rw [pow_mul]; positivity)
    (probE_mono hq fun ω => by
      rw [pow_mul, pow_mul, ← sq_abs (f ω), ← sq_abs (g ω)]
      exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) (h ω) 2) m)
    (by positivity)

lemma lpNorm_markov {E : Type*} [Fintype E] {q : E → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) (f : (E → Bool) → ℝ) {t : ℝ} (ht : 0 < t) :
    probE q (fun ω => if t ≤ |f ω| then 1 else 0) ≤ (lpNorm q m f / t) ^ (2 * m) := by
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have h1 : probE q (fun ω => if t ≤ |f ω| then 1 else 0) ≤
      probE q (fun ω => if t ^ (2 * m) ≤ (f ω) ^ (2 * m) then 1 else 0) :=
    probE_mono hq fun ω => by
      split_ifs with ha hb
      · exact le_rfl
      · exfalso; apply hb
        rw [pow_mul (f ω), ← sq_abs (f ω), ← pow_mul]
        exact pow_le_pow_left₀ ht.le ha _
      · norm_num
      · exact le_rfl
  refine (h1.trans (probE_markov hq (fun ω => by rw [pow_mul]; positivity) (pow_pos ht _))).trans_eq ?_
  rw [div_pow]; congr 1
  unfold lpNorm
  rw [← Real.rpow_natCast _ (2 * m), ← Real.rpow_mul (probE_nonneg hq fun ω => by rw [pow_mul]; positivity)]
  push_cast; rw [one_div_mul_cancel hm_pos.ne', Real.rpow_one]

/-- Conditional Bernstein `L^{2m}` bound for `∑_{e : χ e = i0} Y (φ e) ω * etaE q e ω` where `Y`
depends only on coordinates with `χ e ≠ i0` and varies only over fibers of `φ : E → ι`. -/
lemma lpNorm_indep_linear {E ι : Type*} [Fintype E] [Fintype ι] {q : E → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (p : E → Prop) [DecidablePred p] (φ : E → ι)
    (Y : ι → (E → Bool) → ℝ)
    (hY_ind : ∀ i ω e b, p e → Y i (Function.update ω e b) = Y i ω)
    {m : ℕ} (hm : 1 ≤ m) {V B : ℝ} (hV : 0 ≤ V) (hB : 0 ≤ B)
    (hsum_q : ∑ e ∈ Finset.univ.filter p, q e ≤ V)
    (hY_bd : ∀ i : ι, lpNorm q m (Y i) ≤ B) :
    lpNorm q m (fun ω => ∑ e ∈ Finset.univ.filter p, Y (φ e) ω * etaE q e ω) ≤
      8 * (Real.sqrt (2 * (m : ℝ) * V) + 2 * (m : ℝ)) * (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) * B := by
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  let S1 := Finset.univ.filter p
  let S2 := Finset.univ.filter (fun e => ¬p e)
  let q1 : ↥S1 → ℝ := fun e => q e.1
  let q2 : ↥S2 → ℝ := fun e => q e.1
  let Y2 : ι → (↥S2 → Bool) → ℝ := fun i ω2 =>
    Y i (fun e => if h : ¬p e then ω2 ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩⟩ else false)
  have hY2_eq : ∀ i ω, Y i ω = Y2 i (fun e => ω e.1) := fun i ω => by
    dsimp only [Y2]
    have hstep : ∀ (T : Finset E), (∀ e ∈ T, p e) →
        Y i (fun e => if e ∈ T then false else ω e) = Y i ω := fun T => by
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert a T ha ih =>
        intro hT
        have hpa : p a := hT a (Finset.mem_insert_self a T)
        have heq : (fun e => if e ∈ insert a T then false else ω e) =
            Function.update (fun e => if e ∈ T then false else ω e) a false := by
          funext e; by_cases h : e = a <;> simp [h]
        rw [heq, hY_ind i _ a false hpa, ih fun e he => hT e (Finset.mem_insert_of_mem he)]
    have hfun : (fun e => if h : ¬p e then ω e else false) = (fun e => if e ∈ S1 then false else ω e) := by
      funext e; by_cases h : p e <;> simp [S1, h]
    rw [hfun, hstep S1 fun e he => (Finset.mem_filter.mp he).2]
  have hY2_norm : ∀ i : ι, lpNorm q2 m (Y2 i) = lpNorm q m (Y i) := fun i => by
    unfold lpNorm; congr 1
    have hsp := probE_split q p (fun _ ω2 => (Y2 i ω2) ^ (2 * m))
    have hL : (fun ω : E → Bool => (Y i ω) ^ (2 * m)) = fun ω => (Y2 i (fun e => ω e.1)) ^ (2 * m) := by
      funext ω; rw [hY2_eq i ω]
    rw [hL, hsp]
    have hconst : (fun _ : ↥S1 → Bool => probE q2 (fun ω2 => (Y2 i ω2) ^ (2 * m))) =
        fun _ => probE q2 (fun ω2 => (Y2 i ω2) ^ (2 * m)) * 1 := by simp
    rw [hconst, probE_const_mul, probE_one, mul_one]
  have hq1 : ∀ e : ↥S1, 0 ≤ q1 e ∧ q1 e ≤ 1 := fun e => hq e.1
  have hq2 : ∀ e : ↥S2, 0 ≤ q2 e ∧ q2 e ≤ 1 := fun e => hq e.1
  have hcond : ∀ ω2 : ↥S2 → Bool,
      probE q1 (fun ω1 => (∑ e : ↥S1, Y2 (φ e.1) ω2 * etaE q1 e ω1) ^ (2 * m)) ≤
      (8 * (Real.sqrt (2 * (m : ℝ) * V) + 2 * (m : ℝ))) ^ (2 * m) *
        (∑ i : ι, (Y2 i ω2) ^ (2 * m)) := fun ω2 => by
    let M : ℝ := (∑ i : ι, (Y2 i ω2) ^ (2 * m)) ^ (1 / (2 * (m : ℝ)))
    have hM_nn : 0 ≤ M := Real.rpow_nonneg (Finset.sum_nonneg fun i _ => by rw [pow_mul]; positivity) _
    have hY_le_M : ∀ i : ι, |Y2 i ω2| ≤ M := fun i => by
      have h1 : (Y2 i ω2) ^ (2 * m) ≤ ∑ j : ι, (Y2 j ω2) ^ (2 * m) :=
        Finset.single_le_sum (f := fun j => (Y2 j ω2) ^ (2 * m)) (fun j _ => by rw [pow_mul]; positivity) (Finset.mem_univ i)
      calc |Y2 i ω2| = ((Y2 i ω2) ^ (2 * m)) ^ (1 / (2 * (m : ℝ))) := by
            rw [pow_mul, ← sq_abs, ← pow_mul, ← Real.rpow_natCast |Y2 i ω2| (2 * m), ← Real.rpow_mul (abs_nonneg _)]
            push_cast; rw [mul_one_div_cancel h2m_pos.ne', Real.rpow_one]
        _ ≤ M := Real.rpow_le_rpow (by rw [pow_mul]; positivity) h1 (by positivity)
    have hsq_M : ∑ e : ↥S1, q1 e * (Y2 (φ e.1) ω2) ^ 2 ≤ V * M ^ 2 := by
      calc _ ≤ ∑ e : ↥S1, q1 e * M ^ 2 := Finset.sum_le_sum fun e _ =>
            mul_le_mul_of_nonneg_left (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hY_le_M _) 2) (hq1 e).1
        _ = (∑ e ∈ S1, q e) * M ^ 2 := by rw [← Finset.sum_mul, Finset.sum_coe_sort S1 q]
        _ ≤ V * M ^ 2 := mul_le_mul_of_nonneg_right hsum_q (sq_nonneg M)
    have hlp := probE_bernstein_Lp hq1 (fun e => Y2 (φ e.1) ω2) hM_nn (fun e => hY_le_M _)
      (mul_nonneg hV (sq_nonneg M)) hsq_M hm
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (probE_nonneg hq1 fun ω1 => by rw [pow_mul]; positivity) _)
      hlp h2m_pos.le
    rw [← Real.rpow_mul (probE_nonneg hq1 fun ω1 => by rw [pow_mul]; positivity),
      one_div_mul_cancel h2m_pos.ne', Real.rpow_one] at hpow
    have hsqrt_M : Real.sqrt (2 * (m : ℝ) * (V * M ^ 2)) = Real.sqrt (2 * (m : ℝ) * V) * M := by
      rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq hM_nn]
    rw [hsqrt_M, show 8 * (Real.sqrt (2 * (m : ℝ) * V) * M + 2 * (m : ℝ) * M) =
      8 * (Real.sqrt (2 * (m : ℝ) * V) + 2 * (m : ℝ)) * M by ring,
      Real.mul_rpow (by positivity) hM_nn,
      show ((8 * (Real.sqrt (2 * (m : ℝ) * V) + 2 * (m : ℝ))) ^ (2 * (m : ℝ))) =
        (8 * (Real.sqrt (2 * (m : ℝ) * V) + 2 * (m : ℝ))) ^ (2 * m) by
        rw [show 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast],
      show M ^ (2 * (m : ℝ)) = ∑ i : ι, (Y2 i ω2) ^ (2 * m) by
        dsimp only [M]; rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => by rw [pow_mul]; positivity),
          one_div_mul_cancel h2m_pos.ne', Real.rpow_one]] at hpow
    exact hpow
  have htot : probE q (fun ω => (∑ e ∈ S1, Y (φ e) ω * etaE q e ω) ^ (2 * m)) ≤
      (8 * (Real.sqrt (2 * (m : ℝ) * V) + 2 * (m : ℝ))) ^ (2 * m) *
        (Fintype.card ι : ℝ) * B ^ (2 * m) := by
    have hrew : (fun ω : E → Bool => (∑ e ∈ S1, Y (φ e) ω * etaE q e ω) ^ (2 * m)) =
        (fun ω => (∑ e : ↥S1, Y2 (φ e.1) (fun r => ω r.1) * etaE q1 e (fun r => ω r.1)) ^ (2 * m)) := by
      funext ω; congr 1
      rw [← Finset.sum_coe_sort S1 (fun e => Y (φ e) ω * etaE q e ω)]
      exact Finset.sum_congr rfl fun e _ => by rw [hY2_eq (φ e.1) ω]; rfl
    rw [hrew, probE_split q p (fun ω1 ω2 => (∑ e : ↥S1, Y2 (φ e.1) ω2 * etaE q1 e ω1) ^ (2 * m))]
    have hswap : probE q1 (fun ω1 => probE q2 (fun ω2 => (∑ e : ↥S1, Y2 (φ e.1) ω2 * etaE q1 e ω1) ^ (2 * m))) =
        probE q2 (fun ω2 => probE q1 (fun ω1 => (∑ e : ↥S1, Y2 (φ e.1) ω2 * etaE q1 e ω1) ^ (2 * m))) := by
      simp only [probE, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ω2 _ => Finset.sum_congr rfl fun ω1 _ => by ring
    rw [hswap]
    refine (probE_mono hq2 hcond).trans ?_
    rw [probE_const_mul, probE_sum]
    calc _ ≤ (8 * (Real.sqrt (2 * (m : ℝ) * V) + 2 * (m : ℝ))) ^ (2 * m) * ∑ _i : ι, B ^ (2 * m) := by
          gcongr with i _
          have hb1 := hY2_norm i ▸ hY_bd i
          have := Real.rpow_le_rpow (lpNorm_nonneg hq2 m (Y2 i)) hb1 h2m_pos.le
          unfold lpNorm at this
          rw [← Real.rpow_mul (probE_nonneg hq2 fun ω2 => by rw [pow_mul]; positivity),
            one_div_mul_cancel h2m_pos.ne', Real.rpow_one,
            show 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at this
          exact this
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring
  unfold lpNorm
  calc _ ≤ ((8 * (Real.sqrt (2 * (m : ℝ) * V) + 2 * (m : ℝ))) ^ (2 * m) *
          (Fintype.card ι : ℝ) * B ^ (2 * m)) ^ (1 / (2 * (m : ℝ))) :=
        Real.rpow_le_rpow (probE_nonneg hq fun ω => by rw [pow_mul]; positivity) htot (by positivity)
    _ = 8 * (Real.sqrt (2 * (m : ℝ) * V) + 2 * (m : ℝ)) *
          (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) * B := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (8 * _) (2 * m), ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast B (2 * m), ← Real.rpow_mul hB]
        push_cast; rw [mul_one_div_cancel h2m_pos.ne', Real.rpow_one, Real.rpow_one]

/-- Unordered-to-decoupled `l`-coloring inequality in `L^{2m}`. -/
lemma chaos_coloring_Lp {E : Type*} [Fintype E] {q : E → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) (c : Finset E → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ χ : E → Fin l,
      lpNorm q m (fun ω => ∑ J ∈ (Finset.univ : Finset E).powersetCard l,
        if (∀ e1 ∈ J, ∀ e2 ∈ J, χ e1 = χ e2 → e1 = e2)
        then c J * ∏ e ∈ J, etaE q e ω else 0) ≤ B) :
    lpNorm q m (fun ω => ∑ J ∈ (Finset.univ : Finset E).powersetCard l,
      c J * ∏ e ∈ J, etaE q e ω) ≤ ((l : ℝ) ^ l / (l.factorial : ℝ)) * B := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hcnt : ∀ J ∈ (Finset.univ : Finset E).powersetCard l,
      ((Finset.univ : Finset (E → Fin l)).filter
        (fun χ => ∀ e1 ∈ J, ∀ e2 ∈ J, χ e1 = χ e2 → e1 = e2)).card =
      l.factorial * l ^ (Fintype.card E - l) := fun J hJ => by
    have hJc : J.card = l := (Finset.mem_powersetCard.mp hJ).2
    let eEquiv : (E → Fin l) ≃ (↥J → Fin l) × (↥(Jᶜ) → Fin l) :=
      { toFun := fun χ => (fun e => χ e.1, fun e => χ e.1)
        invFun := fun p e => if h : e ∈ J then p.1 ⟨e, h⟩ else p.2 ⟨e, Finset.mem_compl.mpr h⟩
        left_inv := fun χ => by funext e; by_cases h : e ∈ J <;> simp [h]
        right_inv := fun ⟨p1, p2⟩ => by
          ext ⟨e, he⟩
          · simp [he]
          · simp [Finset.mem_compl.mp he] }
    have hcard_eq : ((Finset.univ : Finset (E → Fin l)).filter
          (fun χ => ∀ e1 ∈ J, ∀ e2 ∈ J, χ e1 = χ e2 → e1 = e2)).card =
        ((Finset.univ : Finset (↥J → Fin l)).filter Function.Injective).card *
        (Finset.univ : Finset (↥(Jᶜ) → Fin l)).card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun χ _ => (fun e => χ e.1, fun e => χ e.1)) ?_ ?_ ?_
      · intro χ hχ
        have hinj := (Finset.mem_filter.mp hχ).2
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun a b h => Subtype.ext (hinj a.1 a.2 b.1 b.2 h)⟩, Finset.mem_univ _⟩
      · intro χ1 _ χ2 _ h
        exact eEquiv.injective h
      · intro p hp
        refine ⟨eEquiv.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eEquiv.apply_symm_apply p⟩
        intro e1 he1 e2 he2 heq
        have hinj := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        have h1 : eEquiv.symm p e1 = p.1 ⟨e1, he1⟩ := by simp [eEquiv, he1]
        have h2 : eEquiv.symm p e2 = p.1 ⟨e2, he2⟩ := by simp [eEquiv, he2]
        rw [h1, h2] at heq
        exact congrArg Subtype.val (hinj heq)
    rw [hcard_eq]
    have h1 : ((Finset.univ : Finset (↥J → Fin l)).filter Function.Injective).card = l.factorial := by
      have hcard_J : Fintype.card ↥J = Fintype.card (Fin l) := by simp [hJc]
      have hbij : ((Finset.univ : Finset (↥J → Fin l)).filter Function.Injective).card =
          Fintype.card (↥J ≃ Fin l) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun f hf => Equiv.ofBijective f
          ((Fintype.bijective_iff_injective_and_card f).mpr ⟨(Finset.mem_filter.mp hf).2, hcard_J⟩))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => by funext x; exact congrArg (fun e : ↥J ≃ Fin l => e x) h)
          (fun e _ => ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩, by ext x; rfl⟩)
      rw [hbij, Fintype.card_equiv (Fintype.equivOfCardEq hcard_J)]
      exact congrArg Nat.factorial (hcard_J.trans (Fintype.card_fin l))
    have h2 : (Finset.univ : Finset (↥(Jᶜ) → Fin l)).card = l ^ (Fintype.card E - l) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_compl, hJc]
    rw [h1, h2]
  by_cases hemp : ((Finset.univ : Finset E).powersetCard l).Nonempty
  · obtain ⟨J0, hJ0⟩ := hemp
    have hl_le : l ≤ Fintype.card E := by
      rw [← (Finset.mem_powersetCard.mp hJ0).2]; exact Finset.card_le_univ J0
    have hsum_eq : ∀ ω,
        ∑ J ∈ (Finset.univ : Finset E).powersetCard l, c J * ∏ e ∈ J, etaE q e ω =
        ((l : ℝ) ^ l / (l.factorial : ℝ)) *
          ((1 / ((l : ℝ) ^ Fintype.card E)) *
            ∑ χ : E → Fin l, ∑ J ∈ (Finset.univ : Finset E).powersetCard l,
              if (∀ e1 ∈ J, ∀ e2 ∈ J, χ e1 = χ e2 → e1 = e2)
              then c J * ∏ e ∈ J, etaE q e ω else 0) := fun ω => by
      rw [Finset.sum_comm]
      have hinner : ∀ J ∈ (Finset.univ : Finset E).powersetCard l,
          ∑ χ : E → Fin l, (if (∀ e1 ∈ J, ∀ e2 ∈ J, χ e1 = χ e2 → e1 = e2)
            then c J * ∏ e ∈ J, etaE q e ω else 0) =
          ((l.factorial * l ^ (Fintype.card E - l) : ℕ) : ℝ) * (c J * ∏ e ∈ J, etaE q e ω) := fun J hJ => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt J hJ]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← mul_assoc, ← mul_assoc]
      have hcoef : ((l : ℝ) ^ l / (l.factorial : ℝ)) * (1 / (l : ℝ) ^ Fintype.card E) *
          ((l.factorial * l ^ (Fintype.card E - l) : ℕ) : ℝ) = 1 := by
        push_cast
        have hpow : (l : ℝ) ^ l * (l : ℝ) ^ (Fintype.card E - l) = (l : ℝ) ^ Fintype.card E := by
          rw [← pow_add, Nat.add_sub_of_le hl_le]
        have hf : (l.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos l).ne'
        have hp : (l : ℝ) ^ Fintype.card E ≠ 0 := pow_ne_zero _ hl_pos.ne'
        field_simp [hf, hp]; linarith
      rw [show ((l : ℝ) ^ l / (l.factorial : ℝ)) * (1 / (l : ℝ) ^ Fintype.card E) *
        ((l.factorial * l ^ (Fintype.card E - l) : ℕ) : ℝ) = 1 from hcoef, one_mul]
    simp_rw [hsum_eq]
    rw [lpNorm_const_mul hq hm, abs_of_nonneg (by positivity),
      lpNorm_const_mul hq hm, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcard_chi : ((Finset.univ : Finset (E → Fin l)).card : ℝ) = (l : ℝ) ^ Fintype.card E := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
    calc (1 / (l : ℝ) ^ Fintype.card E) * lpNorm q m (fun ω => ∑ χ : E → Fin l, _)
        ≤ (1 / (l : ℝ) ^ Fintype.card E) * ∑ χ : E → Fin l, lpNorm q m (fun ω => _) :=
          mul_le_mul_of_nonneg_left (lpNorm_sum_le hq hm _ _) (by positivity)
      _ ≤ (1 / (l : ℝ) ^ Fintype.card E) * ∑ _χ : E → Fin l, B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => hbd χ) (by positivity)
      _ = B := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_chi]
          field_simp [pow_ne_zero _ hl_pos.ne']
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp]
    unfold lpNorm
    simp only [Finset.sum_empty, zero_pow (by omega : 2 * m ≠ 0)]
    rw [show probE q (fun _ => (0 : ℝ)) = 0 by simp [probE], Real.zero_rpow (by positivity)]
    positivity

/-- Recursive `L^{2m}` bound for a colored degree-`d` chaos (colors `0..d-1` inside `Fin l`)
with bin sum constraint `∑ b (t i) = j_tgt` and coefficients factoring through `φ : E → ι`. -/
lemma decoupled_chaos_Lp_bound_aux {E ι : Type*} [Fintype E] [Fintype ι] {q : E → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {l d m B_num : ℕ} (hd1 : 1 ≤ d) (hdl : d ≤ l) (hm : 1 ≤ m)
    (χ : E → Fin l) (φ : E → ι) (b : E → Fin B_num)
    (hφb : ∀ e1 e2, φ e1 = φ e2 → b e1 = b e2)
    {Q v0 : ℝ} (hQ : 0 ≤ Q) (hv0 : 0 ≤ v0)
    (hsum_q : ∑ e : E, q e ≤ Q)
    (hbin_0 : ∀ j : ℕ, ∑ e ∈ Finset.univ.filter (fun e => (χ e).val = 0 ∧ (b e).val = j), q e ≤ v0)
    (j_tgt : ℕ) (c : (Fin d → E) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ t : Fin d → E, |c t| ≤ B)
    (hcf : ∀ (t : Fin d → E) (i : Fin d) (e1 e2 : E), φ e1 = φ e2 →
      c (Function.update t i e1) = c (Function.update t i e2)) :
    lpNorm q m (fun ω =>
      ∑ t : Fin d → E,
        if (∀ i : Fin d, (χ (t i)).val = i.val) ∧ (∑ i : Fin d, (b (t i)).val) = j_tgt
        then c t * ∏ i : Fin d, etaE q (t i) ω else 0) ≤
      B * (8 * (Real.sqrt (2 * (m : ℝ) * Q) + 2 * (m : ℝ)) * (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ)))) ^ (d - 1) *
        (8 * (Real.sqrt (2 * (m : ℝ) * v0) + 2 * (m : ℝ))) := by
  induction d generalizing j_tgt with
  | zero => omega
  | succ l' ih =>
    cases l' with
    | zero =>
      simp only [Nat.add_sub_cancel, pow_zero, mul_one]
      let S0 := Finset.univ.filter (fun e : E => (χ e).val = 0 ∧ (b e).val = j_tgt)
      have hrew : (fun ω : E → Bool => ∑ t : Fin 1 → E,
          if (∀ i : Fin 1, (χ (t i)).val = i.val) ∧ (∑ i : Fin 1, (b (t i)).val) = j_tgt
          then c t * ∏ i : Fin 1, etaE q (t i) ω else 0) =
          (fun ω => ∑ e : E, (if e ∈ S0 then c (fun _ => e) else 0) * etaE q e ω) := by
        funext ω
        rw [← Finset.sum_filter, show (∑ e : E, (if e ∈ S0 then c (fun _ => e) else 0) * etaE q e ω) =
          ∑ e ∈ S0, c (fun _ => e) * etaE q e ω by
          rw [← Finset.sum_subset (Finset.subset_univ S0) fun e _ hn => by simp [hn]]
          exact Finset.sum_congr rfl fun e he => by simp [he]]
        refine Finset.sum_bij (fun t _ => t 0) ?_ ?_ ?_ ?_
        · intro t ht
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp ht).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 0, by simpa using h2⟩
        · intro t1 _ t2 _ h; funext i; fin_cases i; exact h
        · intro e he
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp he).2
          exact ⟨fun _ => e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by fin_cases i; exact h1, by simpa using h2⟩, rfl⟩
        · intro t _
          rw [Fin.prod_univ_one]
          have hteq : t = (fun _ => t 0) := by funext i; fin_cases i; rfl
          rw [← hteq]
      have hsq : ∑ e : E, q e * (if e ∈ S0 then c (fun _ => e) else 0) ^ 2 ≤ v0 * B ^ 2 := by
        calc ∑ e : E, q e * (if e ∈ S0 then c (fun _ => e) else 0) ^ 2
            = ∑ e ∈ S0, q e * (c (fun _ => e)) ^ 2 := by
              rw [← Finset.sum_subset (Finset.subset_univ S0) fun e _ hn => by simp [hn]]
              exact Finset.sum_congr rfl fun e he => by simp [he]
          _ ≤ ∑ e ∈ S0, q e * B ^ 2 := Finset.sum_le_sum fun e _ =>
              mul_le_mul_of_nonneg_left (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc _) 2) (hq e).1
          _ = (∑ e ∈ S0, q e) * B ^ 2 := (Finset.sum_mul _ _ _).symm
          _ ≤ v0 * B ^ 2 := mul_le_mul_of_nonneg_right (hbin_0 j_tgt) (sq_nonneg B)
      have hlp := probE_bernstein_Lp hq (fun e : E => if e ∈ S0 then c (fun _ => e) else 0) hB
        (fun e => by split_ifs; exact hc _; simp [hB])
        (mul_nonneg hv0 (sq_nonneg B)) hsq hm
      change lpNorm q m _ ≤ _
      rw [hrew]
      refine hlp.trans_eq ?_
      rw [show 2 * (m : ℝ) * (v0 * B ^ 2) = (2 * (m : ℝ) * v0) * B ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hB]; ring
    | succ k =>
      have hk1_le : k + 1 ≤ l := by omega
      let p : E → Prop := fun e => (χ e).val = k + 1
      let last : Fin (k + 2) := Fin.last (k + 1)
      let snocE : (Fin (k + 1) → E) → E → (Fin (k + 2) → E) := fun t' e => Fin.snoc (α := fun _ => E) t' e
      let Y : ι → (E → Bool) → ℝ := fun idx ω =>
        if h : ∃ e0 : E, φ e0 = idx then
          let e0 := Classical.choose h
          if (b e0).val ≤ j_tgt then
            ∑ t' : Fin (k + 1) → E,
              if (∀ i : Fin (k + 1), (χ (t' i)).val = i.val) ∧
                 (∑ i : Fin (k + 1), (b (t' i)).val) = j_tgt - (b e0).val
              then c (snocE t' e0) * ∏ i : Fin (k + 1), etaE q (t' i) ω else 0
          else 0
        else 0
      have hY_ind : ∀ idx ω e bv, p e → Y idx (Function.update ω e bv) = Y idx ω := fun idx ω e bv hpe => by
        dsimp only [Y]
        split_ifs with h hb
        · refine Finset.sum_congr rfl fun t' _ => ?_
          split_ifs with ht'
          · congr 1; refine Finset.prod_congr rfl fun i _ => ?_
            have hne : t' i ≠ e := fun heq => by
              have h1 := ht'.1 i; rw [heq, hpe] at h1; omega
            simp [etaE, hne]
          · rfl
        · rfl
        · rfl
      have hsum_eq : ∀ ω,
          ∑ t : Fin (k + 2) → E,
            (if (∀ i : Fin (k + 2), (χ (t i)).val = i.val) ∧ (∑ i : Fin (k + 2), (b (t i)).val) = j_tgt
             then c t * ∏ i : Fin (k + 2), etaE q (t i) ω else 0) =
          ∑ e ∈ Finset.univ.filter p, Y (φ e) ω * etaE q e ω := fun ω => by
        let eEquiv : (Fin (k + 2) → E) ≃ (Fin (k + 1) → E) × E :=
          { toFun := fun t => (Fin.init t, t last)
            invFun := fun pe => snocE pe.1 pe.2
            left_inv := fun t => Fin.snoc_init_self t
            right_inv := fun ⟨t', e⟩ => Prod.ext (by funext i; simp [snocE, Fin.init, Fin.snoc_castSucc])
              (Fin.snoc_last (α := fun _ => E) e t') }
        calc ∑ t : Fin (k + 2) → E, _
            = ∑ pe : (Fin (k + 1) → E) × E,
                (if (∀ i : Fin (k + 2), (χ (snocE pe.1 pe.2 i)).val = i.val) ∧
                    (∑ i : Fin (k + 2), (b (snocE pe.1 pe.2 i)).val) = j_tgt
                 then c (snocE pe.1 pe.2) * ∏ i : Fin (k + 2), etaE q (snocE pe.1 pe.2 i) ω else 0) :=
              Fintype.sum_equiv eEquiv _ _ fun t => by
                have hsn : snocE (eEquiv t).1 (eEquiv t).2 = t := Fin.snoc_init_self t
                simp [hsn]
          _ = ∑ e : E, ∑ t' : Fin (k + 1) → E,
                (if (∀ i : Fin (k + 2), (χ (snocE t' e i)).val = i.val) ∧
                    (∑ i : Fin (k + 2), (b (snocE t' e i)).val) = j_tgt
                 then c (snocE t' e) * ∏ i : Fin (k + 2), etaE q (snocE t' e i) ω else 0) := by
              rw [Fintype.sum_prod_type, Finset.sum_comm]
          _ = ∑ e ∈ Finset.univ.filter p, Y (φ e) ω * etaE q e ω := by
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter p)) fun e _ hnp => by
                refine Finset.sum_eq_zero fun t' _ => ite_eq_right fun h => hnp ?_
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, by simpa [last, snocE, Fin.snoc_last] using h.1 last⟩]
              refine Finset.sum_congr rfl fun e he => ?_
              have hpe : (χ e).val = k + 1 := (Finset.mem_filter.mp he).2
              have hex : ∃ e0 : E, φ e0 = φ e := ⟨e, rfl⟩
              set e0 : E := Classical.choose hex
              have hφeq : φ e0 = φ e := Classical.choose_spec hex
              have hbeq : b e0 = b e := hφb e0 e hφeq
              have hbval : (b e0).val = (b e).val := congrArg Fin.val hbeq
              have hceq : ∀ t' : Fin (k + 1) → E, c (snocE t' e) = c (snocE t' e0) := fun t' => by
                have h1 : snocE t' e = Function.update (snocE t' e0) last e := by
                  funext i; refine Fin.lastCases ?_ (fun j => ?_) i
                  · simp [last, snocE, Fin.snoc_last]
                  · simp [last, snocE, Fin.castSucc_ne_last, Fin.snoc_castSucc]
                have h2 : snocE t' e0 = Function.update (snocE t' e0) last e0 := by
                  funext i; refine Fin.lastCases ?_ (fun j => ?_) i
                  · simp [last, snocE, Fin.snoc_last]
                  · simp [last, snocE, Fin.castSucc_ne_last, Fin.snoc_castSucc]
                rw [h1, hcf (snocE t' e0) last e e0 hφeq.symm, ← h2]
              dsimp only [Y]; simp only [hex, ↓reduceDIte]
              split_ifs with hb
              · rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun t' _ => ?_
                have hcond_iff : ((∀ i : Fin (k + 2), (χ (snocE t' e i)).val = i.val) ∧
                    (∑ i : Fin (k + 2), (b (snocE t' e i)).val) = j_tgt) ↔
                    ((∀ i : Fin (k + 1), (χ (t' i)).val = i.val) ∧
                     (∑ i : Fin (k + 1), (b (t' i)).val) = j_tgt - (b e0).val) := by
                  constructor
                  · rintro ⟨h1, h2⟩
                    rw [Fin.sum_univ_castSucc] at h2
                    simp only [snocE, Fin.snoc_castSucc, Fin.snoc_last] at h2
                    refine ⟨fun i => by simpa [snocE, Fin.snoc_castSucc] using h1 i.castSucc,
                      Nat.eq_sub_of_add_eq (by rwa [hbval])⟩
                  · rintro ⟨h1, h2⟩
                    refine ⟨fun i => Fin.lastCases (by simpa [last, snocE, Fin.snoc_last] using hpe)
                      (fun j => by simpa [snocE, Fin.snoc_castSucc] using h1 j) i, ?_⟩
                    rw [Fin.sum_univ_castSucc]
                    simp only [snocE, Fin.snoc_castSucc, Fin.snoc_last, ← hbval, h2]
                    exact Nat.sub_add_cancel hb
                simp only [hcond_iff]
                split_ifs with ht'
                · rw [Fin.prod_univ_castSucc]
                  simp only [snocE, Fin.snoc_castSucc, Fin.snoc_last, hceq t']; ring
                · simp
              · rw [zero_mul]; refine Finset.sum_eq_zero fun t' _ => ite_eq_right fun h => hb ?_
                have h2 := h.2
                rw [Fin.sum_univ_castSucc] at h2
                simp only [snocE, Fin.snoc_castSucc, Fin.snoc_last] at h2
                rw [hbval]; omega
      set B_sub : ℝ := B * (8 * (Real.sqrt (2 * (m : ℝ) * Q) + 2 * (m : ℝ)) *
          (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ)))) ^ k *
          (8 * (Real.sqrt (2 * (m : ℝ) * v0) + 2 * (m : ℝ)))
      have hB_sub_nn : 0 ≤ B_sub := by positivity
      have hY_bd : ∀ idx : ι, lpNorm q m (Y idx) ≤ B_sub := fun idx => by
        dsimp only [Y]; split_ifs with h hb
        · let e0 := Classical.choose h
          have hsub := ih (by omega) hk1_le (j_tgt - (b e0).val) (fun t' => c (snocE t' e0))
            (fun t' => hc _) fun t' i e1 e2 hφ => by
              have hsn : ∀ e', snocE (Function.update t' i e') e0 = Function.update (snocE t' e0) i.castSucc e' := by
                intro e'; funext j; refine Fin.lastCases ?_ (fun r => ?_) j
                · dsimp only [snocE]
                  rw [Function.update_of_ne (Fin.castSucc_ne_last i).symm, Fin.snoc_last, Fin.snoc_last]
                · by_cases hr : r = i
                  · subst hr; simp [snocE, Fin.snoc_castSucc]
                  · simp [snocE, Fin.snoc_castSucc, hr, Fin.castSucc_inj]
              rw [hsn e1, hsn e2]; exact hcf (snocE t' e0) i.castSucc e1 e2 hφ
          exact hsub
        · unfold lpNorm; simp only [zero_pow (by omega : 2 * m ≠ 0)]
          rw [show probE q (fun _ => (0 : ℝ)) = 0 by simp [probE], Real.zero_rpow (by positivity)]; exact hB_sub_nn
        · unfold lpNorm; simp only [zero_pow (by omega : 2 * m ≠ 0)]
          rw [show probE q (fun _ => (0 : ℝ)) = 0 by simp [probE], Real.zero_rpow (by positivity)]; exact hB_sub_nn
      simp_rw [hsum_eq]
      have hlin := lpNorm_indep_linear hq p φ Y hY_ind hm hQ hB_sub_nn
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => (hq e).1).trans hsum_q)
        hY_bd
      refine hlin.trans_eq ?_
      dsimp only [B_sub]
      rw [show k + 2 - 1 = k + 1 by omega, pow_succ]; ring

/-- Specialization: arbitrary coefficients `c` (no bin constraint), using `ι = E, φ = id`. -/
lemma decoupled_chaos_Lp_full {E : Type*} [Fintype E] {q : E → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m)
    (χ : E → Fin l) (c : (Fin l → E) → ℝ) {B Q : ℝ} (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (hc : ∀ t : Fin l → E, |c t| ≤ B) (hsum_q : ∑ e : E, q e ≤ Q) :
    lpNorm q m (fun ω =>
      ∑ t : Fin l → E,
        if ∀ i : Fin l, (χ (t i)).val = i.val
        then c t * ∏ i : Fin l, etaE q (t i) ω else 0) ≤
      B * (8 * (Real.sqrt (2 * (m : ℝ) * Q) + 2 * (m : ℝ))) ^ l *
        (Fintype.card E : ℝ) ^ (((l - 1 : ℕ) : ℝ) / (2 * (m : ℝ))) := by
  have h := decoupled_chaos_Lp_bound_aux hq hl le_rfl hm χ id (fun _ => (0 : Fin 1))
    (fun _ _ _ => rfl) hQ hQ hsum_q
    (fun _ => (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => (hq e).1).trans hsum_q)
    0 c hB hc (fun t i e1 e2 heq => by rw [show e1 = e2 from heq])
  have hrew : (fun ω : E → Bool => ∑ t : Fin l → E,
      if ∀ i : Fin l, (χ (t i)).val = i.val then c t * ∏ i : Fin l, etaE q (t i) ω else 0) =
      (fun ω => ∑ t : Fin l → E,
        if (∀ i : Fin l, (χ (t i)).val = i.val) ∧ (∑ _i : Fin l, ((0 : Fin 1)).val) = 0
        then c t * ∏ i : Fin l, etaE q (t i) ω else 0) := by
    funext ω; refine Finset.sum_congr rfl fun t _ => by simp
  rw [hrew]
  refine h.trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast ((Fintype.card E : ℝ) ^ _) (l - 1),
    ← Real.rpow_mul (Nat.cast_nonneg _),
    show 1 / (2 * (m : ℝ)) * ((l - 1 : ℕ) : ℝ) = ((l - 1 : ℕ) : ℝ) / (2 * (m : ℝ)) by ring,
    show (8 * (Real.sqrt (2 * (m : ℝ) * Q) + 2 * (m : ℝ))) ^ l =
      (8 * (Real.sqrt (2 * (m : ℝ) * Q) + 2 * (m : ℝ))) ^ (l - 1) *
      (8 * (Real.sqrt (2 * (m : ℝ) * Q) + 2 * (m : ℝ))) by
      conv_lhs => rw [← Nat.sub_add_cancel hl, pow_succ]]
  ring

/-- Specialization: constant coefficient `1` on a bin-sum hyperplane `∑ b (t i) = j_tgt`. -/
lemma decoupled_chaos_Lp_bin {E : Type*} [Fintype E] {q : E → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {l m B_num : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m)
    (χ : E → Fin l) (b : E → Fin B_num) (j_tgt : ℕ)
    {Q v0 : ℝ} (hQ : 0 ≤ Q) (hv0 : 0 ≤ v0) (hsum_q : ∑ e : E, q e ≤ Q)
    (hbin_0 : ∀ j : ℕ, ∑ e ∈ Finset.univ.filter (fun e => (χ e).val = 0 ∧ (b e).val = j), q e ≤ v0) :
    lpNorm q m (fun ω =>
      ∑ t : Fin l → E,
        if (∀ i : Fin l, (χ (t i)).val = i.val) ∧ (∑ i : Fin l, (b (t i)).val) = j_tgt
        then ∏ i : Fin l, etaE q (t i) ω else 0) ≤
      (8 * (Real.sqrt (2 * (m : ℝ) * Q) + 2 * (m : ℝ)) * (B_num : ℝ) ^ (1 / (2 * (m : ℝ)))) ^ (l - 1) *
        (8 * (Real.sqrt (2 * (m : ℝ) * v0) + 2 * (m : ℝ))) := by
  have h := decoupled_chaos_Lp_bound_aux hq hl le_rfl hm χ b b (fun _ _ h => h) hQ hv0 hsum_q hbin_0
    j_tgt (fun _ => (1 : ℝ)) (B := 1) (by norm_num) (fun _ => by norm_num) (fun _ _ _ _ _ => rfl)
  simpa [Fintype.card_fin] using h

end BH04
end
