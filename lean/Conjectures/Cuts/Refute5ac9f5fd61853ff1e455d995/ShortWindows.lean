import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Counting
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Average
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Coefficients2

noncomputable section
open scoped Classical
open Finset
namespace BH01.Repair

def Recursion (B : Blocks) (f : Finset ℕ → ℝ → ℝ) : Prop :=
  ∀ (I : Finset ℕ) (i : ℕ), i ∉ I → ∀ x : ℝ, 0 < x →
    f (insert i I) x =
      f I x + ∑ p ∈ cell B i, prob B i p * f (insert i I) (x/p)

/-- A uniform weighted contraction on each inserted block. The induction
uses the smaller real argument x/p, so no inverse Euler product is needed. -/
lemma lift_base (B : Blocks) (f : Finset ℕ → ℝ → ℝ) (hr : Recursion B f)
    (w : ℝ → ℝ) (hw : ∀ x : ℝ, 0 < x → 0 ≤ w x)
    (hscale : ∀ x p : ℝ, 0 < x → 1 ≤ p → w (x/p) ≤ p^(-(θ/2))*w x)
    (C : ℝ) (hC : 2 ≤ C)
    (hsmall : ∀ I : Finset ℕ, ∀ x : ℝ, 0 < x → x < 1 → |f I x| ≤ C^(I.card+1)*w x)
    (hlarge : ∀ x : ℝ, 1 ≤ x → |f ∅ x| ≤ C*w x) :
    ∀ I : Finset ℕ, ∀ x : ℝ, 0 < x → |f I x| ≤ C^(I.card+1)*w x := by
  have c0 : 0 < C := by linarith
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro x hx
    rcases lt_or_ge x 1 with h|h
    · exact hsmall _ x hx h
    · simpa using hlarge x h
  | @insert i I hi ih =>
    have step (n : ℕ) : ∀ x : ℝ, 0 < x → x < (n:ℝ)+1 →
        |f (insert i I) x| ≤ C^((insert i I).card+1)*w x := by
      induction n with
      | zero => simpa using hsmall (insert i I)
      | succ n hn =>
        intro x hx hxn
        have hwx := hw x hx
        have hu : |∑ p ∈ cell B i, prob B i p * f (insert i I) (x/p)| ≤
            (1/2)*(C^((insert i I).card+1)*w x) := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine le_trans ?_ (mul_le_mul_of_nonneg_right (prob_half B i)
            (show 0 ≤ C^((insert i I).card+1)*w x by positivity))
          rw [sum_mul]
          apply sum_le_sum
          intro p hp
          have p2 : (2:ℝ) ≤ p := by exact_mod_cast (mem_cell.mp hp).2.two_le
          have pp : 0 < (p:ℝ) := by linarith
          have px : x/p < (n:ℝ)+1 := by
            rw [div_lt_iff₀ pp]
            push_cast at hxn
            nlinarith
          rw [abs_mul, abs_of_nonneg (prob_nonneg B i p)]
          calc
            _ ≤ prob B i p * (C^((insert i I).card+1)*(p^(-(θ/2))*w x)) := by
              apply mul_le_mul_of_nonneg_left _ (prob_nonneg B i p)
              exact (hn (x/p) (div_pos hx pp) px).trans
                (mul_le_mul_of_nonneg_left (hscale x p hx (by linarith)) (by positivity))
            _ = _ := by ring
        rw [hr I i hi x hx]
        refine (abs_add_le _ _).trans ((add_le_add (ih x hx) hu).trans ?_)
        rw [card_insert_of_notMem hi, pow_succ C (I.card+1)]
        nlinarith only [mul_le_mul_of_nonneg_right hC
          (show 0 ≤ C^(I.card+1)*w x by positivity)]
    intro x hx
    exact step ⌈x⌉₊ x hx (lt_add_of_le_of_pos (Nat.le_ceil x) one_pos)

def weight (x : ℝ) := x^θ / Real.sqrt (100 + Real.log (2+x))

lemma log_lower {x : ℝ} (hx : 0 ≤ x) : 1/2 ≤ Real.log (2+x) := by
  exact le_trans (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2)
    (Real.log_le_log (by norm_num) (by linarith))

lemma weight_pos {x : ℝ} (hx : 0 < x) : 0 < weight x := by
  have hl := log_lower hx.le
  unfold weight
  exact div_pos (Real.rpow_pos_of_pos hx _) (Real.sqrt_pos_of_pos (by linarith))

lemma root_ratio {x p : ℝ} (hx : 0 < x) (hp : 1 ≤ p) :
    Real.sqrt (100 + Real.log (2+x)) ≤
    p^(θ/2) * Real.sqrt (100 + Real.log (2+x/p)) := by
  have p0 : 0 < p := by linarith
  have h1 : Real.log (2+x) ≤ Real.log p + Real.log (2+x/p) := by
    rw [← Real.log_mul p0.ne' (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [mul_add, mul_div_cancel₀ _ p0.ne']
    linarith
  have h2 : 1 + θ*Real.log p ≤ p^θ := by
    rw [Real.rpow_def_of_pos p0, mul_comm, add_comm]
    exact Real.add_one_le_exp _
  have h3 := log_lower (div_pos hx p0).le
  have h4 : 1 ≤ p^θ := Real.one_le_rpow hp (by norm_num [θ])
  have h5 : 100 + Real.log (2+x) ≤ p^θ * (100 + Real.log (2+x/p)) := by
    have h6 := mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ Real.log (2+x/p))
    norm_num [θ] at h2 h6 ⊢
    linarith
  have h := Real.sqrt_le_sqrt h5
  rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (p^θ),
    ← Real.rpow_mul p0.le, ← div_eq_mul_one_div] at h
  exact h

lemma weight_scale (x p : ℝ) (hx : 0 < x) (hp : 1 ≤ p) :
    weight (x/p) ≤ p^(-(θ/2))*weight x := by
  have p0 : 0 < p := by linarith
  have hl := log_lower hx.le
  have hl' := log_lower (div_pos hx p0).le
  have h1 : 0 < Real.sqrt (100 + Real.log (2+x)) := Real.sqrt_pos_of_pos (by linarith)
  have h2 : 0 < Real.sqrt (100 + Real.log (2+x/p)) := Real.sqrt_pos_of_pos (by linarith)
  unfold weight
  rw [Real.div_rpow hx.le p0.le, div_div, Real.rpow_neg p0.le, inv_mul_eq_div, div_div]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  refine (mul_le_mul_of_nonneg_right (root_ratio hx hp)
     (show 0 ≤ p^(θ/2) by positivity)).trans_eq ?_
  rw [mul_right_comm, ← Real.rpow_add p0, add_halves]

lemma weight_lower {x : ℝ} (hx : 0 < x) :
    x^θ / Real.sqrt (Real.log (2+x)) ≤ 20 * weight x := by
  have hl := log_lower hx.le
  have hl' : 0 < Real.log (2+x) := by linarith
  have h1 : 0 < Real.sqrt (100 + Real.log (2+x)) := Real.sqrt_pos_of_pos (by linarith)
  have h2 : 0 < Real.sqrt (Real.log (2+x)) := by positivity
  have ht : Real.sqrt (100 + Real.log (2+x)) ≤ 20 * Real.sqrt (Real.log (2+x)) := by
    have ht := Real.sqrt_le_sqrt
      (show 100 + Real.log (2+x) ≤ (20:ℝ)^2 * Real.log (2+x) by linarith)
    rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 20)] at ht
  unfold weight
  rw [← mul_div_assoc, div_le_div_iff₀ h2 h1, mul_comm (20:ℝ) (x^θ), mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

lemma weight_upper {x : ℝ} (hx : 0 < x) :
    weight x ≤ x^θ / Real.sqrt (Real.log (2+x)) := by
  have hl : 0 < Real.log (2+x) := by linarith [log_lower hx.le]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.sqrt_le_sqrt (by linarith))

lemma weight_bare {x : ℝ} (hx : 0 < x) : weight x ≤ x^θ := by
  apply div_le_self (by positivity)
  exact Real.one_le_sqrt.mpr (by linarith [log_lower hx.le])

lemma weight_at_zero {x : ℝ} (hx : 0 < x) (hx' : x < 1) : x ≤ 20*weight x := by
  have h1 : Real.log (2+x) ≤ 2+x-1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : 0 < Real.sqrt (100+Real.log (2+x)) :=
    Real.sqrt_pos_of_pos (by linarith [log_lower hx.le])
  have h3 : Real.sqrt (100+Real.log (2+x)) ≤ 20 :=
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
  have h4 : x ≤ x^θ := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hx hx'.le (by norm_num [θ] : θ ≤ 1)
  unfold weight
  rw [← mul_div_assoc, le_div_iff₀ h2, mul_comm]
  exact mul_le_mul h3 h4 hx.le (by norm_num)

def light (h d x : ℝ) :=
  x^θ * h^d + x^(θ/2) * h^(-(1/640000:ℝ))

lemma light_scale {h : ℝ} (hh : 0 < h) (d x p : ℝ) (hx : 0 < x) (hp : 1 ≤ p) :
    light h d (x/p) ≤ p^(-(θ/2))*light h d x := by
  have hp0 : 0 < p := by linarith
  have h1 : p^(-θ) ≤ p^(-(θ/2)) := Real.rpow_le_rpow_of_exponent_le hp (by norm_num [θ])
  unfold light
  rw [Real.div_rpow hx.le hp0.le, Real.div_rpow hx.le hp0.le, mul_add]
  refine add_le_add ?_ ?_
  · rw [div_eq_mul_inv, ← Real.rpow_neg hp0.le, mul_comm (x^θ), mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · rw [div_eq_mul_inv, ← Real.rpow_neg hp0.le, mul_comm (x^(θ/2)), mul_assoc]

lemma light_small {h x : ℝ} (hh : 0 < h) (d : ℝ) (hx : 0 < x)
    (hs : x ≤ h^(-(1/3200:ℝ))) : x^θ ≤ light h d x := by
  have he := Real.rpow_le_rpow hx.le hs (by norm_num [θ] : 0 ≤ θ/2)
  rw [← Real.rpow_mul hh.le, show -(1/3200:ℝ)*(θ/2) = -(1/640000:ℝ) by norm_num [θ]] at he
  unfold light
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  calc
    x^θ = x^(θ/2) * x^(θ/2) := by rw [← Real.rpow_add hx, add_halves]
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

lemma light_large {h x d : ℝ} (hh : 0 < h) (hh' : h ≤ 1/2)
    (hd : d ≤ 1/640000) (hx : h^(-(1/1600:ℝ)) ≤ x) :
    light h d x ≤ 2 * (x^θ*h^d) := by
  have hx0 : 0 < x := (Real.rpow_pos_of_pos hh _).trans_le hx
  have he := Real.rpow_le_rpow (Real.rpow_nonneg hh.le _) hx
    (by norm_num [θ] : 0 ≤ θ/2)
  rw [← Real.rpow_mul hh.le, show -(1/1600:ℝ)*(θ/2) = -(1/320000:ℝ) by norm_num [θ]] at he
  have h1 : h^(-(1/640000:ℝ)) ≤ x^(θ/2) * h^d := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity))
    rw [← Real.rpow_add hh]
    exact Real.rpow_le_rpow_of_exponent_ge hh (by linarith) (by linarith)
  unfold light
  rw [two_mul]
  apply add_le_add le_rfl
  simpa only [← mul_assoc, ← Real.rpow_add hx0, add_halves] using
    mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx0.le (θ/2))

def Inc (B : Blocks) : Prop :=
  ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧
    ∀ h x x' : ℝ, 0 < h → h ≤ 1/2 → h^(-(1/3200 : ℝ)) ≤ x →
      x ≤ x' → x' ≤ (1+h)*x → |E B ∅ x' - E B ∅ x| ≤ C * x^θ * h^δ

private lemma E_small (B : Blocks) (I : Finset ℕ) (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    |E B I x| ≤ 20 * weight x := by
  have hz : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx1
  simp only [E, hz, Icc_eq_empty_of_lt (by decide : (0:ℕ)<1), sum_empty, zero_sub,
    abs_neg, abs_mul, abs_of_pos hx]
  exact (mul_le_of_le_one_left hx.le (arith_slope_le B I)).trans (weight_at_zero hx hx1)

private lemma rec_diff (B : Blocks) {t : ℝ} (ht : 0 < t) :
    Recursion B (fun I x => E B I (t*x) - E B I x) := by
  intro I i hi x hx
  simp only
  rw [E_insert B I hi (t*x) (mul_pos ht hx), E_insert B I hi x hx]
  simp_rw [mul_sub, sum_sub_distrib, mul_div_assoc]
  ring

private lemma onepow {C : ℝ} (hC : 1 ≤ C) (n : ℕ) : C ≤ C^(n+1) := by
  simpa using pow_le_pow_right₀ hC (by omega : 1 ≤ n+1)

lemma lifted_decay (B : Blocks) (hd : Decay B) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ I : Finset ℕ, ∀ x : ℝ, 0 < x →
      |E B I x| ≤ D^(I.card+1) * weight x := by
  obtain ⟨C,hC,h⟩ := hd
  have hD : 1 ≤ 20*C := by linarith
  refine ⟨20*C,hD, lift_base B (E B) (fun I _ hi x hx => E_insert B I hi x hx)
    weight (fun _ hx => (weight_pos hx).le) weight_scale _ (by linarith) ?_ ?_⟩
  · intro I x hx hx1
    refine (E_small B I x hx hx1).trans (mul_le_mul_of_nonneg_right ?_ (weight_pos hx).le)
    exact (show 20 ≤ 20*C by linarith).trans (onepow hD I.card)
  · intro x hx
    refine (h x hx).trans ?_
    rw [mul_div_assoc, mul_comm 20, mul_assoc]
    exact mul_le_mul_of_nonneg_left (weight_lower (zero_lt_one.trans_le hx)) (by linarith)

private lemma diff_bare (B : Blocks) {D : ℝ} (hD : 1 ≤ D)
    (h : ∀ I : Finset ℕ, ∀ x : ℝ, 0 < x → |E B I x| ≤ D^(I.card+1) * weight x)
    (I : Finset ℕ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (ht' : t ≤ 2) :
    |E B I (t*x) - E B I x| ≤ 3 * D^(I.card+1) * x^θ := by
  have D0 : 0 < D := by linarith
  have h1 := weight_bare (mul_pos ht hx)
  rw [Real.mul_rpow ht.le hx.le] at h1
  have h2 : t^θ ≤ 2 :=
    (Real.rpow_le_rpow ht.le ht' (by norm_num [θ] : 0 ≤ θ)).trans
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num [θ] : θ ≤ 1))
  have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx.le θ))
  have h4 := add_le_add (mul_le_mul_of_nonneg_left h3
    (show 0 ≤ D^(I.card+1) by positivity))
    (mul_le_mul_of_nonneg_left (weight_bare hx) (show 0 ≤ D^(I.card+1) by positivity))
  refine (abs_sub _ _).trans ((add_le_add (h I _ (mul_pos ht hx)) (h I x hx)).trans
    (h4.trans_eq ?_))
  ring

lemma kernel_from_inc (B : Blocks) (hd : Decay B) (hi : Inc B) : Kernel B := by
  obtain ⟨D,hD,h⟩ := lifted_decay B hd
  obtain ⟨A,hA,hδ,hA1,hδ1⟩ := hi
  let C := A + 3*D
  let d := min hA (1/640000)
  have hc : 2 ≤ C := by unfold C; linarith
  have hc1 : 1 ≤ C := by linarith
  have hc0 : 0 < C := by linarith
  have hD0 : 0 < D := by linarith
  have hdom : 3*D ≤ C := by unfold C; linarith
  have hdom' : A ≤ C := by unfold C; linarith
  have hd0 : 0 < d := lt_min hA1 (by norm_num)
  refine ⟨2*C, d, by linarith, hd0, ?_, ?_⟩
  · intro I x hx
    rw [mul_div_assoc]
    exact (h I x (zero_lt_one.trans_le hx)).trans (mul_le_mul
      (pow_le_pow_left₀ hD0.le (by linarith : D ≤ 2*C) _)
      (weight_upper (zero_lt_one.trans_le hx)) (weight_pos (zero_lt_one.trans_le hx)).le
      (by positivity))
  intro I h' x x' hh hh' hx hxx' hx'
  have hx0 : 0 < x := (Real.rpow_pos_of_pos hh _).trans_le hx
  let t := x'/x
  have ht : 1 ≤ t := (one_le_div hx0).mpr hxx'
  have ht1 : t ≤ 1+h' := (div_le_iff₀ hx0).mpr hx'
  have ht0 : 0 < t := by linarith
  have small (J : Finset ℕ) (y : ℝ) (hy : 0 < y) (hsmall : y ≤ h'^(-(1/3200:ℝ))) :
      |E B J (t*y) - E B J y| ≤ C^(J.card+1)*light h' d y := by
    refine (diff_bare B hD h J hy ht0 (by linarith)).trans ?_
    refine mul_le_mul ?_ (light_small hh d hy hsmall) (by positivity) (by positivity)
    have h3 := onepow (by norm_num : (1:ℝ) ≤ 3) J.card
    refine (mul_le_mul_of_nonneg_right h3 (show 0 ≤ D^(J.card+1) by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hdom _
  have hsmall' (J : Finset ℕ) (y : ℝ) (hy : 0 < y) (hy1 : y < 1) :
      |E B J (t*y) - E B J y| ≤ C^(J.card+1)*light h' d y := by
    exact small J y hy (hy1.le.trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      hh (by linarith) (by norm_num)))
  have hbase (y : ℝ) (hy : 1 ≤ y) : |E B ∅ (t*y)-E B ∅ y| ≤ C*light h' d y := by
    have hy0 := zero_lt_one.trans_le hy
    rcases le_total y (h'^(-(1/3200:ℝ))) with hs|hs
    · simpa using small ∅ y hy0 hs
    refine (hδ1 h' y (t*y) hh hh' hs (le_mul_of_one_le_left hy0.le ht)
      (mul_le_mul_of_nonneg_right ht1 hy0.le)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul hdom' ?_ (by positivity) hc0.le
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hh (by linarith) (min_le_left hA (1/640000)))
      (Real.rpow_nonneg hy0.le θ)).trans (le_add_of_nonneg_right (by positivity))
  have hb := lift_base B _ (rec_diff B ht0) (light h' d)
    (fun y hy => by unfold light; positivity) (light_scale hh d) C hc hsmall' hbase I x hx0
  rw [show t*x = x' from div_mul_cancel₀ _ hx0.ne'] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_left
    (light_large hh hh' (min_le_right hA (1/640000)) hx)
    (show 0 ≤ C^(I.card+1) by positivity)).trans ?_)
  rw [mul_pow, mul_assoc _ (x^θ), ← mul_assoc, mul_comm (C^(I.card+1))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (onepow (by norm_num : (1:ℝ) ≤ 2) I.card) (by positivity)) (by positivity)

end BH01.Repair

end

noncomputable section
open scoped Classical
open Finset
namespace BH01.Repair

private def qmul : ArithmeticFunction ℝ :=
  ⟨q, by simp [q, Real.zero_rpow (by norm_num [lam] : -lam ≠ 0)]⟩

private lemma qm : qmul.IsMultiplicative := by
  constructor
  · change q 1 = 1
    simp [q]
  · intro a b _
    exact arith_q_mul a b

private def jump (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, (1 - q p)

private lemma jump_unit (n : ℕ) : 0 ≤ jump n ∧ jump n ≤ 1 := by
  have hq (p : ℕ) (hp : p ∈ n.primeFactors) : 0 ≤ 1-q p :=
    sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
      (by norm_num [lam]))
  exact ⟨prod_nonneg hq, prod_le_one₀ hq (fun p _ => sub_le_self _ (by unfold q; positivity))⟩

private lemma H_formula (x : ℝ) :
    arithH x = ∑ n ∈ Icc 1 ⌊x⌋₊, jump n := by
  have h := arith_conv_sum (fun n => (ArithmeticFunction.moebius n:ℝ) * q n) (fun _ => 1) x
  simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_one] at h
  refine h.trans (sum_congr rfl fun n hn => ?_)
  rw [Nat.sum_divisorsAntidiagonal
     (fun i _ => (ArithmeticFunction.moebius i:ℝ) * q i)]
  exact (qm.prodPrimeFactors_one_sub qmul (Nat.ne_of_gt (mem_Icc.mp hn).1)).symm

private lemma H_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ arithH x ∧ arithH x ≤ x := by
  rw [H_formula]
  refine ⟨sum_nonneg (fun n _ => (jump_unit n).1), ?_⟩
  refine le_trans (sum_le_sum (fun n _ => (jump_unit n).2)) ?_
  simpa [Nat.card_Icc] using Nat.floor_le hx

private lemma H_diff {x y : ℝ} (h : x ≤ y) :
    0 ≤ arithH y - arithH x ∧ arithH y - arithH x ≤ (⌊y⌋₊:ℝ) - ⌊x⌋₊ := by
  have he := Nat.floor_mono h
  have hs : Icc 1 ⌊y⌋₊ = Icc 1 ⌊x⌋₊ ∪ Ioc ⌊x⌋₊ ⌊y⌋₊ := by
    ext n
    simp only [mem_Icc,mem_union,mem_Ioc]
    omega
  rw [H_formula, H_formula, hs, sum_union (disjoint_left.mpr
    (fun n hn hn' => (mem_Ioc.mp hn').1.not_ge (mem_Icc.mp hn).2)), add_sub_cancel_left]
  refine ⟨sum_nonneg (fun n _ => (jump_unit n).1), ?_⟩
  refine le_trans (sum_le_sum (fun n _ => (jump_unit n).2)) ?_
  simp [Nat.card_Ioc, Nat.cast_sub he]

private lemma mother0 {x : ℝ} (h : x < 1) : mother x = -(baseSlope*x) := by
  rw [mother, Nat.floor_eq_zero.mpr h]
  simp

lemma mother_flat {x t : ℝ} (hx : 0 ≤ x) (ht : 1 ≤ t) (h : t*x < 1) :
    mother (t*x) - t * mother x = 0 := by
  rw [mother0 h, mother0 ((le_mul_of_one_le_left hx ht).trans_lt h)]
  ring

private lemma mother_inc {z t h : ℝ} (hz : 0 < z) (ht : 1 ≤ t) (hth : t ≤ 1+h) :
    |mother (t*z) - t * mother z| ≤
      h*z + if ⌊z⌋₊ = ⌊t*z⌋₊ then 0 else 1 := by
  have h0 : z ≤ t*z := le_mul_of_one_le_left hz.le ht
  have h1 := H_bounds hz.le
  have h2 := H_diff h0
  have h3 := mul_le_mul_of_nonneg_right hth hz.le
  have h4 := mul_nonneg (sub_nonneg.mpr ht) h1.1
  have h5 := mul_le_mul_of_nonneg_left h1.2 (sub_nonneg.mpr ht)
  change |(arithH (t*z) - baseSlope * (t*z)) - t * (arithH z - baseSlope*z)| ≤ _
  rw [abs_le]
  split
  · next h =>
    rw [h] at h2
    constructor <;> linarith only [h0,h2.1,h2.2,h3,h4,h5]
  · constructor <;>
      linarith only [h0,h2.1,h2.2,h3,h4,h5,Nat.lt_floor_add_one z,Nat.floor_le (hz.trans_le h0).le]

private lemma mother_all (h : MotherBound) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℝ, 0 < z → |mother z| ≤ C*z^gam := by
  obtain ⟨C,hc,hbound⟩ := h
  refine ⟨1+C+|baseSlope|, by linarith [abs_nonneg baseSlope], ?_⟩
  intro z hz
  rcases le_or_gt 1 z with hz1|hz1
  · exact (hbound _ hz1).trans (mul_le_mul_of_nonneg_right
      (by linarith [abs_nonneg baseSlope]) (by positivity))
  rw [mother0 hz1, abs_neg, abs_mul, abs_of_pos hz]
  have h1 : z ≤ z^gam := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hz hz1.le (by norm_num [gam] : gam ≤ 1)
  exact mul_le_mul (by linarith) h1 hz.le (by positivity)

abbrev cut : ℝ := 1/10000000
abbrev gain : ℝ := 1/50000000000
abbrev sl : ℝ := 1/10000
abbrev cutSet (h : ℝ) := Icc 1 ⌊h^(-cut)⌋₊

def cross (z t : ℝ) (n : ℕ) : ℝ := if z ≤ (n:ℝ) ∧ (n:ℝ) ≤ t*z then 1 else 0

lemma cross_nn (z t : ℝ) (n : ℕ) : 0 ≤ cross z t n := by
  unfold cross
  split <;> norm_num

private lemma cut_floor {z t h : ℝ} (hz : 0 < z) (ht : 1 ≤ t) (hc : t*z < h^(-cut)) :
    (if ⌊z⌋₊ = ⌊t*z⌋₊ then (0:ℝ) else 1) ≤ ∑ n ∈ cutSet h, cross z t n := by
  split
  · exact sum_nonneg fun n _ => cross_nn z t n
  · next ne =>
    have hz' := le_mul_of_one_le_left hz.le ht
    have h1 := lt_of_le_of_ne (Nat.floor_mono hz') ne
    have h2 : z ≤ (⌊t*z⌋₊:ℝ) :=
      (Nat.lt_floor_add_one z).le.trans (by exact_mod_cast h1)
    have h3 : ⌊t*z⌋₊ ∈ cutSet h :=
      mem_Icc.mpr ⟨(show 0 < ⌊t*z⌋₊ by omega), Nat.floor_mono hc.le⟩
    have he : cross z t ⌊t*z⌋₊ = 1 := ite_eq_left ⟨h2,Nat.floor_le (hz.le.trans hz')⟩
    exact he.ge.trans (single_le_sum (f := cross z t) (fun _ _ => cross_nn _ _ _) h3)

private lemma two_rpow {r : ℝ} (hr : r ≤ 1) : (2:ℝ)^r ≤ 2 := by
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hr

private lemma large_gain {h z : ℝ} (hh : 0 < h) (hz : 0 < z) (hg : h^(-cut) ≤ 2*z) :
    z^gam ≤ 2*z^θ*h^gain := by
  have e1 : (h^(-cut))^(θ-gam) = h^(-gain) := by
    rw [← Real.rpow_mul hh.le]
    congr 1
    norm_num [θ, gam, cut, gain]
  have e2 := Real.rpow_le_rpow (by positivity) hg
    (by norm_num [θ,gam] : 0 ≤ θ-gam)
  rw [e1, Real.mul_rpow (by norm_num) hz.le] at e2
  have e3 := e2.trans (mul_le_mul_of_nonneg_right (two_rpow
    (by norm_num [θ,gam] : θ-gam ≤ 1)) (by positivity))
  calc
    _ = z^gam * h^(-gain) * h^gain := by
      rw [mul_assoc, ← Real.rpow_add hh, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ z^gam * (2*z^(θ-gam)) * h^gain :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e3 (by positivity)) (by positivity)
    _ = _ := by rw [mul_left_comm, ← Real.rpow_add hz, add_sub_cancel]

private lemma far_inc {C : ℝ} (hC : 1 ≤ C)
    (hb : ∀ z : ℝ, 0 < z → |mother z| ≤ C*z^gam)
    {z t h : ℝ} (hz : 0 < z) (ht : 1 ≤ t) (ht2 : t ≤ 2)
    (hh : 0 < h) (hg : h^(-cut) ≤ t*z) :
    |mother (t*z) - t * mother z| ≤ z^θ * (8*C*h^gain) := by
  have ht0 : 0 < t := by linarith
  have hc : 0 < C := by linarith
  have tpow := (Real.rpow_le_rpow ht0.le ht2 (by norm_num [gam] : 0 ≤ gam)).trans
    (two_rpow (by norm_num [gam] : gam ≤ 1))
  have a := hb (t*z) (mul_pos ht0 hz)
  rw [Real.mul_rpow ht0.le hz.le] at a
  have a' := a.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right tpow (Real.rpow_nonneg hz.le gam)) hc.le)
  have b := mul_le_mul ht2 (hb z hz) (abs_nonneg _) (by norm_num)
  have c := large_gain hh hz (hg.trans (mul_le_mul_of_nonneg_right ht2 hz.le))
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos ht0]
  linarith only [a', b, mul_le_mul_of_nonneg_left c hc.le]

private lemma near_inc {C : ℝ} (hC : 1 ≤ C)
    {z t h : ℝ} (hz : 0 < z) (ht : 1 ≤ t) (hth : t ≤ 1+h)
    (hh : 0 < h) (hh' : h ≤ 1/2) (hg : t*z < h^(-cut)) :
    |mother (t*z) - t * mother z| ≤
       z^θ * (8*C*h^gain + 2 * ∑ n ∈ cutSet h, cross z t n) := by
  have hs := sum_nonneg (s := cutSet h) fun n _ => cross_nn z t n
  have hc : 0 < C := by linarith
  by_cases small : t*z < 1
  · rw [mother_flat hz.le ht small, abs_zero]
    positivity
  have ht2 : t ≤ 2 := by linarith
  have z1 := (le_of_not_gt small).trans (mul_le_mul_of_nonneg_right ht2 hz.le)
  have z2 := Real.one_le_rpow z1 (by norm_num [θ] : 0 ≤ θ)
  rw [Real.mul_rpow (by norm_num) hz.le] at z2
  have z3 := z2.trans (mul_le_mul_of_nonneg_right
    (two_rpow (by norm_num [θ] : θ ≤ 1)) (Real.rpow_nonneg hz.le θ))
  have h1 : h*z ≤ h^gain := by
    refine (mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_left hz.le ht).trans hg.le) hh.le).trans ?_
    nth_rw 1 [← Real.rpow_one h]
    rw [← Real.rpow_add hh]
    exact Real.rpow_le_rpow_of_exponent_ge hh (by linarith) (by norm_num [cut,gain])
  have h2 := (mother_inc hz ht hth).trans (add_le_add h1 (cut_floor hz ht hg))
  have h3 : 1 ≤ z^θ * (8*C) := by
    have := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ 8*C by linarith)
      (Real.rpow_nonneg hz.le θ)
    linarith only [this,z3]
  exact h2.trans (by
    linarith only [mul_le_mul_of_nonneg_right z3 hs,
      mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hh.le gain)])

lemma cut_bound (hm : MotherBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z t h : ℝ), 0 < z → 1 ≤ t → t ≤ 1+h →
    0 < h → h ≤ 1/2 → |mother (t*z) - t * mother z| ≤
      z^θ * (C*h^gain + 2 * ∑ n ∈ cutSet h, cross z t n) := by
  obtain ⟨C,hC,hb⟩ := mother_all hm
  refine ⟨8*C,by linarith,?_⟩
  intro z t h hz ht hth hh hh'
  rcases lt_or_ge (t*z) (h^(-cut)) with hg|hg
  · exact near_inc hC hz ht hth hh hh' hg
  exact (far_inc hC hb hz ht (by linarith) hh hg).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (sum_nonneg fun _ _ => cross_nn _ _ _))) (by positivity))

end BH01.Repair

end

noncomputable section
open scoped Classical
open Finset
namespace BH01.Repair

private lemma small_slice (B : Blocks) {R V h : ℝ}
    (hR : 1 < R) (hh : 0 ≤ h) (hhR : h*R^2 ≤ 1)
    (t : Finset ℕ) (ht : ∀ d ∈ t, R ≤ (d:ℝ) ∧ V ≤ (d:ℝ) ∧
      (d:ℝ) ≤ (1+h)*V ∧ (d:ℝ) ≤ R^2) :
    ∑ d ∈ t, nu B d ≤ 2 * R^(-(θ/4)) := by
  have hR0 := zero_lt_one.trans hR
  have sub : t ⊆ Icc ⌈V⌉₊ (⌈V⌉₊+1) := by
    intro d hd
    obtain ⟨_,h1,h2,h3⟩ := ht d hd
    refine mem_Icc.mpr ⟨Nat.ceil_le.mpr h1, ?_⟩
    have h4 := mul_le_mul_of_nonneg_left (h1.trans h3) hh
    exact_mod_cast (show (d:ℝ) ≤ (⌈V⌉₊:ℝ)+1 by linarith [Nat.le_ceil V])
  have hc : t.card ≤ 2 := (card_le_card sub).trans (by rw [Nat.card_Icc]; omega)
  calc
    _ ≤ ∑ _d ∈ t, R^(-(θ/4)) := by
      refine sum_le_sum (fun d hd => ?_)
      have h1 := (ht d hd).1
      have h2 : d ≠ 0 := (Nat.cast_pos.mp (hR0.trans_le h1)).ne'
      exact (nu_point B d h2).trans
        ((Real.rpow_le_rpow_of_nonpos hR0 h1 (by norm_num : (-(1/2):ℝ) ≤ 0)).trans
          (Real.rpow_le_rpow_of_exponent_le hR.le (by norm_num [θ])))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

private lemma pair_range (B : Blocks) {j n : ℕ} (hn : pairIn B j n) :
    (B.y j:ℝ)^2 ≤ n ∧ (n:ℝ) ≤ (B.y (j+1):ℝ)^2 := by
  obtain ⟨p,hp,r,hr,_,rfl⟩ := hn
  rw [sq, sq]
  exact_mod_cast (And.intro (Nat.mul_le_mul (mem_cell.mp hp).1.1 (mem_cell.mp hr).1.1)
    (Nat.mul_le_mul (mem_cell.mp hp).1.2.le (mem_cell.mp hr).1.2.le))

private lemma pair_one (B : Blocks) (j : ℕ) (a : Finset ℕ)
    (h : ∀ n ∈ a, pairIn B j n)
    {X : ℝ} (hx : 0 < X) (hj : X ≤ (B.y (j+1):ℝ)) :
    ∑ n ∈ a, nu B n ≤ 4*X^(-β) := by
  refine (nu_pair_bound B j a h).trans ?_
  have h1 : X/2 ≤ (B.y j:ℝ) := by linarith [B.ratio j]
  have h2 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < X/2) h1
    (by norm_num [β] : -β ≤ 0)
  rw [Real.div_rpow hx.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    div_inv_eq_mul] at h2
  have h3 : (2:ℝ)^β ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num [β] : β ≤ 1)
  linarith only [h2, mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hx.le (-β))]

private lemma pair_slice (B : Blocks) {R V h : ℝ}
    (hR : 1 < R) (hh : 0 ≤ h) (hhR : h*R^2 ≤ 1)
    (t : Finset ℕ) (ht : ∀ d ∈ t, R ≤ (d:ℝ) ∧ V ≤ (d:ℝ) ∧ (d:ℝ) ≤ (1+h)*V)
    (hf : ∀ d ∈ t, ∃ j, pairIn B j d) :
    ∑ d ∈ t, nu B d ≤ 20 * R^(-(θ/4)) := by
  choose! f hw using hf
  let X := Real.sqrt (max R V)
  have hR0 := zero_lt_one.trans hR
  have hx1 : 1 ≤ X := Real.one_le_sqrt.mpr (hR.le.trans (le_max_left _ _))
  have hx0 := zero_lt_one.trans_le hx1
  have hx2 : X^2 = max R V := Real.sq_sqrt (le_max_of_le_left hR0.le)
  have hj : ∀ j ∈ t.image f, (B.y (j+1):ℝ) ≥ X ∧ (B.y j:ℝ) ≤ (1+h)*X := by
    intro j hmem
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hmem
    obtain ⟨hl,hu⟩ := pair_range B (hw d hd)
    obtain ⟨h1,h2,h3⟩ := ht d hd
    constructor
    · exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, (max_le h1 h2).trans hu⟩
    · apply (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp
      have h0 : 1+h ≤ (1+h)^2 := by nlinarith
      rw [mul_pow, hx2]
      exact hl.trans (h3.trans (mul_le_mul_of_nonneg_left (le_max_right R V)
        (by positivity) |>.trans (mul_le_mul_of_nonneg_right h0 (le_max_of_le_left hR0.le))))
  have hc := cell_short_bound B (t.image f) hx1 hh hj
  have hneg : X^(-β) ≤ R^(-(θ/4)) := by
    have hRX : R ≤ X^2 := hx2.symm ▸ le_max_left _ _
    have h1 := Real.rpow_le_rpow_of_nonpos hR0 hRX (by norm_num [θ] : -θ ≤ 0)
    rw [← Real.rpow_natCast_mul hx0.le, show (↑(2:ℕ):ℝ)*(-θ) = -β by norm_num [θ,β]] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hR.le (by norm_num [θ]))
  have hneg' : h ≤ R^(-(θ/4)) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hR.le
      (show -(↑(2:ℕ):ℝ) ≤ -(θ/4) by norm_num [θ]))
    rw [Real.rpow_neg hR0.le, Real.rpow_natCast, ← one_div]
    exact (le_div_iff₀ (by positivity)).mpr hhR
  rw [← sum_fiberwise_of_maps_to (fun d => mem_image_of_mem f)]
  calc
    _ ≤ ∑ _j ∈ t.image f, 4 * X^(-β) := by
      refine sum_le_sum (fun j hjs => pair_one B j _
        (fun d hd => ?_) hx0 (hj j hjs).1)
      exact (mem_filter.mp hd).2 ▸ hw d (mem_filter.mp hd).1
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have he : X^β * X^(-β) = 1 := by rw [← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero]
      linarith only [mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx0.le (-β)),
        hneg,hneg',congrArg (fun z => h*z) he]

private def single (B : Blocks) (d : ℕ) :=
  (∀ p ∈ d.primeFactors, p < B.y 0) ∨ (∃ j, d.primeFactors ⊆ cell B j)

private lemma single_moment (B : Blocks) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : Finset ℕ,
      (∀ d ∈ t, 1 < d ∧ single B d ∧ ¬ ∃ j, pairIn B j d) →
      ∑ d ∈ t, nu B d * (d:ℝ)^(θ/4) ≤ C := by
  obtain ⟨H,hH,hh⟩ := nu_head_moment B
  obtain ⟨N,hN,hn⟩ := nu_nonpair_moment B
  refine ⟨H+N, by positivity, ?_⟩
  intro t ht
  let head (d : ℕ) := ∀ p ∈ d.primeFactors, p < B.y 0
  rw [← sum_filter_add_sum_filter_not t head]
  refine add_le_add (hh _ fun d hd => ⟨(ht d (mem_filter.mp hd).1).1.le, (mem_filter.mp hd).2⟩) ?_
  let v := t.filter fun d => ¬head d
  have chosen : ∀ d ∈ v, ∃ j, d.primeFactors ⊆ cell B j := by
    intro d hd
    exact (ht d (mem_filter.mp hd).1).2.1.resolve_left (mem_filter.mp hd).2
  choose! f hf using chosen
  rw [← sum_fiberwise_of_maps_to (fun d => mem_image_of_mem f)]
  refine hn _ _ (fun j _ d hd => ?_)
  obtain ⟨hd',hj⟩ := mem_filter.mp hd
  obtain ⟨h1,_,h3⟩ := ht d (mem_filter.mp hd').1
  exact ⟨h1,hj ▸ hf d hd',fun e => h3 ⟨j,e⟩⟩

private lemma bound_slice (B : Blocks) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R V h : ℝ), 1 < R → 0 ≤ h → h*R^2 ≤ 1 →
      ∀ t : Finset ℕ, (∀ d ∈ t, R ≤ (d:ℝ) ∧ V ≤ (d:ℝ) ∧ (d:ℝ) ≤ (1+h)*V ∧
        ((d:ℝ) ≤ R^2 ∨ single B d)) →
      ∑ d ∈ t, nu B d ≤ C * R^(-(θ/4)) := by
  obtain ⟨C,hC,hc⟩ := single_moment B
  refine ⟨2+(20+C), by positivity, ?_⟩
  intro R V h hR hh hhR t ht
  have hR0 := zero_lt_one.trans hR
  let big : Finset ℕ := t.filter fun d : ℕ => ¬(d:ℝ) ≤ R^2
  let keep := big.filter fun d => ¬ ∃ j, pairIn B j d
  rw [add_mul, add_mul, ← sum_filter_add_sum_filter_not t (fun d => (d:ℝ) ≤ R^2)]
  refine add_le_add (small_slice B (V := V) hR hh hhR _ ?_) ?_
  · intro d hd
    obtain ⟨h1,h2,h3,_⟩ := ht d (mem_filter.mp hd).1
    exact ⟨h1,h2,h3,(mem_filter.mp hd).2⟩
  rw [← sum_filter_add_sum_filter_not big (fun d => ∃ j, pairIn B j d)]
  refine add_le_add (pair_slice B (V := V) hR hh hhR _ ?_ (fun _ hmem => (mem_filter.mp hmem).2)) ?_
  · intro d hd
    obtain ⟨h1,h2,h3,_⟩ := ht d (mem_filter.mp (mem_filter.mp hd).1).1
    exact ⟨h1,h2,h3⟩
  rw [Real.rpow_neg hR0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), sum_mul]
  have hk : ∀ d ∈ keep, d ∈ t ∧ 1 < d ∧ single B d ∧ ¬ ∃ j, pairIn B j d := by
    intro d hd
    obtain ⟨hb,hno⟩ := mem_filter.mp hd
    obtain ⟨htd,hbig⟩ := mem_filter.mp hb
    have h1 := hR.trans_le (ht d htd).1
    exact ⟨htd, by exact_mod_cast h1, (ht d htd).2.2.2.resolve_left hbig, hno⟩
  refine le_trans ?_ (hc keep fun d hd => (hk d hd).2)
  exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hR0.le (ht d (hk d hd).1).1 (by norm_num [θ])) (nu_nonneg _ _)

/-- Short interval bound with a separate threshold for the slice divisor.
Each integer is assigned one factor and the rest of the product is held fixed. -/
lemma short_aux (B : Blocks) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R V h : ℝ), 1 < R → 0 ≤ h → h*R^2 ≤ 1 →
      ∀ t : Finset ℕ, (∀ n ∈ t, R^2 ≤ (n:ℝ) ∧ V ≤ (n:ℝ) ∧ (n:ℝ) ≤ (1+h)*V) →
      ∃ v : Finset ℕ, (∀ l ∈ v, 1 ≤ l ∧ (l:ℝ) ≤ (1+h)*V) ∧
      ∑ n ∈ t, nu B n ≤ C * R^(-(θ/4)) * ∑ l ∈ v, nu B l := by
  obtain ⟨C,hC,hc⟩ := bound_slice B
  refine ⟨C,hC,?_⟩
  intro R V h hR hh hhR t ht
  have hx : ∀ n ∈ t, ∃ d l : ℕ, d*l=n ∧ nu B n=nu B d * nu B l ∧
      R ≤ (d:ℝ) ∧ ((d:ℝ) ≤ R^2 ∨ single B d) :=
    fun n hn => nu_slice B hR (ht n hn).1
  choose! d l hdl using hx
  have hl : ∀ n ∈ t, 1 ≤ l n ∧ (l n:ℝ) ≤ (1+h)*V := by
    intro n hn
    have hn1 : 0 < n := Nat.cast_pos.mp (lt_of_lt_of_le (by nlinarith : 0 < R^2) (ht n hn).1)
    have hdiv : l n ∣ n := ⟨d n, (hdl n hn).1.symm.trans (Nat.mul_comm _ _)⟩
    exact ⟨Nat.pos_of_dvd_of_pos hdiv hn1,
      (Nat.cast_le.mpr (Nat.le_of_dvd hn1 hdiv)).trans (ht n hn).2.2⟩
  refine ⟨t.image l, ?_, ?_⟩
  · intro a ha
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
    exact hl n hn
  rw [← sum_fiberwise_of_maps_to (fun n => mem_image_of_mem l), mul_sum]
  apply sum_le_sum
  intro a ha
  have ha0 : 0 < (a:ℝ) := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
    exact Nat.cast_pos.mpr (hl n hn).1
  let s := t.filter fun n => l n = a
  have he : ∀ n ∈ s, d n*a=n ∧ nu B n=nu B (d n)*nu B a := by
    intro n hn
    obtain ⟨htn,ha'⟩ := mem_filter.mp hn
    rw [← ha']
    exact ⟨(hdl n htn).1,(hdl n htn).2.1⟩
  have hi : Set.InjOn d s := by
    intro m hm n hn eq
    exact (he m hm).1.symm.trans (by rw [eq, (he n hn).1])
  have hw : ∀ r ∈ s.image d, R ≤ (r:ℝ) ∧ V/a ≤ (r:ℝ) ∧ (r:ℝ) ≤ (1+h)*(V/a) ∧
      ((r:ℝ) ≤ R^2 ∨ single B r) := by
    intro r hr
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hr
    have htn := (mem_filter.mp hn).1
    have eq : (d n:ℝ)*a = n := by exact_mod_cast (he n hn).1
    rw [← mul_div_assoc, div_le_iff₀ ha0, le_div_iff₀ ha0, eq]
    exact ⟨(hdl n htn).2.2.1, (ht n htn).2.1, (ht n htn).2.2, (hdl n htn).2.2.2⟩
  calc
    _ = ∑ n ∈ s, nu B (d n)*nu B a := sum_congr rfl (fun n hn => (he n hn).2)
    _ = (∑ n ∈ s.image d, nu B n)*nu B a := by rw [sum_image hi, sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hc R (V/a) h hR hh hhR _ hw) (nu_nonneg _ _)

lemma nu_short (B : Blocks) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R V h X : ℝ), 1 < R → 0 ≤ h → h*R^2 ≤ 1 →
      R^2 ≤ V → (1+h)*V ≤ X → ∀ t : Finset ℕ,
      (∀ n ∈ t, V ≤ (n:ℝ) ∧ (n:ℝ) ≤ (1+h)*V) →
      ∑ n ∈ t, nu B n ≤ C * R^(-(θ/4)) * Real.sqrt (Real.log (2+X)) := by
  obtain ⟨C,hC,hc⟩ := short_aux B
  obtain ⟨D,hD,hd⟩ := nu_initial B
  refine ⟨C*D,by positivity,?_⟩
  intro R V h X hR hh hhR hV hX t ht
  obtain ⟨v,hv,hb⟩ := hc R V h hR hh hhR t
    (fun n hn => ⟨hV.trans (ht n hn).1, ht n hn⟩)
  have hv1 : 1 ≤ V := by nlinarith
  have hx1 : 1 ≤ X := hv1.trans ((le_mul_of_one_le_left
    (by linarith : 0 ≤ V) (by linarith : 1 ≤ 1+h)).trans hX)
  refine hb.trans ((mul_le_mul_of_nonneg_left
    (hd X hx1 v (fun l hl => ⟨(hv l hl).1,(hv l hl).2.trans hX⟩))
    (by have hR0 := zero_lt_one.trans hR; positivity)).trans_eq ?_)
  ring

end BH01.Repair

end

noncomputable section
open scoped Classical
open Finset
namespace BH01
namespace Repair

def logW (x : ℝ) := Real.sqrt (Real.log (2+2*x))

private lemma x_lower {x h : ℝ} (hh : 0 < h) (hh' : h ≤ 1/2)
    (hx : h^(-(1/3200:ℝ)) ≤ x) : 1 ≤ x :=
  (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh (by linarith)
    (by norm_num : -(1/3200:ℝ) ≤ 0)).trans hx

private lemma slice_condition {x h : ℝ} (hh : 0 < h) (hh' : h ≤ 1/2)
    (hx : h^(-(1/3200:ℝ)) ≤ x) {n : ℕ} (hn : n ∈ cutSet h) :
    1 < h^(-sl) ∧ h*(h^(-sl))^2 ≤ 1 ∧
    (h^(-sl))^2 ≤ x/n ∧ (1+h)*(x/n) ≤ 2*x := by
  have hx1 := x_lower hh hh' hx
  have hx0 : 0 < x := by linarith
  have h1 : 1 < h^(-sl) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hh (by linarith) (by norm_num [sl])
  have hi : 1 ≤ (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have hi0 : 0 < (n:ℝ) := by linarith
  have hu := (Nat.le_floor_iff (Real.rpow_nonneg hh.le (-cut))).mp (mem_Icc.mp hn).2
  have he : (h^(-sl))^2 = h^(-sl + -sl) := by rw [Real.rpow_add hh, sq]
  rw [he]
  refine ⟨h1, ?_, ?_, ?_⟩
  · nth_rw 1 [← Real.rpow_one h]
    rw [← Real.rpow_add hh]
    exact Real.rpow_le_one hh.le (by linarith) (by norm_num [sl])
  · rw [le_div_iff₀ hi0]
    refine (mul_le_mul_of_nonneg_left hu (by positivity :
      0 ≤ h^(-sl + -sl))).trans ?_
    rw [← Real.rpow_add hh]
    exact (Real.rpow_le_rpow_of_exponent_ge hh (by linarith)
      (by norm_num [sl,cut] : -(1/3200:ℝ) ≤ -sl + -sl + -cut)).trans hx
  exact mul_le_mul (by linarith) (div_le_self hx0.le hi) (by positivity) (by norm_num)

private lemma in_window {x t h : ℝ} (hx : 0 < x) (ht' : t ≤ 1+h) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hl : x/m ≤ n ∧ (n:ℝ) ≤ t*(x/m)) :
    x/n ≤ m ∧ (m:ℝ) ≤ (1+h)*(x/n) := by
  have m0 : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  constructor
  · rw [div_le_iff₀ n0, mul_comm]
    exact (div_le_iff₀ m0).mp hl.1
  rw [← mul_div_assoc, le_div_iff₀ n0, mul_comm (m:ℝ)]
  have h' := hl.2.trans (mul_le_mul_of_nonneg_right ht' (div_pos hx m0).le)
  rw [← mul_div_assoc] at h'
  exact (le_div_iff₀ m0).mp h'

private lemma cut_sum (B : Blocks) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x t h : ℝ), t ≤ 1+h → 0 < h → h ≤ 1/2 →
      h^(-(1/3200:ℝ)) ≤ x → ∀ a : Finset ℕ, (∀ m ∈ a, 1 ≤ m) →
      ∑ m ∈ a, nu B m * (∑ n ∈ cutSet h, cross (x/m) t n) ≤
        C * h^gain * logW x := by
  obtain ⟨C,hC,hc⟩ := nu_short B
  refine ⟨C,hC,?_⟩
  intro x t h ht' hh hh' hx a ha
  have hx0 := zero_lt_one.trans_le (x_lower hh hh' hx)
  have hu (n : ℕ) (hn : n ∈ cutSet h) :
      ∑ m ∈ a, nu B m * cross (x/m) t n ≤ C * h^(sl*(θ/4)) * logW x := by
    obtain ⟨h1,h2,h3,h4⟩ := slice_condition hh hh' hx hn
    have h5 := hc (h^(-sl)) (x/n) h (2*x) h1 hh.le h2 h3 h4
    rw [← Real.rpow_mul hh.le, neg_mul_neg] at h5
    simp only [cross, mul_ite, mul_one, mul_zero, ← sum_filter]
    apply h5
    exact fun m hm => in_window hx0 ht' (ha m (mem_filter.mp hm).1)
      (mem_Icc.mp hn).1 (mem_filter.mp hm).2
  simp only [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum hu).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hN : ((cutSet h).card:ℝ) ≤ h^(-cut) := by
    simpa [cutSet,Nat.card_Icc] using Nat.floor_le (Real.rpow_nonneg hh.le (-cut))
  have hgain : h^(-cut) * h^(sl*(θ/4)) ≤ h^gain := by
    rw [← Real.rpow_add hh]
    exact Real.rpow_le_rpow_of_exponent_ge hh (by linarith) (by norm_num [sl,θ,cut,gain])
  have hl : 0 ≤ logW x := Real.sqrt_nonneg _
  refine (mul_le_mul_of_nonneg_right hN (by positivity :
    0 ≤ C * h^(sl*(θ/4)) * logW x)).trans ?_
  rw [← mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgain hC.le) hl

private def adj (B : Blocks) (t x : ℝ) (m : ℕ) :=
  corr B m * (mother (t*(x/m)) - t * mother (x/m))

/-- Subtracting the dilated linear term makes the convolution finite. -/
private lemma recentered (B : Blocks) {x t : ℝ} (hx : 0 < x) (ht : 1 ≤ t) :
    E B ∅ (t*x) - t * E B ∅ x = ∑ m ∈ Icc 1 ⌊t*x⌋₊, adj B t x m := by
  have htx := mul_pos (zero_lt_one.trans_le ht) hx
  have hf := (E_corr_hasSum B (arith_corr_abs B) (t*x) htx).sub
    ((E_corr_hasSum B (arith_corr_abs B) x hx).mul_left t)
  have h' : HasSum (adj B t x) (E B ∅ (t*x) - t * E B ∅ x) := by
    refine hf.congr (fun _ => sum_congr rfl fun m _ => ?_)
    unfold adj
    simp only [mul_div_assoc]
    ring
  rw [← h'.tsum_eq]
  apply tsum_eq_sum
  intro m hm
  have h1 : t*(x/m) < 1 := by
    rw [← mul_div_assoc]
    by_cases hm0 : m = 0
    · simp [hm0]
    have hp := Nat.pos_of_ne_zero hm0
    have hl : ⌊t*x⌋₊ < m := lt_of_not_ge fun e => hm (mem_Icc.mpr ⟨hp,e⟩)
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hp), one_mul]
    exact (Nat.floor_lt htx.le).mp hl
  rw [adj, mother_flat (by positivity) ht h1, mul_zero]

private lemma adj_bound (B : Blocks) (hm : MotherBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ x t h : ℝ, 1 ≤ t → t ≤ 1+h → 0 < h → h ≤ 1/2 →
      h^(-(1/3200:ℝ)) ≤ x →
      |E B ∅ (t*x) - t * E B ∅ x| ≤ C * x^θ * h^gain * logW x := by
  obtain ⟨A,hA,ha⟩ := cut_bound hm
  obtain ⟨D,hD,hd⟩ := cut_sum B
  obtain ⟨G,hG,hg⟩ := nu_initial B
  refine ⟨A*G + 2*D, by positivity, ?_⟩
  intro x t h ht hth hh hh' hx
  have hx1 := x_lower hh hh' hx
  have hx0 := zero_lt_one.trans_le hx1
  have ht0 := zero_lt_one.trans_le ht
  let s := Icc 1 ⌊t*x⌋₊
  have hs (m : ℕ) (hm : m ∈ s) : 1 ≤ m ∧ (m:ℝ) ≤ 2*x := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hm
    have h3 := (Nat.le_floor_iff (mul_pos ht0 hx0).le).mp h2
    exact ⟨h1,h3.trans (mul_le_mul_of_nonneg_right (by linarith) hx0.le)⟩
  have hS : (∑ m ∈ s, nu B m) ≤ G * logW x :=
    hg (2*x) (by linarith) s hs
  have hT := hd x t h hth hh hh' hx s (fun m hm => (hs m hm).1)
  rw [recentered B hx0 ht]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ m ∈ s, x^θ * (A*h^gain * nu B m + 2 * (nu B m *
        ∑ n ∈ cutSet h, cross (x/m) t n)) := by
      apply sum_le_sum
      intro m hm'
      have hmp : 0 < (m:ℝ) := Nat.cast_pos.mpr (hs m hm').1
      rw [adj, abs_mul]
      refine (mul_le_mul_of_nonneg_left (ha _ t h (div_pos hx0 hmp) ht hth hh hh')
        (abs_nonneg (corr B m))).trans_eq ?_
      rw [nu, Real.div_rpow hx0.le hmp.le, Real.rpow_neg hmp.le]
      ring
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
      refine (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ A*h^gain))
        (mul_le_mul_of_nonneg_left hT (by norm_num : (0:ℝ) ≤ 2)))
        (Real.rpow_nonneg hx0.le θ)).trans_eq ?_
      ring

private lemma compare_log {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    1 ≤ logW x ∧ logW x ≤ 2*Real.sqrt (Real.log (2+y)) := by
  have h1 : 1 ≤ Real.log ((2:ℝ)^2) := by
    rw [Real.log_pow]
    push_cast
    linarith [Real.log_two_gt_d9]
  have h2 : Real.log (2+2*x) ≤ 4*Real.log (2+y) := by
    have h := Real.log_le_log (by linarith : 0 < 2+2*x)
      (by nlinarith : 2+2*x ≤ (2+y)^2)
    rw [Real.log_pow] at h
    push_cast at h
    linarith [log_lower (by linarith : 0 ≤ y)]
  unfold logW
  constructor
  · exact Real.one_le_sqrt.mpr (h1.trans (Real.log_le_log (by norm_num) (by linarith)))
  · simpa [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] using
      Real.sqrt_le_sqrt h2

private lemma decay_scale {B : Blocks} {D : ℝ} (hD : 0 < D)
    (hd : ∀ y : ℝ, 1 ≤ y → |E B ∅ y| ≤ D*y^θ / Real.sqrt (Real.log (2+y)))
    {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) (hy' : y ≤ 2*x) :
    |E B ∅ y| * logW x ≤ 4*D*x^θ := by
  have hx0 := zero_lt_one.trans_le hx
  have hy0 := hx0.trans_le hy
  have hl : 0 < Real.log (2+y) := by linarith [log_lower hy0.le]
  have h1 := (le_div_iff₀ (Real.sqrt_pos_of_pos hl)).mp (hd y (hx.trans hy))
  have h2 : y^θ ≤ 2 * x^θ := by
    refine (Real.rpow_le_rpow hy0.le hy' (by norm_num [θ] : 0 ≤ θ)).trans ?_
    rw [Real.mul_rpow (by norm_num) hx0.le]
    have he : (2:ℝ)^θ ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num [θ] : θ ≤ 1)
    exact mul_le_mul_of_nonneg_right he (by positivity)
  have h3 := mul_le_mul_of_nonneg_left (compare_log hx hy).2 (abs_nonneg (E B ∅ y))
  linarith only [h1,h3,mul_le_mul_of_nonneg_left h2 hD.le]

lemma inc_of_decay (B : Blocks) (hm : MotherBound) (hd : Decay B) : Inc B := by
  obtain ⟨C,hC,hc⟩ := adj_bound B hm
  obtain ⟨D,hD,hd'⟩ := hd
  have D0 := zero_lt_one.trans_le hD
  refine ⟨C+8*D, gain/2, by linarith, by norm_num [gain], ?_⟩
  intro h x y hh hh' hx hy hy'
  have hx1 := x_lower hh hh' hx
  have hx0 := zero_lt_one.trans_le hx1
  have hL := (compare_log hx1 (le_refl x)).1
  have hL0 := zero_lt_one.trans_le hL
  have hy2 : y ≤ 2*x :=
    hy'.trans (mul_le_mul_of_nonneg_right (by linarith) hx0.le)
  have Hx := decay_scale D0 hd' hx1 (le_refl x) (by linarith)
  have Hy := decay_scale D0 hd' hx1 hy hy2
  have hR : |E B ∅ x| ≤ 4*D*x^θ :=
    (le_mul_of_one_le_right (abs_nonneg _) hL).trans Hx
  rcases le_total (h^(gain/2)*logW x) 1 with h1|h1
  · let t := y/x
    have ht : 1 ≤ t := (one_le_div hx0).mpr hy
    have ht' : t ≤ 1+h := (div_le_iff₀ hx0).mpr hy'
    have hb := hc x t h ht ht' hh hh' hx
    rw [show t*x = y from div_mul_cancel₀ _ hx0.ne'] at hb
    have hu : |E B ∅ y - t * E B ∅ x| ≤ C*x^θ*h^(gain/2) := by
      refine hb.trans ?_
      have he : h^gain = h^(gain/2) * h^(gain/2) := by rw [← Real.rpow_add hh, add_halves]
      rw [he]
      linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ C*x^θ*h^(gain/2) by positivity)]
    have hdif : t-1 ≤ h^(gain/2) := by
      refine le_trans (show t-1 ≤ h by linarith) ?_
      simpa using Real.rpow_le_rpow_of_exponent_ge hh (by linarith)
        (by norm_num [gain] : gain/2 ≤ 1)
    have hv : |(t-1)*E B ∅ x| ≤ h^(gain/2)*(4*D*x^θ) := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht)]
      exact mul_le_mul hdif hR (abs_nonneg _) (by positivity)
    have he : E B ∅ y - E B ∅ x = E B ∅ y - t * E B ∅ x + (t-1)*E B ∅ x := by ring
    rw [he]
    refine (abs_add_le _ _).trans ((add_le_add hu hv).trans ?_)
    linarith only [show 0 ≤ D*x^θ*h^(gain/2) by positivity]
  · have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (E B ∅ y - E B ∅ x))
    have h3 := mul_le_mul_of_nonneg_right (abs_sub (E B ∅ y) (E B ∅ x)) hL0.le
    have h4 : |E B ∅ y - E B ∅ x| * logW x ≤ 8*D*x^θ := by
      linarith only [h3,Hx,Hy]
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hh.le (gain/2))
    linarith only [h2,h5,show 0 ≤ C*x^θ*h^(gain/2) by positivity]

end Repair

theorem kernel (B : Blocks) (hm : MotherBound) (hd : Decay B) : Kernel B :=
  Repair.kernel_from_inc B hd (Repair.inc_of_decay B hm hd)

end BH01

end
