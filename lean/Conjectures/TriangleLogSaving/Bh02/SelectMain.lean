import Conjectures.TriangleLogSaving.Bh02.SelectHelpers

noncomputable section
namespace Bh02Proof
open Filter Topology Finset

private lemma mem_univ_of_fintype {α : Type*} [Fintype α] (a : α) : a ∈ Finset.univ := by simp

private lemma filter_univ_sub_of_imp {α : Type*} [Fintype α] {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ a, p a → q a) :
    Finset.univ.filter p ⊆ Finset.univ.filter q := by
  intro a ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, h a (Finset.mem_filter.mp ha).2⟩

private lemma filter_univ_eq_of_iff {α : Type*} [Fintype α] {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ a, p a ↔ q a) :
    Finset.univ.filter p = Finset.univ.filter q := by
  ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, h a]

private lemma sum_filter_bool_eq (S : Finset ℕ) (f : ℕ → Bool) (g : ℕ → ℝ) :
    (∑ p ∈ S.filter (fun p => f p = true), g p) = ∑ p ∈ S, if f p then g p else 0 :=
  Finset.sum_filter _ _

private lemma not_mem_filter_univ_of_not {α : Type*} [Fintype α] {p : α → Prop}
    [DecidablePred p] {a : α} (h : a ∉ Finset.univ.filter p) : ¬ p a :=
  fun hp => h (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hp⟩)

private lemma two_le_div4_mul {δ : ℝ} {k : ℕ} (hkδ : 16 ≤ δ * (k : ℝ)) :
    ((2 : ℕ) : ℝ) ≤ δ / 4 * ((2 * k : ℕ) : ℝ) := by
  push_cast; linarith only [hkδ]

private lemma two_le_div16_mul {δ : ℝ} {k : ℕ} (hkδ : 16 ≤ δ * (k : ℝ)) :
    ((2 : ℕ) : ℝ) ≤ δ / 16 * ((2 * k : ℕ) : ℝ) := by
  push_cast; linarith only [hkδ]

private lemma union6_sum_lt {α : Type*} [DecidableEq α] (w : α → ℝ) (hnn : ∀ a, 0 ≤ w a)
    (A1 A2 A3 A4 A5 A6 : Finset α)
    (h1 : ∑ a ∈ A1, w a ≤ 1 / 40) (h2 : ∑ a ∈ A2, w a ≤ 1 / 20)
    (h3 : ∑ a ∈ A3, w a ≤ 1 / 50) (h4 : ∑ a ∈ A4, w a ≤ 1 / 50)
    (h5 : ∑ a ∈ A5, w a ≤ 1 / 50) (h6 : ∑ a ∈ A6, w a ≤ 1 / 50) :
    ∑ a ∈ A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A6, w a < 1 := by
  have hu : ∀ A B : Finset α, (∑ a ∈ A ∪ B, w a) ≤ (∑ a ∈ A, w a) + (∑ a ∈ B, w a) :=
    fun A B => finset_sum_union_le_aux A B w hnn
  have u1 := hu (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5) A6
  have u2 := hu (A1 ∪ A2 ∪ A3 ∪ A4) A5
  have u3 := hu (A1 ∪ A2 ∪ A3) A4
  have u4 := hu (A1 ∪ A2) A3
  have u5 := hu A1 A2
  linarith only [u1, u2, u3, u4, u5, h1, h2, h3, h4, h5, h6]

private lemma exists_not_mem_of_sum_lt {α : Type*} [Fintype α] (S : Finset α) (w : α → ℝ)
    (hnn : ∀ a, 0 ≤ w a) (hone : ∑ a : α, w a = 1) (hlt : ∑ a ∈ S, w a < 1) :
    ∃ a : α, a ∉ S := by
  by_contra hall; push Not at hall
  have hsub : Finset.univ ⊆ S := fun a _ => hall a
  have hle : ∑ a : α, w a ≤ ∑ a ∈ S, w a := Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hnn a
  linarith only [hone, hlt, hle]

private lemma gSqfree_congr_set {β : ℝ} {A B : Finset ℕ} {f g : ℕ → Bool} {r : ℕ}
    (hA : ∀ p ∈ r.primeFactors, p ∈ A) (hB : ∀ p ∈ r.primeFactors, p ∈ B)
    (hfg : ∀ p ∈ r.primeFactors, f p = g p) :
    gSqfree (qProb β) A (fun p => f p.val) r = gSqfree (qProb β) B (fun p => g p.val) r := by
  unfold gSqfree
  refine Finset.prod_congr rfl fun p hp => ?_
  simp only [dite_eq_left (hA p hp), dite_eq_left (hB p hp), hfg p hp]

private lemma prod_subset_of_true (S T : Finset ℕ) (f : ℕ → ℝ)
    (hST : S ⊆ T) (h1 : ∀ p ∈ T, p ∉ S → f p = 1) :
    (∏ p ∈ T, f p) = ∏ p ∈ S, f p :=
  (Finset.prod_subset hST h1).symm

private lemma tendsto_abs_mul_sub_add (a c M K : ℝ) (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun J => |a - f J| * M * K + c) atTop (𝓝 c) := by
  have h := (((tendsto_const_nhds (x := a).sub hf).abs.mul_const M).mul_const K).add (tendsto_const_nhds (x := c))
  simpa only [sub_self, abs_zero, zero_mul, zero_add] using h

private lemma not_mem_union_left {α : Type*} [DecidableEq α] {A B : Finset α} {a : α}
    (h : a ∉ A ∪ B) : a ∉ A := fun ha => h (Finset.mem_union_left B ha)

private lemma not_mem_union_right {α : Type*} [DecidableEq α] {A B : Finset α} {a : α}
    (h : a ∉ A ∪ B) : a ∉ B := fun hb => h (Finset.mem_union_right A hb)

private lemma abs_sum_four_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith only [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]

private lemma finset_prod_le_one_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hsnn := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith only [ha0, ha1, hsnn, hs1]

private lemma prod_PsetOf_eq_range {Q : ℕ → Bool}
    (hQP : ∀ p, Q p = true → p.Prime ∧ P0 ≤ p) (J : ℕ) :
    (∏ p ∈ Finset.range (2 ^ J + 1), if Q p then 1 - (p : ℝ)⁻¹ else 1) =
    ∏ p ∈ PsetOf (2 ^ J), if Q p then 1 - (p : ℝ)⁻¹ else 1 := by
  refine prod_subset_of_true (PsetOf (2 ^ J)) (Finset.range (2 ^ J + 1)) _ (fun p hp => by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    exact Finset.mem_range.mpr (by omega)) fun p hp hnp => ?_
  cases hqv : Q p with
  | false => simp
  | true =>
    have hpr := hQP p hqv
    have hlt : p < 2 ^ J + 1 := Finset.mem_range.mp hp
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.2, by omega⟩, hpr.1⟩) hnp

private lemma htele_abs {β : ℝ} {Q : ℕ → Bool} {m j0 K : ℕ}
    (P_ R_ : ℕ → Finset ℕ) (hK : j0 ≤ K)
    (hR_sub : ∀ k, R_ k ⊆ R_ (k + 1))
    (hP_sub : ∀ k, ∀ r ∈ R_ k, ∀ p ∈ r.primeFactors, p ∈ P_ k ∧ p ∈ P_ (k + 1)) :
    (∑ r ∈ R_ K, gSqfree (qProb β) (P_ K) (fun p => Q p.val) r * dCoef β r (m : ℝ)) =
    (∑ r ∈ R_ j0, gSqfree (qProb β) (P_ j0) (fun p => Q p.val) r * dCoef β r (m : ℝ)) +
    ∑ j ∈ Finset.Ico j0 K,
      ∑ r ∈ R_ (j + 1) \ R_ j,
        gSqfree (qProb β) (P_ (j + 1)) (fun p => Q p.val) r * dCoef β r (m : ℝ) := by
  induction K with
  | zero =>
    have hj0z : j0 = 0 := Nat.eq_zero_of_le_zero hK
    subst hj0z; rw [Finset.Ico_self, Finset.sum_empty, add_zero]
  | succ K ih =>
    rcases eq_or_lt_of_le hK with heq | hlt
    · rw [heq, Finset.Ico_self, Finset.sum_empty, add_zero]
    · have hK' : j0 ≤ K := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hK', ← add_assoc, ← ih hK', ← Finset.sum_sdiff (hR_sub K), add_comm]
      refine congrArg (· + ∑ r ∈ R_ (K + 1) \ R_ K,
        gSqfree (qProb β) (P_ (K + 1)) (fun p => Q p.val) r * dCoef β r (m : ℝ)) ?_
      refine Finset.sum_congr rfl fun r hr => congrArg (· * dCoef β r (m : ℝ)) ?_
      exact gSqfree_congr_set (fun p hp => (hP_sub K r hr p hp).2)
        (fun p hp => (hP_sub K r hr p hp).1) (fun _ _ => rfl)

private lemma sq_var_sum_le {δ β : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ)
    (Pset : Finset ℕ) (hP : ∀ p ∈ Pset, P0 ≤ p) (w : ℕ → ℝ)
    (hw : ∀ p ∈ Pset, 0 ≤ w p ∧ w p ≤ 2 * (p : ℝ) ^ (-(1 / 5 - 5 * δ / 8))) :
    (∑ p ∈ Pset, qProb β p * (w p) ^ 2) ≤ 4 * (1 + 2 / δ) := by
  have hq_all := qProb_bounds hδ0 hδ1 hβ
  calc (∑ p ∈ Pset, qProb β p * (w p) ^ 2)
      ≤ ∑ p ∈ Pset, qProb β p * (4 * (p : ℝ) ^ (-(2 / 5 - 5 * δ / 4))) := by
        refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hq_all p).1
        have h1 := pow_le_pow_left₀ (hw p hp).1 (hw p hp).2 2
        refine h1.trans_eq ?_
        rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (-(1 / 5 - 5 * δ / 8))) 2,
          ← Real.rpow_mul (Nat.cast_nonneg p)]
        rw [show (-(1 / 5 - 5 * δ / 8) * (2 : ℕ)) = -(2 / 5 - 5 * δ / 4) by push_cast; ring]; norm_num
    _ ≤ ∑ p ∈ Pset, 4 * (p : ℝ) ^ (-1 - δ / 2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by have := hP p hp; unfold P0 at this; omega : 1 ≤ p)
        have hp0 : (0 : ℝ) < p := by linarith
        unfold qProb
        split_ifs
        · rw [mul_left_comm, ← Real.rpow_add hp0]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)) (by norm_num)
        · rw [zero_mul]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg p) (-1 - δ / 2))
    _ ≤ 4 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 - δ / 2) := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hsumm : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-1 - δ / 2)) :=
          (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
        refine (hsumm.sum_le_tsum (Pset.image (fun p => p - 1))
          (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg (n + 1)) _)).trans_eq' ?_
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun p hp => ?_
          have hp1 : 1 ≤ p := by have := hP p hp; unfold P0 at this; omega
          congr 2; omega
        · intro a ha b hb heq
          dsimp only at heq
          have ha1 : 1 ≤ a := by have := hP a ha; unfold P0 at this; omega
          have hb1 : 1 ≤ b := by have := hP b hb; unfold P0 at this; omega
          omega
    _ ≤ 4 * (1 + 1 / (δ / 2)) := mul_le_mul_of_nonneg_left (sum_nat_rpow_neg_one_sub_le (by linarith)) (by norm_num)
    _ = 4 * (1 + 2 / δ) := by ring

private lemma sq_sum_inv_sq_le2 (N : ℕ) : (∑ x ∈ Finset.Icc 1 N, ((x : ℝ) ^ 2)⁻¹) ≤ 2 := by
  have hsumm : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-1 - (1 : ℝ))) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  refine ((hsumm.sum_le_tsum ((Finset.Icc 1 N).image fun x => x - 1)
    (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg (n + 1)) _)).trans_eq' ?_).trans
    ((sum_nat_rpow_neg_one_sub_le (γ := 1) one_pos).trans_eq (by norm_num))
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
    have hcast : ((x - 1 + 1 : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast Nat.sub_add_cancel hx1
    rw [show (-1 - (1 : ℝ)) = (-2 : ℝ) by norm_num, hcast,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg x),
      Real.rpow_natCast]
  · intro a ha b hb heq
    dsimp only at heq
    have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega

private lemma sq_E_ind {β : ℝ} (Pset : Finset ℕ) (g : ℕ → ℝ) :
    (∑ Q : Pset → Bool, bernWeight (qProb β) Pset Q *
      ∑ p ∈ Pset, if (if h : p ∈ Pset then Q ⟨p, h⟩ else false) then g p else 0) =
    ∑ p ∈ Pset, qProb β p * g p := by
  have hswap : (∑ Q : Pset → Bool, bernWeight (qProb β) Pset Q *
      ∑ p ∈ Pset, if (if h : p ∈ Pset then Q ⟨p, h⟩ else false) then g p else 0) =
      ∑ p : Pset, ∑ Q : Pset → Bool, bernWeight (qProb β) Pset Q * (if Q p then g p.val else 0) := by
    calc _ = ∑ Q : Pset → Bool, ∑ p : Pset, bernWeight (qProb β) Pset Q * (if Q p then g p.val else 0) := by
          refine Finset.sum_congr rfl fun Q _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_coe_sort Pset]
          exact Finset.sum_congr rfl fun p _ => by simp [p.property]
      _ = _ := Finset.sum_comm
  rw [hswap, ← Finset.sum_coe_sort Pset]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 := sum_bernWeight_prod (qProb β) Pset (fun q b => if q = p.val then (if b then g p.val else 0) else 1)
  have hlhs : (∑ Q : Pset → Bool, bernWeight (qProb β) Pset Q * (if Q p then g p.val else 0)) =
      ∑ Q : Pset → Bool, bernWeight (qProb β) Pset Q *
        ∏ q : Pset, (if q.val = p.val then (if Q q then g p.val else 0) else 1) := by
    refine Finset.sum_congr rfl fun Q _ => congrArg (bernWeight (qProb β) Pset Q * ·) ?_
    rw [Finset.prod_eq_single p]
    · simp
    · intro q _ hqp; exact ite_eq_right (fun heq => hqp (Subtype.ext heq))
    · intro hp; exact absurd (Finset.mem_univ p) hp
  rw [hlhs, h1, Finset.prod_eq_single p]
  · simp
  · intro q _ hqp
    simp [show q.val ≠ p.val from fun heq => hqp (Subtype.ext heq)]
  · intro hp; exact absurd (Finset.mem_univ p) hp

private lemma sq_E0_div {E₀ : ℝ} {k : ℕ} (hE₀ : 1 ≤ E₀) (hk1 : 1 ≤ k) (c : ℝ) (hc : 10 ≤ c) :
    E₀ / (c * E₀) ^ (2 * k) ≤ 1 / 100 := by
  have hcE : 1 ≤ c * E₀ := by nlinarith only [hE₀, hc]
  have hpw : (c * E₀) ^ 2 ≤ (c * E₀) ^ (2 * k) := pow_le_pow_right₀ hcE (by omega)
  rw [div_le_iff₀ (by positivity)]
  calc E₀ = E₀ * 1 := (mul_one E₀).symm
    _ ≤ E₀ * E₀ := mul_le_mul_of_nonneg_left hE₀ (by positivity)
    _ = 1 / 100 * (10 * E₀) ^ 2 := by ring
    _ ≤ 1 / 100 * (c * E₀) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (by norm_num)
        nlinarith only [hE₀, hc]
    _ ≤ 1 / 100 * (c * E₀) ^ (2 * k) := mul_le_mul_of_nonneg_left hpw (by norm_num)

private lemma sq_B1_le {δ β : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ) (K : ℕ) :
    let Pset := PsetOf (2 ^ K)
    let extQ : (Pset → Bool) → ℕ → Bool := fun Q p => if h : p ∈ Pset then Q ⟨p, h⟩ else false
    (∑ Q ∈ Finset.univ.filter (fun Q : Pset → Bool =>
      (1 / 48 : ℝ) < ∑ p ∈ Pset, if extQ Q p then (p : ℝ)⁻¹ else 0),
      bernWeight (qProb β) Pset Q) ≤ 1 / 40 := by
  intro Pset extQ
  have hq_all := qProb_bounds hδ0 hδ1 hβ
  have hq01 : ∀ p ∈ Pset, 0 ≤ qProb β p ∧ qProb β p ≤ 1 := fun p _ => ⟨(hq_all p).1, (hq_all p).2.trans (by norm_num)⟩
  have hP_prop : ∀ p ∈ Pset, P0 ≤ p := fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hE : (∑ Q : Pset → Bool, bernWeight (qProb β) Pset Q * ∑ p ∈ Pset, if extQ Q p then (p : ℝ)⁻¹ else 0) ≤
      2 * ((2 : ℝ) ^ 20) ^ (-(3 / 5 : ℝ)) := by
    rw [sq_E_ind Pset (fun p => (p : ℝ)⁻¹)]
    calc (∑ p ∈ Pset, qProb β p * (p : ℝ)⁻¹)
        ≤ ∑ p ∈ Pset, (p : ℝ) ^ (-(8 / 5 : ℝ)) :=
          Finset.sum_le_sum fun p hp => by rw [← div_eq_mul_inv]; exact qProb_div_le hδ0 hδ1 hβ p (hP_prop p hp)
      _ ≤ ∑' n : ℕ, ((n + 2 ^ 20 : ℕ) : ℝ) ^ (-(8 / 5 : ℝ)) := by
          have hsumm : Summable (fun n : ℕ => ((n + 2 ^ 20 : ℕ) : ℝ) ^ (-(8 / 5 : ℝ))) :=
            (summable_nat_add_iff (2 ^ 20)).mpr (Real.summable_nat_rpow.mpr (by norm_num))
          refine (hsumm.sum_le_tsum (Pset.image fun p => p - 2 ^ 20)
            (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg (n + 2 ^ 20)) _)).trans_eq' ?_
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun p hp => ?_
            have : 2 ^ 20 ≤ p := hP_prop p hp; congr 2; omega
          · intro a ha b hb heq
            dsimp only at heq
            have : 2 ^ 20 ≤ a := hP_prop a ha; have : 2 ^ 20 ≤ b := hP_prop b hb; omega
      _ ≤ 2 * ((2 : ℝ) ^ 20) ^ (-(3 / 5 : ℝ)) := sum_inv_eight_fifth_le le_rfl
  refine (markov_nonneg hq01 _ (fun _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    (by norm_num : (0 : ℝ) < 1 / 48) hE).trans ?_
  have h1 : (4096 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
  have h2 : ((2 : ℝ) ^ 20) ^ (-(3 / 5 : ℝ)) ≤ (4096 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    (Real.rpow_le_rpow_of_nonpos (by norm_num) h1 (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  have h3 : (4096 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 64 := by
    rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, ← Real.rpow_natCast (64 : ℝ) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64)]; norm_num
  linarith

private lemma sq_B2_le {δ β : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ) (K : ℕ) :
    let Pset := PsetOf (2 ^ K)
    let extQ : (Pset → Bool) → ℕ → Bool := fun Q p => if h : p ∈ Pset then Q ⟨p, h⟩ else false
    let K₁ : ℝ := 20 * (1 + 1 / (2 * δ) + 1)
    (∑ Q ∈ Finset.univ.filter (fun Q : Pset → Bool =>
      K₁ < ∑ p ∈ Pset, if extQ Q p then (p : ℝ) ^ (-(2 / 5 : ℝ)) else 0),
      bernWeight (qProb β) Pset Q) ≤ 1 / 20 := by
  intro Pset extQ K₁
  have hq_all := qProb_bounds hδ0 hδ1 hβ
  have hq01 : ∀ p ∈ Pset, 0 ≤ qProb β p ∧ qProb β p ≤ 1 := fun p _ => ⟨(hq_all p).1, (hq_all p).2.trans (by norm_num)⟩
  have hP_prop : ∀ p ∈ Pset, P0 ≤ p := fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hP_prime : ∀ p ∈ Pset, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hE : (∑ Q : Pset → Bool, bernWeight (qProb β) Pset Q * ∑ p ∈ Pset, if extQ Q p then (p : ℝ) ^ (-(2 / 5 : ℝ)) else 0) ≤
      1 + 1 / (2 * δ) + 1 := by
    rw [sq_E_ind Pset (fun p => (p : ℝ) ^ (-(2 / 5 : ℝ)))]
    have hsum_le : (∑ p ∈ Pset, qProb β p * (p : ℝ) ^ (-(2 / 5 : ℝ))) ≤
        ∑ p ∈ Pset, (p : ℝ) ^ (-1 - 2 * δ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP_prime p hp).pos
      unfold qProb
      rw [ite_eq_left ⟨hP_prime p hp, hP_prop p hp⟩, ← Real.rpow_add hp0]
      exact le_of_eq (by congr 1; linarith)
    refine hsum_le.trans ?_
    have hsumm : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-1 - 2 * δ)) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
    have hle_tsum : (∑ p ∈ Pset, (p : ℝ) ^ (-1 - 2 * δ)) ≤
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 - 2 * δ) := by
      refine (hsumm.sum_le_tsum (Pset.image fun p => p - 1)
        (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg (n + 1)) _)).trans_eq' ?_
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have : 1 ≤ p := (hP_prime p hp).one_le; congr 2; omega
      · intro a ha b hb heq
        dsimp only at heq
        have : 1 ≤ a := (hP_prime a ha).one_le; have : 1 ≤ b := (hP_prime b hb).one_le; omega
    linarith [hle_tsum, sum_nat_rpow_neg_one_sub_le (show 0 < 2 * δ by linarith)]
  refine (markov_nonneg hq01 _ (fun _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    (by dsimp only [K₁]; positivity) hE).trans ?_
  dsimp only [K₁]; rw [div_le_iff₀ (by positivity)]; linarith

private lemma sq_B3_le {δ β α₀ C_f : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ) (hCf : 0 < C_f)
    (hmodel : ∀ x : ℝ, 1 ≤ x → |(∑ d ∈ Finset.Icc 1 ⌊x⌋₊, fModel β d) - α₀ * x| ≤ C_f * x ^ (1 / 5 - δ / 2))
    (K : ℕ) (Pset R : Finset ℕ)
    (hP_prop : ∀ p ∈ Pset, P0 ≤ p) (hP_prime : ∀ p ∈ Pset, p.Prime)
    (hR : ∀ r ∈ R, 2 ≤ r ∧ Squarefree r ∧ ∀ p ∈ r.primeFactors, p ∈ Pset) :
    let k : ℕ := Nat.ceil (16 / δ)
    let E₀ : ℝ := Real.exp ((2 : ℝ) ^ (2 * k) * (4 * (1 + 2 / δ)))
    let C_Y : ℝ := C_f * (10 * E₀)
    let B3 : ℕ → Finset (Pset → Bool) := fun x => Finset.univ.filter fun Q =>
      C_Y * (x : ℝ) ^ (1 / 5 - δ / 4) <
        |∑ r ∈ R, gSqfree (qProb β) Pset Q r * cCoef β α₀ r (x : ℝ)|
    (∑ Q ∈ (Finset.Icc (1 : ℕ) (2 ^ K)).biUnion B3, bernWeight (qProb β) Pset Q) ≤ 1 / 50 := by
  intro k E₀ C_Y B3
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun hk0 => by
    have := Nat.le_ceil (16 / δ); change 16 / δ ≤ (k : ℝ) at this
    rw [hk0, Nat.cast_zero] at this; linarith [div_pos (by norm_num : (0 : ℝ) < 16) hδ0]
  have hk_ge : 16 / δ ≤ (k : ℝ) := Nat.le_ceil _
  have hE₀_ge1 : 1 ≤ E₀ := Real.one_le_exp (by positivity)
  have hq_all := qProb_bounds hδ0 hδ1 hβ
  have hq01 : ∀ p ∈ Pset, 0 ≤ qProb β p ∧ qProb β p ≤ 1 := fun p _ => ⟨(hq_all p).1, (hq_all p).2.trans (by norm_num)⟩
  let wt := bernWeight (qProb β) Pset
  have hwt_nn : ∀ Q, 0 ≤ wt Q := bernWeight_nonneg hq01
  have hsum_x : ∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ K), (∑ Q ∈ B3 x, wt Q) ≤ (1 / 100 : ℝ) * ((x : ℝ) ^ 2)⁻¹ := by
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (Finset.mem_Icc.mp hx).1
    have hx0 : (0 : ℝ) < x := by linarith
    let w : ℕ → ℝ := fun p => 2 * (p : ℝ) ^ (-(1 / 5 - δ / 2))
    have hw01 : ∀ p ∈ Pset, 0 ≤ w p ∧ w p ≤ 1 := fun p hp => ⟨by positivity, two_rpow_le_one hδ0 hδ1 (hP_prop p hp)⟩
    have hR' : ∀ r ∈ R, Squarefree r ∧ ∀ p ∈ r.primeFactors, p ∈ Pset := fun r hr => ⟨(hR r hr).2.1, (hR r hr).2.2⟩
    let a : ℕ → ℝ := fun r => cCoef β α₀ r (x : ℝ) / (C_f * (x : ℝ) ^ (1 / 5 - δ / 2))
    have ha_le : ∀ r ∈ R, |a r| ≤ ∏ p ∈ r.primeFactors, w p := by
      intro r hr
      obtain ⟨hr2, hsq, hrP⟩ := hR r hr
      have hrP0 : ∀ p ∈ r.primeFactors, P0 ≤ p := fun p hp => hP_prop p (hrP p hp)
      dsimp only [a]
      rw [abs_div, abs_of_pos (by positivity : 0 < C_f * (x : ℝ) ^ (1 / 5 - δ / 2)), div_le_iff₀ (by positivity)]
      unfold cCoef
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ m ∈ (Finset.Icc 1 ⌊(x : ℝ) / (r : ℝ)⌋₊).filter
          (fun m => ∀ p ∈ m.primeFactors, p ∈ r.primeFactors),
          |(∏ p ∈ r.primeFactors, (qProb β p) ^ (m.factorization p)) *
            ((∑ d ∈ Finset.Icc 1 ⌊(x : ℝ) / ((r * m : ℕ) : ℝ)⌋₊, fModel β d) -
              α₀ * ((x : ℝ) / ((r * m : ℕ) : ℝ)))| ≤
          (∏ p ∈ r.primeFactors, (qProb β p * (p : ℝ) ^ (-(1 / 5 - δ / 2))) ^ (m.factorization p)) *
            ((∏ p ∈ r.primeFactors, (p : ℝ) ^ (-(1 / 5 - δ / 2))) * (C_f * (x : ℝ) ^ (1 / 5 - δ / 2))) := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
        have hmle : m ≤ ⌊(x : ℝ) / (r : ℝ)⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
        have hrm_le : ((r * m : ℕ) : ℝ) ≤ (x : ℝ) := by
          have h1 : (m : ℝ) ≤ (x : ℝ) / (r : ℝ) := (Nat.le_floor_iff (by positivity)).mp hmle
          rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < r))] at h1; push_cast; linarith
        have hf_bd := hmodel _ ((one_le_div (by exact_mod_cast Nat.mul_pos (by omega : 0 < r) (by omega : 0 < m))).mpr hrm_le)
        rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun p _ => pow_nonneg (hq_all p).1 _)]
        have hr_eq : (r : ℝ) ^ (-(1 / 5 - δ / 2)) = ∏ p ∈ r.primeFactors, (p : ℝ) ^ (-(1 / 5 - δ / 2)) := by
          have : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) := by
            rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
          rw [this, finset_prod_rpow_aux _ _ (fun _ _ => Nat.cast_nonneg _)]
        have hm_eq : (m : ℝ) ^ (-(1 / 5 - δ / 2)) =
            ∏ p ∈ r.primeFactors, ((p : ℝ) ^ (-(1 / 5 - δ / 2))) ^ (m.factorization p) := by
          have hfm := (Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)).symm
          rw [Finsupp.prod] at hfm
          have hprod_m : (m : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) ^ (m.factorization p) := by
            have hsub : m.factorization.support ⊆ r.primeFactors := by
              rw [Nat.support_factorization]; exact (Finset.mem_filter.mp hm).2
            have hm' : m = ∏ p ∈ r.primeFactors, p ^ (m.factorization p) :=
              hfm.trans (Finset.prod_subset hsub fun p _ hnp => by rw [Finsupp.notMem_support_iff.mp hnp, pow_zero])
            exact_mod_cast hm'
          rw [hprod_m, finset_prod_rpow_aux _ _ (fun _ _ => by positivity)]
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [← Real.rpow_natCast (p : ℝ) (m.factorization p), ← Real.rpow_mul (Nat.cast_nonneg p),
            ← Real.rpow_natCast ((p : ℝ) ^ (-(1 / 5 - δ / 2))) (m.factorization p),
            ← Real.rpow_mul (Nat.cast_nonneg p)]; ring_nf
        have hdiv_pow : ((x : ℝ) / ((r * m : ℕ) : ℝ)) ^ (1 / 5 - δ / 2) =
            (x : ℝ) ^ (1 / 5 - δ / 2) * (r : ℝ) ^ (-(1 / 5 - δ / 2)) * (m : ℝ) ^ (-(1 / 5 - δ / 2)) := by
          rw [Real.div_rpow hx0.le (by positivity), Nat.cast_mul,
            Real.mul_rpow (Nat.cast_nonneg r) (Nat.cast_nonneg m), div_eq_mul_inv, mul_inv,
            ← Real.rpow_neg (Nat.cast_nonneg r), ← Real.rpow_neg (Nat.cast_nonneg m)]; ring
        calc (∏ p ∈ r.primeFactors, (qProb β p) ^ (m.factorization p)) *
              |(∑ d ∈ Finset.Icc 1 ⌊(x : ℝ) / ((r * m : ℕ) : ℝ)⌋₊, fModel β d) - α₀ * ((x : ℝ) / ((r * m : ℕ) : ℝ))|
            ≤ (∏ p ∈ r.primeFactors, (qProb β p) ^ (m.factorization p)) *
                (C_f * ((x : ℝ) / ((r * m : ℕ) : ℝ)) ^ (1 / 5 - δ / 2)) :=
              mul_le_mul_of_nonneg_left hf_bd (Finset.prod_nonneg fun p _ => pow_nonneg (hq_all p).1 _)
          _ = (∏ p ∈ r.primeFactors, (qProb β p) ^ (m.factorization p)) *
                (∏ p ∈ r.primeFactors, ((p : ℝ) ^ (-(1 / 5 - δ / 2))) ^ (m.factorization p)) *
                ((∏ p ∈ r.primeFactors, (p : ℝ) ^ (-(1 / 5 - δ / 2))) * (C_f * (x : ℝ) ^ (1 / 5 - δ / 2))) := by
              rw [hdiv_pow, hr_eq, hm_eq]; ring
          _ = _ := by rw [← Finset.prod_mul_distrib]; congr 1; exact Finset.prod_congr rfl fun p _ => (mul_pow _ _ _).symm
      calc _ ≤ ∑ m ∈ (Finset.Icc 1 ⌊(x : ℝ) / (r : ℝ)⌋₊).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ r.primeFactors),
              (∏ p ∈ r.primeFactors, (qProb β p * (p : ℝ) ^ (-(1 / 5 - δ / 2))) ^ (m.factorization p)) *
                ((∏ p ∈ r.primeFactors, (p : ℝ) ^ (-(1 / 5 - δ / 2))) * (C_f * (x : ℝ) ^ (1 / 5 - δ / 2))) := Finset.sum_le_sum hterm
        _ = (∑ m ∈ (Finset.Icc 1 ⌊(x : ℝ) / (r : ℝ)⌋₊).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ r.primeFactors),
              ∏ p ∈ r.primeFactors, (qProb β p * (p : ℝ) ^ (-(1 / 5 - δ / 2))) ^ (m.factorization p)) *
              ((∏ p ∈ r.primeFactors, (p : ℝ) ^ (-(1 / 5 - δ / 2))) * (C_f * (x : ℝ) ^ (1 / 5 - δ / 2))) := (Finset.sum_mul _ _ _).symm
        _ ≤ (∏ p ∈ r.primeFactors, (1 - qProb β p * (p : ℝ) ^ (-(1 / 5 - δ / 2)))⁻¹) *
              ((∏ p ∈ r.primeFactors, (p : ℝ) ^ (-(1 / 5 - δ / 2))) * (C_f * (x : ℝ) ^ (1 / 5 - δ / 2))) :=
            mul_le_mul_of_nonneg_right
              (prod_factorization_le_prod_inv hsq.ne_zero (fun p => qProb β p * (p : ℝ) ^ (-(1 / 5 - δ / 2)))
                (fun p hp => ⟨(smooth_term_bound hδ0 hδ1 hβ hrP0 p hp).1,
                  by linarith [(smooth_term_bound hδ0 hδ1 hβ hrP0 p hp).2]⟩) ⌊(x : ℝ) / (r : ℝ)⌋₊) (by positivity)
        _ ≤ (∏ p ∈ r.primeFactors, (2 : ℝ)) *
              ((∏ p ∈ r.primeFactors, (p : ℝ) ^ (-(1 / 5 - δ / 2))) * (C_f * (x : ℝ) ^ (1 / 5 - δ / 2))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine Finset.prod_le_prod₀ (fun p hp => inv_nonneg.mpr (by
              linarith [(smooth_term_bound hδ0 hδ1 hβ hrP0 p hp).2])) fun p hp => ?_
            rw [inv_le_comm₀ (by linarith [(smooth_term_bound hδ0 hδ1 hβ hrP0 p hp).2]) (by norm_num)]
            linarith [(smooth_term_bound hδ0 hδ1 hβ hrP0 p hp).2]
        _ = (∏ p ∈ r.primeFactors, w p) * (C_f * (x : ℝ) ^ (1 / 5 - δ / 2)) := by
            dsimp only [w]; rw [← mul_assoc, ← Finset.prod_mul_distrib]
    have hmom := (moment_2k_bound (qProb β) Pset (R) a w k hq01 hR' hw01 ha_le).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sq_var_sum_le hδ0 hδ1 hβ Pset hP_prop w fun p hp => ⟨by positivity, by
          dsimp only [w]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (hP_prime p hp).one_le) (by linarith)⟩) (by positivity)))
    have hmk := markov_moment_2k hq01 (fun Q => ∑ r ∈ R, gSqfree (qProb β) Pset Q r * a r)
      (t := 10 * E₀ * (x : ℝ) ^ (δ / 4)) (by positivity) k hmom
    have hsub : B3 x ⊆ Finset.univ.filter (fun Q : Pset → Bool =>
        10 * E₀ * (x : ℝ) ^ (δ / 4) < |∑ r ∈ R, gSqfree (qProb β) Pset Q r * a r|) := by
      refine filter_univ_sub_of_imp fun Q hQ => ?_
      have heq : (∑ r ∈ R, gSqfree (qProb β) Pset Q r * a r) =
          (∑ r ∈ R, gSqfree (qProb β) Pset Q r * cCoef β α₀ r (x : ℝ)) /
            (C_f * (x : ℝ) ^ (1 / 5 - δ / 2)) := by
        dsimp only [a]; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => (mul_div_assoc _ _ _).symm
      rw [heq, abs_div, abs_of_pos (by positivity : 0 < C_f * (x : ℝ) ^ (1 / 5 - δ / 2)), lt_div_iff₀ (by positivity)]
      have hpw : 10 * E₀ * (x : ℝ) ^ (δ / 4) * (C_f * (x : ℝ) ^ (1 / 5 - δ / 2)) = C_Y * (x : ℝ) ^ (1 / 5 - δ / 4) := by
        dsimp only [C_Y]
        calc _ = C_f * (10 * E₀) * ((x : ℝ) ^ (δ / 4) * (x : ℝ) ^ (1 / 5 - δ / 2)) := by ring
          _ = C_f * (10 * E₀) * (x : ℝ) ^ (1 / 5 - δ / 4) := by rw [← Real.rpow_add hx0, show δ / 4 + (1 / 5 - δ / 2) = 1 / 5 - δ / 4 by ring]
      exact lt_of_eq_of_lt hpw hQ
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hwt_nn _).trans (hmk.trans ?_)
    rw [mul_pow, div_le_iff₀ (by positivity)]
    have hx2 : (x : ℝ) ^ 2 ≤ ((x : ℝ) ^ (δ / 4)) ^ (2 * k) := by
      rw [← Real.rpow_natCast ((x : ℝ) ^ (δ / 4)) (2 * k), ← Real.rpow_mul hx0.le, ← Real.rpow_natCast (x : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le hx1 ((two_le_div4_mul (by have := (div_le_iff₀ hδ0).mp hk_ge; linarith : 16 ≤ δ * (k : ℝ))))
    have hcE := sq_E0_div hE₀_ge1 hk1 10 le_rfl; rw [div_le_iff₀ (by positivity)] at hcE
    calc E₀ ≤ (1 / 100 : ℝ) * (10 * E₀) ^ (2 * k) := hcE
      _ = (1 / 100 : ℝ) * ((x : ℝ) ^ 2)⁻¹ * ((10 * E₀) ^ (2 * k) * (x : ℝ) ^ 2) := by field_simp [hx0.ne']
      _ ≤ (1 / 100 : ℝ) * ((x : ℝ) ^ 2)⁻¹ * ((10 * E₀) ^ (2 * k) * ((x : ℝ) ^ (δ / 4)) ^ (2 * k)) := by gcongr
  calc (∑ Q ∈ (Finset.Icc (1 : ℕ) (2 ^ K)).biUnion B3, wt Q)
      ≤ ∑ x ∈ Finset.Icc (1 : ℕ) (2 ^ K), ∑ Q ∈ B3 x, wt Q := finset_sum_biUnion_le_aux _ _ _ fun _ => hwt_nn _
    _ ≤ ∑ x ∈ Finset.Icc (1 : ℕ) (2 ^ K), (1 / 100 : ℝ) * ((x : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hsum_x
    _ = (1 / 100 : ℝ) * ∑ x ∈ Finset.Icc (1 : ℕ) (2 ^ K), ((x : ℝ) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / 100 : ℝ) * 2 := mul_le_mul_of_nonneg_left (sq_sum_inv_sq_le2 (2 ^ K)) (by norm_num)
    _ = 1 / 50 := by norm_num


private lemma sq_B4_le {δ β : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ) (K : ℕ)
    (Pset : Finset ℕ) (P_ R_ : ℕ → Finset ℕ)
    (hP_prop : ∀ p ∈ Pset, P0 ≤ p) (hP_prime : ∀ p ∈ Pset, p.Prime)
    (hP_sub : ∀ j ≤ K, P_ j ⊆ Pset)
    (hR_prop : ∀ j, ∀ r ∈ R_ j, 2 ≤ r ∧ Squarefree r ∧ ∀ p ∈ r.primeFactors, p ∈ P_ j) :
    let k : ℕ := Nat.ceil (16 / δ)
    let E₀ : ℝ := Real.exp ((2 : ℝ) ^ (2 * k) * (4 * (1 + 2 / δ)))
    let C_Z : ℝ := 10 * E₀
    let extQ : (Pset → Bool) → ℕ → Bool := fun Q p => if h : p ∈ Pset then Q ⟨p, h⟩ else false
    let B4 : ℕ → Finset (Pset → Bool) := fun x => Finset.univ.filter fun Q =>
      C_Z * (x : ℝ) ^ (1 / 5 - δ / 4) <
        |(x : ℝ) * ∑ r ∈ R_ (Nat.clog 2 x),
          gSqfree (qProb β) (P_ (Nat.clog 2 x))
            (fun p => extQ Q p.val) r * dCoef β r (x : ℝ)|
    (∑ Q ∈ (Finset.Icc (1 : ℕ) (2 ^ K)).biUnion B4, bernWeight (qProb β) Pset Q) ≤ 1 / 50 := by
  intro k E₀ C_Z extQ B4
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun hk0 => by
    have := Nat.le_ceil (16 / δ); change 16 / δ ≤ (k : ℝ) at this
    rw [hk0, Nat.cast_zero] at this; linarith [div_pos (by norm_num : (0 : ℝ) < 16) hδ0]
  have hk_ge : 16 / δ ≤ (k : ℝ) := Nat.le_ceil _
  have hE₀_ge1 : 1 ≤ E₀ := Real.one_le_exp (by positivity)
  have hq_all := qProb_bounds hδ0 hδ1 hβ
  have hq01 : ∀ P0' : Finset ℕ, ∀ p ∈ P0', 0 ≤ qProb β p ∧ qProb β p ≤ 1 :=
    fun _ p _ => ⟨(hq_all p).1, (hq_all p).2.trans (by norm_num)⟩
  let wt := bernWeight (qProb β) Pset
  have hwt_nn : ∀ Q, 0 ≤ wt Q := bernWeight_nonneg (hq01 Pset)
  have hvar_sum := sq_var_sum_le hδ0 hδ1 hβ
  have hE0_div : ∀ (c : ℝ), 10 ≤ c → E₀ / (c * E₀) ^ (2 * k) ≤ 1 / 100 := sq_E0_div hE₀_ge1 hk1
  have hsum_inv_sq_le2 := sq_sum_inv_sq_le2
  have hsum_x : ∀ x ∈ Finset.Icc 1 (2 ^ K),
      (∑ Q ∈ B4 x, wt Q) ≤ (1 / 100 : ℝ) * ((x : ℝ) ^ 2)⁻¹ := by
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (Finset.mem_Icc.mp hx).1
    have hx0 : (0 : ℝ) < x := by linarith
    let j0 := Nat.clog 2 x
    have hj0_le : j0 ≤ K := by
      have := (Finset.mem_Icc.mp hx).2
      exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr this
    let P0x := P_ j0
    have hP0x_sub : P0x ⊆ Pset := hP_sub j0 hj0_le
    let w : ℕ → ℝ := fun p => 2 * (p : ℝ) ^ (-(1 / 5 - δ / 2))
    have hw01 : ∀ p ∈ P0x, 0 ≤ w p ∧ w p ≤ 1 := fun p hp =>
      ⟨by positivity, two_rpow_le_one hδ0 hδ1 (hP_prop p (hP0x_sub hp))⟩
    have hR : ∀ r ∈ R_ j0, Squarefree r ∧ ∀ p ∈ r.primeFactors, p ∈ P0x :=
      fun r hr => ⟨(hR_prop j0 _ hr).2.1, (hR_prop j0 _ hr).2.2⟩
    let a : ℕ → ℝ := fun r => (x : ℝ) * dCoef β r (x : ℝ) / (x : ℝ) ^ (1 / 5 - δ / 2)
    have ha_le : ∀ r ∈ R_ j0, |a r| ≤ ∏ p ∈ r.primeFactors, w p := by
      intro r hr
      obtain ⟨_, hsq, hrP⟩ := hR_prop j0 _ hr
      have hrP0 : ∀ p ∈ r.primeFactors, P0 ≤ p := fun p hp => hP_prop p (hP0x_sub (hrP p hp))
      dsimp only [a]
      rw [abs_div, abs_of_pos (by positivity : 0 < (x : ℝ) ^ (1 / 5 - δ / 2)),
        div_le_iff₀ (by positivity), abs_mul, abs_of_pos hx0]
      have hst := smooth_sum_tail_le hδ0 hδ1 hβ (γ := 1 / 5 - δ / 2) (by linarith) (by linarith)
        hsq hrP0 hx1
      unfold dCoef
      refine (mul_le_mul_of_nonneg_left hst hx0.le).trans_eq ?_
      rw [← mul_assoc, ← Real.rpow_one_add' hx0.le (by linarith : 1 + (1 / 5 - δ / 2 - 1) ≠ 0),
        show 1 + (1 / 5 - δ / 2 - 1) = 1 / 5 - δ / 2 by ring, mul_comm]
    have hmom := (moment_2k_bound (qProb β) P0x (R_ j0) a w k (hq01 P0x) hR hw01 ha_le).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (hvar_sum P0x (fun p hp => hP_prop p (hP0x_sub hp)) w fun p hp => ⟨by positivity, by
          dsimp only [w]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP_prime p (hP0x_sub hp)).one_le
          exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)⟩) (by positivity)))
    -- Marginals of bernWeight on P0x ⊆ Pset agree with bernWeight on P0x
    have hproj : ∀ (φ : (P0x → Bool) → ℝ),
        (∑ Q : Pset → Bool, wt Q * φ (fun p => extQ Q p.val)) =
        ∑ Q₀ : P0x → Bool, bernWeight (qProb β) P0x Q₀ * φ Q₀ := by
      intro φ
      let P1 := Pset \ P0x
      have hdisj : Disjoint P0x P1 := disjoint_sdiff_self_right
      have hunion : P0x ∪ P1 = Pset := Finset.union_sdiff_of_subset hP0x_sub
      let e : (Pset → Bool) ≃ (P0x → Bool) × (P1 → Bool) :=
        { toFun := fun Q => (fun p => Q ⟨p.val, hP0x_sub p.property⟩,
            fun p => Q ⟨p.val, (Finset.mem_sdiff.mp p.property).1⟩)
          invFun := fun pair p =>
            if h : p.val ∈ P0x then pair.1 ⟨p.val, h⟩
            else pair.2 ⟨p.val, Finset.mem_sdiff.mpr ⟨p.property, h⟩⟩
          left_inv := fun Q => by ext p; dsimp only; split_ifs <;> rfl
          right_inv := fun ⟨Q0, Q1⟩ => by
            apply Prod.ext
            · ext p; simp [p.property]
            · ext p; simp [(Finset.mem_sdiff.mp p.property).2] }
      have hwt_split : ∀ (Q0 : P0x → Bool) (Q1 : P1 → Bool),
          wt (e.symm (Q0, Q1)) = bernWeight (qProb β) P0x Q0 * bernWeight (qProb β) P1 Q1 := by
        intro Q0 Q1
        dsimp only [wt, bernWeight]
        have hlhs : (∏ p : Pset, if e.symm (Q0, Q1) p then qProb β p.val else 1 - qProb β p.val) =
            ∏ p ∈ Pset, (if Q0_ext : p ∈ P0x then (if Q0 ⟨p, Q0_ext⟩ then qProb β p else 1 - qProb β p)
              else if Q1_ext : p ∈ P1 then (if Q1 ⟨p, Q1_ext⟩ then qProb β p else 1 - qProb β p) else 1) := by
          rw [← Finset.prod_coe_sort Pset]
          refine Finset.prod_congr rfl fun p _ => ?_
          dsimp only [e]
          by_cases hp0 : p.val ∈ P0x
          · simp [hp0]
          · have hp1 : p.val ∈ P1 := Finset.mem_sdiff.mpr ⟨p.property, hp0⟩
            simp [hp0, hp1]
        rw [hlhs, ← hunion, Finset.prod_union hdisj]
        refine congrArg₂ (· * ·) ?_ ?_
        · rw [← Finset.prod_coe_sort P0x]
          refine Finset.prod_congr rfl fun p _ => by simp [p.property]
        · rw [← Finset.prod_coe_sort P1]
          refine Finset.prod_congr rfl fun p _ => by
            simp [(Finset.mem_sdiff.mp p.property).2]
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun Q0 _ => ?_
      have harg : ∀ Q1 : P1 → Bool,
          (fun p : P0x => extQ (e.symm (Q0, Q1)) p.val) = Q0 := by
        intro Q1; ext p; simp [extQ, e, p.property, hP0x_sub p.property]
      simp_rw [harg, hwt_split]
      have hfac : ∀ Q1 : P1 → Bool, bernWeight (qProb β) P0x Q0 * bernWeight (qProb β) P1 Q1 * φ Q0 = bernWeight (qProb β) P1 Q1 * (bernWeight (qProb β) P0x Q0 * φ Q0) := fun _ => by ring
      simp_rw [hfac, ← Finset.sum_mul, sum_bernWeight_eq_one, one_mul]
    have hsum_eq : (∑ Q ∈ B4 x, wt Q) =
        ∑ Q₀ ∈ Finset.univ.filter (fun Q₀ : P0x → Bool =>
          C_Z * (x : ℝ) ^ (1 / 5 - δ / 4) <
            |(x : ℝ) * ∑ r ∈ R_ j0, gSqfree (qProb β) P0x Q₀ r * dCoef β r (x : ℝ)|),
          bernWeight (qProb β) P0x Q₀ := by
      have := hproj (fun Q₀ => if C_Z * (x : ℝ) ^ (1 / 5 - δ / 4) <
          |(x : ℝ) * ∑ r ∈ R_ j0, gSqfree (qProb β) P0x Q₀ r * dCoef β r (x : ℝ)|
          then 1 else 0)
      simpa [B4, Finset.sum_filter, mul_ite] using this
    rw [hsum_eq]
    have hmk := markov_moment_2k (hq01 P0x) (fun Q₀ => ∑ r ∈ R_ j0, gSqfree (qProb β) P0x Q₀ r * a r)
      (t := 10 * E₀ * (x : ℝ) ^ (δ / 4)) (by positivity) k hmom
    have hsub : Finset.univ.filter (fun Q₀ : P0x → Bool =>
          C_Z * (x : ℝ) ^ (1 / 5 - δ / 4) <
            |(x : ℝ) * ∑ r ∈ R_ j0, gSqfree (qProb β) P0x Q₀ r * dCoef β r (x : ℝ)|) ⊆
        Finset.univ.filter (fun Q₀ : P0x → Bool =>
          10 * E₀ * (x : ℝ) ^ (δ / 4) <
            |∑ r ∈ R_ j0, gSqfree (qProb β) P0x Q₀ r * a r|) := by
      refine filter_univ_sub_of_imp fun Q₀ hQ₀ => ?_
      have heq : (∑ r ∈ R_ j0, gSqfree (qProb β) P0x Q₀ r * a r) =
          ((x : ℝ) * ∑ r ∈ R_ j0, gSqfree (qProb β) P0x Q₀ r * dCoef β r (x : ℝ)) /
            (x : ℝ) ^ (1 / 5 - δ / 2) := by
        dsimp only [a]; rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [heq, abs_div, abs_of_pos (by positivity : 0 < (x : ℝ) ^ (1 / 5 - δ / 2)),
        lt_div_iff₀ (by positivity)]
      have hpw : 10 * E₀ * (x : ℝ) ^ (δ / 4) * (x : ℝ) ^ (1 / 5 - δ / 2) =
          C_Z * (x : ℝ) ^ (1 / 5 - δ / 4) := by
        dsimp only [C_Z]; rw [mul_assoc, ← Real.rpow_add hx0, show δ / 4 + (1 / 5 - δ / 2) = 1 / 5 - δ / 4 by ring]
      exact lt_of_eq_of_lt hpw hQ₀
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => bernWeight_nonneg (hq01 P0x) _).trans
      (hmk.trans ?_)
    rw [mul_pow, div_le_iff₀ (by positivity)]
    have hx2 : (x : ℝ) ^ 2 ≤ ((x : ℝ) ^ (δ / 4)) ^ (2 * k) := by
      rw [← Real.rpow_natCast ((x : ℝ) ^ (δ / 4)) (2 * k), ← Real.rpow_mul hx0.le,
        ← Real.rpow_natCast (x : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le hx1 ((two_le_div4_mul (by have := (div_le_iff₀ hδ0).mp hk_ge; linarith : 16 ≤ δ * (k : ℝ))))
    calc E₀ ≤ (1 / 100 : ℝ) * (10 * E₀) ^ (2 * k) := by
          have := hE0_div 10 le_rfl; rw [div_le_iff₀ (by positivity)] at this; exact this
      _ = (1 / 100 : ℝ) * ((x : ℝ) ^ 2)⁻¹ * ((10 * E₀) ^ (2 * k) * (x : ℝ) ^ 2) := by
          field_simp [hx0.ne']
      _ ≤ (1 / 100 : ℝ) * ((x : ℝ) ^ 2)⁻¹ * ((10 * E₀) ^ (2 * k) * ((x : ℝ) ^ (δ / 4)) ^ (2 * k)) := by
          gcongr
  calc (∑ Q ∈ (Finset.Icc (1 : ℕ) (2 ^ K)).biUnion B4, wt Q)
      ≤ ∑ x ∈ Finset.Icc (1 : ℕ) (2 ^ K), ∑ Q ∈ B4 x, wt Q :=
        finset_sum_biUnion_le_aux _ _ _ fun _ => hwt_nn _
    _ ≤ ∑ x ∈ Finset.Icc (1 : ℕ) (2 ^ K), (1 / 100 : ℝ) * ((x : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hsum_x
    _ = (1 / 100 : ℝ) * ∑ x ∈ Finset.Icc (1 : ℕ) (2 ^ K), ((x : ℝ) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / 100 : ℝ) * 2 := mul_le_mul_of_nonneg_left (hsum_inv_sq_le2 (2 ^ K)) (by norm_num)
    _ = 1 / 50 := by norm_num

private lemma sq_B5_le {δ β : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ) (K : ℕ)
    (Pset : Finset ℕ) (R_ : ℕ → Finset ℕ)
    (hP_prop : ∀ p ∈ Pset, P0 ≤ p)
    (hR_sub : ∀ j < K, ∀ r ∈ R_ (j + 1), 2 ≤ r ∧ Squarefree r ∧ ∀ p ∈ r.primeFactors, p ∈ Pset)
    (hR_gt : ∀ j r, r ∈ R_ (j + 1) \ R_ j → 2 ^ j < r) :
    let k : ℕ := Nat.ceil (16 / δ)
    let E₀ : ℝ := Real.exp ((2 : ℝ) ^ (2 * k) * (4 * (1 + 2 / δ)))
    let C_Z : ℝ := 10 * E₀
    let B5 : ℕ → ℕ → Finset (Pset → Bool) := fun j x => Finset.univ.filter fun Q =>
      C_Z * ((2 : ℝ) ^ j) ^ (-(δ / 16)) * (x : ℝ) ^ (1 / 5 - δ / 2) <
        |(x : ℝ) * ∑ r ∈ R_ (j + 1) \ R_ j,
          gSqfree (qProb β) Pset Q r * dCoef β r (x : ℝ)|
    (∑ Q ∈ (Finset.range K).biUnion (fun j => (Finset.Icc (1 : ℕ) (2 ^ j)).biUnion (B5 j)),
      bernWeight (qProb β) Pset Q) ≤ 1 / 50 := by
  intro k E₀ C_Z B5
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun hk0 => by
    have := Nat.le_ceil (16 / δ); change 16 / δ ≤ (k : ℝ) at this
    rw [hk0, Nat.cast_zero] at this; linarith [div_pos (by norm_num : (0 : ℝ) < 16) hδ0]
  have hk_ge : 16 / δ ≤ (k : ℝ) := Nat.le_ceil _
  have hE₀_ge1 : 1 ≤ E₀ := Real.one_le_exp (by positivity)
  have hq_all := qProb_bounds hδ0 hδ1 hβ
  have hq01 : ∀ P0' : Finset ℕ, ∀ p ∈ P0', 0 ≤ qProb β p ∧ qProb β p ≤ 1 :=
    fun _ p _ => ⟨(hq_all p).1, (hq_all p).2.trans (by norm_num)⟩
  let wt := bernWeight (qProb β) Pset
  have hwt_nn : ∀ Q, 0 ≤ wt Q := bernWeight_nonneg (hq01 Pset)
  have hvar_sum := sq_var_sum_le hδ0 hδ1 hβ
  have hE0_div : ∀ (c : ℝ), 10 ≤ c → E₀ / (c * E₀) ^ (2 * k) ≤ 1 / 100 := sq_E0_div hE₀_ge1 hk1
  have hsum_jx : ∀ j ∈ Finset.range K, ∀ x ∈ Finset.Icc 1 (2 ^ j),
      (∑ Q ∈ B5 j x, wt Q) ≤ (1 / 100 : ℝ) * (((2 : ℝ) ^ j) ^ 2)⁻¹ := by
    intro j hj x hx
    have hjK : j + 1 ≤ K := by have := Finset.mem_range.mp hj; omega
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (Finset.mem_Icc.mp hx).1
    have hx0 : (0 : ℝ) < x := by linarith
    have h2j0 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have h2j1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    let Rdiff := R_ (j + 1) \ R_ j
    let w : ℕ → ℝ := fun p => 2 * (p : ℝ) ^ (-(1 / 5 - 5 * δ / 8))
    have hw01 : ∀ p ∈ Pset, 0 ≤ w p ∧ w p ≤ 1 := fun p hp =>
      ⟨by positivity, two_rpow_neg_gen_le_one hδ0 hδ1 (hP_prop p hp)⟩
    have hR : ∀ r ∈ Rdiff, Squarefree r ∧ ∀ p ∈ r.primeFactors, p ∈ Pset := fun r hr => ⟨(hR_sub j (Finset.mem_range.mp hj) r (Finset.mem_sdiff.mp hr).1).2.1, (hR_sub j (Finset.mem_range.mp hj) r (Finset.mem_sdiff.mp hr).1).2.2⟩
    let a : ℕ → ℝ := fun r =>
      (x : ℝ) * dCoef β r (x : ℝ) / (((2 : ℝ) ^ j) ^ (-(δ / 8)) * (x : ℝ) ^ (1 / 5 - δ / 2))
    have ha_le : ∀ r ∈ Rdiff, |a r| ≤ ∏ p ∈ r.primeFactors, w p := by
      intro r hr
      have hsq : Squarefree r := (hR r hr).1
      have hr_gt : 2 ^ j < r := hR_gt j r hr
      have hrP0 : ∀ p ∈ r.primeFactors, P0 ≤ p := fun p hp => hP_prop p ((hR r hr).2 p hp)
      dsimp only [a]
      rw [abs_div, abs_of_pos (by positivity : 0 < ((2 : ℝ) ^ j) ^ (-(δ / 8)) * (x : ℝ) ^ (1 / 5 - δ / 2)),
        div_le_iff₀ (by positivity), abs_mul, abs_of_pos hx0]
      have hst := smooth_sum_tail_le hδ0 hδ1 hβ (γ := 1 / 5 - δ / 2) (by linarith) (by linarith)
        hsq hrP0 hx1
      have hsplit_r : (∏ p ∈ r.primeFactors, (2 * (p : ℝ) ^ (-(1 / 5 - δ / 2)))) =
          (r : ℝ) ^ (-(δ / 8)) * ∏ p ∈ r.primeFactors, w p := by
        have hr_eq : (r : ℝ) ^ (-(δ / 8)) = ∏ p ∈ r.primeFactors, (p : ℝ) ^ (-(δ / 8)) := by
          have : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) := by
            rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
          rw [this, finset_prod_rpow_aux _ _ (fun _ _ => Nat.cast_nonneg _)]
        rw [hr_eq, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
        dsimp only [w]
        rw [mul_left_comm, ← Real.rpow_add hp0]; congr 2; ring
      have hr_pow : (r : ℝ) ^ (-(δ / 8)) ≤ ((2 : ℝ) ^ j) ^ (-(δ / 8)) :=
        Real.rpow_le_rpow_of_nonpos h2j0 (by exact_mod_cast hr_gt.le) (by linarith)
      unfold dCoef
      calc (x : ℝ) * _ ≤ (x : ℝ) * ((x : ℝ) ^ (1 / 5 - δ / 2 - 1) *
            ∏ p ∈ r.primeFactors, (2 * (p : ℝ) ^ (-(1 / 5 - δ / 2)))) :=
            mul_le_mul_of_nonneg_left hst hx0.le
        _ = (x : ℝ) ^ (1 / 5 - δ / 2) * ((r : ℝ) ^ (-(δ / 8)) * ∏ p ∈ r.primeFactors, w p) := by
            rw [hsplit_r, ← mul_assoc, ← Real.rpow_one_add' hx0.le (by linarith : 1 + (1 / 5 - δ / 2 - 1) ≠ 0),
              show 1 + (1 / 5 - δ / 2 - 1) = 1 / 5 - δ / 2 by ring]
        _ ≤ (x : ℝ) ^ (1 / 5 - δ / 2) * (((2 : ℝ) ^ j) ^ (-(δ / 8)) * ∏ p ∈ r.primeFactors, w p) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr_pow
              (Finset.prod_nonneg fun _ _ => by positivity)) (by positivity)
        _ = _ := by ring
    have hmom := (moment_2k_bound (qProb β) Pset Rdiff a w k (hq01 Pset) hR hw01 ha_le).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (hvar_sum Pset hP_prop w fun _ _ => ⟨by positivity, le_rfl⟩) (by positivity)))
    have hmk := markov_moment_2k (hq01 Pset) (fun Q => ∑ r ∈ Rdiff, gSqfree (qProb β) Pset Q r * a r)
      (t := 10 * E₀ * ((2 : ℝ) ^ j) ^ (δ / 16)) (by positivity) k hmom
    have hsub : B5 j x ⊆ Finset.univ.filter (fun Q : Pset → Bool =>
        10 * E₀ * ((2 : ℝ) ^ j) ^ (δ / 16) <
          |∑ r ∈ Rdiff, gSqfree (qProb β) Pset Q r * a r|) := by
      refine filter_univ_sub_of_imp fun Q hQ => ?_
      have heq : (∑ r ∈ Rdiff, gSqfree (qProb β) Pset Q r * a r) =
          ((x : ℝ) * ∑ r ∈ Rdiff, gSqfree (qProb β) Pset Q r * dCoef β r (x : ℝ)) /
            (((2 : ℝ) ^ j) ^ (-(δ / 8)) * (x : ℝ) ^ (1 / 5 - δ / 2)) := by
        dsimp only [a]; rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hden : 0 < ((2 : ℝ) ^ j) ^ (-(δ / 8)) * (x : ℝ) ^ (1 / 5 - δ / 2) := mul_pos (Real.rpow_pos_of_pos h2j0 _) (Real.rpow_pos_of_pos hx0 _)
      rw [heq, abs_div, abs_of_pos hden, lt_div_iff₀ hden]
      have hpw : 10 * E₀ * ((2 : ℝ) ^ j) ^ (δ / 16) *
          (((2 : ℝ) ^ j) ^ (-(δ / 8)) * (x : ℝ) ^ (1 / 5 - δ / 2)) =
          C_Z * ((2 : ℝ) ^ j) ^ (-(δ / 16)) * (x : ℝ) ^ (1 / 5 - δ / 2) := by
        dsimp only [C_Z]
        calc 10 * E₀ * ((2 : ℝ) ^ j) ^ (δ / 16) * (((2 : ℝ) ^ j) ^ (-(δ / 8)) * (x : ℝ) ^ (1 / 5 - δ / 2))
            = 10 * E₀ * (((2 : ℝ) ^ j) ^ (δ / 16) * ((2 : ℝ) ^ j) ^ (-(δ / 8))) * (x : ℝ) ^ (1 / 5 - δ / 2) := by ring
          _ = _ := by rw [← Real.rpow_add h2j0, show δ / 16 + -(δ / 8) = -(δ / 16) by ring]
      exact lt_of_eq_of_lt hpw hQ
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hwt_nn _).trans (hmk.trans ?_)
    rw [mul_pow, div_le_iff₀ (by positivity)]
    have hj2 : ((2 : ℝ) ^ j) ^ 2 ≤ (((2 : ℝ) ^ j) ^ (δ / 16)) ^ (2 * k) := by
      rw [← Real.rpow_natCast (((2 : ℝ) ^ j) ^ (δ / 16)) (2 * k), ← Real.rpow_mul h2j0.le,
        ← Real.rpow_natCast ((2 : ℝ) ^ j) 2]
      exact Real.rpow_le_rpow_of_exponent_le h2j1 ((two_le_div16_mul (by have := (div_le_iff₀ hδ0).mp hk_ge; linarith : 16 ≤ δ * (k : ℝ))))
    calc E₀ ≤ (1 / 100 : ℝ) * (10 * E₀) ^ (2 * k) := by
          have := hE0_div 10 le_rfl; rw [div_le_iff₀ (by positivity)] at this; exact this
      _ = (1 / 100 : ℝ) * (((2 : ℝ) ^ j) ^ 2)⁻¹ * ((10 * E₀) ^ (2 * k) * ((2 : ℝ) ^ j) ^ 2) := by
          field_simp [h2j0.ne']
      _ ≤ (1 / 100 : ℝ) * (((2 : ℝ) ^ j) ^ 2)⁻¹ *
            ((10 * E₀) ^ (2 * k) * (((2 : ℝ) ^ j) ^ (δ / 16)) ^ (2 * k)) := by gcongr
  calc (∑ Q ∈ (Finset.range K).biUnion (fun j => (Finset.Icc 1 (2 ^ j)).biUnion (B5 j)), wt Q)
      ≤ ∑ j ∈ Finset.range K, ∑ x ∈ Finset.Icc 1 (2 ^ j), ∑ Q ∈ B5 j x, wt Q :=
        (finset_sum_biUnion_le_aux _ _ _ fun _ => hwt_nn _).trans
          (Finset.sum_le_sum fun j _ => finset_sum_biUnion_le_aux _ _ _ fun _ => hwt_nn _)
    _ ≤ ∑ j ∈ Finset.range K, ∑ _x ∈ Finset.Icc 1 (2 ^ j), (1 / 100 : ℝ) * (((2 : ℝ) ^ j) ^ 2)⁻¹ :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum (hsum_jx j hj)
    _ = ∑ j ∈ Finset.range K, (1 / 100 : ℝ) * ((1 / 2 : ℝ) ^ j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        push_cast
        have hne : ((2 : ℝ) ^ j) ≠ 0 := by positivity
        rw [one_div (2 : ℝ), inv_pow]
        field_simp [hne]
    _ = (1 / 100 : ℝ) * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / 100 : ℝ) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hgs := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        exact (hgs.sum_le_tsum (Finset.range K) fun _ _ => pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _).trans_eq
          (by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
    _ = 1 / 50 := by norm_num

private lemma sq_B6_le {δ β : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ) (K : ℕ)
    (Pset : Finset ℕ) (Px_ : ℕ → Finset ℕ)
    (hP_prop : ∀ p ∈ Pset, P0 ≤ p) (hP_prime : ∀ p ∈ Pset, p.Prime)
    (hPx_sub : ∀ x ≤ 2 ^ K, Px_ x ⊆ Pset) :
    let k : ℕ := Nat.ceil (16 / δ)
    let E₀ : ℝ := Real.exp ((2 : ℝ) ^ (2 * k) * (4 * (1 + 2 / δ)))
    let C_U : ℝ := 10 * E₀
    let extQ : (Pset → Bool) → ℕ → Bool := fun Q p => if h : p ∈ Pset then Q ⟨p, h⟩ else false
    let B6 : ℕ → Finset (Pset → Bool) := fun x => Finset.univ.filter fun Q =>
      C_U * (x : ℝ) ^ (δ / 16) <
        |∑ p ∈ Px_ x,
          xiBool (qProb β p) (extQ Q p) * (p : ℝ) ^ (-(1 / 5 - δ / 4))|
    (∑ Q ∈ (Finset.Icc (1 : ℕ) (2 ^ K)).biUnion B6, bernWeight (qProb β) Pset Q) ≤ 1 / 50 := by
  intro k E₀ C_U extQ B6
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun hk0 => by
    have := Nat.le_ceil (16 / δ); change 16 / δ ≤ (k : ℝ) at this
    rw [hk0, Nat.cast_zero] at this; linarith [div_pos (by norm_num : (0 : ℝ) < 16) hδ0]
  have hk_ge : 16 / δ ≤ (k : ℝ) := Nat.le_ceil _
  have hE₀_ge1 : 1 ≤ E₀ := Real.one_le_exp (by positivity)
  have hq_all := qProb_bounds hδ0 hδ1 hβ
  have hq01 : ∀ P0' : Finset ℕ, ∀ p ∈ P0', 0 ≤ qProb β p ∧ qProb β p ≤ 1 :=
    fun _ p _ => ⟨(hq_all p).1, (hq_all p).2.trans (by norm_num)⟩
  let wt := bernWeight (qProb β) Pset
  have hwt_nn : ∀ Q, 0 ≤ wt Q := bernWeight_nonneg (hq01 Pset)
  have hvar_sum := sq_var_sum_le hδ0 hδ1 hβ
  have hE0_div : ∀ (c : ℝ), 10 ≤ c → E₀ / (c * E₀) ^ (2 * k) ≤ 1 / 100 := sq_E0_div hE₀_ge1 hk1
  have hsum_inv_sq_le2 := sq_sum_inv_sq_le2
  have hsum_x : ∀ x ∈ Finset.Icc 1 (2 ^ K),
      (∑ Q ∈ B6 x, wt Q) ≤ (1 / 100 : ℝ) * ((x : ℝ) ^ 2)⁻¹ := by
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (Finset.mem_Icc.mp hx).1
    have hx0 : (0 : ℝ) < x := by linarith
    let Px := Px_ x
    let w : ℕ → ℝ := fun p => (p : ℝ) ^ (-(1 / 5 - δ / 4))
    have hw01 : ∀ p ∈ Pset, 0 ≤ w p ∧ w p ≤ 1 := fun p hp => by
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP_prime p hp).one_le
      exact ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)⟩
    have hR : ∀ r ∈ Px, Squarefree r ∧ ∀ p ∈ r.primeFactors, p ∈ Pset := by
      intro p hp
      have hpP : p ∈ Pset := hPx_sub x (Finset.mem_Icc.mp hx).2 hp
      have hpr := hP_prime p hpP
      refine ⟨hpr.squarefree, fun q hq => ?_⟩
      rw [hpr.primeFactors, Finset.mem_singleton] at hq
      subst hq
      exact hpP
    let a : ℕ → ℝ := fun p => -w p
    have ha_le : ∀ p ∈ Px, |a p| ≤ ∏ q ∈ p.primeFactors, w q := by
      intro p hp
      have hpr := hP_prime p (hPx_sub x (Finset.mem_Icc.mp hx).2 hp)
      rw [hpr.primeFactors, Finset.prod_singleton, abs_neg, abs_of_nonneg (by positivity)]
    have hmom := (moment_2k_bound (qProb β) Pset Px a w k (hq01 Pset) hR hw01 ha_le).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (hvar_sum Pset hP_prop w fun p hp => by
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP_prime p hp).one_le
          refine ⟨by positivity, (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)).trans
            (le_mul_of_one_le_left (by positivity) (by norm_num))⟩) (by positivity)))
    have hsum_eq : ∀ Q : Pset → Bool,
        (∑ p ∈ Px, gSqfree (qProb β) Pset Q p * a p) =
        ∑ p ∈ Px, xiBool (qProb β p) (extQ Q p) * (p : ℝ) ^ (-(1 / 5 - δ / 4)) := by
      intro Q; refine Finset.sum_congr rfl fun p hp => ?_
      have hpP : p ∈ Pset := hPx_sub x (Finset.mem_Icc.mp hx).2 hp
      have hpr := hP_prime p hpP
      rw [gSqfree, hpr.primeFactors, Finset.prod_singleton]
      dsimp only [a, w, extQ]
      simp only [dite_eq_left hpP]; ring
    have hmk := markov_moment_2k (hq01 Pset)
      (fun Q => ∑ p ∈ Px, gSqfree (qProb β) Pset Q p * a p)
      (t := C_U * (x : ℝ) ^ (δ / 16)) (by positivity) k hmom
    have hsub : B6 x ⊆ Finset.univ.filter (fun Q : Pset → Bool =>
        C_U * (x : ℝ) ^ (δ / 16) < |∑ p ∈ Px, gSqfree (qProb β) Pset Q p * a p|) :=
      filter_univ_sub_of_imp fun Q hQ => lt_of_lt_of_eq hQ (congrArg abs (hsum_eq Q).symm)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hwt_nn _).trans (hmk.trans ?_)
    rw [mul_pow, div_le_iff₀ (by positivity)]
    have hx2 : (x : ℝ) ^ 2 ≤ ((x : ℝ) ^ (δ / 16)) ^ (2 * k) := by
      rw [← Real.rpow_natCast ((x : ℝ) ^ (δ / 16)) (2 * k), ← Real.rpow_mul hx0.le,
        ← Real.rpow_natCast (x : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le hx1 ((two_le_div16_mul (by have := (div_le_iff₀ hδ0).mp hk_ge; linarith : 16 ≤ δ * (k : ℝ))))
    calc E₀ ≤ (1 / 100 : ℝ) * C_U ^ (2 * k) := by
          have := hE0_div 10 le_rfl; rw [div_le_iff₀ (by positivity)] at this; exact this
      _ = (1 / 100 : ℝ) * ((x : ℝ) ^ 2)⁻¹ * (C_U ^ (2 * k) * (x : ℝ) ^ 2) := by
          field_simp [hx0.ne']
      _ ≤ (1 / 100 : ℝ) * ((x : ℝ) ^ 2)⁻¹ * (C_U ^ (2 * k) * ((x : ℝ) ^ (δ / 16)) ^ (2 * k)) := by
          gcongr
  calc (∑ Q ∈ (Finset.Icc (1 : ℕ) (2 ^ K)).biUnion B6, wt Q)
      ≤ ∑ x ∈ Finset.Icc (1 : ℕ) (2 ^ K), ∑ Q ∈ B6 x, wt Q :=
        finset_sum_biUnion_le_aux _ _ _ fun _ => hwt_nn _
    _ ≤ ∑ x ∈ Finset.Icc (1 : ℕ) (2 ^ K), (1 / 100 : ℝ) * ((x : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hsum_x
    _ = (1 / 100 : ℝ) * ∑ x ∈ Finset.Icc (1 : ℕ) (2 ^ K), ((x : ℝ) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / 100 : ℝ) * 2 := mul_le_mul_of_nonneg_left (hsum_inv_sq_le2 (2 ^ K)) (by norm_num)
    _ = 1 / 50 := by norm_num

private lemma le_of_not_mem_filter_lt {α : Type*} [Fintype α] {p : α → Prop}
    [DecidablePred p] {a : α} {x y : ℝ} (h : a ∉ Finset.univ.filter p) (hiff : x < y → p a) :
    y ≤ x :=
  not_lt.mp fun hlt => h (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hiff hlt⟩)

private lemma sq_fin_abs {δ β α₀ C_f : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ) (hCf : 0 < C_f)
    (hmodel : ∀ x : ℝ, 1 ≤ x → |(∑ d ∈ Finset.Icc 1 ⌊x⌋₊, fModel β d) - α₀ * x| ≤ C_f * x ^ (1 / 5 - δ / 2))
    (K : ℕ) (Pset : Finset ℕ) (P_ R_ Px_ : ℕ → Finset ℕ)
    (hP_prop : ∀ p ∈ Pset, P0 ≤ p) (hP_prime : ∀ p ∈ Pset, p.Prime)
    (hP_sub : ∀ j ≤ K, P_ j ⊆ Pset)
    (hR_prop : ∀ j, ∀ r ∈ R_ j, 2 ≤ r ∧ Squarefree r ∧ ∀ p ∈ r.primeFactors, p ∈ P_ j)
    (hR_sub : ∀ j < K, ∀ r ∈ R_ (j + 1), 2 ≤ r ∧ Squarefree r ∧ ∀ p ∈ r.primeFactors, p ∈ Pset)
    (hR_gt : ∀ j r, r ∈ R_ (j + 1) \ R_ j → 2 ^ j < r)
    (hPx_sub : ∀ x ≤ 2 ^ K, Px_ x ⊆ Pset)
    (hB1_le : ∀ (extQ : (Pset → Bool) → ℕ → Bool),
      (∀ Q p, extQ Q p = if h : p ∈ Pset then Q ⟨p, h⟩ else false) →
      (∑ Q ∈ Finset.univ.filter (fun Q : Pset → Bool =>
        (1 / 48 : ℝ) < ∑ p ∈ Pset, if extQ Q p then (p : ℝ)⁻¹ else 0),
        bernWeight (qProb β) Pset Q) ≤ 1 / 40)
    (hB2_le : ∀ (extQ : (Pset → Bool) → ℕ → Bool),
      (∀ Q p, extQ Q p = if h : p ∈ Pset then Q ⟨p, h⟩ else false) →
      (∑ Q ∈ Finset.univ.filter (fun Q : Pset → Bool =>
        20 * (1 + 1 / (2 * δ) + 1) < ∑ p ∈ Pset, if extQ Q p then (p : ℝ) ^ (-(2 / 5 : ℝ)) else 0),
        bernWeight (qProb β) Pset Q) ≤ 1 / 20) :
    let k : ℕ := Nat.ceil (16 / δ)
    let E₀ : ℝ := Real.exp ((2 : ℝ) ^ (2 * k) * (4 * (1 + 2 / δ)))
    let C_Y : ℝ := C_f * (10 * E₀)
    let C_Z : ℝ := 10 * E₀
    let C_U : ℝ := 10 * E₀
    let K₁ : ℝ := 20 * (1 + 1 / (2 * δ) + 1)
    ∃ Q : ℕ → Bool,
      (∀ p, Q p = true → p.Prime ∧ P0 ≤ p ∧ p ∈ Pset) ∧
      (∑ p ∈ Pset, if Q p then (p : ℝ)⁻¹ else 0) ≤ 1 / 48 ∧
      (∑ p ∈ Pset, if Q p then (p : ℝ) ^ (-(2 / 5 : ℝ)) else 0) ≤ K₁ ∧
      (∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ K),
        |∑ r ∈ R_ K, gSqfree (qProb β) Pset (fun p => Q p.val) r * cCoef β α₀ r (x : ℝ)| ≤
          C_Y * (x : ℝ) ^ (1 / 5 - δ / 4)) ∧
      (∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ K),
        |(x : ℝ) * ∑ r ∈ R_ (Nat.clog 2 x),
          gSqfree (qProb β) (P_ (Nat.clog 2 x)) (fun p => Q p.val) r * dCoef β r (x : ℝ)| ≤
          C_Z * (x : ℝ) ^ (1 / 5 - δ / 4)) ∧
      (∀ j ∈ Finset.range K, ∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ j),
        |(x : ℝ) * ∑ r ∈ R_ (j + 1) \ R_ j,
          gSqfree (qProb β) Pset (fun p => Q p.val) r * dCoef β r (x : ℝ)| ≤
          C_Z * ((2 : ℝ) ^ j) ^ (-(δ / 16)) * (x : ℝ) ^ (1 / 5 - δ / 2)) ∧
      (∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ K),
        |∑ p ∈ Px_ x,
          xiBool (qProb β p) (Q p) * (p : ℝ) ^ (-(1 / 5 - δ / 4))| ≤
          C_U * (x : ℝ) ^ (δ / 16)) := by
  intro k E₀ C_Y C_Z C_U K₁
  have hq_all := qProb_bounds hδ0 hδ1 hβ
  have hq01 : ∀ p ∈ Pset, 0 ≤ qProb β p ∧ qProb β p ≤ 1 := fun p _ => ⟨(hq_all p).1, (hq_all p).2.trans (by norm_num)⟩
  let extQ : (Pset → Bool) → ℕ → Bool := fun Q p => if h : p ∈ Pset then Q ⟨p, h⟩ else false
  let wt := bernWeight (qProb β) Pset
  have hwt_nn : ∀ Q, 0 ≤ wt Q := bernWeight_nonneg hq01
  have hwt_one : ∑ Q : Pset → Bool, wt Q = 1 := sum_bernWeight_eq_one (qProb β) Pset
  let B1 := Finset.univ.filter fun Q : Pset → Bool =>
    (1 / 48 : ℝ) < ∑ p ∈ Pset, if extQ Q p then (p : ℝ)⁻¹ else 0
  let B2 := Finset.univ.filter fun Q : Pset → Bool =>
    K₁ < ∑ p ∈ Pset, if extQ Q p then (p : ℝ) ^ (-(2 / 5 : ℝ)) else 0
  let B3 : ℕ → Finset (Pset → Bool) := fun x => Finset.univ.filter fun Q =>
    C_Y * (x : ℝ) ^ (1 / 5 - δ / 4) <
      |∑ r ∈ R_ K, gSqfree (qProb β) Pset Q r * cCoef β α₀ r (x : ℝ)|
  let B4 : ℕ → Finset (Pset → Bool) := fun x => Finset.univ.filter fun Q =>
    C_Z * (x : ℝ) ^ (1 / 5 - δ / 4) <
      |(x : ℝ) * ∑ r ∈ R_ (Nat.clog 2 x),
        gSqfree (qProb β) (P_ (Nat.clog 2 x)) (fun p => extQ Q p.val) r * dCoef β r (x : ℝ)|
  let B5 : ℕ → ℕ → Finset (Pset → Bool) := fun j x => Finset.univ.filter fun Q =>
    C_Z * ((2 : ℝ) ^ j) ^ (-(δ / 16)) * (x : ℝ) ^ (1 / 5 - δ / 2) <
      |(x : ℝ) * ∑ r ∈ R_ (j + 1) \ R_ j,
        gSqfree (qProb β) Pset Q r * dCoef β r (x : ℝ)|
  let B6 : ℕ → Finset (Pset → Bool) := fun x => Finset.univ.filter fun Q =>
    C_U * (x : ℝ) ^ (δ / 16) <
      |∑ p ∈ Px_ x,
        xiBool (qProb β p) (extQ Q p) * (p : ℝ) ^ (-(1 / 5 - δ / 4))|
  have hB1 : (∑ Q ∈ B1, wt Q) ≤ 1 / 40 := hB1_le extQ fun _ _ => rfl
  have hB2 : (∑ Q ∈ B2, wt Q) ≤ 1 / 20 := hB2_le extQ fun _ _ => rfl
  have hB3_all : (∑ Q ∈ (Finset.Icc (1 : ℕ) (2 ^ K)).biUnion B3, wt Q) ≤ 1 / 50 :=
    sq_B3_le hδ0 hδ1 hβ hCf hmodel K Pset (R_ K) hP_prop hP_prime
      (fun r hr => let ⟨h1, h2, h3⟩ := hR_prop K r hr; ⟨h1, h2, fun p hp => hP_sub K le_rfl (h3 p hp)⟩)
  have hB4_all : (∑ Q ∈ (Finset.Icc (1 : ℕ) (2 ^ K)).biUnion B4, wt Q) ≤ 1 / 50 :=
    sq_B4_le hδ0 hδ1 hβ K Pset P_ R_ hP_prop hP_prime hP_sub hR_prop
  have hB5_all : (∑ Q ∈ (Finset.range K).biUnion (fun j => (Finset.Icc (1 : ℕ) (2 ^ j)).biUnion (B5 j)), wt Q) ≤ 1 / 50 :=
    sq_B5_le hδ0 hδ1 hβ K Pset R_ hP_prop hR_sub hR_gt
  have hB6_all : (∑ Q ∈ (Finset.Icc (1 : ℕ) (2 ^ K)).biUnion B6, wt Q) ≤ 1 / 50 :=
    sq_B6_le hδ0 hδ1 hβ K Pset Px_ hP_prop hP_prime hPx_sub
  let B3u := (Finset.Icc (1 : ℕ) (2 ^ K)).biUnion B3
  let B4u := (Finset.Icc (1 : ℕ) (2 ^ K)).biUnion B4
  let B5u := (Finset.range K).biUnion (fun j => (Finset.Icc (1 : ℕ) (2 ^ j)).biUnion (B5 j))
  let B6u := (Finset.Icc (1 : ℕ) (2 ^ K)).biUnion B6
  let Bad := B1 ∪ B2 ∪ B3u ∪ B4u ∪ B5u ∪ B6u
  have hBad : (∑ Q ∈ Bad, wt Q) < 1 :=
    union6_sum_lt wt hwt_nn B1 B2 B3u B4u B5u B6u hB1 hB2 hB3_all hB4_all hB5_all hB6_all
  obtain ⟨Q, hQ⟩ := exists_not_mem_of_sum_lt Bad wt hwt_nn hwt_one hBad
  have hQ5 : Q ∉ B1 ∪ B2 ∪ B3u ∪ B4u ∪ B5u := not_mem_union_left hQ
  have hQ4 : Q ∉ B1 ∪ B2 ∪ B3u ∪ B4u := not_mem_union_left hQ5
  have hQ3 : Q ∉ B1 ∪ B2 ∪ B3u := not_mem_union_left hQ4
  have hQ2 : Q ∉ B1 ∪ B2 := not_mem_union_left hQ3
  have h1 : Q ∉ B1 := not_mem_union_left hQ2
  have h2 : Q ∉ B2 := not_mem_union_right hQ2
  have h3 : ∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ K), Q ∉ B3 x := fun x hx h =>
    not_mem_union_right hQ3 (Finset.mem_biUnion.mpr ⟨x, hx, h⟩)
  have h4 : ∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ K), Q ∉ B4 x := fun x hx h =>
    not_mem_union_right hQ4 (Finset.mem_biUnion.mpr ⟨x, hx, h⟩)
  have h5 : ∀ j ∈ Finset.range K, ∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ j), Q ∉ B5 j x := fun j hj x hx h =>
    not_mem_union_right hQ5 (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_biUnion.mpr ⟨x, hx, h⟩⟩)
  have h6 : ∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ K), Q ∉ B6 x := fun x hx h =>
    not_mem_union_right hQ (Finset.mem_biUnion.mpr ⟨x, hx, h⟩)
  have hQeq : ∀ p : Pset, extQ Q p.val = Q p := fun p => dite_eq_left p.property
  refine ⟨extQ Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; dsimp only [extQ] at hp
    by_cases hmem : p ∈ Pset
    · exact ⟨hP_prime p hmem, hP_prop p hmem, hmem⟩
    · simp [hmem] at hp
  · exact not_lt.mp fun hlt => h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hlt⟩)
  · exact not_lt.mp fun hlt => h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hlt⟩)
  · intro x hx
    refine not_lt.mp fun hlt => h3 x hx (Finset.mem_filter.mpr ⟨Finset.mem_univ Q, ?_⟩)
    have hsum_eq : (∑ r ∈ R_ K, gSqfree (qProb β) Pset Q r * cCoef β α₀ r (x : ℝ)) =
        ∑ r ∈ R_ K, gSqfree (qProb β) Pset (fun p => extQ Q p.val) r * cCoef β α₀ r (x : ℝ) :=
      Finset.sum_congr rfl fun r _ => congrArg (· * cCoef β α₀ r (x : ℝ))
        (by unfold gSqfree; refine Finset.prod_congr rfl fun p _ => ?_; by_cases hp : p ∈ Pset <;> simp [extQ, hp])
    exact lt_of_lt_of_eq hlt (congrArg abs hsum_eq.symm)
  · intro x hx
    exact not_lt.mp fun hlt => h4 x hx (Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hlt⟩)
  · intro j hj x hx
    refine not_lt.mp fun hlt => h5 j hj x hx (Finset.mem_filter.mpr ⟨Finset.mem_univ Q, ?_⟩)
    have hsum_eq : (∑ r ∈ R_ (j + 1) \ R_ j, gSqfree (qProb β) Pset Q r * dCoef β r (x : ℝ)) =
        ∑ r ∈ R_ (j + 1) \ R_ j, gSqfree (qProb β) Pset (fun p => extQ Q p.val) r * dCoef β r (x : ℝ) :=
      Finset.sum_congr rfl fun r _ => congrArg (· * dCoef β r (x : ℝ))
        (by unfold gSqfree; refine Finset.prod_congr rfl fun p _ => ?_; by_cases hp : p ∈ Pset <;> simp [extQ, hp])
    exact lt_of_lt_of_eq hlt (congrArg (fun z => |(x : ℝ) * z|) hsum_eq.symm)
  · intro x hx
    exact le_of_not_mem_filter_lt (h6 x hx) id

private lemma exists_good_Q_fin {δ β α₀ C_f : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ) (hCf : 0 < C_f)
    (hmodel : ∀ x : ℝ, 1 ≤ x →
      |(∑ d ∈ Finset.Icc 1 ⌊x⌋₊, fModel β d) - α₀ * x| ≤ C_f * x ^ (1 / 5 - δ / 2)) :
    let k : ℕ := Nat.ceil (16 / δ)
    let E₀ : ℝ := Real.exp ((2 : ℝ) ^ (2 * k) * (4 * (1 + 2 / δ)))
    let C_Y : ℝ := C_f * (10 * E₀)
    let C_Z : ℝ := 10 * E₀
    let C_U : ℝ := 10 * E₀
    let K₁ : ℝ := 20 * (1 + 1 / (2 * δ) + 1)
    ∀ K : ℕ, ∃ Q : ℕ → Bool,
      (∀ p, Q p = true → p.Prime ∧ P0 ≤ p ∧ p ≤ 2 ^ K) ∧
      (∑ p ∈ PsetOf (2 ^ K), if Q p then (p : ℝ)⁻¹ else 0) ≤ 1 / 48 ∧
      (∑ p ∈ PsetOf (2 ^ K), if Q p then (p : ℝ) ^ (-(2 / 5 : ℝ)) else 0) ≤ K₁ ∧
      (∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ K),
        |∑ r ∈ RsqfreeOf (2 ^ K),
          gSqfree (qProb β) (PsetOf (2 ^ K)) (fun p => Q p.val) r * cCoef β α₀ r (x : ℝ)| ≤
          C_Y * (x : ℝ) ^ (1 / 5 - δ / 4)) ∧
      (∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ K),
        |(x : ℝ) * ∑ r ∈ RsqfreeOf (2 ^ (Nat.clog 2 x)),
          gSqfree (qProb β) (PsetOf (2 ^ (Nat.clog 2 x))) (fun p => Q p.val) r * dCoef β r (x : ℝ)| ≤
          C_Z * (x : ℝ) ^ (1 / 5 - δ / 4)) ∧
      (∀ j ∈ Finset.range K, ∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ j),
        |(x : ℝ) * ∑ r ∈ RsqfreeOf (2 ^ (j + 1)) \ RsqfreeOf (2 ^ j),
          gSqfree (qProb β) (PsetOf (2 ^ K)) (fun p => Q p.val) r * dCoef β r (x : ℝ)| ≤
          C_Z * ((2 : ℝ) ^ j) ^ (-(δ / 16)) * (x : ℝ) ^ (1 / 5 - δ / 2)) ∧
      (∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ K),
        |∑ p ∈ (Finset.Icc P0 x).filter Nat.Prime,
          xiBool (qProb β p) (Q p) * (p : ℝ) ^ (-(1 / 5 - δ / 4))| ≤
          C_U * (x : ℝ) ^ (δ / 16)) := by
  intro k E₀ C_Y C_Z C_U K₁ K
  have hP_sub_fn : ∀ j ≤ K, PsetOf (2 ^ j) ⊆ PsetOf (2 ^ K) := fun j hj p hp => by
    have hm := Finset.mem_filter.mp hp; have hI := Finset.mem_Icc.mp hm.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hI.1, hI.2.trans (Nat.pow_le_pow_right (by norm_num) hj)⟩, hm.2⟩
  have hR_prop_fn : ∀ j, ∀ r ∈ RsqfreeOf (2 ^ j), 2 ≤ r ∧ Squarefree r ∧ ∀ p ∈ r.primeFactors, p ∈ PsetOf (2 ^ j) :=
    fun _ _ hr => mem_RsqfreeOf_iff.mp hr
  have hR_sub_fn : ∀ j < K, ∀ r ∈ RsqfreeOf (2 ^ (j + 1)), 2 ≤ r ∧ Squarefree r ∧ ∀ p ∈ r.primeFactors, p ∈ PsetOf (2 ^ K) :=
    fun j hj _ hr =>
      let ⟨h1, h2, h3⟩ := mem_RsqfreeOf_iff.mp hr
      ⟨h1, h2, fun p hp => hP_sub_fn (j + 1) (by omega) (h3 p hp)⟩
  have hR_gt_fn : ∀ j r, r ∈ RsqfreeOf (2 ^ (j + 1)) \ RsqfreeOf (2 ^ j) → 2 ^ j < r := fun j r hr => by
    obtain ⟨hr2, hsq, hrP⟩ := mem_RsqfreeOf_iff.mp (Finset.mem_sdiff.mp hr).1
    by_contra hle; push Not at hle
    exact (Finset.mem_sdiff.mp hr).2 (mem_RsqfreeOf_iff.mpr ⟨hr2, hsq, fun p hp => by
      have hm := Finset.mem_filter.mp (hrP p hp)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm.1).1,
        (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hle⟩, hm.2⟩⟩)
  have hPx_sub_fn : ∀ x ≤ 2 ^ K, (Finset.Icc P0 x).filter Nat.Prime ⊆ PsetOf (2 ^ K) := fun x hx p hp => by
    have hm := Finset.mem_filter.mp hp; have hI := Finset.mem_Icc.mp hm.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hI.1, hI.2.trans hx⟩, hm.2⟩
  obtain ⟨Q, hQ1, hQ2, hQ3, hQ4, hQ5, hQ6, hQ7⟩ := sq_fin_abs hδ0 hδ1 hβ hCf hmodel K
    (PsetOf (2 ^ K)) (fun j => PsetOf (2 ^ j)) (fun j => RsqfreeOf (2 ^ j))
    (fun x => (Finset.Icc P0 x).filter Nat.Prime)
    (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1)
    (fun p hp => (Finset.mem_filter.mp hp).2)
    hP_sub_fn hR_prop_fn hR_sub_fn hR_gt_fn hPx_sub_fn
    (fun extQ hext => by
      have := sq_B1_le hδ0 hδ1 hβ K
      have hfeq : extQ = fun Q p => if h : p ∈ PsetOf (2 ^ K) then Q ⟨p, h⟩ else false := funext fun Q => funext (hext Q)
      subst hfeq; exact this)
    (fun extQ hext => by
      have := sq_B2_le hδ0 hδ1 hβ K
      have hfeq : extQ = fun Q p => if h : p ∈ PsetOf (2 ^ K) then Q ⟨p, h⟩ else false := funext fun Q => funext (hext Q)
      subst hfeq; exact this)
  exact ⟨Q, fun p hp =>
    let ⟨h1, h2, h3⟩ := hQ1 p hp
    ⟨h1, h2, (Finset.mem_Icc.mp (Finset.mem_filter.mp h3).1).2⟩,
    hQ2, hQ3, hQ4, hQ5, hQ6, hQ7⟩

private lemma exists_good_Q_Z_sum {δ β α₀ C_Y C_Z C_U K₁ Sδ : ℝ} {Q : ℕ → Bool}
    {Qseq : ℕ → ℕ → Bool} {φ : ℕ → ℕ} {m J n : ℕ}
    (hδ0 : 0 < δ) (hC_Z : 0 ≤ C_Z) (hm1 : 1 ≤ m) (hJ : Nat.clog 2 m ≤ J)
    (hSδ_summ : Summable fun j : ℕ => ((2 : ℝ) ^ j) ^ (-(δ / 16)))
    (hSδ_eq : Sδ = ∑' j : ℕ, ((2 : ℝ) ^ j) ^ (-(δ / 16)))
    (hφn : J ≤ φ n)
    (hagr : ∀ p ≤ 2 ^ J, Qseq (φ n) p = Q p)
    (hQprop : ∀ K : ℕ,
      (∀ p, Qseq K p = true → p.Prime ∧ P0 ≤ p ∧ p ≤ 2 ^ K) ∧
      (∑ p ∈ PsetOf (2 ^ K), if Qseq K p then (p : ℝ)⁻¹ else 0) ≤ 1 / 48 ∧
      (∑ p ∈ PsetOf (2 ^ K), if Qseq K p then (p : ℝ) ^ (-(2 / 5 : ℝ)) else 0) ≤ K₁ ∧
      (∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ K),
        |∑ r ∈ RsqfreeOf (2 ^ K),
          gSqfree (qProb β) (PsetOf (2 ^ K)) (fun p => Qseq K p.val) r * cCoef β α₀ r (x : ℝ)| ≤
          C_Y * (x : ℝ) ^ (1 / 5 - δ / 4)) ∧
      (∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ K),
        |(x : ℝ) * ∑ r ∈ RsqfreeOf (2 ^ (Nat.clog 2 x)),
          gSqfree (qProb β) (PsetOf (2 ^ (Nat.clog 2 x))) (fun p => Qseq K p.val) r * dCoef β r (x : ℝ)| ≤
          C_Z * (x : ℝ) ^ (1 / 5 - δ / 4)) ∧
      (∀ j ∈ Finset.range K, ∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ j),
        |(x : ℝ) * ∑ r ∈ RsqfreeOf (2 ^ (j + 1)) \ RsqfreeOf (2 ^ j),
          gSqfree (qProb β) (PsetOf (2 ^ K)) (fun p => Qseq K p.val) r * dCoef β r (x : ℝ)| ≤
          C_Z * ((2 : ℝ) ^ j) ^ (-(δ / 16)) * (x : ℝ) ^ (1 / 5 - δ / 2)) ∧
      (∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ K),
        |∑ p ∈ (Finset.Icc P0 x).filter Nat.Prime,
          xiBool (qProb β p) (Qseq K p) * (p : ℝ) ^ (-(1 / 5 - δ / 4))| ≤
          C_U * (x : ℝ) ^ (δ / 16))) :
    |(m : ℝ) * ∑ r ∈ RsqfreeOf (2 ^ J),
      gSqfree (qProb β) (PsetOf (2 ^ J)) (fun p => Q p.val) r * dCoef β r (m : ℝ)| ≤
      C_Z * (1 + Sδ) * (m : ℝ) ^ (1 / 5 - δ / 4) := by
  set j0 := Nat.clog 2 m
  have hmR1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm_le : m ≤ 2 ^ J :=
    (Nat.le_pow_clog (by norm_num : 1 < 2) m).trans (Nat.pow_le_pow_right (by norm_num) hJ)
  have hR_sub : ∀ {a b : ℕ}, a ≤ b → RsqfreeOf a ⊆ RsqfreeOf b := fun hab r hr => by
    obtain ⟨hr2, hsq, hrP⟩ := mem_RsqfreeOf_iff.mp hr
    refine mem_RsqfreeOf_iff.mpr ⟨hr2, hsq, fun p hp => ?_⟩
    have hm := Finset.mem_filter.mp (hrP p hp)
    have hI := Finset.mem_Icc.mp hm.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hI.1, hI.2.trans hab⟩, hm.2⟩
  have hg_agree : ∀ {B : ℕ} (hB : B ≤ 2 ^ J) {r : ℕ} (hr : r ∈ RsqfreeOf B),
      gSqfree (qProb β) (PsetOf B) (fun p => Q p.val) r =
      gSqfree (qProb β) (PsetOf (2 ^ φ n)) (fun p => Qseq (φ n) p.val) r := by
    intro B hB r hr
    unfold gSqfree
    refine Finset.prod_congr rfl fun p hp => ?_
    have hmemB : p ∈ PsetOf B := (mem_RsqfreeOf_iff.mp hr).2.2 p hp
    have hp_leB : p ≤ B := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmemB).1).2
    have hmemφ : p ∈ PsetOf (2 ^ φ n) := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hmemB).1).1,
        hp_leB.trans (hB.trans (Nat.pow_le_pow_right (by norm_num) hφn))⟩,
       (Finset.mem_filter.mp hmemB).2⟩
    simp only [dite_eq_left hmemB, dite_eq_left hmemφ, hagr p (hp_leB.trans hB)]
  have htele : ∀ K : ℕ, j0 ≤ K →
      (∑ r ∈ RsqfreeOf (2 ^ K),
        gSqfree (qProb β) (PsetOf (2 ^ K)) (fun p => Q p.val) r * dCoef β r (m : ℝ)) =
      (∑ r ∈ RsqfreeOf (2 ^ j0),
        gSqfree (qProb β) (PsetOf (2 ^ j0)) (fun p => Q p.val) r * dCoef β r (m : ℝ)) +
      ∑ j ∈ Finset.Ico j0 K,
        ∑ r ∈ RsqfreeOf (2 ^ (j + 1)) \ RsqfreeOf (2 ^ j),
          gSqfree (qProb β) (PsetOf (2 ^ (j + 1))) (fun p => Q p.val) r * dCoef β r (m : ℝ) :=
    fun K hK => htele_abs (fun k => PsetOf (2 ^ k)) (fun k => RsqfreeOf (2 ^ k)) hK
      (fun k => hR_sub (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)))
      (fun k r hr p hp => by
        have hmK := (mem_RsqfreeOf_iff.mp hr).2.2 p hp
        exact ⟨hmK, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hmK).1).1,
           (Finset.mem_Icc.mp (Finset.mem_filter.mp hmK).1).2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))⟩,
          (Finset.mem_filter.mp hmK).2⟩⟩)
  rw [htele J hJ, mul_add]
  have h0 : |(m : ℝ) * ∑ r ∈ RsqfreeOf (2 ^ j0),
        gSqfree (qProb β) (PsetOf (2 ^ j0)) (fun p => Q p.val) r * dCoef β r (m : ℝ)| ≤
      C_Z * (m : ℝ) ^ (1 / 5 - δ / 4) := by
    have heq0 : (∑ r ∈ RsqfreeOf (2 ^ j0),
          gSqfree (qProb β) (PsetOf (2 ^ j0)) (fun p => Q p.val) r * dCoef β r (m : ℝ)) =
        ∑ r ∈ RsqfreeOf (2 ^ j0),
          gSqfree (qProb β) (PsetOf (2 ^ j0)) (fun p => Qseq (φ n) p.val) r * dCoef β r (m : ℝ) := by
      refine Finset.sum_congr rfl fun r hr => congrArg (· * dCoef β r (m : ℝ)) ?_
      exact gSqfree_congr_set (mem_RsqfreeOf_iff.mp hr).2.2 (mem_RsqfreeOf_iff.mp hr).2.2
        fun p hp => (hagr p ((Finset.mem_Icc.mp (Finset.mem_filter.mp ((mem_RsqfreeOf_iff.mp hr).2.2 p hp)).1).2.trans
          (Nat.pow_le_pow_right (by norm_num) hJ))).symm
    rw [heq0]
    exact (hQprop (φ n)).2.2.2.2.1 m (Finset.mem_Icc.mpr ⟨hm1, hm_le.trans (Nat.pow_le_pow_right (by norm_num) hφn)⟩)
  have htail : |(m : ℝ) * ∑ j ∈ Finset.Ico j0 J,
        ∑ r ∈ RsqfreeOf (2 ^ (j + 1)) \ RsqfreeOf (2 ^ j),
          gSqfree (qProb β) (PsetOf (2 ^ (j + 1))) (fun p => Q p.val) r * dCoef β r (m : ℝ)| ≤
      C_Z * Sδ * (m : ℝ) ^ (1 / 5 - δ / 4) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hj_bd : ∀ j ∈ Finset.Ico j0 J,
        |(m : ℝ) * ∑ r ∈ RsqfreeOf (2 ^ (j + 1)) \ RsqfreeOf (2 ^ j),
          gSqfree (qProb β) (PsetOf (2 ^ (j + 1))) (fun p => Q p.val) r * dCoef β r (m : ℝ)| ≤
        C_Z * ((2 : ℝ) ^ j) ^ (-(δ / 16)) * (m : ℝ) ^ (1 / 5 - δ / 4) := by
      intro j hj
      have hj1J : j + 1 ≤ J := (Finset.mem_Ico.mp hj).2
      have hmj : m ≤ 2 ^ j :=
        (Nat.le_pow_clog (by norm_num : 1 < 2) m).trans (Nat.pow_le_pow_right (by norm_num) (Finset.mem_Ico.mp hj).1)
      have heqj : (∑ r ∈ RsqfreeOf (2 ^ (j + 1)) \ RsqfreeOf (2 ^ j),
            gSqfree (qProb β) (PsetOf (2 ^ (j + 1))) (fun p => Q p.val) r * dCoef β r (m : ℝ)) =
          ∑ r ∈ RsqfreeOf (2 ^ (j + 1)) \ RsqfreeOf (2 ^ j),
            gSqfree (qProb β) (PsetOf (2 ^ φ n)) (fun p => Qseq (φ n) p.val) r * dCoef β r (m : ℝ) :=
        Finset.sum_congr rfl fun r hr => by
          rw [hg_agree (Nat.pow_le_pow_right (by norm_num) hj1J) (Finset.mem_sdiff.mp hr).1]
      rw [heqj]
      have hbd := (hQprop (φ n)).2.2.2.2.2.1 j
        (Finset.mem_range.mpr (by omega : j < φ n)) m (Finset.mem_Icc.mpr ⟨hm1, hmj⟩)
      exact hbd.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hmR1 (by linarith))
        (mul_nonneg hC_Z (Real.rpow_nonneg (by positivity) _)))
    calc _ ≤ ∑ j ∈ Finset.Ico j0 J, C_Z * ((2 : ℝ) ^ j) ^ (-(δ / 16)) * (m : ℝ) ^ (1 / 5 - δ / 4) :=
          Finset.sum_le_sum hj_bd
      _ = C_Z * (∑ j ∈ Finset.Ico j0 J, ((2 : ℝ) ^ j) ^ (-(δ / 16))) * (m : ℝ) ^ (1 / 5 - δ / 4) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ C_Z * Sδ * (m : ℝ) ^ (1 / 5 - δ / 4) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hC_Z)) (by positivity)
          rw [hSδ_eq]; exact hSδ_summ.sum_le_tsum _ fun j _ => Real.rpow_nonneg (by positivity) _
  exact (abs_add_le _ _).trans (by linarith)

private lemma exists_good_Q_bd_J {δ β α₀ C_f C_Y C_Z C_U K₁ Sδ : ℝ} {Q : ℕ → Bool}
    {Qseq : ℕ → ℕ → Bool} {φ : ℕ → ℕ} {m J : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ) (hCf : 0 < C_f)
    (hC_Z : 0 ≤ C_Z)
    (hmodel : ∀ x : ℝ, 1 ≤ x →
      |(∑ d ∈ Finset.Icc 1 ⌊x⌋₊, fModel β d) - α₀ * x| ≤ C_f * x ^ (1 / 5 - δ / 2))
    (hφ_mono : StrictMono φ)
    (hagree : ∀ N : ℕ, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ p ≤ N, Qseq (φ n) p = Q p)
    (hQP : ∀ p, Q p = true → p.Prime ∧ P0 ≤ p)
    (hQprop : ∀ K : ℕ,
      (∀ p, Qseq K p = true → p.Prime ∧ P0 ≤ p ∧ p ≤ 2 ^ K) ∧
      (∑ p ∈ PsetOf (2 ^ K), if Qseq K p then (p : ℝ)⁻¹ else 0) ≤ 1 / 48 ∧
      (∑ p ∈ PsetOf (2 ^ K), if Qseq K p then (p : ℝ) ^ (-(2 / 5 : ℝ)) else 0) ≤ K₁ ∧
      (∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ K),
        |∑ r ∈ RsqfreeOf (2 ^ K),
          gSqfree (qProb β) (PsetOf (2 ^ K)) (fun p => Qseq K p.val) r * cCoef β α₀ r (x : ℝ)| ≤
          C_Y * (x : ℝ) ^ (1 / 5 - δ / 4)) ∧
      (∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ K),
        |(x : ℝ) * ∑ r ∈ RsqfreeOf (2 ^ (Nat.clog 2 x)),
          gSqfree (qProb β) (PsetOf (2 ^ (Nat.clog 2 x))) (fun p => Qseq K p.val) r * dCoef β r (x : ℝ)| ≤
          C_Z * (x : ℝ) ^ (1 / 5 - δ / 4)) ∧
      (∀ j ∈ Finset.range K, ∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ j),
        |(x : ℝ) * ∑ r ∈ RsqfreeOf (2 ^ (j + 1)) \ RsqfreeOf (2 ^ j),
          gSqfree (qProb β) (PsetOf (2 ^ K)) (fun p => Qseq K p.val) r * dCoef β r (x : ℝ)| ≤
          C_Z * ((2 : ℝ) ^ j) ^ (-(δ / 16)) * (x : ℝ) ^ (1 / 5 - δ / 2)) ∧
      (∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ K),
        |∑ p ∈ (Finset.Icc P0 x).filter Nat.Prime,
          xiBool (qProb β p) (Qseq K p) * (p : ℝ) ^ (-(1 / 5 - δ / 4))| ≤
          C_U * (x : ℝ) ^ (δ / 16)))
    (hSδ_summ : Summable fun j : ℕ => ((2 : ℝ) ^ j) ^ (-(δ / 16)))
    (hSδ_eq : Sδ = ∑' j : ℕ, ((2 : ℝ) ^ j) ^ (-(δ / 16)))
    (hm1 : 1 ≤ m) (hJ : Nat.clog 2 m ≤ J) :
    |(∑ n ∈ Finset.Icc 1 m, dOne Q n) -
      (∏ p ∈ PsetOf (2 ^ J), if Q p then 1 - (p : ℝ)⁻¹ else 1) * (m : ℝ)| ≤
    |(α₀ - ∏ p ∈ PsetOf (2 ^ J), (1 - qProb β p / (p : ℝ))) * (m : ℝ) *
      (∑ e ∈ Finset.Icc 1 m, gCoef β Q e / (e : ℝ))| +
    (C_f + C_Y + C_Z * (1 + Sδ)) * (m : ℝ) ^ (1 / 5 - δ / 4) := by
  have hq_all := qProb_bounds hδ0 hδ1 hβ
  have hmR1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  let C_Q0 : ℝ := C_f + C_Y + C_Z * (1 + Sδ)
  have hm_le : m ≤ 2 ^ J :=
    ((Nat.le_pow_clog (by norm_num : 1 < 2) m)).trans (Nat.pow_le_pow_right (by norm_num) hJ)
  have hflm : ⌊(m : ℝ)⌋₊ = m := Nat.floor_natCast m
  obtain ⟨n0, hn0⟩ := hagree (2 ^ J)
  let n := max n0 J
  have hφn : J ≤ φ n := (le_max_right n0 J).trans (hφ_mono.id_le n)
  have hagr := hn0 n (le_max_left n0 J)
  have hdecomp := dOne_sum_eq_decomp (β := β) (α₀ := α₀) hQP hmR1 (hflm.symm ▸ hm_le) (fun p _ => (hq_all p).2)
  rw [hflm] at hdecomp
  rw [hdecomp]
  have hE_f : |(∑ d ∈ Finset.Icc 1 m, fModel β d) - α₀ * (m : ℝ)| ≤ C_f * (m : ℝ) ^ (1 / 5 - δ / 4) := by
    have h := hmodel (m : ℝ) hmR1
    rw [hflm] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hmR1 (by linarith)) hCf.le)
  have hR_sub : ∀ {a b : ℕ}, a ≤ b → RsqfreeOf a ⊆ RsqfreeOf b := fun hab r hr => by
    obtain ⟨hr2, hsq, hrP⟩ := mem_RsqfreeOf_iff.mp hr
    refine mem_RsqfreeOf_iff.mpr ⟨hr2, hsq, fun p hp => ?_⟩
    have hm := Finset.mem_filter.mp (hrP p hp)
    have hI := Finset.mem_Icc.mp hm.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hI.1, hI.2.trans hab⟩, hm.2⟩
  have hg_agree : ∀ {B : ℕ} (hB : B ≤ 2 ^ J) {r : ℕ} (hr : r ∈ RsqfreeOf B),
      gSqfree (qProb β) (PsetOf B) (fun p => Q p.val) r =
      gSqfree (qProb β) (PsetOf (2 ^ φ n)) (fun p => Qseq (φ n) p.val) r := by
    intro B hB r hr
    unfold gSqfree
    refine Finset.prod_congr rfl fun p hp => ?_
    have hmemB : p ∈ PsetOf B := (mem_RsqfreeOf_iff.mp hr).2.2 p hp
    have hp_leB : p ≤ B := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmemB).1).2
    have hmemφ : p ∈ PsetOf (2 ^ φ n) := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hmemB).1).1,
        hp_leB.trans (hB.trans (Nat.pow_le_pow_right (by norm_num) hφn))⟩,
       (Finset.mem_filter.mp hmemB).2⟩
    simp only [dite_eq_left hmemB, dite_eq_left hmemφ, hagr p (hp_leB.trans hB)]
  have hY : |∑ r ∈ RsqfreeOf (2 ^ J),
        gSqfree (qProb β) (PsetOf (2 ^ J)) (fun p => Q p.val) r * cCoef β α₀ r (m : ℝ)| ≤
      C_Y * (m : ℝ) ^ (1 / 5 - δ / 4) := by
    have hsub : RsqfreeOf (2 ^ J) ⊆ RsqfreeOf (2 ^ φ n) :=
      hR_sub (Nat.pow_le_pow_right (by norm_num) hφn)
    have heq_sum : (∑ r ∈ RsqfreeOf (2 ^ J),
          gSqfree (qProb β) (PsetOf (2 ^ J)) (fun p => Q p.val) r * cCoef β α₀ r (m : ℝ)) =
        ∑ r ∈ RsqfreeOf (2 ^ φ n),
          gSqfree (qProb β) (PsetOf (2 ^ φ n)) (fun p => Qseq (φ n) p.val) r * cCoef β α₀ r (m : ℝ) := by
      calc _ = ∑ r ∈ RsqfreeOf (2 ^ J),
            gSqfree (qProb β) (PsetOf (2 ^ φ n)) (fun p => Qseq (φ n) p.val) r * cCoef β α₀ r (m : ℝ) :=
            Finset.sum_congr rfl fun r hr => by rw [hg_agree le_rfl hr]
        _ = _ := by
            refine Finset.sum_subset hsub fun r hr hnr => ?_
            obtain ⟨hr2, hsq, hrP⟩ := mem_RsqfreeOf_iff.mp hr
            have hr_gt : 2 ^ J < r := by
              by_contra hle; push Not at hle
              refine hnr (mem_RsqfreeOf_iff.mpr ⟨hr2, hsq, fun p hp => ?_⟩)
              have hm' := Finset.mem_filter.mp (hrP p hp)
              have hpl : p ≤ r := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm'.1).1, hpl.trans hle⟩, hm'.2⟩
            have hfl0 : ⌊(m : ℝ) / (r : ℝ)⌋₊ = 0 := by
              refine Nat.floor_eq_zero.mpr ((div_lt_one (by exact_mod_cast (by omega : 0 < r))).mpr ?_)
              exact_mod_cast lt_of_le_of_lt hm_le hr_gt
            simp [cCoef, hfl0]
    rw [heq_sum]
    exact (hQprop (φ n)).2.2.2.1 m (Finset.mem_Icc.mpr ⟨hm1, hm_le.trans (Nat.pow_le_pow_right (by norm_num) hφn)⟩)
  have hαM_bd : 0 ≤ (∏ p ∈ PsetOf (2 ^ J), (1 - qProb β p / (p : ℝ))) ∧
      (∏ p ∈ PsetOf (2 ^ J), (1 - qProb β p / (p : ℝ))) ≤ 1 := by
    refine ⟨Finset.prod_nonneg fun p hp => ?_, finset_prod_le_one_aux _ _ (fun p hp => ?_) (fun p hp => ?_)⟩
    · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
      linarith [(div_le_self (hq_all p).1 hp1).trans (hq_all p).2]
    · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
      linarith [(div_le_self (hq_all p).1 hp1).trans (hq_all p).2]
    · linarith [div_nonneg (hq_all p).1 (Nat.cast_nonneg p)]
  have hZ_sum := exists_good_Q_Z_sum hδ0 hC_Z hm1 hJ hSδ_summ hSδ_eq hφn hagr hQprop
  have hZ : |(∏ p ∈ PsetOf (2 ^ J), (1 - qProb β p / (p : ℝ))) *
        ((m : ℝ) * ∑ r ∈ RsqfreeOf (2 ^ J),
          gSqfree (qProb β) (PsetOf (2 ^ J)) (fun p => Q p.val) r * dCoef β r (m : ℝ))| ≤
      C_Z * (1 + Sδ) * (m : ℝ) ^ (1 / 5 - δ / 4) := by
    rw [abs_mul, abs_of_nonneg hαM_bd.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hαM_bd.2).trans hZ_sum
  calc |(α₀ - ∏ p ∈ PsetOf (2 ^ J), (1 - qProb β p / (p : ℝ))) * (m : ℝ) *
          (∑ e ∈ Finset.Icc 1 m, gCoef β Q e / (e : ℝ)) +
          (∏ p ∈ PsetOf (2 ^ J), (1 - qProb β p / (p : ℝ))) *
            ((m : ℝ) * ∑ r ∈ RsqfreeOf (2 ^ J),
              gSqfree (qProb β) (PsetOf (2 ^ J)) (fun p => Q p.val) r * dCoef β r (m : ℝ)) +
          ((∑ d ∈ Finset.Icc 1 m, fModel β d) - α₀ * (m : ℝ)) +
          ∑ r ∈ RsqfreeOf (2 ^ J),
            gSqfree (qProb β) (PsetOf (2 ^ J)) (fun p => Q p.val) r * cCoef β α₀ r (m : ℝ)|
      ≤ |(α₀ - ∏ p ∈ PsetOf (2 ^ J), (1 - qProb β p / (p : ℝ))) * (m : ℝ) *
          (∑ e ∈ Finset.Icc 1 m, gCoef β Q e / (e : ℝ))| +
        |(∏ p ∈ PsetOf (2 ^ J), (1 - qProb β p / (p : ℝ))) *
            ((m : ℝ) * ∑ r ∈ RsqfreeOf (2 ^ J),
              gSqfree (qProb β) (PsetOf (2 ^ J)) (fun p => Q p.val) r * dCoef β r (m : ℝ))| +
        |(∑ d ∈ Finset.Icc 1 m, fModel β d) - α₀ * (m : ℝ)| +
        |∑ r ∈ RsqfreeOf (2 ^ J),
            gSqfree (qProb β) (PsetOf (2 ^ J)) (fun p => Q p.val) r * cCoef β α₀ r (m : ℝ)| := by
          exact abs_sum_four_le _ _ _ _
    _ ≤ _ := by linarith only [hZ, hE_f, hY]

private lemma tprod_one_sub_abs_le_one {Q : ℕ → Bool} (P_ : ℕ → Finset ℕ)
    (hP_prime : ∀ J, ∀ p ∈ P_ J, p.Prime)
    (hprod_Q_tend : Tendsto (fun J : ℕ => ∏ p ∈ P_ J, if Q p then 1 - (p : ℝ)⁻¹ else 1)
      atTop (𝓝 (∏' p : ℕ, if Q p then 1 - (p : ℝ)⁻¹ else 1))) :
    |∏' p : ℕ, if Q p then 1 - (p : ℝ)⁻¹ else 1| ≤ 1 := by
  have h0 : ∀ J : ℕ, 0 ≤ ∏ p ∈ P_ J, if Q p then 1 - (p : ℝ)⁻¹ else 1 := fun J =>
    Finset.prod_nonneg fun p hp => by
      split_ifs
      · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP_prime J p hp).two_le
        linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ p)]
      · norm_num
  have h1 : ∀ J : ℕ, (∏ p ∈ P_ J, if Q p then 1 - (p : ℝ)⁻¹ else 1) ≤ 1 := fun J =>
    finset_prod_le_one_aux _ _ (fun p hp => by
      split_ifs
      · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP_prime J p hp).two_le
        linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ p)]
      · norm_num) (fun p _ => by split_ifs <;> linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p)])
  rw [abs_le]
  exact ⟨by linarith [ge_of_tendsto hprod_Q_tend (Eventually.of_forall h0)],
    le_of_tendsto hprod_Q_tend (Eventually.of_forall h1)⟩

private lemma tendsto_prod_P_pow (P_ : ℕ → Finset ℕ) (g : ℕ → ℝ) (a : ℝ)
    (h : Tendsto (fun M : ℕ => ∏ p ∈ P_ M, g p) atTop (𝓝 a)) :
    Tendsto (fun J : ℕ => ∏ p ∈ P_ (2 ^ J), g p) atTop (𝓝 a) :=
  h.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2))

private lemma tendsto_prod_PsetOf_pow {δ β : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ) :
    Tendsto (fun J : ℕ => ∏ p ∈ PsetOf (2 ^ J), (1 - qProb β p / (p : ℝ))) atTop (𝓝 (alphaModel β)) :=
  tendsto_prod_P_pow PsetOf (fun p => 1 - qProb β p / (p : ℝ)) (alphaModel β)
    (prod_PsetOf_tendsto_alphaModel hδ0 hδ1 hβ)

private lemma exists_good_Q_count {δ β α₀ C_f C_Y C_Z C_U K₁ Sδ : ℝ} {Q : ℕ → Bool}
    {Qseq : ℕ → ℕ → Bool} {φ : ℕ → ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ) (hCf : 0 < C_f)
    (hα₀ : α₀ = alphaModel β)
    (hC_Y : 0 ≤ C_Y) (hC_Z : 0 ≤ C_Z)
    (hmodel : ∀ x : ℝ, 1 ≤ x →
      |(∑ d ∈ Finset.Icc 1 ⌊x⌋₊, fModel β d) - α₀ * x| ≤ C_f * x ^ (1 / 5 - δ / 2))
    (hφ_mono : StrictMono φ)
    (hagree : ∀ N : ℕ, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ p ≤ N, Qseq (φ n) p = Q p)
    (hQP : ∀ p, Q p = true → p.Prime ∧ P0 ≤ p)
    (hQprop : ∀ K : ℕ,
      (∀ p, Qseq K p = true → p.Prime ∧ P0 ≤ p ∧ p ≤ 2 ^ K) ∧
      (∑ p ∈ PsetOf (2 ^ K), if Qseq K p then (p : ℝ)⁻¹ else 0) ≤ 1 / 48 ∧
      (∑ p ∈ PsetOf (2 ^ K), if Qseq K p then (p : ℝ) ^ (-(2 / 5 : ℝ)) else 0) ≤ K₁ ∧
      (∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ K),
        |∑ r ∈ RsqfreeOf (2 ^ K),
          gSqfree (qProb β) (PsetOf (2 ^ K)) (fun p => Qseq K p.val) r * cCoef β α₀ r (x : ℝ)| ≤
          C_Y * (x : ℝ) ^ (1 / 5 - δ / 4)) ∧
      (∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ K),
        |(x : ℝ) * ∑ r ∈ RsqfreeOf (2 ^ (Nat.clog 2 x)),
          gSqfree (qProb β) (PsetOf (2 ^ (Nat.clog 2 x))) (fun p => Qseq K p.val) r * dCoef β r (x : ℝ)| ≤
          C_Z * (x : ℝ) ^ (1 / 5 - δ / 4)) ∧
      (∀ j ∈ Finset.range K, ∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ j),
        |(x : ℝ) * ∑ r ∈ RsqfreeOf (2 ^ (j + 1)) \ RsqfreeOf (2 ^ j),
          gSqfree (qProb β) (PsetOf (2 ^ K)) (fun p => Qseq K p.val) r * dCoef β r (x : ℝ)| ≤
          C_Z * ((2 : ℝ) ^ j) ^ (-(δ / 16)) * (x : ℝ) ^ (1 / 5 - δ / 2)) ∧
      (∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ K),
        |∑ p ∈ (Finset.Icc P0 x).filter Nat.Prime,
          xiBool (qProb β p) (Qseq K p) * (p : ℝ) ^ (-(1 / 5 - δ / 4))| ≤
          C_U * (x : ℝ) ^ (δ / 16)))
    (hSδ_summ : Summable fun j : ℕ => ((2 : ℝ) ^ j) ^ (-(δ / 16)))
    (hSδ_eq : Sδ = ∑' j : ℕ, ((2 : ℝ) ^ j) ^ (-(δ / 16)))
    (hprod_Q_tend : Tendsto (fun J : ℕ => ∏ p ∈ PsetOf (2 ^ J), if Q p then 1 - (p : ℝ)⁻¹ else 1)
      atTop (𝓝 (∏' p : ℕ, if Q p then 1 - (p : ℝ)⁻¹ else 1))) :
    ∀ x : ℝ, 1 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, dOne Q n) -
        (∏' p : ℕ, if Q p then 1 - (p : ℝ)⁻¹ else 1) * x| ≤
        (C_f + C_Y + C_Z * (1 + Sδ) + 1) * x ^ (1 / 5 - δ / 4) := by
  have hq_all := qProb_bounds hδ0 hδ1 hβ
  have hSδ_nn : 0 ≤ Sδ := hSδ_eq ▸ tsum_nonneg fun _ => Real.rpow_nonneg (by positivity) _
  let C_Q : ℝ := C_f + C_Y + C_Z * (1 + Sδ) + 1
  intro x hx
  have hx0 : (0 : ℝ) < x := by linarith
  set m := ⌊x⌋₊
  have hm1 : 1 ≤ m := Nat.floor_pos.mpr hx
  have hmR1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmR0 : (0 : ℝ) < (m : ℝ) := by linarith
  set j0 := Nat.clog 2 m
  let C_Q0 : ℝ := C_f + C_Y + C_Z * (1 + Sδ)
  have hbd_J : ∀ J : ℕ, j0 ≤ J →
      |(∑ n ∈ Finset.Icc 1 m, dOne Q n) -
        (∏ p ∈ PsetOf (2 ^ J), if Q p then 1 - (p : ℝ)⁻¹ else 1) * (m : ℝ)| ≤
      |(α₀ - ∏ p ∈ PsetOf (2 ^ J), (1 - qProb β p / (p : ℝ))) * (m : ℝ) *
        (∑ e ∈ Finset.Icc 1 m, gCoef β Q e / (e : ℝ))| +
      C_Q0 * (m : ℝ) ^ (1 / 5 - δ / 4) :=
    fun J hJ => exists_good_Q_bd_J hδ0 hδ1 hβ hCf hC_Z hmodel hφ_mono hagree hQP hQprop hSδ_summ hSδ_eq hm1 hJ
  have hα_tend : Tendsto (fun J : ℕ =>
      |(α₀ - ∏ p ∈ PsetOf (2 ^ J), (1 - qProb β p / (p : ℝ))) * (m : ℝ) *
        (∑ e ∈ Finset.Icc 1 m, gCoef β Q e / (e : ℝ))| + C_Q0 * (m : ℝ) ^ (1 / 5 - δ / 4))
      atTop (𝓝 (C_Q0 * (m : ℝ) ^ (1 / 5 - δ / 4))) := by
    have ht1 : Tendsto (fun J : ℕ => ∏ p ∈ PsetOf (2 ^ J), (1 - qProb β p / (p : ℝ))) atTop (𝓝 α₀) := by
      rw [hα₀]; exact tendsto_prod_PsetOf_pow hδ0 hδ1 hβ
    refine (tendsto_abs_mul_sub_add α₀ (C_Q0 * (m : ℝ) ^ (1 / 5 - δ / 4)) (m : ℝ)
      |∑ e ∈ Finset.Icc 1 m, gCoef β Q e / (e : ℝ)| _ ht1).congr fun J => ?_
    rw [abs_mul, abs_mul, abs_of_pos hmR0]
  have hlhs_tend : Tendsto (fun J : ℕ =>
      |(∑ n ∈ Finset.Icc 1 m, dOne Q n) -
        (∏ p ∈ PsetOf (2 ^ J), if Q p then 1 - (p : ℝ)⁻¹ else 1) * (m : ℝ)|)
      atTop (𝓝 |(∑ n ∈ Finset.Icc 1 m, dOne Q n) -
        (∏' p : ℕ, if Q p then 1 - (p : ℝ)⁻¹ else 1) * (m : ℝ)|) :=
    (tendsto_const_nhds.sub (hprod_Q_tend.mul_const (m : ℝ))).abs
  have hm_bd := le_of_tendsto_of_tendsto hlhs_tend hα_tend (eventually_atTop.mpr ⟨j0, hbd_J⟩)
  have hα_le1 : |∏' p : ℕ, if Q p then 1 - (p : ℝ)⁻¹ else 1| ≤ 1 :=
    tprod_one_sub_abs_le_one (fun J => PsetOf (2 ^ J))
      (fun _ _ hp => (Finset.mem_filter.mp hp).2) hprod_Q_tend
  have hxm : |x - (m : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hx0.le))]
    linarith [Nat.lt_floor_add_one x]
  have hm_pow : (m : ℝ) ^ (1 / 5 - δ / 4) ≤ x ^ (1 / 5 - δ / 4) :=
    Real.rpow_le_rpow hmR0.le (Nat.floor_le hx0.le) (by linarith)
  have h1_pow : 1 ≤ x ^ (1 / 5 - δ / 4) := Real.one_le_rpow hx (by linarith)
  calc |(∑ n ∈ Finset.Icc 1 m, dOne Q n) - (∏' p : ℕ, if Q p then 1 - (p : ℝ)⁻¹ else 1) * x|
      = |((∑ n ∈ Finset.Icc 1 m, dOne Q n) - (∏' p : ℕ, if Q p then 1 - (p : ℝ)⁻¹ else 1) * (m : ℝ)) -
          (∏' p : ℕ, if Q p then 1 - (p : ℝ)⁻¹ else 1) * (x - (m : ℝ))| := by ring_nf
    _ ≤ |(∑ n ∈ Finset.Icc 1 m, dOne Q n) - (∏' p : ℕ, if Q p then 1 - (p : ℝ)⁻¹ else 1) * (m : ℝ)| +
          |∏' p : ℕ, if Q p then 1 - (p : ℝ)⁻¹ else 1| * |x - (m : ℝ)| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ C_Q0 * (m : ℝ) ^ (1 / 5 - δ / 4) + 1 * 1 := by
        exact add_le_add hm_bd (mul_le_mul hα_le1 hxm (abs_nonneg _) zero_le_one)
    _ ≤ C_Q0 * x ^ (1 / 5 - δ / 4) + x ^ (1 / 5 - δ / 4) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hm_pow (by dsimp only [C_Q0]; positivity)) (by linarith)
    _ = C_Q * x ^ (1 / 5 - δ / 4) := by dsimp only [C_Q, C_Q0]; ring

theorem exists_good_Q {δ β α₀ C_f : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ) (hCf : 0 < C_f)
    (hα₀ : α₀ = alphaModel β)
    (hmodel : ∀ x : ℝ, 1 ≤ x →
      |(∑ d ∈ Finset.Icc 1 ⌊x⌋₊, fModel β d) - α₀ * x| ≤ C_f * x ^ (1 / 5 - δ / 2)) :
    ∃ (Q : ℕ → Bool) (C_Q C_U : ℝ), 0 < C_Q ∧ 0 < C_U ∧
      (∀ p, Q p = true → p.Prime ∧ P0 ≤ p) ∧
      Summable (fun p : ℕ => if Q p then (p : ℝ)⁻¹ else 0) ∧
      (∑' p : ℕ, if Q p then (p : ℝ)⁻¹ else 0) ≤ 1 / 48 ∧
      Summable (fun p : ℕ => if Q p then (p : ℝ) ^ (-(2 / 5 : ℝ)) else 0) ∧
      (∀ x : ℝ, 1 ≤ x →
        |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, dOne Q n) -
          (∏' p : ℕ, if Q p then 1 - (p : ℝ)⁻¹ else 1) * x| ≤ C_Q * x ^ (1 / 5 - δ / 4)) ∧
      (∀ x : ℝ, 1 ≤ x →
        |∑ p ∈ (Finset.Icc P0 ⌊x⌋₊).filter Nat.Prime,
          xiBool (qProb β p) (Q p) * (p : ℝ) ^ (-(1 / 5 - δ / 4))| ≤ C_U * x ^ (δ / 16)) := by
  let k : ℕ := Nat.ceil (16 / δ)
  let S_var : ℝ := 4 * (1 + 2 / δ)
  let E₀ : ℝ := Real.exp ((2 : ℝ) ^ (2 * k) * S_var)
  let C_Y : ℝ := C_f * (10 * E₀)
  let C_Z : ℝ := 10 * E₀
  let C_U : ℝ := 10 * E₀
  let K₁ : ℝ := 20 * (1 + 1 / (2 * δ) + 1)
  have hq_all := qProb_bounds hδ0 hδ1 hβ
  have hq01 : ∀ Pset : Finset ℕ, ∀ p ∈ Pset, 0 ≤ qProb β p ∧ qProb β p ≤ 1 :=
    fun _ p _ => ⟨(hq_all p).1, (hq_all p).2.trans (by norm_num)⟩
  have hfin := exists_good_Q_fin hδ0 hδ1 hβ hCf hmodel
  choose Qseq hQprop using hfin
  obtain ⟨Q, _, φ, hφ_mono, hφ_tend⟩ := isCompact_univ.tendsto_subseq (fun K => Set.mem_univ (Qseq K))
  have hagree : ∀ N : ℕ, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ p ≤ N, Qseq (φ n) p = Q p := by
    intro N
    have hpt : ∀ p : ℕ, ∃ n0 : ℕ, ∀ n ≥ n0, Qseq (φ n) p = Q p := fun p => by
      have ht := (tendsto_pi_nhds.mp hφ_tend) p
      rw [nhds_discrete] at ht
      simpa [eventually_atTop] using ht
    choose n0 hn0 using hpt
    refine ⟨(Finset.range (N + 1)).sup n0, fun n hn p hp => hn0 p n ?_⟩
    exact (Finset.le_sup (Finset.mem_range.mpr (by omega : p < N + 1))).trans hn
  have hQP : ∀ p, Q p = true → p.Prime ∧ P0 ≤ p := by
    intro p hp
    obtain ⟨n0, hn0⟩ := hagree p
    have heq := hn0 n0 le_rfl p le_rfl
    have h := (hQprop (φ n0)).1 p (heq.trans hp)
    exact ⟨h.1, h.2.1⟩
  have hsumm_inv : Summable (fun p : ℕ => if Q p then (p : ℝ)⁻¹ else 0) := by
    refine summable_of_sum_le (c := 1 / 48) (fun _ => by split_ifs <;> positivity) fun F => ?_
    let N := F.sup id
    obtain ⟨n0, hn0⟩ := hagree N
    let n := max n0 N
    have hφn : N ≤ φ n := (le_max_right n0 N).trans (hφ_mono.id_le n)
    have hsub : (∑ p ∈ F, if Q p then (p : ℝ)⁻¹ else 0) ≤
        ∑ p ∈ PsetOf (2 ^ (φ n)), if Qseq (φ n) p then (p : ℝ)⁻¹ else 0 := by
      have hfilt : (∑ p ∈ F, if Q p then (p : ℝ)⁻¹ else 0) =
          ∑ p ∈ F.filter (fun p => Q p = true), (p : ℝ)⁻¹ := by
        rw [Finset.sum_filter]
      rw [hfilt, ← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro p hp
      have hmemF := (Finset.mem_filter.mp hp).1
      have hQp := (Finset.mem_filter.mp hp).2
      have hple : p ≤ N := Finset.le_sup (f := id) hmemF
      have hpr := hQP p hQp
      have hpow : N ≤ 2 ^ φ n := hφn.trans (Nat.lt_two_pow_self.le)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpr.2, hple.trans hpow⟩, hpr.1⟩,
        (hn0 n (le_max_left n0 N) p hple).trans hQp⟩
    exact hsub.trans (hQprop (φ n)).2.1
  have htsum_inv : (∑' p : ℕ, if Q p then (p : ℝ)⁻¹ else 0) ≤ 1 / 48 := by
    refine hsumm_inv.tsum_le_of_sum_range_le fun N => ?_
    obtain ⟨n0, hn0⟩ := hagree N
    let n := max n0 N
    have hφn : N ≤ 2 ^ (φ n) := ((le_max_right n0 N).trans (hφ_mono.id_le n)).trans Nat.lt_two_pow_self.le
    calc (∑ p ∈ Finset.range N, if Q p then (p : ℝ)⁻¹ else 0)
        = ∑ p ∈ (Finset.range N).filter (fun p => Q p = true), (p : ℝ)⁻¹ := by rw [Finset.sum_filter]
      _ ≤ ∑ p ∈ (PsetOf (2 ^ φ n)).filter (fun p => Qseq (φ n) p = true), (p : ℝ)⁻¹ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro p hp
          have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
          have hQp := (Finset.mem_filter.mp hp).2
          have hpr := hQP p hQp
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hpr.2, by omega⟩, hpr.1⟩,
            (hn0 n (le_max_left n0 N) p hlt.le).trans hQp⟩
      _ = ∑ p ∈ PsetOf (2 ^ φ n), if Qseq (φ n) p then (p : ℝ)⁻¹ else 0 := sum_filter_bool_eq _ _ _
      _ ≤ 1 / 48 := (hQprop (φ n)).2.1
  have hsumm_25 : Summable (fun p : ℕ => if Q p then (p : ℝ) ^ (-(2 / 5 : ℝ)) else 0) := by
    refine summable_of_sum_le (c := K₁) (fun _ => by split_ifs <;> positivity) fun F => ?_
    let N := F.sup id
    obtain ⟨n0, hn0⟩ := hagree N
    let n := max n0 N
    have hφn : N ≤ 2 ^ (φ n) := ((le_max_right n0 N).trans (hφ_mono.id_le n)).trans Nat.lt_two_pow_self.le
    calc (∑ p ∈ F, if Q p then (p : ℝ) ^ (-(2 / 5 : ℝ)) else 0)
        = ∑ p ∈ F.filter (fun p => Q p = true), (p : ℝ) ^ (-(2 / 5 : ℝ)) := by rw [Finset.sum_filter]
      _ ≤ ∑ p ∈ (PsetOf (2 ^ φ n)).filter (fun p => Qseq (φ n) p = true), (p : ℝ) ^ (-(2 / 5 : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro p hp
          have hple : p ≤ N := Finset.le_sup (f := id) (Finset.mem_filter.mp hp).1
          have hQp := (Finset.mem_filter.mp hp).2
          have hpr := hQP p hQp
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hpr.2, hple.trans hφn⟩, hpr.1⟩,
            (hn0 n (le_max_left n0 N) p hple).trans hQp⟩
      _ = ∑ p ∈ PsetOf (2 ^ φ n), if Qseq (φ n) p then (p : ℝ) ^ (-(2 / 5 : ℝ)) else 0 := sum_filter_bool_eq _ _ _
      _ ≤ K₁ := (hQprop (φ n)).2.2.1
  have hSδ_summ : Summable (fun j : ℕ => ((2 : ℝ) ^ j) ^ (-(δ / 16))) := by
    refine (summable_geometric_of_lt_one (by positivity : 0 ≤ (2 : ℝ) ^ (-(δ / 16)))
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).congr fun j => ?_
    rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_natCast ((2 : ℝ) ^ (-(δ / 16))) j,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
  let Sδ : ℝ := ∑' j : ℕ, ((2 : ℝ) ^ j) ^ (-(δ / 16))
  let C_Q : ℝ := C_f + C_Y + C_Z * (1 + Sδ) + 1
  have hprod_Q_tend : Tendsto (fun J : ℕ => ∏ p ∈ PsetOf (2 ^ J), if Q p then 1 - (p : ℝ)⁻¹ else 1)
      atTop (𝓝 (∏' p : ℕ, if Q p then 1 - (p : ℝ)⁻¹ else 1)) := by
    let f : ℕ → ℝ := fun p => if Q p then (p : ℝ)⁻¹ else 0
    have hf0 : ∀ p, 0 ≤ f p := fun p => by dsimp only [f]; split_ifs <;> positivity
    have hf1 : ∀ p, f p ≤ 1 / 2 := fun p => by
      dsimp only [f]; split_ifs with hp
      · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hQP p hp).1.two_le
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      · norm_num
    have hm := multipliable_one_sub_of_summable hf0 hf1 hsumm_inv
    have hheq : (fun p : ℕ => 1 - f p) = fun p => if Q p then 1 - (p : ℝ)⁻¹ else 1 := by
      ext p; dsimp only [f]; split_ifs <;> ring
    rw [← hheq]
    have ht := hm.hasProd.tendsto_prod_nat.comp
      ((tendsto_add_atTop_nat 1).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2)))
    refine ht.congr fun J => ?_
    dsimp only [Function.comp_apply]
    calc (∏ p ∈ Finset.range (2 ^ J + 1), (1 - f p))
        = ∏ p ∈ Finset.range (2 ^ J + 1), if Q p then 1 - (p : ℝ)⁻¹ else 1 :=
            Finset.prod_congr rfl fun p _ => congrFun hheq p
      _ = ∏ p ∈ PsetOf (2 ^ J), if Q p then 1 - (p : ℝ)⁻¹ else 1 :=
            prod_PsetOf_eq_range hQP J
      _ = ∏ p ∈ PsetOf (2 ^ J), (1 - f p) :=
            Finset.prod_congr rfl fun p _ => (congrFun hheq p).symm
  have hQ_count : ∀ x : ℝ, 1 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, dOne Q n) -
        (∏' p : ℕ, if Q p then 1 - (p : ℝ)⁻¹ else 1) * x| ≤ C_Q * x ^ (1 / 5 - δ / 4) :=
    exists_good_Q_count hδ0 hδ1 hβ hCf hα₀ (by dsimp only [C_Y]; positivity) (by dsimp only [C_Z]; positivity)
      hmodel hφ_mono hagree hQP hQprop hSδ_summ rfl hprod_Q_tend
  have hU_bd : ∀ x : ℝ, 1 ≤ x →
      |∑ p ∈ (Finset.Icc P0 ⌊x⌋₊).filter Nat.Prime,
        xiBool (qProb β p) (Q p) * (p : ℝ) ^ (-(1 / 5 - δ / 4))| ≤ C_U * x ^ (δ / 16) := by
    intro x hx
    set m := ⌊x⌋₊
    have hm1 : 1 ≤ m := Nat.floor_pos.mpr hx
    obtain ⟨n0, hn0⟩ := hagree m
    let n := max n0 m
    have hm_le : m ≤ 2 ^ φ n := ((le_max_right n0 m).trans (hφ_mono.id_le n)).trans Nat.lt_two_pow_self.le
    have heq : (∑ p ∈ (Finset.Icc P0 m).filter Nat.Prime,
          xiBool (qProb β p) (Q p) * (p : ℝ) ^ (-(1 / 5 - δ / 4))) =
        ∑ p ∈ (Finset.Icc P0 m).filter Nat.Prime,
          xiBool (qProb β p) (Qseq (φ n) p) * (p : ℝ) ^ (-(1 / 5 - δ / 4)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hn0 n (le_max_left n0 m) p (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2]
    rw [heq]
    calc _ ≤ C_U * (m : ℝ) ^ (δ / 16) := (hQprop (φ n)).2.2.2.2.2.2 m (Finset.mem_Icc.mpr ⟨hm1, hm_le⟩)
      _ ≤ C_U * x ^ (δ / 16) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.floor_le (by linarith)) (by linarith))
          (by dsimp only [C_U]; positivity)
  exact ⟨Q, C_Q, C_U, by dsimp only [C_Q, C_Y, C_Z]; positivity, by dsimp only [C_U]; positivity,
    hQP, hsumm_inv, htsum_inv, hsumm_25, hQ_count, hU_bd⟩

end Bh02Proof
