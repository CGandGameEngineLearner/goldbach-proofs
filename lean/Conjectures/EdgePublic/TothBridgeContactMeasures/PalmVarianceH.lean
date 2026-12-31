import Conjectures.EdgePublic.TothBridgeContactMeasures.ContactWeightsC

/-!
# 1-Point Palm Identity, Exponential-Growth Disjoint Independence, and Empirical Bell Variance

Establishes the Poisson-sequence concentration tools needed for the dynamic contact measure `W_H_push`:
1. Exact Poisson count moments (`seqAvg_count_mean`, `seqAvg_count_rel_var_le`, `seqAvg_edge_count_sq`).
2. `seqAvg_of_subseqIn_of_pow` and `seqAvg_disjoint_indep_of_pow` for observables growing at most
   exponentially in subsequence length (`|ψ L| ≤ B * C ^ L.length`).
3. Exact 1-point Palm identity `seqAvg_palm_one` for `runL j * postRunL j` on `seqAvg d l β`.
4. List-splitting ball-localization identity and generic `L²` concentration `seqAvg_empH_sq_le`
   for empirical bell averages `empH d l β P`, specialized to `isEffEdge` and `isMixLoc`.
-/

namespace Conjectures.EdgePublic.TothBridgeContactMeasures.PalmVarianceH

open Finset BigOperators
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel PoissonInsertion NearestArcPrep NearestArcTail BoxReconnectQ25
open LocalRateAndBoxQ3 CutSegmentQ26 BallDecouplingQ31 WindowGoodEventQ31 WindowParamsQ31
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw
open Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgSplit
open Conjectures.EdgePublic.TothBridgeContactMeasures.LocalRates
open Conjectures.EdgePublic.TothBridgeContactMeasures.ContactWeightsC
open scoped Classical

noncomputable section

private lemma sq_sub_three_le (a b c d : ℝ) :
    (a - d) ^ 2 ≤ 3 * (a - b) ^ 2 + 3 * (b - c) ^ 2 + 3 * (c - d) ^ 2 := by
  nlinarith [sq_nonneg (a - b - (b - c)), sq_nonneg (a - b - (c - d)), sq_nonneg (b - c - (c - d))]

private lemma nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    push_cast; rw [pow_succ]; linarith

private lemma nat_sq_le_four_pow (n : ℕ) : (n : ℝ) ^ 2 ≤ (4 : ℝ) ^ n := by
  have h1 := nat_le_two_pow n
  have h2 : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-! ### Section 1: Exact Poisson Count Moments -/

private lemma tsum_pow_div_fact (x : ℝ) : ∑' n : ℕ, x ^ n / (n.factorial : ℝ) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma tsum_mul_pow_div_fact (x : ℝ) :
    ∑' n : ℕ, (n : ℝ) * (x ^ n / (n.factorial : ℝ)) = x * Real.exp x := by
  have hs : Summable (fun n : ℕ => (n : ℝ) * (x ^ n / (n.factorial : ℝ))) := by
    have hdom : Summable (fun n : ℕ => (2 * |x|) ^ n / (n.factorial : ℝ)) :=
      Real.summable_pow_div_factorial (2 * |x|)
    refine Summable.of_norm_bounded hdom fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, Nat.abs_cast, mul_pow]
    have hle := nat_le_two_pow n
    calc (n : ℝ) * (|x| ^ n / (n.factorial : ℝ))
        ≤ (2 : ℝ) ^ n * (|x| ^ n / (n.factorial : ℝ)) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (2 : ℝ) ^ n * |x| ^ n / (n.factorial : ℝ) := by ring
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  have hterm : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) * (x ^ (m + 1) / ((m + 1).factorial : ℝ)) =
      x * (x ^ m / (m.factorial : ℝ)) := fun m => by
    rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm1, hfm]
  simp_rw [hterm, tsum_mul_left, tsum_pow_div_fact]

private lemma tsum_sq_mul_pow_div_fact (x : ℝ) :
    ∑' n : ℕ, (n : ℝ) ^ 2 * (x ^ n / (n.factorial : ℝ)) = (x + x ^ 2) * Real.exp x := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ 2 * (x ^ n / (n.factorial : ℝ))) := by
    have hdom : Summable (fun n : ℕ => (4 * |x|) ^ n / (n.factorial : ℝ)) :=
      Real.summable_pow_div_factorial (4 * |x|)
    refine Summable.of_norm_bounded hdom fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_div, abs_pow, Nat.abs_cast, Nat.abs_cast, mul_pow]
    have hle := nat_sq_le_four_pow n
    calc (n : ℝ) ^ 2 * (|x| ^ n / (n.factorial : ℝ))
        ≤ (4 : ℝ) ^ n * (|x| ^ n / (n.factorial : ℝ)) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (4 : ℝ) ^ n * |x| ^ n / (n.factorial : ℝ) := by ring
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add]
  have hterm : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 * (x ^ (m + 1) / ((m + 1).factorial : ℝ)) =
      x * ((m : ℝ) * (x ^ m / (m.factorial : ℝ)) + x ^ m / (m.factorial : ℝ)) := fun m => by
    rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    push_cast; field_simp [hm1, hfm]; ring
  have hs1 : Summable (fun m : ℕ => (m : ℝ) * (x ^ m / (m.factorial : ℝ))) := by
    have hdom : Summable (fun m : ℕ => (2 * |x|) ^ m / (m.factorial : ℝ)) :=
      Real.summable_pow_div_factorial (2 * |x|)
    refine Summable.of_norm_bounded hdom fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, Nat.abs_cast, mul_pow]
    calc (m : ℝ) * (|x| ^ m / (m.factorial : ℝ))
        ≤ (2 : ℝ) ^ m * (|x| ^ m / (m.factorial : ℝ)) := mul_le_mul_of_nonneg_right (nat_le_two_pow m) (by positivity)
      _ = (2 : ℝ) ^ m * |x| ^ m / (m.factorial : ℝ) := by ring
  have hs2 : Summable (fun m : ℕ => x ^ m / (m.factorial : ℝ)) := Real.summable_pow_div_factorial x
  simp_rw [hterm, tsum_mul_left]
  rw [hs1.tsum_add hs2, tsum_mul_pow_div_fact, tsum_pow_div_fact]
  ring

lemma seqAvg_count_eq (d l : ℕ) (u : ℝ) :
    seqAvg d l u (fun n _ => (n : ℝ)) = (d : ℝ) * (V d l : ℝ) * u := by
  unfold seqAvg
  have hcard : ∀ n : ℕ, (∑ _f : Fin n → E d l, (n : ℝ)) = (n : ℝ) * ((d : ℝ) * (V d l : ℝ)) ^ n := fun n => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_E, nsmul_eq_mul]
    push_cast; ring
  simp_rw [hcard]
  have hrew : ∀ n : ℕ, u ^ n / (n.factorial : ℝ) * ((n : ℝ) * ((d : ℝ) * (V d l : ℝ)) ^ n) =
      (n : ℝ) * (((d : ℝ) * (V d l : ℝ) * u) ^ n / (n.factorial : ℝ)) := fun n => by
    rw [mul_pow]; ring
  simp_rw [hrew, tsum_mul_pow_div_fact]
  have hexp : Real.exp (-(d : ℝ) * (V d l : ℝ) * u) * Real.exp ((d : ℝ) * (V d l : ℝ) * u) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc Real.exp (-(d : ℝ) * (V d l : ℝ) * u) * ((d : ℝ) * (V d l : ℝ) * u * Real.exp ((d : ℝ) * (V d l : ℝ) * u))
      = (d : ℝ) * (V d l : ℝ) * u * (Real.exp (-(d : ℝ) * (V d l : ℝ) * u) * Real.exp ((d : ℝ) * (V d l : ℝ) * u)) := by ring
    _ = (d : ℝ) * (V d l : ℝ) * u := by rw [hexp, mul_one]

lemma seqAvg_count_sq_eq (d l : ℕ) (u : ℝ) :
    seqAvg d l u (fun n _ => (n : ℝ) ^ 2) =
      (d : ℝ) * (V d l : ℝ) * u + ((d : ℝ) * (V d l : ℝ) * u) ^ 2 := by
  unfold seqAvg
  have hcard : ∀ n : ℕ, (∑ _f : Fin n → E d l, (n : ℝ) ^ 2) = (n : ℝ) ^ 2 * ((d : ℝ) * (V d l : ℝ)) ^ n := fun n => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_E, nsmul_eq_mul]
    push_cast; ring
  simp_rw [hcard]
  have hrew : ∀ n : ℕ, u ^ n / (n.factorial : ℝ) * ((n : ℝ) ^ 2 * ((d : ℝ) * (V d l : ℝ)) ^ n) =
      (n : ℝ) ^ 2 * (((d : ℝ) * (V d l : ℝ) * u) ^ n / (n.factorial : ℝ)) := fun n => by
    rw [mul_pow]; ring
  simp_rw [hrew, tsum_sq_mul_pow_div_fact]
  have hexp : Real.exp (-(d : ℝ) * (V d l : ℝ) * u) * Real.exp ((d : ℝ) * (V d l : ℝ) * u) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc Real.exp (-(d : ℝ) * (V d l : ℝ) * u) * (((d : ℝ) * (V d l : ℝ) * u + ((d : ℝ) * (V d l : ℝ) * u) ^ 2) *
        Real.exp ((d : ℝ) * (V d l : ℝ) * u))
      = ((d : ℝ) * (V d l : ℝ) * u + ((d : ℝ) * (V d l : ℝ) * u) ^ 2) *
          (Real.exp (-(d : ℝ) * (V d l : ℝ) * u) * Real.exp ((d : ℝ) * (V d l : ℝ) * u)) := by ring
    _ = _ := by rw [hexp, mul_one]

lemma seqAvg_rel_count_var {d l : ℕ} (hd1 : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    let lam0 := β * (d : ℝ) * (V d l : ℝ)
    seqAvg d l β (fun n _ => ((n : ℝ) - lam0) ^ 2 / lam0 ^ 2) = 1 / lam0 := by
  intro lam0
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hlam0_pos : 0 < lam0 := by positivity
  have hrew : (fun (n : ℕ) (_ : Fin n → E d l) => ((n : ℝ) - lam0) ^ 2 / lam0 ^ 2) =
      fun (n : ℕ) (_ : Fin n → E d l) => (1 / lam0 ^ 2) * ((n : ℝ) ^ 2 + (-2 * lam0) * (n : ℝ) + lam0 ^ 2) := by
    funext n _; ring
  rw [hrew, seqAvg_mul_const]
  have hB : 0 ≤ 1 + 2 * lam0 + lam0 ^ 2 := by positivity
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  have h14 : ∀ n : ℕ, (1 : ℝ) ≤ (4 : ℝ) ^ n := fun n => one_le_pow₀ (by norm_num)
  have h24 : ∀ n : ℕ, (n : ℝ) ≤ (4 : ℝ) ^ n := fun n => (nat_le_two_pow n).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
  rw [seqAvg_add_of_pow d l β hB h4
      (fun n _ => by
        calc |(n : ℝ) ^ 2 + (-2 * lam0) * (n : ℝ)|
            ≤ |(n : ℝ) ^ 2| + |(-2 * lam0) * (n : ℝ)| := abs_add_le _ _
          _ = (n : ℝ) ^ 2 + 2 * lam0 * (n : ℝ) := by
              rw [abs_of_nonneg (sq_nonneg _), abs_mul, neg_mul, abs_neg, abs_of_nonneg (by positivity), Nat.abs_cast]
          _ ≤ (4 : ℝ) ^ n + 2 * lam0 * (4 : ℝ) ^ n := add_le_add (nat_sq_le_four_pow n) (mul_le_mul_of_nonneg_left (h24 n) (by positivity))
          _ ≤ (1 + 2 * lam0 + lam0 ^ 2) * (4 : ℝ) ^ n := by nlinarith [h14 n, sq_nonneg lam0])
      (fun n _ => by
        rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [h14 n, sq_nonneg lam0]),
    seqAvg_add_of_pow d l β hB h4
      (fun n _ => by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [nat_sq_le_four_pow n, h14 n, sq_nonneg lam0])
      (fun n _ => by
        rw [abs_mul, neg_mul, abs_neg, abs_of_nonneg (by positivity), Nat.abs_cast]
        nlinarith [h24 n, h14 n, sq_nonneg lam0]),
    seqAvg_mul_const, seqAvg_const, seqAvg_count_sq_eq, seqAvg_count_eq]
  have hlam_eq : (d : ℝ) * (V d l : ℝ) * β = lam0 := by dsimp only [lam0]; ring
  rw [hlam_eq]; field_simp [hlam0_pos.ne']; ring

/-! ### Section 2: `seqAvg_of_subseqIn_of_pow` and `seqAvg_disjoint_indep_of_pow` -/

private lemma tsum_prod_eq_antidiag {F : ℕ → ℕ → ℝ}
    (hsum : Summable (fun p : ℕ × ℕ => F p.1 p.2)) :
    ∑' p : ℕ × ℕ, F p.1 p.2 = ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), F k (n - k) := by
  let heqv : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨n, k⟩ => (k.val, n - k.val)
      invFun := fun ⟨a, b⟩ => ⟨a + b, ⟨a, by omega⟩⟩
      left_inv := fun ⟨n, k⟩ => by
        ext
        · dsimp only; omega
        · refine (Fin.heq_ext_iff ?_).mpr rfl; dsimp only; omega
      right_inv := fun ⟨a, b⟩ => Prod.ext rfl (by dsimp only; omega) }
  rw [← Equiv.tsum_eq heqv]
  have hsumSig : Summable (fun x : Σ n : ℕ, Fin (n + 1) => F (heqv x).1 (heqv x).2) :=
    (Equiv.summable_iff heqv).mpr hsum
  rw [hsumSig.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
  apply tsum_congr; intro n
  rw [tsum_fintype]
  have hfn : (fun k : Fin (n + 1) => F (heqv ⟨n, k⟩).1 (heqv ⟨n, k⟩).2) =
      (fun k : Fin (n + 1) => F k.val (n - k.val)) := rfl
  rw [hfn, Fin.sum_univ_eq_sum_range (fun k => F k (n - k))]

private lemma card_fin_fun_subset {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (k : ℕ) :
    (univ.filter (fun f : Fin k → α => ∀ i, f i ∈ S)).card = S.card ^ k := by
  have heq : (univ.filter (fun f : Fin k → α => ∀ i, f i ∈ S)).card = Fintype.card (Fin k → S) := by
    refine Finset.card_bij (fun f hf => fun i => ⟨f i, (mem_filter.mp hf).2 i⟩)
      (fun _ _ => mem_univ _)
      (fun f₁ _ f₂ _ h => funext fun i => congrArg Subtype.val (congrFun h i))
      (fun g _ => ⟨fun i => (g i).1, mem_filter.mpr ⟨mem_univ _, fun i => (g i).2⟩, rfl⟩)
  rw [heq, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

private lemma sum_fin_split_subset {d l : ℕ} (S : Finset (E d l)) (n : ℕ)
    (F : List (E d l) → List (E d l) → ℝ) :
    ∑ e : Fin n → E d l, F (subseqIn S n e) (subseqIn Sᶜ n e) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) *
        (∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S then
          ∑ e₂ : Fin (n - k) → E d l, if ∀ j, e₂ j ∈ Sᶜ then
            F ((List.finRange k).map e₁) ((List.finRange (n - k)).map e₂)
          else 0
         else 0) := by
  have hpart : ∑ e : Fin n → E d l, F (subseqIn S n e) (subseqIn Sᶜ n e) =
      ∑ I : Finset (Fin n), ∑ e ∈ univ.filter (fun e : Fin n → E d l => univ.filter (fun i => e i ∈ S) = I),
        F (subseqIn S n e) (subseqIn Sᶜ n e) := by
    symm; exact Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  rw [hpart]
  have hcard_grp : ∑ I : Finset (Fin n),
        (∑ e ∈ univ.filter (fun e : Fin n → E d l => univ.filter (fun i => e i ∈ S) = I),
          F (subseqIn S n e) (subseqIn Sᶜ n e)) =
      ∑ k ∈ Finset.range (n + 1), ∑ I ∈ (univ : Finset (Fin n)).powersetCard k,
        ∑ e ∈ univ.filter (fun e : Fin n → E d l => univ.filter (fun i => e i ∈ S) = I),
          F (subseqIn S n e) (subseqIn Sᶜ n e) := by
    have hmaps : ∀ I ∈ (univ : Finset (Fin n)).powerset, I.card ∈ Finset.range (n + 1) := fun I _ =>
      mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ I))
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin n)).powerset)
      (g := Finset.card) hmaps
      (fun I => ∑ e ∈ univ.filter (fun e : Fin n → E d l => univ.filter (fun i => e i ∈ S) = I),
        F (subseqIn S n e) (subseqIn Sᶜ n e))
    have hpow : (univ : Finset (Fin n)).powerset = univ := by ext I; simp
    rw [hpow] at hfib; rw [← hfib]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; ext I; simp [Finset.mem_powersetCard]
  rw [hcard_grp]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hper_I : ∀ I ∈ (univ : Finset (Fin n)).powersetCard k,
      (∑ e ∈ univ.filter (fun e : Fin n → E d l => univ.filter (fun i => e i ∈ S) = I),
        F (subseqIn S n e) (subseqIn Sᶜ n e)) =
      ∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S then
        ∑ e₂ : Fin (n - k) → E d l, if ∀ j, e₂ j ∈ Sᶜ then
          F ((List.finRange k).map e₁) ((List.finRange (n - k)).map e₂)
        else 0
      else 0 := by
    intro I hI
    have hIcard : I.card = k := (Finset.mem_powersetCard.mp hI).2
    have hIccard : Iᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hIcard]
    let embI : Fin k ↪o Fin n := I.orderEmbOfFin hIcard
    let embIc : Fin (n - k) ↪o Fin n := Iᶜ.orderEmbOfFin hIccard
    let eqvIdx : Fin k ⊕ Fin (n - k) ≃ Fin n :=
      Equiv.ofBijective (Sum.elim embI embIc) (by
        constructor
        · rintro (a | a) (b | b) h
          · simp only [Sum.elim_inl] at h; exact congrArg Sum.inl (embI.injective h)
          · simp only [Sum.elim_inl, Sum.elim_inr] at h; exfalso
            have h1 : embI a ∈ I := I.orderEmbOfFin_mem hIcard a
            have h2 : embIc b ∈ Iᶜ := Iᶜ.orderEmbOfFin_mem hIccard b
            rw [← h, Finset.mem_compl] at h2; exact h2 h1
          · simp only [Sum.elim_inl, Sum.elim_inr] at h; exfalso
            have h1 : embIc a ∈ Iᶜ := Iᶜ.orderEmbOfFin_mem hIccard a
            have h2 : embI b ∈ I := I.orderEmbOfFin_mem hIcard b
            rw [h, Finset.mem_compl] at h1; exact h1 h2
          · simp only [Sum.elim_inr] at h; exact congrArg Sum.inr (embIc.injective h)
        · intro x
          by_cases hx : x ∈ I
          · have hx' : x ∈ (I : Set (Fin n)) := hx
            rw [← I.range_orderEmbOfFin hIcard] at hx'
            rcases Set.mem_range.mp hx' with ⟨a, rfl⟩; exact ⟨Sum.inl a, rfl⟩
          · have hxc : x ∈ ((Iᶜ : Finset (Fin n)) : Set (Fin n)) := Finset.mem_compl.mpr hx
            rw [← Iᶜ.range_orderEmbOfFin hIccard] at hxc
            rcases Set.mem_range.mp hxc with ⟨b, rfl⟩; exact ⟨Sum.inr b, rfl⟩)
    let eqvFun : (Fin k → E d l) × (Fin (n - k) → E d l) ≃ (Fin n → E d l) :=
      (Equiv.sumArrowEquivProdArrow (Fin k) (Fin (n - k)) (E d l)).symm.trans
        (Equiv.arrowCongr eqvIdx (Equiv.refl _))
    rw [Finset.sum_filter, ← Equiv.sum_comp eqvFun, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    have happ1 : ∀ (e₂ : Fin (n - k) → E d l) (a : Fin k), eqvFun (e₁, e₂) (embI a) = e₁ a := fun e₂ a => by
      have hsym : eqvIdx.symm (embI a) = Sum.inl a := eqvIdx.symm_apply_eq.mpr rfl
      change (Equiv.sumArrowEquivProdArrow (Fin k) (Fin (n - k)) (E d l)).symm (e₁, e₂) (eqvIdx.symm (embI a)) = e₁ a
      rw [hsym]; rfl
    have happ2 : ∀ (e₂ : Fin (n - k) → E d l) (b : Fin (n - k)), eqvFun (e₁, e₂) (embIc b) = e₂ b := fun e₂ b => by
      have hsym : eqvIdx.symm (embIc b) = Sum.inr b := eqvIdx.symm_apply_eq.mpr rfl
      change (Equiv.sumArrowEquivProdArrow (Fin k) (Fin (n - k)) (E d l)).symm (e₁, e₂) (eqvIdx.symm (embIc b)) = e₂ b
      rw [hsym]; rfl
    have hfilt_iff : ∀ e₂ : Fin (n - k) → E d l,
        (univ.filter (fun i : Fin n => eqvFun (e₁, e₂) i ∈ S) = I) ↔
        ((∀ a, e₁ a ∈ S) ∧ (∀ b, e₂ b ∈ Sᶜ)) := fun e₂ => by
      constructor
      · intro h
        refine ⟨fun a => ?_, fun b => ?_⟩
        · have hmem : embI a ∈ I := I.orderEmbOfFin_mem hIcard a
          rw [← h, mem_filter] at hmem; have hmem2 := hmem.2; rwa [happ1] at hmem2
        · have hmem : embIc b ∉ I := Finset.mem_compl.mp (Iᶜ.orderEmbOfFin_mem hIccard b)
          rw [← h, mem_filter] at hmem
          exact Finset.mem_compl.mpr fun hS => hmem ⟨mem_univ _, by rwa [happ2]⟩
      · rintro ⟨h1, h2⟩
        ext i; simp only [mem_filter, mem_univ, true_and]
        rcases eqvIdx.surjective i with ⟨a | b, rfl⟩
        · change eqvFun (e₁, e₂) (embI a) ∈ S ↔ embI a ∈ I
          rw [happ1]; exact iff_of_true (h1 a) (I.orderEmbOfFin_mem hIcard a)
        · change eqvFun (e₁, e₂) (embIc b) ∈ S ↔ embIc b ∈ I
          rw [happ2]; exact iff_of_false (Finset.mem_compl.mp (h2 b)) (Finset.mem_compl.mp (Iᶜ.orderEmbOfFin_mem hIccard b))
    have hlist_eq : ∀ {l₁ l₂ : List (Fin n)}, l₁.Perm l₂ → l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁ = l₂ := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ hp _ _; exact (List.perm_nil.mp hp.symm).symm
      | cons a as ih =>
        intro l₂ hp h1 h2
        cases l₂ with
        | nil => exact absurd hp.symm (List.not_perm_nil_cons a as)
        | cons b bs =>
          have hab : a = b := by
            rcases List.mem_cons.mp (hp.subset List.mem_cons_self) with rfl | ha_bs
            · rfl
            · rcases List.mem_cons.mp (hp.symm.subset List.mem_cons_self) with rfl | hb_as
              · rfl
              · exact absurd ((List.pairwise_cons.mp h1).1 b hb_as) (lt_asymm ((List.pairwise_cons.mp h2).1 a ha_bs))
          subst hab; congr 1
          exact ih ((List.perm_cons a).mp hp) (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2
    have hord_filter : ∀ (J : Finset (Fin n)) (m : ℕ) (hJ : J.card = m),
        (List.finRange n).filter (fun i => decide (i ∈ J)) = (List.finRange m).map (J.orderEmbOfFin hJ) := fun J m hJ => by
      refine hlist_eq ?_ ((List.pairwise_lt_finRange n).filter _)
        (List.pairwise_map.mpr ((List.pairwise_lt_finRange m).imp fun h => (J.orderEmbOfFin hJ).strictMono h))
      rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _)
        ((List.nodup_finRange m).map (J.orderEmbOfFin hJ).injective)]
      intro i; simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
      constructor
      · intro hi
        have hi' : i ∈ (J : Set (Fin n)) := hi
        rw [← J.range_orderEmbOfFin hJ] at hi'
        rcases Set.mem_range.mp hi' with ⟨a, rfl⟩; exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩; exact J.orderEmbOfFin_mem hJ a
    by_cases h1 : ∀ a, e₁ a ∈ S
    · rw [ite_eq_left_iff.mpr fun hc => absurd h1 hc]
      refine Finset.sum_congr rfl fun e₂ _ => ?_
      by_cases h2 : ∀ b, e₂ b ∈ Sᶜ
      · have heqI : univ.filter (fun i : Fin n => eqvFun (e₁, e₂) i ∈ S) = I := (hfilt_iff e₂).mpr ⟨h1, h2⟩
        rw [ite_eq_left_iff.mpr fun hc => absurd heqI hc, ite_eq_left_iff.mpr fun hc => absurd h2 hc]
        have hsub1 : subseqIn S n (eqvFun (e₁, e₂)) = (List.finRange k).map e₁ := by
          unfold subseqIn; rw [List.filter_map]
          have hpred : (fun i : Fin n => decide (eqvFun (e₁, e₂) i ∈ S)) = (fun i : Fin n => decide (i ∈ I)) := by
            funext i; apply decide_eq_decide.mpr; have := Finset.ext_iff.mp heqI i; simpa using this
          rw [Function.comp_def, hpred, hord_filter I k hIcard, List.map_map]
          exact List.map_congr_left fun a _ => happ1 e₂ a
        have hsub2 : subseqIn Sᶜ n (eqvFun (e₁, e₂)) = (List.finRange (n - k)).map e₂ := by
          unfold subseqIn; rw [List.filter_map]
          have hpred : (fun i : Fin n => decide (eqvFun (e₁, e₂) i ∈ Sᶜ)) = (fun i : Fin n => decide (i ∈ Iᶜ)) := by
            funext i; apply decide_eq_decide.mpr; have := Finset.ext_iff.mp heqI i
            simp only [Finset.mem_compl, mem_filter, mem_univ, true_and] at this ⊢; exact not_congr this
          rw [Function.comp_def, hpred, hord_filter Iᶜ (n - k) hIccard, List.map_map]
          exact List.map_congr_left fun b _ => happ2 e₂ b
        rw [hsub1, hsub2]
      · rw [ite_eq_right_iff.mpr fun hc => absurd hc h2]
        exact ite_eq_right_iff.mpr fun h => absurd ((hfilt_iff e₂).mp h).2 h2
    · rw [ite_eq_right_iff.mpr fun hc => absurd hc h1]
      exact Finset.sum_eq_zero fun e₂ _ => ite_eq_right_iff.mpr fun h => absurd ((hfilt_iff e₂).mp h).1 h1
  rw [Finset.sum_congr rfl hper_I, Finset.sum_const, Finset.card_powersetCard, card_univ,
      Fintype.card_fin, nsmul_eq_mul]

/-- Exact thinning formula for `seqAvg` on a subset `S` with exponential length growth `|ψ L| ≤ B * C^|L|`. -/
theorem seqAvg_of_subseqIn_of_pow {d l : ℕ} (S : Finset (E d l)) (u : ℝ) (ψ : List (E d l) → ℝ)
    {B C : ℝ} (_hB : 0 ≤ B) (_hC : 1 ≤ C) (hψ : ∀ L, |ψ L| ≤ B * C ^ L.length) :
    seqAvg d l u (fun n e => ψ (subseqIn S n e)) =
      Real.exp (-(S.card : ℝ) * u) *
        ∑' k : ℕ, u ^ k / (k.factorial : ℝ) *
          ∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S then ψ ((List.finRange k).map e₁) else 0 := by
  have hS_le : S.card ≤ Fintype.card (E d l) := Finset.card_le_univ S
  have hcardE : Fintype.card (E d l) = d * V d l := card_E d l
  have hcardSc : (Sᶜ : Finset (E d l)).card = Fintype.card (E d l) - S.card := Finset.card_compl S
  set cR : ℝ := ((Fintype.card (E d l) - S.card : ℕ) : ℝ)
  have hcR_eq : (S.card : ℝ) + cR = (d : ℝ) * (V d l : ℝ) := by
    dsimp only [cR]; rw [Nat.cast_sub hS_le, hcardE]; push_cast; ring
  have hstep : ∀ n : ℕ, (∑ e : Fin n → E d l, ψ (subseqIn S n e)) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (cR ^ (n - k) *
        ∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S then ψ ((List.finRange k).map e₁) else 0) := fun n => by
    have hsplit := sum_fin_split_subset S n (fun L₁ _ => ψ L₁)
    rw [hsplit]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have hinner : ∀ e₁ : Fin k → E d l,
        (if ∀ i, e₁ i ∈ S then
          ∑ e₂ : Fin (n - k) → E d l, if ∀ j, e₂ j ∈ Sᶜ then ψ ((List.finRange k).map e₁) else 0
         else 0) =
        cR ^ (n - k) * (if ∀ i, e₁ i ∈ S then ψ ((List.finRange k).map e₁) else 0) := fun e₁ => by
      by_cases h1 : ∀ i, e₁ i ∈ S
      · rw [ite_eq_left_iff.mpr fun hc => absurd h1 hc, ite_eq_left_iff.mpr fun hc => absurd h1 hc,
          ← Finset.sum_filter, Finset.sum_const, card_fin_fun_subset, hcardSc, nsmul_eq_mul, Nat.cast_pow]
      · rw [ite_eq_right_iff.mpr fun hc => absurd hc h1, ite_eq_right_iff.mpr fun hc => absurd hc h1, mul_zero]
    simp_rw [hinner, ← Finset.mul_sum]
  let fA (k : ℕ) : ℝ := u ^ k / (k.factorial : ℝ) *
    ∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S then ψ ((List.finRange k).map e₁) else 0
  let fB (m : ℕ) : ℝ := (cR * u) ^ m / (m.factorial : ℝ)
  have hA_norm : Summable (fun k : ℕ => ‖fA k‖) := by
    have hdom : Summable (fun k : ℕ => B * ((|u| * C * (S.card : ℝ)) ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (|u| * C * (S.card : ℝ))).mul_left B
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
    dsimp only [fA]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    have hcardS := card_fin_fun_subset S k
    have hsum : |∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S then ψ ((List.finRange k).map e₁) else 0| ≤
        B * C ^ k * (S.card : ℝ) ^ k := by
      rw [← Finset.sum_filter]
      calc _ ≤ ∑ _e₁ ∈ univ.filter (fun e₁ : Fin k → E d l => ∀ i, e₁ i ∈ S), (B * C ^ k) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e₁ _ => by
              have := hψ ((List.finRange k).map e₁); simpa using this)
        _ = B * C ^ k * (S.card : ℝ) ^ k := by rw [Finset.sum_const, hcardS, nsmul_eq_mul, Nat.cast_pow]; ring
    calc |u| ^ k / (k.factorial : ℝ) * |∑ e₁, _|
        ≤ |u| ^ k / (k.factorial : ℝ) * (B * C ^ k * (S.card : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = B * ((|u| * C * (S.card : ℝ)) ^ k / (k.factorial : ℝ)) := by rw [mul_pow, mul_pow]; ring
  have hB_norm : Summable (fun m : ℕ => ‖fB m‖) := by
    simpa only [fB, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using Real.summable_pow_div_factorial |cR * u|
  have hsumG : Summable (fun p : ℕ × ℕ => fA p.1 * fB p.2) :=
    Summable.of_norm_bounded (hA_norm.mul_of_nonneg hB_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
      (fun p => (norm_mul (fA p.1) (fB p.2)).le)
  have hanti : ∑' p : ℕ × ℕ, fA p.1 * fB p.2 = ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), fA k * fB (n - k) :=
    tsum_prod_eq_antidiag (F := fun k m => fA k * fB m) hsumG
  have hprod_tsum : ∑' p : ℕ × ℕ, fA p.1 * fB p.2 = (∑' k : ℕ, fA k) * Real.exp (cR * u) := by
    rw [hsumG.tsum_prod]
    simp_rw [tsum_mul_left]
    rw [tsum_mul_right]
    congr 1; dsimp only [fB]; exact tsum_pow_div_fact (cR * u)
  have hterm_eq : ∀ n : ℕ,
      u ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, ψ (subseqIn S n e) =
      ∑ k ∈ Finset.range (n + 1), fA k * fB (n - k) := fun n => by
    rw [hstep n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hchR : (Nat.choose n k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfnk : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    dsimp only [fA, fB]
    rw [mul_pow, show u ^ n = u ^ k * u ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hkn]]
    have hcoef : u ^ k * u ^ (n - k) / (n.factorial : ℝ) * (Nat.choose n k : ℝ) =
        (u ^ k / (k.factorial : ℝ)) * (u ^ (n - k) / ((n - k).factorial : ℝ)) := by
      field_simp [hfk, hfnk, hfn]; rw [← hchR]; ring
    set Sk := ∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S then ψ ((List.finRange k).map e₁) else 0
    calc u ^ k * u ^ (n - k) / (n.factorial : ℝ) * ((Nat.choose n k : ℝ) * (cR ^ (n - k) * Sk))
        = (u ^ k * u ^ (n - k) / (n.factorial : ℝ) * (Nat.choose n k : ℝ)) * (cR ^ (n - k) * Sk) := by ring
      _ = (u ^ k / (k.factorial : ℝ)) * (u ^ (n - k) / ((n - k).factorial : ℝ)) * (cR ^ (n - k) * Sk) := by rw [hcoef]
      _ = u ^ k / (k.factorial : ℝ) * Sk * (cR ^ (n - k) * u ^ (n - k) / ((n - k).factorial : ℝ)) := by ring
  unfold seqAvg
  simp_rw [hterm_eq, ← hanti, hprod_tsum]
  have hexp : Real.exp (-(d : ℝ) * (V d l : ℝ) * u) * Real.exp (cR * u) = Real.exp (-(S.card : ℝ) * u) := by
    rw [← Real.exp_add]; congr 1
    have hmul := congrArg (fun x => x * u) hcR_eq; linarith
  calc Real.exp (-(d : ℝ) * (V d l : ℝ) * u) * ((∑' k : ℕ, fA k) * Real.exp (cR * u))
      = (Real.exp (-(d : ℝ) * (V d l : ℝ) * u) * Real.exp (cR * u)) * (∑' k : ℕ, fA k) := by ring
    _ = Real.exp (-(S.card : ℝ) * u) * (∑' k : ℕ, fA k) := by rw [hexp]

/-- Independence of `seqAvg` across disjoint edge sets `S₁, S₂` for observables with
exponential length growth `|ψ_i L| ≤ B * C ^ L.length`. -/
theorem seqAvg_disjoint_indep_of_pow {d l : ℕ} {S₁ S₂ : Finset (E d l)} (hdisj : Disjoint S₁ S₂)
    (u : ℝ) (ψ₁ ψ₂ : List (E d l) → ℝ) {B C : ℝ} (hB : 0 ≤ B) (hC : 1 ≤ C)
    (h1 : ∀ L, |ψ₁ L| ≤ B * C ^ L.length) (h2 : ∀ L, |ψ₂ L| ≤ B * C ^ L.length) :
    seqAvg d l u (fun n e => ψ₁ (subseqIn S₁ n e) * ψ₂ (subseqIn S₂ n e)) =
      seqAvg d l u (fun n e => ψ₁ (subseqIn S₁ n e)) *
      seqAvg d l u (fun n e => ψ₂ (subseqIn S₂ n e)) := by
  have hsub_union : ∀ (n : ℕ) (e : Fin n → E d l),
      subseqIn S₁ n e = (subseqIn (S₁ ∪ S₂) n e).filter (fun a => decide (a ∈ S₁)) ∧
      subseqIn S₂ n e = (subseqIn (S₁ ∪ S₂) n e).filter (fun a => decide (a ∈ S₂)) := by
    intro n e; unfold subseqIn
    rw [List.filter_filter, List.filter_filter]
    constructor
    · congr 1; funext a; by_cases h1 : a ∈ S₁ <;> by_cases h2 : a ∈ S₂ <;> simp [h1, h2]
    · congr 1; funext a; by_cases h1 : a ∈ S₁ <;> by_cases h2 : a ∈ S₂ <;> simp [h1, h2]
  let ψ12 (L : List (E d l)) : ℝ :=
    ψ₁ (L.filter (fun a => decide (a ∈ S₁))) * ψ₂ (L.filter (fun a => decide (a ∈ S₂)))
  have hrew : (fun n e => ψ₁ (subseqIn S₁ n e) * ψ₂ (subseqIn S₂ n e)) =
      (fun n e => ψ12 (subseqIn (S₁ ∪ S₂) n e)) := by
    funext n e; dsimp only [ψ12]; rw [(hsub_union n e).1, (hsub_union n e).2]
  have h12_bd : ∀ L : List (E d l), |ψ12 L| ≤ (B * B) * (C * C) ^ L.length := fun L => by
    dsimp only [ψ12]; rw [abs_mul, mul_pow]
    have hl1 : (L.filter (fun a => decide (a ∈ S₁))).length ≤ L.length := List.length_filter_le _ _
    have hl2 : (L.filter (fun a => decide (a ∈ S₂))).length ≤ L.length := List.length_filter_le _ _
    have ha1 := (h1 _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC hl1) hB)
    have ha2 := (h2 _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC hl2) hB)
    have hmul := mul_le_mul ha1 ha2 (abs_nonneg _) (by positivity)
    linarith
  have hCC : 1 ≤ C * C := by nlinarith
  rw [hrew, seqAvg_of_subseqIn_of_pow (S₁ ∪ S₂) u ψ12 (mul_nonneg hB hB) hCC h12_bd,
    seqAvg_of_subseqIn_of_pow S₁ u ψ₁ hB hC h1, seqAvg_of_subseqIn_of_pow S₂ u ψ₂ hB hC h2]
  have hsum_n : ∀ n : ℕ,
      (∑ e : Fin n → E d l, if ∀ i, e i ∈ S₁ ∪ S₂ then ψ12 ((List.finRange n).map e) else 0) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) *
        (∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S₁ then ψ₁ ((List.finRange k).map e₁) else 0) *
        (∑ e₂ : Fin (n - k) → E d l, if ∀ j, e₂ j ∈ S₂ then ψ₂ ((List.finRange (n - k)).map e₂) else 0) := by
    intro n
    have hsplit_eq : (∑ e : Fin n → E d l, if ∀ i, e i ∈ S₁ ∪ S₂ then ψ12 ((List.finRange n).map e) else 0) =
        ∑ e : Fin n → E d l,
          (if ∀ a ∈ subseqIn S₁ n e, a ∈ S₁ then
            if ∀ b ∈ subseqIn S₁ᶜ n e, b ∈ S₂ then ψ₁ (subseqIn S₁ n e) * ψ₂ (subseqIn S₁ᶜ n e) else 0
           else 0) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      have hA : ∀ a ∈ subseqIn S₁ n e, a ∈ S₁ := fun a ha => by
        unfold subseqIn at ha; exact of_decide_eq_true (List.mem_filter.mp ha).2
      rw [ite_eq_left_iff.mpr fun hc => absurd hA hc]
      have hiff : (∀ i, e i ∈ S₁ ∪ S₂) ↔ (∀ b ∈ subseqIn S₁ᶜ n e, b ∈ S₂) := by
        constructor
        · intro hall b hb
          unfold subseqIn at hb
          rcases List.mem_filter.mp hb with ⟨hmem, hnot1⟩
          rcases List.mem_map.mp hmem with ⟨i, _, rfl⟩
          have hnot1' : e i ∉ S₁ := by simpa using hnot1
          rcases Finset.mem_union.mp (hall i) with h1i | h2i
          · exact absurd h1i hnot1'
          · exact h2i
        · intro h2 i
          by_cases h1i : e i ∈ S₁
          · exact Finset.mem_union_left _ h1i
          · apply Finset.mem_union_right
            apply h2 (e i)
            unfold subseqIn; rw [List.mem_filter]
            exact ⟨List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, by simpa using h1i⟩
      by_cases hall : ∀ i, e i ∈ S₁ ∪ S₂
      · rw [ite_eq_left_iff.mpr fun hc => absurd hall hc,
          ite_eq_left_iff.mpr fun hc => absurd (hiff.mp hall) hc]
        dsimp only [ψ12]
        have hf1 : ((List.finRange n).map e).filter (fun a => decide (a ∈ S₁)) = subseqIn S₁ n e := rfl
        have hf2 : ((List.finRange n).map e).filter (fun a => decide (a ∈ S₂)) = subseqIn S₁ᶜ n e := by
          unfold subseqIn; apply List.filter_congr; intro a ha
          rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
          apply decide_eq_decide.mpr; rw [Finset.mem_compl]
          constructor
          · intro ha2 ha1; exact Finset.disjoint_left.mp hdisj ha1 ha2
          · intro hna1; rcases Finset.mem_union.mp (hall i) with h1i | h2i
            · exact absurd h1i hna1
            · exact h2i
        rw [hf1, hf2]
      · rw [ite_eq_right_iff.mpr fun hc => absurd hc hall,
          ite_eq_right_iff.mpr fun hc => absurd (hiff.mpr hc) hall]
    rw [hsplit_eq, sum_fin_split_subset S₁ n
      (fun L1 L2 => if ∀ a ∈ L1, a ∈ S₁ then if ∀ b ∈ L2, b ∈ S₂ then ψ₁ L1 * ψ₂ L2 else 0 else 0)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc]; congr 1
    have hinner : ∀ e₁ : Fin k → E d l,
        (if ∀ i, e₁ i ∈ S₁ then
          ∑ e₂ : Fin (n - k) → E d l, if ∀ j, e₂ j ∈ S₁ᶜ then
            (if ∀ a ∈ (List.finRange k).map e₁, a ∈ S₁ then
              if ∀ b ∈ (List.finRange (n - k)).map e₂, b ∈ S₂ then
                ψ₁ ((List.finRange k).map e₁) * ψ₂ ((List.finRange (n - k)).map e₂) else 0 else 0)
          else 0
        else 0) =
        (if ∀ i, e₁ i ∈ S₁ then ψ₁ ((List.finRange k).map e₁) else 0) *
        (∑ e₂ : Fin (n - k) → E d l, if ∀ j, e₂ j ∈ S₂ then ψ₂ ((List.finRange (n - k)).map e₂) else 0) := fun e₁ => by
      by_cases h1e : ∀ i, e₁ i ∈ S₁
      · have h1L : ∀ a ∈ (List.finRange k).map e₁, a ∈ S₁ := by
          intro a ha; rcases List.mem_map.mp ha with ⟨i, _, rfl⟩; exact h1e i
        rw [ite_eq_left_iff.mpr fun hc => absurd h1e hc, ite_eq_left_iff.mpr fun hc => absurd h1e hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₂ _ => ?_
        by_cases h2e : ∀ j, e₂ j ∈ S₂
        · have h2c : ∀ j, e₂ j ∈ S₁ᶜ := fun j => Finset.mem_compl.mpr (Finset.disjoint_right.mp hdisj (h2e j))
          have h2L : ∀ b ∈ (List.finRange (n - k)).map e₂, b ∈ S₂ := by
            intro b hb; rcases List.mem_map.mp hb with ⟨j, _, rfl⟩; exact h2e j
          rw [ite_eq_left_iff.mpr fun hc => absurd h2c hc, ite_eq_left_iff.mpr fun hc => absurd h1L hc,
            ite_eq_left_iff.mpr fun hc => absurd h2L hc, ite_eq_left_iff.mpr fun hc => absurd h2e hc]
        · have h2L : ¬ ∀ b ∈ (List.finRange (n - k)).map e₂, b ∈ S₂ := fun h =>
            h2e fun j => h (e₂ j) (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
          rw [ite_eq_right_iff.mpr fun hc => absurd hc h2e, mul_zero]
          by_cases h2c : ∀ j, e₂ j ∈ S₁ᶜ
          · rw [ite_eq_left_iff.mpr fun hc => absurd h2c hc, ite_eq_left_iff.mpr fun hc => absurd h1L hc,
              ite_eq_right_iff.mpr fun hc => absurd hc h2L]
          · rw [ite_eq_right_iff.mpr fun hc => absurd hc h2c]
      · rw [ite_eq_right_iff.mpr fun hc => absurd hc h1e, ite_eq_right_iff.mpr fun hc => absurd hc h1e, zero_mul]
    simp_rw [hinner, ← Finset.sum_mul]
  let f₁ (k : ℕ) : ℝ := u ^ k / (k.factorial : ℝ) *
    ∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S₁ then ψ₁ ((List.finRange k).map e₁) else 0
  let f₂ (m : ℕ) : ℝ := u ^ m / (m.factorial : ℝ) *
    ∑ e₂ : Fin m → E d l, if ∀ j, e₂ j ∈ S₂ then ψ₂ ((List.finRange m).map e₂) else 0
  have hf_norm : ∀ (S : Finset (E d l)) (ψ : List (E d l) → ℝ) (_hψ : ∀ L, |ψ L| ≤ B * C ^ L.length),
      Summable (fun k : ℕ => ‖u ^ k / (k.factorial : ℝ) *
        ∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S then ψ ((List.finRange k).map e₁) else 0‖) := fun S ψ hψ => by
    have hdom : Summable (fun k : ℕ => B * ((|u| * C * (S.card : ℝ)) ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (|u| * C * (S.card : ℝ))).mul_left B
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    have hsum : |∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S then ψ ((List.finRange k).map e₁) else 0| ≤
        B * C ^ k * (S.card : ℝ) ^ k := by
      rw [← Finset.sum_filter]
      calc _ ≤ ∑ _e₁ ∈ univ.filter (fun e₁ : Fin k → E d l => ∀ i, e₁ i ∈ S), (B * C ^ k) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e₁ _ => by
              have := hψ ((List.finRange k).map e₁); simpa using this)
        _ = B * C ^ k * (S.card : ℝ) ^ k := by rw [Finset.sum_const, card_fin_fun_subset, nsmul_eq_mul, Nat.cast_pow]; ring
    calc |u| ^ k / (k.factorial : ℝ) * |∑ e₁, _|
        ≤ |u| ^ k / (k.factorial : ℝ) * (B * C ^ k * (S.card : ℝ) ^ k) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = B * ((|u| * C * (S.card : ℝ)) ^ k / (k.factorial : ℝ)) := by rw [mul_pow, mul_pow]; ring
  have hsumG : Summable (fun p : ℕ × ℕ => f₁ p.1 * f₂ p.2) :=
    Summable.of_norm_bounded ((hf_norm S₁ ψ₁ h1).mul_of_nonneg (hf_norm S₂ ψ₂ h2) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
      (fun p => (norm_mul (f₁ p.1) (f₂ p.2)).le)
  have hanti : ∑' p : ℕ × ℕ, f₁ p.1 * f₂ p.2 = ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), f₁ k * f₂ (n - k) :=
    tsum_prod_eq_antidiag (F := fun k m => f₁ k * f₂ m) hsumG
  have hprod_tsum : ∑' p : ℕ × ℕ, f₁ p.1 * f₂ p.2 = (∑' k : ℕ, f₁ k) * (∑' m : ℕ, f₂ m) := by
    rw [hsumG.tsum_prod]; simp_rw [tsum_mul_left]; rw [tsum_mul_right]
  have hterm_eq : ∀ n : ℕ,
      u ^ n / (n.factorial : ℝ) * (∑ e : Fin n → E d l, if ∀ i, e i ∈ S₁ ∪ S₂ then ψ12 ((List.finRange n).map e) else 0) =
      ∑ k ∈ Finset.range (n + 1), f₁ k * f₂ (n - k) := fun n => by
    rw [hsum_n n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hchR : (Nat.choose n k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfnk : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    dsimp only [f₁, f₂]
    rw [show u ^ n = u ^ k * u ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hkn]]
    have hcoef : u ^ k * u ^ (n - k) / (n.factorial : ℝ) * (Nat.choose n k : ℝ) =
        (u ^ k / (k.factorial : ℝ)) * (u ^ (n - k) / ((n - k).factorial : ℝ)) := by
      field_simp [hfk, hfnk, hfn]; rw [← hchR]; ring
    set A1 := ∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S₁ then ψ₁ ((List.finRange k).map e₁) else 0
    set A2 := ∑ e₂ : Fin (n - k) → E d l, if ∀ j, e₂ j ∈ S₂ then ψ₂ ((List.finRange (n - k)).map e₂) else 0
    calc u ^ k * u ^ (n - k) / (n.factorial : ℝ) * ((Nat.choose n k : ℝ) * A1 * A2)
        = (u ^ k * u ^ (n - k) / (n.factorial : ℝ) * (Nat.choose n k : ℝ)) * (A1 * A2) := by ring
      _ = (u ^ k / (k.factorial : ℝ)) * (u ^ (n - k) / ((n - k).factorial : ℝ)) * (A1 * A2) := by rw [hcoef]
      _ = (u ^ k / (k.factorial : ℝ) * A1) * (u ^ (n - k) / ((n - k).factorial : ℝ) * A2) := by ring
  simp_rw [hterm_eq, ← hanti, hprod_tsum]
  rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  have hexp : Real.exp (-((S₁.card : ℝ) + (S₂.card : ℝ)) * u) =
      Real.exp (-(S₁.card : ℝ) * u) * Real.exp (-(S₂.card : ℝ) * u) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

private lemma seqAvg_edge_count_eq (d l : ℕ) (u : ℝ) (e : E d l) :
    seqAvg d l u (fun n f => ((subseqIn ({e} : Finset (E d l)) n f).length : ℝ)) = u := by
  have h := seqAvg_of_subseqIn_of_pow ({e} : Finset (E d l)) u (fun L => (L.length : ℝ))
    zero_le_one (by norm_num : (1 : ℝ) ≤ 2) (fun L => by rw [Nat.abs_cast, one_mul]; exact nat_le_two_pow L.length)
  rw [h, Finset.card_singleton, Nat.cast_one]
  have hs1 : ∀ m : ℕ, (∑ e₁ : Fin m → E d l,
      if ∀ i, e₁ i ∈ ({e} : Finset (E d l)) then (((List.finRange m).map e₁).length : ℝ) else 0) = (m : ℝ) := fun m => by
    rw [Finset.sum_eq_single (fun _ : Fin m => e)]
    · simp
    · intro g _ hne; exact ite_eq_right_iff.mpr fun hall => absurd (funext fun i => Finset.mem_singleton.mp (hall i)) hne
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hs1]
  have hrew : ∀ m : ℕ, u ^ m / (m.factorial : ℝ) * (m : ℝ) = (m : ℝ) * (u ^ m / (m.factorial : ℝ)) := fun m => by ring
  simp_rw [hrew, tsum_mul_pow_div_fact]
  have hexp : Real.exp (-(1 : ℝ) * u) * Real.exp u = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc Real.exp (-(1 : ℝ) * u) * (u * Real.exp u) = u * (Real.exp (-(1 : ℝ) * u) * Real.exp u) := by ring
    _ = u := by rw [hexp, mul_one]

lemma seqAvg_edge_count_sq (d l : ℕ) (u : ℝ) (e : E d l) :
    seqAvg d l u (fun n f => ((subseqIn ({e} : Finset (E d l)) n f).length : ℝ) ^ 2) = u + u ^ 2 := by
  have h := seqAvg_of_subseqIn_of_pow ({e} : Finset (E d l)) u (fun L => (L.length : ℝ) ^ 2)
    zero_le_one (by norm_num : (1 : ℝ) ≤ 4) (fun L => by
      rw [abs_of_nonneg (sq_nonneg _), one_mul]; exact nat_sq_le_four_pow L.length)
  rw [h, Finset.card_singleton, Nat.cast_one]
  have hsum : ∀ k : ℕ, (∑ e₁ : Fin k → E d l,
      if ∀ i, e₁ i ∈ ({e} : Finset (E d l)) then (((List.finRange k).map e₁).length : ℝ) ^ 2 else 0) = (k : ℝ) ^ 2 := fun k => by
    rw [Finset.sum_eq_single (fun _ : Fin k => e)]
    · simp
    · intro g _ hgne
      refine ite_eq_right_iff.mpr fun hall => absurd ?_ hgne
      funext i; exact Finset.mem_singleton.mp (hall i)
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hsum]
  have hrew : ∀ k : ℕ, u ^ k / (k.factorial : ℝ) * (k : ℝ) ^ 2 = (k : ℝ) ^ 2 * (u ^ k / (k.factorial : ℝ)) :=
    fun k => by ring
  simp_rw [hrew, tsum_sq_mul_pow_div_fact]
  have hexp : Real.exp (-(1 : ℝ) * u) * Real.exp u = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc Real.exp (-(1 : ℝ) * u) * ((u + u ^ 2) * Real.exp u)
      = (u + u ^ 2) * (Real.exp (-(1 : ℝ) * u) * Real.exp u) := by ring
    _ = u + u ^ 2 := by rw [hexp, mul_one]

/-! ### Section 3: Exact 1-Point Palm Identity on `seqAvg` -/

private def rotDropFun {α : Type*} {m : ℕ} (j : Fin (m + 1)) (f : Fin (m + 1) → α) : Fin m → α :=
  fun i => if h : i.val < m - j.val then f ⟨j.val + 1 + i.val, by omega⟩
           else f ⟨i.val - (m - j.val), by omega⟩

private def rotDropEquiv {α : Type*} {m : ℕ} (j : Fin (m + 1)) :
    (Fin (m + 1) → α) ≃ α × (Fin m → α) where
  toFun f := (f j, rotDropFun j f)
  invFun p r :=
    if h1 : r.val = j.val then p.1
    else if h2 : j.val < r.val then p.2 ⟨r.val - j.val - 1, by omega⟩
    else p.2 ⟨(m - j.val) + r.val, by omega⟩
  left_inv f := by
    funext r
    by_cases h1 : r.val = j.val
    · simp only [h1, ↓reduceDIte]; congr 1; exact Fin.ext h1.symm
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : j.val < r.val
      · simp only [h2, ↓reduceDIte, rotDropFun]
        have hlt : r.val - j.val - 1 < m - j.val := by omega
        simp only [hlt, ↓reduceDIte]; congr 1; ext; dsimp; omega
      · simp only [h2, ↓reduceDIte, rotDropFun]
        have hlt : ¬ (m - j.val + r.val < m - j.val) := by omega
        simp only [hlt, ↓reduceDIte]; congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨a, g⟩
    ext
    · simp only [↓reduceDIte]
    · rename_i i
      dsimp only [rotDropFun]
      by_cases hlt : i.val < m - j.val
      · simp only [hlt, ↓reduceDIte]
        have hne : ¬ (j.val + 1 + i.val = j.val) := by omega
        have hgt : j.val < j.val + 1 + i.val := by omega
        simp only [hne, hgt, ↓reduceDIte]; congr 1; ext; dsimp; omega
      · simp only [hlt, ↓reduceDIte]
        have hne : ¬ (i.val - (m - j.val) = j.val) := by omega
        have hgt : ¬ (j.val < i.val - (m - j.val)) := by omega
        simp only [hne, hgt, ↓reduceDIte]; congr 1; ext; dsimp; omega

private lemma runL_mul_postRunL_eq_endpL_rotDrop {d l m : ℕ} (j : Fin (m + 1)) (f : Fin (m + 1) → E d l) :
    runL d l (m + 1) f j.val * postRunL d l (m + 1) f j.val = endpL d l m (rotDropFun j f) := by
  unfold runL postRunL endpL
  rw [← List.prod_append, ← List.reverse_append, ← List.map_append]
  congr 2
  refine List.ext_getElem ?_ ?_
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hi_lt : i < m := by simpa using h2
    by_cases hlt : i < m - j.val
    · have hlen_drop : ((List.range (m + 1)).drop (j.val + 1)).length = m - j.val := by simp
      rw [List.getElem_append_left (by omega)]
      simp only [List.getElem_drop, List.getElem_range]
      have hjr : j.val + 1 + i < m + 1 := by omega
      simp only [hi_lt, hjr, ↓reduceDIte, rotDropFun, hlt]
    · have hlen_drop : ((List.range (m + 1)).drop (j.val + 1)).length = m - j.val := by simp
      rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_range, hlen_drop]
      have hjr : i - (m - j.val) < m + 1 := by omega
      simp only [hi_lt, hjr, ↓reduceDIte, rotDropFun, hlt]

/-- Exact 1-point Palm identity on `seqAvg d l u` for observables of `(f j, runL j * postRunL j)`. -/
theorem seqAvg_palm_one {d l : ℕ} (u : ℝ)
    (Ψ : E d l → Equiv.Perm (X d l) → ℝ) {B : ℝ} (hB : 0 ≤ B) (hΨ : ∀ e σ, |Ψ e σ| ≤ B) :
    seqAvg d l u (fun n f => ∑ j : Fin n, Ψ (f j) (runL d l n f j.val * postRunL d l n f j.val)) =
      u * ∑ e : E d l, avg d l u (fun σ => Ψ e σ) := by
  have hs : Summable (fun n : ℕ => u ^ n / (n.factorial : ℝ) *
      ∑ f : Fin n → E d l, ∑ j : Fin n, Ψ (f j) (runL d l n f j.val * postRunL d l n f j.val)) :=
    summable_seqAvg_of_pow_bound d l u _ hB (by norm_num : (0 : ℝ) ≤ 2) fun n f => by
      calc |∑ j : Fin n, Ψ (f j) (runL d l n f j.val * postRunL d l n f j.val)|
          ≤ ∑ _j : Fin n, B := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hΨ _ _)
        _ = (n : ℝ) * B := by simp
        _ ≤ B * (2 : ℝ) ^ n := by nlinarith [nat_le_two_pow n]
  have hinner : ∀ m : ℕ,
      (∑ f : Fin (m + 1) → E d l, ∑ j : Fin (m + 1), Ψ (f j) (runL d l (m + 1) f j.val * postRunL d l (m + 1) f j.val)) =
      ((m + 1 : ℕ) : ℝ) * ∑ g : Fin m → E d l, ∑ e : E d l, Ψ e (endpL d l m g) := fun m => by
    rw [Finset.sum_comm]
    have hj_eq : ∀ j : Fin (m + 1),
        (∑ f : Fin (m + 1) → E d l, Ψ (f j) (runL d l (m + 1) f j.val * postRunL d l (m + 1) f j.val)) =
        ∑ g : Fin m → E d l, ∑ e : E d l, Ψ e (endpL d l m g) := fun j => by
      simp_rw [runL_mul_postRunL_eq_endpL_rotDrop j]
      have hbij := Equiv.sum_comp (rotDropEquiv j)
        (fun p : E d l × (Fin m → E d l) => Ψ p.1 (endpL d l m p.2))
      rw [Fintype.sum_prod_type_right] at hbij
      rw [← hbij]
      exact Finset.sum_congr rfl fun _ _ => rfl
    simp_rw [hj_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hstep : seqAvg d l u (fun n f => ∑ j : Fin n, Ψ (f j) (runL d l n f j.val * postRunL d l n f j.val)) =
      u * seqAvg d l u (fun m g => ∑ e : E d l, Ψ e (endpL d l m g)) := by
    unfold seqAvg
    rw [hs.tsum_eq_zero_add]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero, mul_zero, zero_add]
    simp_rw [hinner]
    have hterm : ∀ m : ℕ, u ^ (m + 1) / ((m + 1).factorial : ℝ) *
        (((m + 1 : ℕ) : ℝ) * ∑ g : Fin m → E d l, ∑ e : E d l, Ψ e (endpL d l m g)) =
        u * (u ^ m / (m.factorial : ℝ) * ∑ g : Fin m → E d l, ∑ e : E d l, Ψ e (endpL d l m g)) := fun m => by
      rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hm1, hfm]
    simp_rw [hterm, tsum_mul_left]; ring
  rw [hstep, seqAvg_fin_sum_of_pow d l u (Finset.univ : Finset (E d l))
    (fun e m g => Ψ e (endpL d l m g)) hB (by norm_num : (0 : ℝ) ≤ 2)
    (fun e _ m g => (hΨ e _).trans (by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]))]
  congr 1
  refine Finset.sum_congr rfl fun e _ => seqAvg_endpL_eq_avg d l u (fun σ => Ψ e σ)

/-! ### Section 4: List-Splitting Ball Localization and Empirical Bell Variance -/

/-- All `(pre, a, post)` decompositions of a list `L = pre ++ [a] ++ post`. -/
def listSplits {α : Type*} : List α → List (List α × α × List α)
  | [] => []
  | x :: xs => ([], x, xs) :: (listSplits xs).map (fun t => (x :: t.1, t.2.1, t.2.2))

private lemma listSplits_filter {α : Type*} (p : α → Bool) (L : List α) :
    listSplits (L.filter p) =
      ((listSplits L).filter (fun t => p t.2.1)).map (fun t => (t.1.filter p, t.2.1, t.2.2.filter p)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p x
    · simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte, listSplits, List.filter_map, List.map_map, ih]
      refine List.map_congr_left fun t _ => ?_
      simp [Function.comp_apply, hx]
    · simp only [List.filter_cons, hx, ↓reduceIte, listSplits, List.map_cons, List.filter_nil,
        List.filter_map, List.map_map, ih]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp [Function.comp_apply, hx]

private lemma listSplits_length {α : Type*} (L : List α) : (listSplits L).length = L.length := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp [listSplits, ih]

private lemma listSplits_getElem {α : Type*} (L : List α) (i : ℕ) (hi : i < L.length) :
    (listSplits L)[i]'(by rw [listSplits_length]; exact hi) = (L.take i, L[i], L.drop (i + 1)) := by
  induction L generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => simp [listSplits]
    | succ k =>
      have hk : k < xs.length := by simpa using hi
      simp [listSplits, ih k hk]

private lemma sum_fin_eq_listSplits_sum {α : Type*} {n : ℕ} (f : Fin n → α)
    (g : List α → α → List α → ℝ) :
    (∑ j : Fin n, g (((List.finRange n).map f).take j.val) (f j) (((List.finRange n).map f).drop (j.val + 1))) =
      ((listSplits ((List.finRange n).map f)).map (fun t => g t.1 t.2.1 t.2.2)).sum := by
  let L := (List.finRange n).map f
  have hL : L.length = n := by simp [L]
  have hlen : ((listSplits L).map (fun t => g t.1 t.2.1 t.2.2)).length = n := by
    rw [List.length_map, listSplits_length, hL]
  rw [← Fin.sum_univ_getElem ((listSplits L).map (fun t => g t.1 t.2.1 t.2.2))]
  rw [← Equiv.sum_comp (finCongr hlen) (fun j : Fin n => g (L.take j.val) (f j) (L.drop (j.val + 1)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : i.val < L.length := by omega
  change g (L.take i.val) (f ⟨i.val, by omega⟩) (L.drop (i.val + 1)) =
    ((listSplits L).map (fun t => g t.1 t.2.1 t.2.2))[i.val]'i.isLt
  rw [List.getElem_map, listSplits_getElem L i.val hi]
  have hf : L[i.val] = f ⟨i.val, by omega⟩ := by simp [L]
  rw [hf]

private lemma list_rotDrop_eq_runL_mul_postRunL {d l n : ℕ} (f : Fin n → E d l) (j : Fin n) :
    (((((List.finRange n).map f).drop (j.val + 1) ++ ((List.finRange n).map f).take j.val).reverse).map (step d l)).prod =
      runL d l n f j.val * postRunL d l n f j.val := by
  unfold runL postRunL
  rw [← List.prod_append, ← List.reverse_append, List.map_reverse]
  congr 2
  rw [List.map_append, ← List.map_drop, ← List.map_take, List.map_map, List.map_map, ← List.map_append, ← List.map_append]
  refine List.ext_getElem ?_ ?_
  · simp
  · intro i h1 h2
    have hlen_drop : ((List.finRange n).drop (j.val + 1)).length = n - (j.val + 1) := by simp
    have hlen_drop' : ((List.range n).drop (j.val + 1)).length = n - (j.val + 1) := by simp
    simp only [List.length_map, List.length_append, List.length_drop, List.length_take, List.length_finRange] at h1
    simp only [List.getElem_map]
    by_cases hlt : i < n - (j.val + 1)
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      simp only [List.getElem_drop, List.getElem_finRange, List.getElem_range]
      have hjr : j.val + 1 + i < n := by omega
      simp only [hjr, ↓reduceDIte, Function.comp_apply, Fin.cast_mk]
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp only [List.getElem_take, List.getElem_finRange, List.getElem_range, hlen_drop, hlen_drop']
      have hjr : i - (n - (j.val + 1)) < n := by omega
      simp only [hjr, ↓reduceDIte, Function.comp_apply, Fin.cast_mk]

/-- Empirical bell average for an edge predicate `P` evaluated at each bell's cyclic pre/post permutation `runL j * postRunL j`. -/
def empH (d l : ℕ) (β : ℝ) (P : Equiv.Perm (X d l) → E d l → Prop) [∀ σ e, Decidable (P σ e)]
    (n : ℕ) (f : Fin n → E d l) : ℝ :=
  (1 / (β * (d : ℝ) * (V d l : ℝ))) *
    ∑ j : Fin n, if P (runL d l n f j.val * postRunL d l n f j.val) (f j) then (1 : ℝ) else 0

/-- Ball-localized bell observable for edge `e` evaluated purely on the subsequence `L` inside `edgeBall R e.1`. -/
private def phiBallH (d l : ℕ) (P : Equiv.Perm (X d l) → E d l → Prop) [∀ σ e, Decidable (P σ e)]
    (e : E d l) (L : List (E d l)) : ℝ :=
  ((listSplits L).map fun t =>
    if t.2.1 = e ∧ P (((t.2.2 ++ t.1).reverse).map (step d l)).prod e then (1 : ℝ) else 0).sum

private lemma phiBallH_bounds {d l : ℕ} (P : Equiv.Perm (X d l) → E d l → Prop) [∀ σ e, Decidable (P σ e)]
    (e : E d l) (L : List (E d l)) :
    0 ≤ phiBallH d l P e L ∧ phiBallH d l P e L ≤ ((L.filter (fun a => decide (a = e))).length : ℝ) := by
  unfold phiBallH
  have hlen : ((L.filter (fun a => decide (a = e))).length : ℝ) =
      ((listSplits L).map fun t => if t.2.1 = e then (1 : ℝ) else 0).sum := by
    have hgen : ∀ (M : List (E d l)),
        ((M.filter (fun a => decide (a = e))).length : ℝ) =
        ((listSplits M).map fun t => if t.2.1 = e then (1 : ℝ) else 0).sum := by
      intro M; induction M with
      | nil => simp [listSplits]
      | cons x xs ih =>
        by_cases hx : x = e
        · simp [hx, listSplits, List.map_map, Function.comp_def, ih]; ring
        · simp [hx, listSplits, List.map_map, Function.comp_def, ih]
    exact hgen L
  rw [hlen]
  have hsum_le : ∀ (M : List (List (E d l) × E d l × List (E d l))),
      0 ≤ (M.map fun t => if t.2.1 = e ∧ P (((t.2.2 ++ t.1).reverse).map (step d l)).prod e then (1 : ℝ) else 0).sum ∧
      (M.map fun t => if t.2.1 = e ∧ P (((t.2.2 ++ t.1).reverse).map (step d l)).prod e then (1 : ℝ) else 0).sum ≤
        (M.map fun t => if t.2.1 = e then (1 : ℝ) else 0).sum := by
    intro M; induction M with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 : 0 ≤ (if a.2.1 = e ∧ P (((a.2.2 ++ a.1).reverse).map (step d l)).prod e then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      have h2 : (if a.2.1 = e ∧ P (((a.2.2 ++ a.1).reverse).map (step d l)).prod e then (1 : ℝ) else 0) ≤
          (if a.2.1 = e then (1 : ℝ) else 0) := by
        split_ifs with h1' h2'
        · exact le_rfl
        · exact absurd h1'.1 h2'
        · exact zero_le_one
        · exact le_rfl
      exact ⟨add_nonneg h1 ih.1, add_le_add h2 ih.2⟩
  exact hsum_le (listSplits L)

private lemma mem_edgeBall_self {d l R : ℕ} (hR : 1 ≤ R) (e : E d l) :
    e ∈ edgeBall d l R e.1 := by
  unfold edgeBall
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · have h0 : LatticeNashFlows.torusDist d (l + 3) e.1 e.1 = 0 := by
      unfold LatticeNashFlows.torusDist LatticeNashFlows.zmodDist; simp
    omega
  · exact (torusDist_eVecT_le_one d l e.1 e.2).trans hR

private lemma phiBallH_subseqIn_eq {d l R : ℕ} (hR : 1 ≤ R)
    (P : Equiv.Perm (X d l) → E d l → Prop) [∀ σ e, Decidable (P σ e)]
    (e : E d l) (n : ℕ) (f : Fin n → E d l) :
    phiBallH d l P e (subseqIn (edgeBall d l R e.1) n f) =
      ∑ j : Fin n,
        if f j = e ∧
          P (((((((List.finRange n).map f).drop (j.val + 1) ++
            ((List.finRange n).map f).take j.val).filter (fun a => decide (a ∈ edgeBall d l R e.1))).reverse).map (step d l)).prod) e
        then (1 : ℝ) else 0 := by
  unfold phiBallH subseqIn
  let p : E d l → Bool := fun a => decide (a ∈ edgeBall d l R e.1)
  have hpe : p e = true := by simp [p, mem_edgeBall_self hR e]
  rw [listSplits_filter p ((List.finRange n).map f), List.map_map]
  have hfilt_sum : ∀ (M : List (List (E d l) × E d l × List (E d l))),
      ((M.filter (fun t => p t.2.1)).map
        ((fun t => if t.2.1 = e ∧ P (((t.2.2 ++ t.1).reverse).map (step d l)).prod e then (1 : ℝ) else 0) ∘
          fun t => (t.1.filter p, t.2.1, t.2.2.filter p))).sum =
      (M.map fun t => if t.2.1 = e ∧ P ((((t.2.2 ++ t.1).filter p).reverse).map (step d l)).prod e then (1 : ℝ) else 0).sum := by
    intro M; induction M with
    | nil => simp
    | cons t ts ih =>
      cases hpt : p t.2.1
      · have hne : t.2.1 ≠ e := fun he => by rw [he, hpe] at hpt; exact Bool.noConfusion hpt
        simp only [List.filter_cons, hpt, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hne, false_and, zero_add, ih]
      · simp only [List.filter_cons, hpt, ↓reduceIte, List.map_cons, List.sum_cons, Function.comp_apply, List.filter_append, ih]
  rw [hfilt_sum]
  exact (sum_fin_eq_listSplits_sum f (fun pre a post =>
    if a = e ∧ P ((((post ++ pre).filter p).reverse).map (step d l)).prod e then (1 : ℝ) else 0)).symm

private def empBallH (d l R : ℕ) (β : ℝ) (P : Equiv.Perm (X d l) → E d l → Prop) [∀ σ e, Decidable (P σ e)]
    (n : ℕ) (f : Fin n → E d l) : ℝ :=
  (1 / (β * (d : ℝ) * (V d l : ℝ))) * ∑ e : E d l, phiBallH d l P e (subseqIn (edgeBall d l R e.1) n f)

private def mismatchBallH (d l R : ℕ) (β : ℝ) (P : Equiv.Perm (X d l) → E d l → Prop) [∀ σ e, Decidable (P σ e)]
    (n : ℕ) (f : Fin n → E d l) : ℝ :=
  (1 / (β * (d : ℝ) * (V d l : ℝ))) * ∑ j : Fin n,
    if (P (runL d l n f j.val * postRunL d l n f j.val) (f j) ↔
        P (((((((List.finRange n).map f).drop (j.val + 1) ++ ((List.finRange n).map f).take j.val).filter
          (fun a => decide (a ∈ edgeBall d l R (f j).1))).reverse).map (step d l)).prod) (f j))
    then (0 : ℝ) else 1

private def muBallH (d l R : ℕ) (β : ℝ) (P : Equiv.Perm (X d l) → E d l → Prop) [∀ σ e, Decidable (P σ e)]
    (e : E d l) : ℝ :=
  seqAvg d l β (fun n f => phiBallH d l P e (subseqIn (edgeBall d l R e.1) n f))

private def muBallAvgH (d l R : ℕ) (β : ℝ) (P : Equiv.Perm (X d l) → E d l → Prop) [∀ σ e, Decidable (P σ e)] : ℝ :=
  (1 / (β * (d : ℝ) * (V d l : ℝ))) * ∑ e : E d l, muBallH d l R β P e

private lemma subseqIn_edgeBall_filter_eq {d l R : ℕ} (hR1 : 1 ≤ R) (e : E d l)
    (n : ℕ) (f : Fin n → E d l) :
    ((subseqIn (edgeBall d l R e.1) n f).filter (fun a => decide (a = e))).length =
      (subseqIn ({e} : Finset (E d l)) n f).length := by
  unfold subseqIn; rw [List.filter_filter]; congr 1; apply List.filter_congr; intro a _
  by_cases ha : a = e
  · subst ha; simp [mem_edgeBall_self hR1 a]
  · simp [ha]

private lemma empH_and_empBallH_bounds {d l R : ℕ} (hd1 : 1 ≤ d) (hR1 : 1 ≤ R) {β : ℝ} (hβ : 0 < β)
    (P : Equiv.Perm (X d l) → E d l → Prop) [∀ σ e, Decidable (P σ e)]
    (n : ℕ) (f : Fin n → E d l) :
    let lam0 := β * (d : ℝ) * (V d l : ℝ)
    0 ≤ empH d l β P n f ∧ empH d l β P n f ≤ (n : ℝ) / lam0 ∧
    0 ≤ empBallH d l R β P n f ∧ empBallH d l R β P n f ≤ (n : ℝ) / lam0 ∧
    0 ≤ mismatchBallH d l R β P n f ∧ mismatchBallH d l R β P n f ≤ (n : ℝ) / lam0 ∧
    |empH d l β P n f - empBallH d l R β P n f| ≤ mismatchBallH d l R β P n f := by
  intro lam0
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hlam0_pos : 0 < lam0 := by positivity
  have h1 : 0 ≤ empH d l β P n f ∧ empH d l β P n f ≤ (n : ℝ) / lam0 := by
    unfold empH
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num), ?_⟩
    calc (1 / lam0) * ∑ j : Fin n, (if P (runL d l n f j.val * postRunL d l n f j.val) (f j) then (1 : ℝ) else 0)
        ≤ (1 / lam0) * ∑ _j : Fin n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num) (by positivity)
      _ = (n : ℝ) / lam0 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
  have h2 : 0 ≤ empBallH d l R β P n f ∧ empBallH d l R β P n f ≤ (n : ℝ) / lam0 := by
    unfold empBallH
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => (phiBallH_bounds P e _).1), ?_⟩
    have hcnt : (∑ e : E d l, (((subseqIn (edgeBall d l R e.1) n f).filter (fun a => decide (a = e))).length : ℝ)) ≤ (n : ℝ) := by
      have hpt_e : ∀ e : E d l, ((subseqIn (edgeBall d l R e.1) n f).filter (fun a => decide (a = e))).length =
          ((List.finRange n).filter (fun j => decide (f j = e))).length := fun e => by
        rw [subseqIn_edgeBall_filter_eq hR1 e n f]; unfold subseqIn
        rw [List.filter_map, List.length_map]; congr 1
        exact List.filter_congr fun j _ => by simp [Function.comp_apply]
      simp_rw [hpt_e]
      have hsum_nat : (∑ e : E d l, ((List.finRange n).filter (fun j => decide (f j = e))).length) = n := by
        have h1' : ∀ e : E d l, ((List.finRange n).filter (fun j => decide (f j = e))).length =
            ∑ j : Fin n, if f j = e then 1 else 0 := fun e => by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
            ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
          congr 1; ext j; simp
        simp_rw [h1']; rw [Finset.sum_comm]; simp
      exact_mod_cast hsum_nat.le
    calc (1 / lam0) * ∑ e : E d l, phiBallH d l P e (subseqIn (edgeBall d l R e.1) n f)
        ≤ (1 / lam0) * ∑ e : E d l, (((subseqIn (edgeBall d l R e.1) n f).filter (fun a => decide (a = e))).length : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => (phiBallH_bounds P e _).2) (by positivity)
      _ ≤ (1 / lam0) * (n : ℝ) := mul_le_mul_of_nonneg_left hcnt (by positivity)
      _ = (n : ℝ) / lam0 := by ring
  have h3 : 0 ≤ mismatchBallH d l R β P n f ∧ mismatchBallH d l R β P n f ≤ (n : ℝ) / lam0 := by
    unfold mismatchBallH
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num), ?_⟩
    calc _ ≤ (1 / lam0) * ∑ _j : Fin n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num) (by positivity)
      _ = (n : ℝ) / lam0 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
  have h4 : |empH d l β P n f - empBallH d l R β P n f| ≤ mismatchBallH d l R β P n f := by
    have hX_ball_j : empBallH d l R β P n f = (1 / lam0) * ∑ j : Fin n,
        if P (((((((List.finRange n).map f).drop (j.val + 1) ++ ((List.finRange n).map f).take j.val).filter
          (fun a => decide (a ∈ edgeBall d l R (f j).1))).reverse).map (step d l)).prod) (f j)
        then (1 : ℝ) else 0 := by
      unfold empBallH
      simp_rw [phiBallH_subseqIn_eq hR1 P _ n f]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (f j)]
      · simp only [true_and]
      · intro e _ hne; exact ite_eq_right_iff.mpr fun h => absurd h.1.symm hne
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hX_ball_j]
    unfold empH mismatchBallH
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (by positivity)
    set q1 : Prop := P (runL d l n f j.val * postRunL d l n f j.val) (f j)
    set q2 : Prop := P (((((((List.finRange n).map f).drop (j.val + 1) ++ ((List.finRange n).map f).take j.val).filter
      (fun a => decide (a ∈ edgeBall d l R (f j).1))).reverse).map (step d l)).prod) (f j)
    change |(if q1 then (1 : ℝ) else 0) - (if q2 then (1 : ℝ) else 0)| ≤ if (q1 ↔ q2) then (0 : ℝ) else 1
    by_cases hp1 : q1 <;> by_cases hp2 : q2 <;>
      simp only [hp1, hp2, iff_true, iff_false, not_true_eq_false, ↓reduceIte] <;> norm_num
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4⟩

private lemma seqAvg_mismatchBallH_le {d l : ℕ} (hd : 3 ≤ d) {β M C_p c_lam_lo : ℝ}
    (hβ : 1 ≤ β) (hSpec : WindowParamsSpec d l hd β M C_p c_lam_lo)
    (P : Equiv.Perm (X d l) → E d l → Prop) [∀ σ e, Decidable (P σ e)]
    (hloc : ∀ (σ σ' : Equiv.Perm (X d l)) (e : E d l),
      (∀ j : ℕ, j ≤ a_loc l →
        (σ : X d l → X d l)^[j] e.1 = (σ' : X d l → X d l)^[j] e.1 ∧
        (σ : X d l → X d l)^[j] (e.1 + eVecT d (l + 3) e.2) =
          (σ' : X d l → X d l)^[j] (e.1 + eVecT d (l + 3) e.2)) →
      (P σ e ↔ P σ' e)) :
    seqAvg d l β (mismatchBallH d l (R_ball_param l) β P) ≤ 1 / (k_param d l : ℝ) := by
  let R := R_ball_param l
  have hd1 : 1 ≤ d := by omega
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hβ_pos : 0 < β := by linarith
  have hE_card : (Fintype.card (E d l) : ℝ) = (d : ℝ) * (V d l : ℝ) := by rw [card_E]; push_cast; ring
  have hE_pos : (0 : ℝ) < (Fintype.card (E d l) : ℝ) := by rw [hE_card]; positivity
  have hball_e : ∀ e : E d l,
      seqAvg d l β (fun n f =>
        if (P (endpL d l n f) e ↔
            P ((((((List.finRange n).map f).filter (fun a => decide (a ∈ edgeBall d l R e.1))).reverse).map (step d l)).prod) e)
        then (0 : ℝ) else 1) ≤ 1 / (k_param d l : ℝ) := fun e => by
    have hrev_eq :
        seqAvg d l β (fun n f =>
          if (P (endpL d l n f) e ↔
              P ((((((List.finRange n).map f).filter (fun a => decide (a ∈ edgeBall d l R e.1))).reverse).map (step d l)).prod) e)
          then (0 : ℝ) else 1) =
        seqAvg d l β (fun n w =>
          if (P (net d l n w) e ↔ P (((subseqIn (edgeBall d l R e.1) n w).map (step d l)).prod) e)
          then (0 : ℝ) else 1) := by
      rw [← seqAvg_rev d l β]
      refine congrArg (seqAvg d l β) (funext fun n => funext fun w => ?_)
      have hnet : endpL d l n (fun j : Fin n => w j.rev) = net d l n w := by
        rw [endpL_eq_net_rev]; congr 1; funext j; simp
      have hsub : ((((List.finRange n).map (fun j : Fin n => w j.rev)).filter (fun a => decide (a ∈ edgeBall d l R e.1))).reverse) =
          subseqIn (edgeBall d l R e.1) n w := by
        unfold subseqIn; rw [← List.filter_reverse]; congr 1
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        simp only [List.length_map, List.length_finRange] at h2
        simp only [List.getElem_reverse, List.getElem_map, List.getElem_finRange, List.length_map, List.length_finRange]
        congr 1; ext; simp [Fin.rev]; omega
      rw [hnet, hsub]
    rw [hrev_eq]
    exact (prob_local_ne_ball_le hβ_pos.le hSpec.hfit P hloc e).trans hSpec.hball_err
  have hpalm_M : seqAvg d l β (mismatchBallH d l R β P) =
      (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
        seqAvg d l β (fun m g =>
          if (P (endpL d l m g) e ↔
              P ((((((List.finRange m).map g).filter (fun a => decide (a ∈ edgeBall d l R e.1))).reverse).map (step d l)).prod) e)
          then (0 : ℝ) else 1) := by
    unfold mismatchBallH
    rw [seqAvg_mul_const]
    have hsM : Summable (fun n : ℕ => β ^ n / (n.factorial : ℝ) *
        ∑ f : Fin n → E d l, ∑ j : Fin n,
          if (P (runL d l n f j.val * postRunL d l n f j.val) (f j) ↔
              P (((((((List.finRange n).map f).drop (j.val + 1) ++ ((List.finRange n).map f).take j.val).filter
                (fun a => decide (a ∈ edgeBall d l R (f j).1))).reverse).map (step d l)).prod) (f j))
          then (0 : ℝ) else 1) :=
      summable_seqAvg_of_pow_bound d l β _ zero_le_one (by norm_num : (0 : ℝ) ≤ 2) fun n f => by
        calc |∑ j : Fin n, _| ≤ ∑ _j : Fin n, (1 : ℝ) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num)
          _ = (n : ℝ) := by simp
          _ ≤ 1 * (2 : ℝ) ^ n := by rw [one_mul]; exact nat_le_two_pow n
    have hinner : ∀ m : ℕ,
        (∑ f : Fin (m + 1) → E d l, ∑ j : Fin (m + 1),
          if (P (runL d l (m + 1) f j.val * postRunL d l (m + 1) f j.val) (f j) ↔
              P (((((((List.finRange (m + 1)).map f).drop (j.val + 1) ++ ((List.finRange (m + 1)).map f).take j.val).filter
                (fun a => decide (a ∈ edgeBall d l R (f j).1))).reverse).map (step d l)).prod) (f j))
          then (0 : ℝ) else 1) =
        ((m + 1 : ℕ) : ℝ) * ∑ g : Fin m → E d l, ∑ e : E d l,
          if (P (endpL d l m g) e ↔
              P ((((((List.finRange m).map g).filter (fun a => decide (a ∈ edgeBall d l R e.1))).reverse).map (step d l)).prod) e)
          then (0 : ℝ) else 1 := fun m => by
      rw [Finset.sum_comm]
      have hj_eq : ∀ j : Fin (m + 1),
          (∑ f : Fin (m + 1) → E d l,
            if (P (runL d l (m + 1) f j.val * postRunL d l (m + 1) f j.val) (f j) ↔
                P (((((((List.finRange (m + 1)).map f).drop (j.val + 1) ++ ((List.finRange (m + 1)).map f).take j.val).filter
                  (fun a => decide (a ∈ edgeBall d l R (f j).1))).reverse).map (step d l)).prod) (f j))
            then (0 : ℝ) else 1) =
          ∑ g : Fin m → E d l, ∑ e : E d l,
            if (P (endpL d l m g) e ↔
                P ((((((List.finRange m).map g).filter (fun a => decide (a ∈ edgeBall d l R e.1))).reverse).map (step d l)).prod) e)
            then (0 : ℝ) else 1 := fun j => by
        have hlist_rot : ∀ f : Fin (m + 1) → E d l,
            ((List.finRange (m + 1)).map f).drop (j.val + 1) ++ ((List.finRange (m + 1)).map f).take j.val =
              (List.finRange m).map (rotDropFun j f) := fun f => by
          refine List.ext_getElem ?_ ?_
          · simp; omega
          · intro i h1 h2
            have hlen_d : (((List.finRange (m + 1)).map f).drop (j.val + 1)).length = m - j.val := by simp
            have hi_m : i < m := by simpa using h2
            simp only [List.getElem_map, List.getElem_finRange]
            by_cases hlt : i < m - j.val
            · rw [List.getElem_append_left (by omega)]
              simp only [List.getElem_drop, List.getElem_map, List.getElem_finRange]
              dsimp only [rotDropFun]; simp only [hlt, ↓reduceDIte, Fin.cast_mk]
            · rw [List.getElem_append_right (by omega)]
              simp only [List.getElem_take, List.getElem_map, List.getElem_finRange, hlen_d]
              dsimp only [rotDropFun]; simp only [hlt, ↓reduceDIte, Fin.cast_mk]
        simp_rw [runL_mul_postRunL_eq_endpL_rotDrop j, hlist_rot]
        have hbij := Equiv.sum_comp (rotDropEquiv j)
          (fun p : E d l × (Fin m → E d l) =>
            if (P (endpL d l m p.2) p.1 ↔
                P ((((((List.finRange m).map p.2).filter (fun a => decide (a ∈ edgeBall d l R p.1.1))).reverse).map (step d l)).prod) p.1)
            then (0 : ℝ) else 1)
        rw [Fintype.sum_prod_type_right] at hbij
        rw [← hbij]
        exact Finset.sum_congr rfl fun _ _ => rfl
      simp_rw [hj_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hstep : seqAvg d l β (fun n f => ∑ j : Fin n,
          if (P (runL d l n f j.val * postRunL d l n f j.val) (f j) ↔
              P (((((((List.finRange n).map f).drop (j.val + 1) ++ ((List.finRange n).map f).take j.val).filter
                (fun a => decide (a ∈ edgeBall d l R (f j).1))).reverse).map (step d l)).prod) (f j))
          then (0 : ℝ) else 1) =
        β * ∑ e : E d l, seqAvg d l β (fun m g =>
          if (P (endpL d l m g) e ↔
              P ((((((List.finRange m).map g).filter (fun a => decide (a ∈ edgeBall d l R e.1))).reverse).map (step d l)).prod) e)
          then (0 : ℝ) else 1) := by
      have h1 : seqAvg d l β (fun n f => ∑ j : Fin n,
            if (P (runL d l n f j.val * postRunL d l n f j.val) (f j) ↔
                P (((((((List.finRange n).map f).drop (j.val + 1) ++ ((List.finRange n).map f).take j.val).filter
                  (fun a => decide (a ∈ edgeBall d l R (f j).1))).reverse).map (step d l)).prod) (f j))
            then (0 : ℝ) else 1) =
          β * seqAvg d l β (fun m g => ∑ e : E d l,
            if (P (endpL d l m g) e ↔
                P ((((((List.finRange m).map g).filter (fun a => decide (a ∈ edgeBall d l R e.1))).reverse).map (step d l)).prod) e)
            then (0 : ℝ) else 1) := by
        unfold seqAvg
        rw [hsM.tsum_eq_zero_add]
        simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero, mul_zero, zero_add]
        simp_rw [hinner]
        have hterm : ∀ m : ℕ, β ^ (m + 1) / ((m + 1).factorial : ℝ) *
            (((m + 1 : ℕ) : ℝ) * ∑ g : Fin m → E d l, ∑ e : E d l,
              if (P (endpL d l m g) e ↔
                  P ((((((List.finRange m).map g).filter (fun a => decide (a ∈ edgeBall d l R e.1))).reverse).map (step d l)).prod) e)
              then (0 : ℝ) else 1) =
            β * (β ^ m / (m.factorial : ℝ) * ∑ g : Fin m → E d l, ∑ e : E d l,
              if (P (endpL d l m g) e ↔
                  P ((((((List.finRange m).map g).filter (fun a => decide (a ∈ edgeBall d l R e.1))).reverse).map (step d l)).prod) e)
              then (0 : ℝ) else 1) := fun m => by
          rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          field_simp [hm1, hfm]
        simp_rw [hterm, tsum_mul_left]; ring
      rw [h1, seqAvg_fin_sum_of_pow d l β (Finset.univ : Finset (E d l)) _ zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
        (fun e _ m g => by
          have h01 : |if (P (endpL d l m g) e ↔
              P ((((((List.finRange m).map g).filter (fun a => decide (a ∈ edgeBall d l R e.1))).reverse).map (step d l)).prod) e)
              then (0 : ℝ) else 1| ≤ 1 := by split_ifs <;> norm_num
          exact h01.trans (by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]))]
    rw [hstep, hE_card]
    field_simp [hβ_pos.ne', hd_pos.ne', hV_pos.ne']
  rw [hpalm_M]
  calc (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l, _
      ≤ (1 / (Fintype.card (E d l) : ℝ)) * ∑ _e : E d l, (1 / (k_param d l : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hball_e e) (by positivity)
    _ = 1 / (k_param d l : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hE_pos.ne', one_mul]

private lemma seqAvg_empH_sub_ball_sq_le {d l : ℕ} (hd : 3 ≤ d) {β M C_p c_lam_lo : ℝ}
    (hβ : 1 ≤ β) (hSpec : WindowParamsSpec d l hd β M C_p c_lam_lo)
    (P : Equiv.Perm (X d l) → E d l → Prop) [∀ σ e, Decidable (P σ e)]
    (hloc : ∀ (σ σ' : Equiv.Perm (X d l)) (e : E d l),
      (∀ j : ℕ, j ≤ a_loc l →
        (σ : X d l → X d l)^[j] e.1 = (σ' : X d l → X d l)^[j] e.1 ∧
        (σ : X d l → X d l)^[j] (e.1 + eVecT d (l + 3) e.2) =
          (σ' : X d l → X d l)^[j] (e.1 + eVecT d (l + 3) e.2)) →
      (P σ e ↔ P σ' e)) :
    seqAvg d l β (fun n f => (empH d l β P n f - empBallH d l (R_ball_param l) β P n f) ^ 2) ≤
      2 / (k_param d l : ℝ) + 4 / (β * (d : ℝ) * (V d l : ℝ)) := by
  let R := R_ball_param l
  have hd1 : 1 ≤ d := by omega
  have hR1 : 1 ≤ R := by have := hSpec.hR_ge8; omega
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hβ_pos : 0 < β := by linarith
  let lam0 : ℝ := β * (d : ℝ) * (V d l : ℝ)
  have hlam0_pos : 0 < lam0 := by positivity
  have hM_le := seqAvg_mismatchBallH_le hd hβ hSpec P hloc
  have hpt : ∀ n f, (empH d l β P n f - empBallH d l R β P n f) ^ 2 ≤
      2 * mismatchBallH d l R β P n f + 4 * (((n : ℝ) - lam0) ^ 2 / lam0 ^ 2) := fun n f => by
    rcases empH_and_empBallH_bounds hd1 hR1 hβ_pos P n f with ⟨h1a, h1b, h2a, h2b, h3a, _, hdiff⟩
    have hab : |empH d l β P n f - empBallH d l R β P n f| ≤ (n : ℝ) / lam0 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    by_cases hle : (n : ℝ) ≤ 2 * lam0
    · have hratio : (n : ℝ) / lam0 ≤ 2 := (div_le_iff₀ hlam0_pos).mpr (by linarith)
      have hsq : (empH d l β P n f - empBallH d l R β P n f) ^ 2 ≤ 2 * |empH d l β P n f - empBallH d l R β P n f| := by
        rw [← sq_abs]
        calc |empH d l β P n f - empBallH d l R β P n f| ^ 2
            = |empH d l β P n f - empBallH d l R β P n f| * |empH d l β P n f - empBallH d l R β P n f| := sq _
          _ ≤ ((n : ℝ) / lam0) * |empH d l β P n f - empBallH d l R β P n f| := mul_le_mul_of_nonneg_right hab (abs_nonneg _)
          _ ≤ 2 * |empH d l β P n f - empBallH d l R β P n f| := mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
      linarith [show 0 ≤ 4 * (((n : ℝ) - lam0) ^ 2 / lam0 ^ 2) by positivity]
    · have hgt : 2 * lam0 < (n : ℝ) := not_le.mp hle
      have hsq : (empH d l β P n f - empBallH d l R β P n f) ^ 2 ≤ ((n : ℝ) / lam0) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
      have h4 : ((n : ℝ) / lam0) ^ 2 ≤ 4 * (((n : ℝ) - lam0) ^ 2 / lam0 ^ 2) := by
        rw [div_pow, mul_div_assoc']; refine div_le_div_of_nonneg_right ?_ (sq_nonneg lam0); nlinarith
      linarith
  have hB : 0 ≤ 4 / lam0 ^ 2 + 8 / lam0 + 4 := by positivity
  have h1lam_nn : 0 ≤ 1 / lam0 := by positivity
  have h2lam_nn : 0 ≤ 1 / lam0 ^ 2 := by positivity
  have h14 : ∀ n : ℕ, (1 : ℝ) ≤ (4 : ℝ) ^ n := fun n => one_le_pow₀ (by norm_num)
  have h24 : ∀ n : ℕ, (n : ℝ) ≤ (4 : ℝ) ^ n := fun n => (nat_le_two_pow n).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
  have hbd_M : ∀ n f, |2 * mismatchBallH d l R β P n f| ≤ (4 / lam0 ^ 2 + 8 / lam0 + 4) * (4 : ℝ) ^ n := fun n f => by
    rcases empH_and_empBallH_bounds hd1 hR1 hβ_pos P n f with ⟨_, _, _, _, h3a, h3b, _⟩
    change mismatchBallH d l R β P n f ≤ (n : ℝ) / lam0 at h3b
    rw [abs_of_nonneg (by positivity)]
    have hdiv1 : (n : ℝ) / lam0 ≤ (1 / lam0) * (4 : ℝ) ^ n := by rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (h24 n) hlam0_pos.le
    have hcoef : 2 * (1 / lam0) ≤ 4 / lam0 ^ 2 + 8 / lam0 + 4 := by
      have h41 : 4 / lam0 ^ 2 = 4 * (1 / lam0 ^ 2) := by ring
      have h81 : 8 / lam0 = 8 * (1 / lam0) := by ring
      linarith
    have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ n := by positivity
    nlinarith
  have hbd_N : ∀ (n : ℕ) (_ : Fin n → E d l), |4 * (((n : ℝ) - lam0) ^ 2 / lam0 ^ 2)| ≤ (4 / lam0 ^ 2 + 8 / lam0 + 4) * (4 : ℝ) ^ n := fun n _ => by
    rw [abs_of_nonneg (by positivity)]
    have hn2 : ((n : ℝ) - lam0) ^ 2 / lam0 ^ 2 ≤ (n : ℝ) ^ 2 / lam0 ^ 2 + 1 := by
      rw [← div_add_same (sq_pos_of_pos hlam0_pos).ne']
      exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (sq_nonneg _)
    have hdiv2 : (n : ℝ) ^ 2 / lam0 ^ 2 ≤ (1 / lam0 ^ 2) * (4 : ℝ) ^ n := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (nat_sq_le_four_pow n) (sq_nonneg _)
    have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ n := by positivity
    have h41 : 4 / lam0 ^ 2 = 4 * (1 / lam0 ^ 2) := by ring
    have h81 : 8 / lam0 = 8 * (1 / lam0) := by ring
    nlinarith [h14 n]
  have hmo := seqAvg_mono_of_pow d l hβ_pos.le (by positivity : 0 ≤ 2 * (4 / lam0 ^ 2 + 8 / lam0 + 4)) (by norm_num : (0 : ℝ) ≤ 4)
    (fun n f => by
      rcases empH_and_empBallH_bounds hd1 hR1 hβ_pos P n f with ⟨h1a, h1b, h2a, h2b, _, _, _⟩
      change empH d l β P n f ≤ (n : ℝ) / lam0 at h1b
      change empBallH d l R β P n f ≤ (n : ℝ) / lam0 at h2b
      rw [abs_of_nonneg (sq_nonneg _)]
      have hab : |empH d l β P n f - empBallH d l R β P n f| ≤ (n : ℝ) / lam0 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsq : (empH d l β P n f - empBallH d l R β P n f) ^ 2 ≤ (n : ℝ) ^ 2 / lam0 ^ 2 := by
        rw [← sq_abs, ← div_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
      have hdiv2 : (n : ℝ) ^ 2 / lam0 ^ 2 ≤ (1 / lam0 ^ 2) * (4 : ℝ) ^ n := by
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (nat_sq_le_four_pow n) (sq_nonneg _)
      have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ n := by positivity
      have h41 : 4 / lam0 ^ 2 = 4 * (1 / lam0 ^ 2) := by ring
      have h81 : 8 / lam0 = 8 * (1 / lam0) := by ring
      nlinarith [h14 n])
    (fun n f => (abs_add_le _ _).trans (by linarith [hbd_M n f, hbd_N n f]))
    hpt
  rw [seqAvg_add_of_pow d l β hB (by norm_num : (0 : ℝ) ≤ 4) hbd_M hbd_N,
    seqAvg_mul_const, seqAvg_mul_const, seqAvg_rel_count_var hd1 hβ_pos] at hmo
  have hstep : 2 * seqAvg d l β (mismatchBallH d l R β P) + 4 * (1 / lam0) ≤ 2 * (1 / (k_param d l : ℝ)) + 4 * (1 / lam0) := by
    exact add_le_add (mul_le_mul_of_nonneg_left hM_le (by norm_num : (0 : ℝ) ≤ 2)) le_rfl
  exact hmo.trans (hstep.trans_eq (by ring))

private lemma muBallH_bounds {d l R : ℕ} (hR1 : 1 ≤ R) {β : ℝ} (hβ : 0 < β)
    (P : Equiv.Perm (X d l) → E d l → Prop) [∀ σ e, Decidable (P σ e)] (e : E d l) :
    0 ≤ muBallH d l R β P e ∧ muBallH d l R β P e ≤ β := by
  unfold muBallH
  have hle_n : ∀ n f, |phiBallH d l P e (subseqIn (edgeBall d l R e.1) n f)| ≤ 1 * (2 : ℝ) ^ n := fun n f => by
    have hb := phiBallH_bounds P e (subseqIn (edgeBall d l R e.1) n f)
    rw [abs_of_nonneg hb.1, one_mul]
    rw [subseqIn_edgeBall_filter_eq hR1 e n f] at hb
    exact hb.2.trans ((Nat.cast_le.mpr ((List.length_filter_le _ _).trans (by simp))).trans (nat_le_two_pow n))
  constructor
  · exact (seqAvg_const d l β 0).symm.trans_le (seqAvg_mono_of_pow d l hβ.le zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
      (fun _ _ => by simp) hle_n (fun n f => (phiBallH_bounds P e _).1))
  · calc seqAvg d l β (fun n f => phiBallH d l P e (subseqIn (edgeBall d l R e.1) n f))
        ≤ seqAvg d l β (fun n f => ((subseqIn ({e} : Finset (E d l)) n f).length : ℝ)) :=
          seqAvg_mono_of_pow (φ := fun n f => phiBallH d l P e (subseqIn (edgeBall d l R e.1) n f))
            (ψ := fun n f => ((subseqIn ({e} : Finset (E d l)) n f).length : ℝ))
            d l hβ.le zero_le_one (by norm_num : (0 : ℝ) ≤ 2) hle_n
            (fun n f => by
              rw [Nat.abs_cast, one_mul]; unfold subseqIn
              exact (Nat.cast_le.mpr ((List.length_filter_le _ _).trans (by simp))).trans (nat_le_two_pow n))
            (fun n f => by rw [← subseqIn_edgeBall_filter_eq hR1 e n f]; exact (phiBallH_bounds P e _).2)
      _ = β := seqAvg_edge_count_eq d l β e

private lemma muBallAvgH_sub_sq_le {d l : ℕ} (hd : 3 ≤ d) {β M C_p c_lam_lo μ_P : ℝ}
    (hβ : 1 ≤ β) (hSpec : WindowParamsSpec d l hd β M C_p c_lam_lo)
    (P : Equiv.Perm (X d l) → E d l → Prop) [∀ σ e, Decidable (P σ e)]
    (hloc : ∀ (σ σ' : Equiv.Perm (X d l)) (e : E d l),
      (∀ j : ℕ, j ≤ a_loc l →
        (σ : X d l → X d l)^[j] e.1 = (σ' : X d l → X d l)^[j] e.1 ∧
        (σ : X d l → X d l)^[j] (e.1 + eVecT d (l + 3) e.2) =
          (σ' : X d l → X d l)^[j] (e.1 + eVecT d (l + 3) e.2)) →
      (P σ e ↔ P σ' e))
    (hmean : ∀ e : E d l, avg d l β (fun σ => if P σ e then (1 : ℝ) else 0) = μ_P) :
    (muBallAvgH d l (R_ball_param l) β P - μ_P) ^ 2 ≤ 1 / (k_param d l : ℝ) := by
  let R := R_ball_param l
  have hd1 : 1 ≤ d := by omega
  have hR1 : 1 ≤ R := by have := hSpec.hR_ge8; omega
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hβ_pos : 0 < β := by linarith
  have hk_pos : (0 : ℝ) < (k_param d l : ℝ) := Nat.cast_pos.mpr (by have := hSpec.hk_ge16; omega)
  let lam0 : ℝ := β * (d : ℝ) * (V d l : ℝ)
  have hlam0_pos : 0 < lam0 := by positivity
  have hE_card : (Fintype.card (E d l) : ℝ) = (d : ℝ) * (V d l : ℝ) := by rw [card_E]; push_cast; ring
  have hE_empH : seqAvg d l β (empH d l β P) = μ_P := by
    unfold empH
    rw [seqAvg_mul_const, seqAvg_palm_one β (fun e σ => if P σ e then (1 : ℝ) else 0) zero_le_one
      (fun _ _ => by split_ifs <;> norm_num)]
    simp_rw [hmean]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hE_card]
    field_simp [hβ_pos.ne', hd_pos.ne', hV_pos.ne']
  have hE_Xball : seqAvg d l β (empBallH d l R β P) = muBallAvgH d l R β P := by
    unfold empBallH muBallAvgH muBallH
    rw [seqAvg_mul_const, seqAvg_fin_sum_of_pow d l β (Finset.univ : Finset (E d l)) _ zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
      (fun e _ n f => by
        have hb := phiBallH_bounds P e (subseqIn (edgeBall d l R e.1) n f)
        rw [abs_of_nonneg hb.1, one_mul]
        rw [subseqIn_edgeBall_filter_eq hR1 e n f] at hb
        exact hb.2.trans ((Nat.cast_le.mpr ((List.length_filter_le _ _).trans (by simp))).trans (nat_le_two_pow n)))]
  have hB1 : 0 ≤ 2 / lam0 := by positivity
  have hbd_all : ∀ n f, |empBallH d l R β P n f| ≤ (2 / lam0) * (2 : ℝ) ^ n ∧
      |empH d l β P n f| ≤ (2 / lam0) * (2 : ℝ) ^ n ∧
      |empBallH d l R β P n f - empH d l β P n f| ≤ (2 / lam0) * (2 : ℝ) ^ n ∧
      |mismatchBallH d l R β P n f| ≤ (2 / lam0) * (2 : ℝ) ^ n := fun n f => by
    rcases empH_and_empBallH_bounds hd1 hR1 hβ_pos P n f with ⟨h1a, h1b, h2a, h2b, h3a, h3b, _⟩
    have hn2 : (n : ℝ) / lam0 ≤ (2 / lam0) * (2 : ℝ) ^ n := by
      have h1 := div_le_div_of_nonneg_right (nat_le_two_pow n) hlam0_pos.le
      have hp : (0 : ℝ) ≤ (2 : ℝ) ^ n / lam0 := by positivity
      have h2 : (2 : ℝ) ^ n / lam0 ≤ (2 / lam0) * (2 : ℝ) ^ n := by
        linarith [show (2 / lam0) * (2 : ℝ) ^ n = 2 * ((2 : ℝ) ^ n / lam0) by ring]
      linarith
    exact ⟨by rw [abs_of_nonneg h2a]; linarith, by rw [abs_of_nonneg h1a]; linarith,
      (abs_le.mpr ⟨by linarith, by linarith⟩).trans hn2, by rw [abs_of_nonneg h3a]; linarith⟩
  have hsub : muBallAvgH d l R β P - μ_P = seqAvg d l β (fun n f => empBallH d l R β P n f - empH d l β P n f) := by
    rw [← hE_empH, ← hE_Xball]
    have hneg_eq : (fun n f => empBallH d l R β P n f - empH d l β P n f) =
        fun n f => empBallH d l R β P n f + (-1 : ℝ) * empH d l β P n f := by funext n f; ring
    rw [hneg_eq, seqAvg_add_of_pow d l β hB1 (by norm_num : (0 : ℝ) ≤ 2) (fun n f => (hbd_all n f).1)
      (fun n f => by rw [abs_mul, abs_neg, abs_one, one_mul]; exact (hbd_all n f).2.1), seqAvg_mul_const]; ring
  have hM_le := seqAvg_mismatchBallH_le hd hβ hSpec P hloc
  have hpos := seqAvg_mono_of_pow d l hβ_pos.le hB1 (by norm_num : (0 : ℝ) ≤ 2)
    (fun n f => (hbd_all n f).2.2.1) (fun n f => (hbd_all n f).2.2.2)
    (fun n f => (le_abs_self _).trans (by rw [abs_sub_comm]; exact (empH_and_empBallH_bounds hd1 hR1 hβ_pos P n f).2.2.2.2.2.2))
  have hneg := seqAvg_mono_of_pow d l hβ_pos.le hB1 (by norm_num : (0 : ℝ) ≤ 2)
    (fun n f => by rw [abs_sub_comm]; exact (hbd_all n f).2.2.1) (fun n f => (hbd_all n f).2.2.2)
    (fun n f => (le_abs_self _).trans (empH_and_empBallH_bounds hd1 hR1 hβ_pos P n f).2.2.2.2.2.2)
  have hneg_eq : seqAvg d l β (fun n f => empH d l β P n f - empBallH d l R β P n f) =
      -seqAvg d l β (fun n f => empBallH d l R β P n f - empH d l β P n f) := by
    have : (fun n f => empH d l β P n f - empBallH d l R β P n f) =
        fun n f => (-1 : ℝ) * (empBallH d l R β P n f - empH d l β P n f) := by funext n f; ring
    rw [this, seqAvg_mul_const]; ring
  rw [hneg_eq] at hneg
  have hab_diff : |muBallAvgH d l R β P - μ_P| ≤ 1 / (k_param d l : ℝ) := by
    rw [hsub]; exact (abs_le.mpr ⟨by linarith, hpos⟩).trans hM_le
  have hk1 : (1 : ℝ) ≤ (k_param d l : ℝ) := by exact_mod_cast (by have := hSpec.hk_ge16; omega : 1 ≤ k_param d l)
  have hinv_le1 : 1 / (k_param d l : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk1
  calc (muBallAvgH d l R β P - μ_P) ^ 2 = |muBallAvgH d l R β P - μ_P| ^ 2 := (sq_abs _).symm
    _ ≤ (1 / (k_param d l : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab_diff 2
    _ ≤ 1 / (k_param d l : ℝ) := by nlinarith [div_nonneg zero_le_one hk_pos.le]

private lemma seqAvg_empBallH_var_le {d l : ℕ} (hd : 3 ≤ d) {β M C_p c_lam_lo : ℝ}
    (hβ : 1 ≤ β) (hSpec : WindowParamsSpec d l hd β M C_p c_lam_lo)
    (P : Equiv.Perm (X d l) → E d l → Prop) [∀ σ e, Decidable (P σ e)] :
    seqAvg d l β (fun n f => (empBallH d l (R_ball_param l) β P n f - muBallAvgH d l (R_ball_param l) β P) ^ 2) ≤
      4 * (2 : ℝ) ^ d / (k_param d l : ℝ) := by
  let R := R_ball_param l
  have hd1 : 1 ≤ d := by omega
  have hR1 : 1 ≤ R := by have := hSpec.hR_ge8; omega
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hβ_pos : 0 < β := by linarith
  have hk_pos : (0 : ℝ) < (k_param d l : ℝ) := Nat.cast_pos.mpr (by have := hSpec.hk_ge16; omega)
  let lam0 : ℝ := β * (d : ℝ) * (V d l : ℝ)
  have hE_card : (Fintype.card (E d l) : ℝ) = (d : ℝ) * (V d l : ℝ) := by rw [card_E]; push_cast; ring
  let ψ (e : E d l) (L : List (E d l)) : ℝ := phiBallH d l P e L - muBallH d l R β P e
  have hψ_bd : ∀ e L, |ψ e L| ≤ (1 + β) * (2 : ℝ) ^ L.length := fun e L => by
    dsimp only [ψ]
    have hb := phiBallH_bounds P e L
    have hm := muBallH_bounds hR1 hβ_pos P e
    have hl : (L.filter (fun a => decide (a = e))).length ≤ L.length := List.length_filter_le _ _
    calc |phiBallH d l P e L - muBallH d l R β P e|
        ≤ |phiBallH d l P e L| + |muBallH d l R β P e| := abs_sub _ _
      _ = phiBallH d l P e L + muBallH d l R β P e := by rw [abs_of_nonneg hb.1, abs_of_nonneg hm.1]
      _ ≤ (L.length : ℝ) + β := add_le_add (hb.2.trans (Nat.cast_le.mpr hl)) hm.2
      _ ≤ (2 : ℝ) ^ L.length + β * (2 : ℝ) ^ L.length := by
          exact add_le_add (nat_le_two_pow L.length) (le_mul_of_one_le_right hβ_pos.le (one_le_pow₀ (by norm_num)))
      _ = (1 + β) * (2 : ℝ) ^ L.length := by ring
  have hψ_zero : ∀ e : E d l, seqAvg d l β (fun n f => ψ e (subseqIn (edgeBall d l R e.1) n f)) = 0 := fun e => by
    dsimp only [ψ]
    have hneg : (fun n f => phiBallH d l P e (subseqIn (edgeBall d l R e.1) n f) - muBallH d l R β P e) =
        fun n f => phiBallH d l P e (subseqIn (edgeBall d l R e.1) n f) + (-muBallH d l R β P e) := by funext n f; ring
    rw [hneg, seqAvg_add_of_pow d l β (by positivity : 0 ≤ 1 + β) (by norm_num : (0 : ℝ) ≤ 2)
      (fun n f => by
        have hb := phiBallH_bounds P e (subseqIn (edgeBall d l R e.1) n f)
        rw [abs_of_nonneg hb.1]
        rw [subseqIn_edgeBall_filter_eq hR1 e n f] at hb
        have := hb.2.trans ((Nat.cast_le.mpr ((List.length_filter_le _ _).trans (by simp))).trans (nat_le_two_pow n))
        nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)])
      (fun n _ => by
        rw [abs_neg, abs_of_nonneg (muBallH_bounds hR1 hβ_pos P e).1]
        nlinarith [(muBallH_bounds hR1 hβ_pos P e).2, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]),
      seqAvg_const]
    unfold muBallH; ring
  have hψ_sq_le : ∀ e : E d l,
      seqAvg d l β (fun n f => (ψ e (subseqIn (edgeBall d l R e.1) n f)) ^ 2) ≤ β + β ^ 2 := fun e => by
    have hsub_eq : (fun n f => (ψ e (subseqIn (edgeBall d l R e.1) n f)) ^ 2) =
        fun n f => (phiBallH d l P e (subseqIn (edgeBall d l R e.1) n f)) ^ 2 +
          (-2 * muBallH d l R β P e) * phiBallH d l P e (subseqIn (edgeBall d l R e.1) n f) + (muBallH d l R β P e) ^ 2 := by
      funext n f; dsimp only [ψ]; ring
    rw [hsub_eq]
    have hB2 : 0 ≤ (1 + 2 * β + β ^ 2) := by positivity
    have hphi_le_n : ∀ n f, 0 ≤ phiBallH d l P e (subseqIn (edgeBall d l R e.1) n f) ∧
        phiBallH d l P e (subseqIn (edgeBall d l R e.1) n f) ≤ (n : ℝ) := fun n f => by
      have hb := phiBallH_bounds P e (subseqIn (edgeBall d l R e.1) n f)
      rw [subseqIn_edgeBall_filter_eq hR1 e n f] at hb
      exact ⟨hb.1, hb.2.trans (Nat.cast_le.mpr ((List.length_filter_le _ _).trans (by simp)))⟩
    have hm := muBallH_bounds hR1 hβ_pos P e
    rw [seqAvg_add_of_pow d l β hB2 (by norm_num : (0 : ℝ) ≤ 4)
        (fun n f => by
          have hp := hphi_le_n n f
          have h24 : (n : ℝ) ≤ (4 : ℝ) ^ n := (nat_le_two_pow n).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
          calc |(phiBallH d l P e (subseqIn (edgeBall d l R e.1) n f)) ^ 2 +
                (-2 * muBallH d l R β P e) * phiBallH d l P e (subseqIn (edgeBall d l R e.1) n f)|
              ≤ (phiBallH d l P e (subseqIn (edgeBall d l R e.1) n f)) ^ 2 +
                2 * muBallH d l R β P e * phiBallH d l P e (subseqIn (edgeBall d l R e.1) n f) := by
                  refine (abs_add_le _ _).trans (add_le_add (by rw [abs_of_nonneg (sq_nonneg _)]) ?_)
                  rw [abs_mul, neg_mul, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg hp.1]
            _ ≤ (n : ℝ) ^ 2 + 2 * β * (n : ℝ) := by nlinarith
            _ ≤ (1 + 2 * β + β ^ 2) * (4 : ℝ) ^ n := by
                nlinarith [nat_sq_le_four_pow n, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := n), sq_nonneg β])
        (fun n _ => by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := n)]),
      seqAvg_add_of_pow d l β hB2 (by norm_num : (0 : ℝ) ≤ 4)
        (fun n f => by have hp := hphi_le_n n f; rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [nat_sq_le_four_pow n, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := n), sq_nonneg β])
        (fun n f => by
          have hp := hphi_le_n n f; rw [abs_mul, neg_mul, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg hp.1]
          have h24 : (n : ℝ) ≤ (4 : ℝ) ^ n := (nat_le_two_pow n).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
          nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := n), sq_nonneg β]),
      seqAvg_mul_const, seqAvg_const]
    have hphi_sq_le : seqAvg d l β (fun n f => (phiBallH d l P e (subseqIn (edgeBall d l R e.1) n f)) ^ 2) ≤ β + β ^ 2 := by
      rw [← seqAvg_edge_count_sq d l β e]
      exact seqAvg_mono_of_pow d l hβ_pos.le zero_le_one (by norm_num : (0 : ℝ) ≤ 4)
        (fun n f => by rw [abs_of_nonneg (sq_nonneg _), one_mul]; nlinarith [hphi_le_n n f, nat_sq_le_four_pow n])
        (fun n f => by
          rw [abs_of_nonneg (sq_nonneg _), one_mul]
          have hl : ((subseqIn ({e} : Finset (E d l)) n f).length : ℝ) ≤ (n : ℝ) :=
            Nat.cast_le.mpr ((List.length_filter_le _ _).trans (by simp))
          nlinarith [nat_sq_le_four_pow n])
        (fun n f => by
          have hb := phiBallH_bounds P e (subseqIn (edgeBall d l R e.1) n f)
          rw [subseqIn_edgeBall_filter_eq hR1 e n f] at hb; exact pow_le_pow_left₀ hb.1 hb.2 2)
    change seqAvg d l β (fun n f => (phiBallH d l P e (subseqIn (edgeBall d l R e.1) n f)) ^ 2) +
        -2 * muBallH d l R β P e * muBallH d l R β P e + muBallH d l R β P e ^ 2 ≤ β + β ^ 2
    nlinarith [sq_nonneg (muBallH d l R β P e)]
  have hexp : (fun n f => (empBallH d l R β P n f - muBallAvgH d l R β P) ^ 2) =
      fun n f => (1 / lam0 ^ 2) * ∑ p : E d l × E d l,
        ψ p.1 (subseqIn (edgeBall d l R p.1.1) n f) *
        ψ p.2 (subseqIn (edgeBall d l R p.2.1) n f) := by
    funext n f
    have hdiff : empBallH d l R β P n f - muBallAvgH d l R β P =
        (1 / lam0) * ∑ e : E d l, ψ e (subseqIn (edgeBall d l R e.1) n f) := by
      unfold empBallH muBallAvgH; dsimp only [ψ]; rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff, mul_pow, one_div_pow]; congr 1
    rw [sq, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  have hsub_len : ∀ (e : E d l) (n : ℕ) (f : Fin n → E d l), (subseqIn (edgeBall d l R e.1) n f).length ≤ n := fun e n f => by
    unfold subseqIn; exact (List.length_filter_le _ _).trans (by simp)
  have hψ_sq_bd : ∀ (e : E d l) (n : ℕ) (f : Fin n → E d l),
      (ψ e (subseqIn (edgeBall d l R e.1) n f)) ^ 2 ≤ (1 + β) ^ 2 * (4 : ℝ) ^ n := fun e n f => by
    have h1 := (hψ_bd e (subseqIn (edgeBall d l R e.1) n f)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hsub_len e n f)) (by positivity))
    have h4n : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    rw [← sq_abs]
    calc |ψ e (subseqIn (edgeBall d l R e.1) n f)| ^ 2 ≤ ((1 + β) * (2 : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (1 + β) ^ 2 * (4 : ℝ) ^ n := by rw [mul_pow, sq ((2 : ℝ) ^ n), h4n]
  have hψ_prod_bd : ∀ (p : E d l × E d l) (n : ℕ) (f : Fin n → E d l),
      |ψ p.1 (subseqIn (edgeBall d l R p.1.1) n f) * ψ p.2 (subseqIn (edgeBall d l R p.2.1) n f)| ≤
        (1 + β) ^ 2 * (4 : ℝ) ^ n := fun p n f => by
    rw [abs_mul]
    have h1 := (hψ_bd p.1 (subseqIn (edgeBall d l R p.1.1) n f)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hsub_len p.1 n f)) (by positivity))
    have h2 := (hψ_bd p.2 (subseqIn (edgeBall d l R p.2.1) n f)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hsub_len p.2 n f)) (by positivity))
    have h4n : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    calc _ ≤ ((1 + β) * (2 : ℝ) ^ n) * ((1 + β) * (2 : ℝ) ^ n) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (1 + β) ^ 2 * (4 : ℝ) ^ n := by rw [← h4n]; ring
  rw [hexp, seqAvg_mul_const,
    seqAvg_fin_sum_of_pow d l β (Finset.univ : Finset (E d l × E d l)) _ (by positivity : 0 ≤ (1 + β) ^ 2)
      (by norm_num : (0 : ℝ) ≤ 4) (fun p _ n f => hψ_prod_bd p n f)]
  have hcov_bd : ∀ p : E d l × E d l,
      seqAvg d l β (fun n f => ψ p.1 (subseqIn (edgeBall d l R p.1.1) n f) *
          ψ p.2 (subseqIn (edgeBall d l R p.2.1) n f)) ≤
        if LatticeNashFlows.torusDist d (l + 3) p.1.1 p.2.1 ≤ 2 * R + 2 then β + β ^ 2 else 0 := fun p => by
    by_cases hnear : LatticeNashFlows.torusDist d (l + 3) p.1.1 p.2.1 ≤ 2 * R + 2
    · simp only [hnear, ↓reduceIte]
      have hmo := seqAvg_mono_of_pow
        (φ := fun n f => ψ p.1 (subseqIn (edgeBall d l R p.1.1) n f) * ψ p.2 (subseqIn (edgeBall d l R p.2.1) n f))
        (ψ := fun n f => (1 / 2 : ℝ) * (ψ p.1 (subseqIn (edgeBall d l R p.1.1) n f)) ^ 2 +
          (1 / 2 : ℝ) * (ψ p.2 (subseqIn (edgeBall d l R p.2.1) n f)) ^ 2)
        d l hβ_pos.le (by positivity : 0 ≤ (1 + β) ^ 2) (by norm_num : (0 : ℝ) ≤ 4)
        (hψ_prod_bd p)
        (fun n f => by rw [abs_of_nonneg (by positivity)]; linarith [hψ_sq_bd p.1 n f, hψ_sq_bd p.2 n f])
        (fun n f => by nlinarith [sq_nonneg (ψ p.1 (subseqIn (edgeBall d l R p.1.1) n f) - ψ p.2 (subseqIn (edgeBall d l R p.2.1) n f))])
      rw [seqAvg_add_of_pow
          (φ := fun n f => (1 / 2 : ℝ) * (ψ p.1 (subseqIn (edgeBall d l R p.1.1) n f)) ^ 2)
          (ψ := fun n f => (1 / 2 : ℝ) * (ψ p.2 (subseqIn (edgeBall d l R p.2.1) n f)) ^ 2)
          d l β (by positivity : 0 ≤ (1 + β) ^ 2) (by norm_num : (0 : ℝ) ≤ 4)
          (fun n f => by rw [abs_of_nonneg (by positivity)]; linarith [hψ_sq_bd p.1 n f, sq_nonneg (ψ p.1 (subseqIn (edgeBall d l R p.1.1) n f))])
          (fun n f => by rw [abs_of_nonneg (by positivity)]; linarith [hψ_sq_bd p.2 n f, sq_nonneg (ψ p.2 (subseqIn (edgeBall d l R p.2.1) n f))]),
        seqAvg_mul_const, seqAvg_mul_const] at hmo
      linarith [hψ_sq_le p.1, hψ_sq_le p.2]
    · simp only [hnear, ↓reduceIte]
      have hdisj : Disjoint (edgeBall d l R p.1.1) (edgeBall d l R p.2.1) := edgeBall_disjoint_of_dist_gt (by omega)
      rw [seqAvg_disjoint_indep_of_pow hdisj β (ψ p.1) (ψ p.2) (by positivity) (by norm_num : (1 : ℝ) ≤ 2)
        (hψ_bd p.1) (hψ_bd p.2), hψ_zero p.1, zero_mul]
  have hsum_le : ∑ p : E d l × E d l,
      seqAvg d l β (fun n f => ψ p.1 (subseqIn (edgeBall d l R p.1.1) n f) *
          ψ p.2 (subseqIn (edgeBall d l R p.2.1) n f)) ≤
      (β + β ^ 2) * ((Fintype.card (E d l) : ℝ) * ((d : ℝ) * ((4 * R + 5 : ℕ) : ℝ) ^ d)) := by
    calc _ ≤ ∑ p : E d l × E d l, if LatticeNashFlows.torusDist d (l + 3) p.1.1 p.2.1 ≤ 2 * R + 2 then β + β ^ 2 else 0 :=
          Finset.sum_le_sum fun p _ => hcov_bd p
      _ = (β + β ^ 2) * ∑ e₁ : E d l, ∑ e₂ : E d l, if LatticeNashFlows.torusDist d (l + 3) e₁.1 e₂.1 ≤ 2 * R + 2 then (1 : ℝ) else 0 := by
          rw [← Fintype.sum_prod_type', Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      _ ≤ (β + β ^ 2) * ∑ _e₁ : E d l, ((d : ℝ) * ((4 * R + 5 : ℕ) : ℝ) ^ d) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e₁ _ => ?_) (by positivity)
          have hE2 : (∑ e₂ : E d l, if LatticeNashFlows.torusDist d (l + 3) e₁.1 e₂.1 ≤ 2 * R + 2 then (1 : ℝ) else 0) =
              (d : ℝ) * ((Finset.univ.filter fun y : X d l => LatticeNashFlows.torusDist d (l + 3) e₁.1 y ≤ 2 * R + 2).card : ℝ) := by
            rw [Fintype.sum_prod_type]
            have hinner : ∀ y : X d l, (∑ _dir : Fin d, if LatticeNashFlows.torusDist d (l + 3) e₁.1 y ≤ 2 * R + 2 then (1 : ℝ) else 0) =
                (d : ℝ) * (if LatticeNashFlows.torusDist d (l + 3) e₁.1 y ≤ 2 * R + 2 then (1 : ℝ) else 0) := fun y => by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            simp_rw [hinner, ← Finset.mul_sum]
            congr 1; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hE2]
          have hcd : ((Finset.univ.filter fun y : X d l => LatticeNashFlows.torusDist d (l + 3) e₁.1 y ≤ 2 * R + 2).card : ℝ) ≤
              ((4 * R + 5 : ℕ) : ℝ) ^ d := by
            have h1 := card_dist_le d l (2 * R + 2) e₁.1
            have h2 : 2 * (2 * R + 2) + 1 = 4 * R + 5 := by omega
            rw [h2] at h1; exact_mod_cast h1
          exact mul_le_mul_of_nonneg_left hcd (by positivity)
      _ = (β + β ^ 2) * ((Fintype.card (E d l) : ℝ) * ((d : ℝ) * ((4 * R + 5 : ℕ) : ℝ) ^ d)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h4R5 : ((4 * R + 5 : ℕ) : ℝ) ^ d ≤ (2 : ℝ) ^ d * ((4 * R + 1 : ℕ) : ℝ) ^ d := by
    rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ d
    have hR8 : 8 ≤ R := hSpec.hR_ge8; exact_mod_cast (by omega : 4 * R + 5 ≤ 2 * (4 * R + 1))
  have hβ_ratio : (β + β ^ 2) / β ^ 2 ≤ 2 := by rw [div_le_iff₀ (sq_pos_of_pos hβ_pos)]; nlinarith
  calc (1 / lam0 ^ 2) * ∑ p : E d l × E d l, _
      ≤ (1 / lam0 ^ 2) * ((β + β ^ 2) * ((Fintype.card (E d l) : ℝ) * ((d : ℝ) * ((4 * R + 5 : ℕ) : ℝ) ^ d))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((β + β ^ 2) / β ^ 2) * (((4 * R + 5 : ℕ) : ℝ) ^ d / (V d l : ℝ)) := by
        rw [hE_card]; dsimp only [lam0]; field_simp [hβ_pos.ne', hd_pos.ne', hV_pos.ne']
    _ ≤ 2 * ((2 : ℝ) ^ d * (((4 * R + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ))) := by
        refine mul_le_mul hβ_ratio ?_ (by positivity) (by norm_num)
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h4R5 hV_pos.le
    _ ≤ 2 * ((2 : ℝ) ^ d * (1 / (k_param d l : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSpec.hball_ovl (by positivity)) (by norm_num)
    _ ≤ 4 * (2 : ℝ) ^ d / (k_param d l : ℝ) := by
        have : 0 ≤ (2 : ℝ) ^ d / (k_param d l : ℝ) := by positivity
        linarith [show 2 * ((2 : ℝ) ^ d * (1 / (k_param d l : ℝ))) = 2 * ((2 : ℝ) ^ d / (k_param d l : ℝ)) by ring,
          show 4 * (2 : ℝ) ^ d / (k_param d l : ℝ) = 4 * ((2 : ℝ) ^ d / (k_param d l : ℝ)) by ring]

/-- Generic `L²` concentration of the empirical bell average `empH d l β P` around its mean `μ_P`. -/
theorem seqAvg_empH_sq_le {d l : ℕ} (hd : 3 ≤ d) {β M C_p c_lam_lo μ_P : ℝ}
    (hβ : 1 ≤ β) (hSpec : WindowParamsSpec d l hd β M C_p c_lam_lo)
    (P : Equiv.Perm (X d l) → E d l → Prop) [∀ σ e, Decidable (P σ e)]
    (hloc : ∀ (σ σ' : Equiv.Perm (X d l)) (e : E d l),
      (∀ j : ℕ, j ≤ a_loc l →
        (σ : X d l → X d l)^[j] e.1 = (σ' : X d l → X d l)^[j] e.1 ∧
        (σ : X d l → X d l)^[j] (e.1 + eVecT d (l + 3) e.2) =
          (σ' : X d l → X d l)^[j] (e.1 + eVecT d (l + 3) e.2)) →
      (P σ e ↔ P σ' e))
    (hmean : ∀ e : E d l, avg d l β (fun σ => if P σ e then (1 : ℝ) else 0) = μ_P) :
    seqAvg d l β (fun n f => (empH d l β P n f - μ_P) ^ 2) ≤
      (9 + 12 * (2 : ℝ) ^ d) / (k_param d l : ℝ) + 12 / (V d l : ℝ) := by
  let R := R_ball_param l
  have hd1 : 1 ≤ d := by omega
  have hR1 : 1 ≤ R := by have := hSpec.hR_ge8; omega
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hβ_pos : 0 < β := by linarith
  let lam0 : ℝ := β * (d : ℝ) * (V d l : ℝ)
  have hlam0_pos : 0 < lam0 := by positivity
  have hE_card : (Fintype.card (E d l) : ℝ) = (d : ℝ) * (V d l : ℝ) := by rw [card_E]; push_cast; ring
  have hT1 := seqAvg_empH_sub_ball_sq_le hd hβ hSpec P hloc
  have hT2 := seqAvg_empBallH_var_le hd hβ hSpec P
  have hT3 := muBallAvgH_sub_sq_le hd hβ hSpec P hloc hmean
  have hμ_P_01 : 0 ≤ μ_P ∧ μ_P ≤ 1 := by
    have he0 : E d l := (0, ⟨0, hd1⟩); rw [← hmean he0]
    exact ⟨avg_nonneg d l hβ_pos.le fun _ => by split_ifs <;> norm_num,
      (avg_mono d l β hβ_pos.le _ (fun _ => 1) fun _ => by split_ifs <;> norm_num).trans_eq (avg_const d l β 1)⟩
  have hμ_bavg_01 : 0 ≤ muBallAvgH d l R β P ∧ muBallAvgH d l R β P ≤ 1 := by
    unfold muBallAvgH
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => (muBallH_bounds hR1 hβ_pos P e).1), ?_⟩
    calc (1 / lam0) * ∑ e : E d l, muBallH d l R β P e
        ≤ (1 / lam0) * ∑ _e : E d l, β := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => (muBallH_bounds hR1 hβ_pos P e).2) (by positivity)
      _ = 1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hE_card]; dsimp only [lam0]; field_simp [hβ_pos.ne', hd_pos.ne', hV_pos.ne']
  have hBtot : 0 ≤ 18 * (1 / lam0 ^ 2 + 1) := by positivity
  have hinv_nn : 0 ≤ 1 / lam0 ^ 2 := by positivity
  have hsq_bd : ∀ n f,
      |(empH d l β P n f - μ_P) ^ 2| ≤ 2 * (1 / lam0 ^ 2 + 1) * (4 : ℝ) ^ n ∧
      |(empH d l β P n f - empBallH d l R β P n f) ^ 2| ≤ 2 * (1 / lam0 ^ 2 + 1) * (4 : ℝ) ^ n ∧
      |(empBallH d l R β P n f - muBallAvgH d l R β P) ^ 2| ≤ 2 * (1 / lam0 ^ 2 + 1) * (4 : ℝ) ^ n := fun n f => by
    rcases empH_and_empBallH_bounds hd1 hR1 hβ_pos P n f with ⟨h1a, h1b, h2a, h2b, _, _, _⟩
    change empH d l β P n f ≤ (n : ℝ) / lam0 at h1b
    change empBallH d l R β P n f ≤ (n : ℝ) / lam0 at h2b
    have h14 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hsq4 : (n : ℝ) ^ 2 / lam0 ^ 2 ≤ (1 / lam0 ^ 2) * (4 : ℝ) ^ n := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (nat_sq_le_four_pow n) (sq_nonneg _)
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_nonneg (sq_nonneg _)]
      have h1 : (empH d l β P n f) ^ 2 ≤ (n : ℝ) ^ 2 / lam0 ^ 2 := by rw [← div_pow]; exact pow_le_pow_left₀ h1a h1b 2
      have h2 : μ_P ^ 2 ≤ 1 := by nlinarith [hμ_P_01]
      have h3 : (empH d l β P n f - μ_P) ^ 2 ≤ 2 * (empH d l β P n f) ^ 2 + 2 * μ_P ^ 2 := by nlinarith [sq_nonneg (empH d l β P n f + μ_P)]
      linarith
    · rw [abs_of_nonneg (sq_nonneg _)]
      have hab : |empH d l β P n f - empBallH d l R β P n f| ≤ (n : ℝ) / lam0 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h1 : (empH d l β P n f - empBallH d l R β P n f) ^ 2 ≤ (n : ℝ) ^ 2 / lam0 ^ 2 := by
        rw [← sq_abs, ← div_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
      have h4p : (0 : ℝ) ≤ (1 / lam0 ^ 2) * (4 : ℝ) ^ n := by positivity
      linarith
    · rw [abs_of_nonneg (sq_nonneg _)]
      have h1 : (empBallH d l R β P n f) ^ 2 ≤ (n : ℝ) ^ 2 / lam0 ^ 2 := by rw [← div_pow]; exact pow_le_pow_left₀ h2a h2b 2
      have h2 : (muBallAvgH d l R β P) ^ 2 ≤ 1 := by nlinarith [hμ_bavg_01]
      have h3 : (empBallH d l R β P n f - muBallAvgH d l R β P) ^ 2 ≤ 2 * (empBallH d l R β P n f) ^ 2 + 2 * (muBallAvgH d l R β P) ^ 2 := by
        nlinarith [sq_nonneg (empBallH d l R β P n f + muBallAvgH d l R β P)]
      linarith
  have h3_le : (muBallAvgH d l R β P - μ_P) ^ 2 ≤ 1 := by nlinarith [hμ_bavg_01, hμ_P_01]
  have hM_pos : ∀ n : ℕ, (1 : ℝ) ≤ (1 / lam0 ^ 2 + 1) * (4 : ℝ) ^ n := fun n => by
    have h14 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have h1l : (1 : ℝ) ≤ 1 / lam0 ^ 2 + 1 := by linarith
    exact one_le_mul_of_one_le_of_one_le h1l h14
  have hmo := seqAvg_mono_of_pow
    (φ := fun n f => (empH d l β P n f - μ_P) ^ 2)
    (ψ := fun n f => 3 * (empH d l β P n f - empBallH d l R β P n f) ^ 2 +
      3 * (empBallH d l R β P n f - muBallAvgH d l R β P) ^ 2 + 3 * (muBallAvgH d l R β P - μ_P) ^ 2)
    d l hβ_pos.le hBtot (by norm_num : (0 : ℝ) ≤ 4)
    (fun n f => (hsq_bd n f).1.trans (by linarith [hM_pos n]))
    (fun n f => by
      have h1 := (hsq_bd n f).2.1; rw [abs_of_nonneg (sq_nonneg _)] at h1
      have h2 := (hsq_bd n f).2.2; rw [abs_of_nonneg (sq_nonneg _)] at h2
      rw [abs_of_nonneg (by positivity)]
      linarith [hM_pos n])
    (fun n f => sq_sub_three_le (empH d l β P n f) (empBallH d l R β P n f) (muBallAvgH d l R β P) μ_P)
  have hadd1 := seqAvg_add_of_pow
    (φ := fun n f => 3 * (empH d l β P n f - empBallH d l R β P n f) ^ 2 +
      3 * (empBallH d l R β P n f - muBallAvgH d l R β P) ^ 2)
    (ψ := fun _ _ => 3 * (muBallAvgH d l R β P - μ_P) ^ 2)
    d l β hBtot (by norm_num : (0 : ℝ) ≤ 4)
    (fun n f => by
      have h1 := (hsq_bd n f).2.1; rw [abs_of_nonneg (sq_nonneg _)] at h1
      have h2 := (hsq_bd n f).2.2; rw [abs_of_nonneg (sq_nonneg _)] at h2
      rw [abs_of_nonneg (by positivity)]; linarith [hM_pos n])
    (fun n _ => by rw [abs_of_nonneg (by positivity)]; linarith [hM_pos n])
  have hadd2 := seqAvg_add_of_pow
    (φ := fun n f => 3 * (empH d l β P n f - empBallH d l R β P n f) ^ 2)
    (ψ := fun n f => 3 * (empBallH d l R β P n f - muBallAvgH d l R β P) ^ 2)
    d l β hBtot (by norm_num : (0 : ℝ) ≤ 4)
    (fun n f => by
      have h1 := (hsq_bd n f).2.1; rw [abs_of_nonneg (sq_nonneg _)] at h1
      rw [abs_of_nonneg (by positivity)]; linarith [hM_pos n])
    (fun n f => by
      have h2 := (hsq_bd n f).2.2; rw [abs_of_nonneg (sq_nonneg _)] at h2
      rw [abs_of_nonneg (by positivity)]; linarith [hM_pos n])
  rw [hadd1, hadd2, seqAvg_mul_const, seqAvg_mul_const, seqAvg_const] at hmo
  have h12_lam : 12 / lam0 ≤ 12 / (V d l : ℝ) := by
    refine div_le_div_of_nonneg_left (by norm_num) hV_pos ?_
    dsimp only [lam0]; have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    exact le_mul_of_one_le_left hV_pos.le (one_le_mul_of_one_le_of_one_le hβ hd1R)
  have hT1' : seqAvg d l β (fun n f => (empH d l β P n f - empBallH d l R β P n f) ^ 2) ≤
      2 / (k_param d l : ℝ) + 4 / lam0 := hT1
  have hT2' : seqAvg d l β (fun n f => (empBallH d l R β P n f - muBallAvgH d l R β P) ^ 2) ≤
      4 * (2 : ℝ) ^ d / (k_param d l : ℝ) := hT2
  have hT3' : (muBallAvgH d l R β P - μ_P) ^ 2 ≤ 1 / (k_param d l : ℝ) := hT3
  have hcomb : 3 * seqAvg d l β (fun n f => (empH d l β P n f - empBallH d l R β P n f) ^ 2) +
      3 * seqAvg d l β (fun n f => (empBallH d l R β P n f - muBallAvgH d l R β P) ^ 2) +
      3 * (muBallAvgH d l R β P - μ_P) ^ 2 ≤
      3 * (2 / (k_param d l : ℝ) + 4 / lam0) + 3 * (4 * (2 : ℝ) ^ d / (k_param d l : ℝ)) + 3 * (1 / (k_param d l : ℝ)) := by
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hT1' (by norm_num : (0 : ℝ) ≤ 3))
      (mul_le_mul_of_nonneg_left hT2' (by norm_num : (0 : ℝ) ≤ 3)))
      (mul_le_mul_of_nonneg_left hT3' (by norm_num : (0 : ℝ) ≤ 3))
  have hstep := hmo.trans hcomb
  have hsimp : 3 * (2 / (k_param d l : ℝ) + 4 / lam0) + 3 * (4 * (2 : ℝ) ^ d / (k_param d l : ℝ)) +
      3 * (1 / (k_param d l : ℝ)) = (9 + 12 * (2 : ℝ) ^ d) / (k_param d l : ℝ) + 12 / lam0 := by ring
  rw [hsimp] at hstep
  exact hstep.trans (add_le_add le_rfl h12_lam)

lemma seqAvg_empH_eff_sq_le {d l : ℕ} (hd : 3 ≤ d) {β M C_p c_lam_lo : ℝ}
    (hβ : 1 ≤ β) (hSpec : WindowParamsSpec d l hd β M C_p c_lam_lo) :
    seqAvg d l β (fun n f =>
      (empH d l β (fun σ e => isEffEdge d l (a_loc l) σ e) n f - lambda_L d l (by omega) β) ^ 2) ≤
      (9 + 12 * (2 : ℝ) ^ d) / (k_param d l : ℝ) + 12 / (V d l : ℝ) := by
  refine seqAvg_empH_sq_le hd hβ hSpec (fun σ e => isEffEdge d l (a_loc l) σ e) ?_
    (fun e => avg_isEffEdge_eq_lambda_L (by omega) β e)
  intro σ σ' e hwalk
  unfold isEffEdge; dsimp only
  rw [lt_len_iff_iter_ne σ, lt_len_iff_iter_ne σ, lt_len_iff_iter_ne σ', lt_len_iff_iter_ne σ']
  refine and_congr (forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun hj => by
      rw [(hwalk j hj).1])
    (and_congr (forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun hj => by
      rw [(hwalk j hj).2])
    (forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun hj => by
      rw [(hwalk j hj).1, (hwalk j hj).2]))

lemma seqAvg_empH_mix_sq_le {d l : ℕ} (hd : 3 ≤ d) {β M C_p c_lam_lo : ℝ}
    (hβ : 1 ≤ β) (hSpec : WindowParamsSpec d l hd β M C_p c_lam_lo) :
    seqAvg d l β (fun n f =>
      (empH d l β (fun σ e => isMixLoc d l (a_loc l) σ e) n f - twoMix_L d l (by omega) β) ^ 2) ≤
      (9 + 12 * (2 : ℝ) ^ d) / (k_param d l : ℝ) + 12 / (V d l : ℝ) := by
  refine seqAvg_empH_sq_le hd hβ hSpec (fun σ e => isMixLoc d l (a_loc l) σ e) ?_
    (fun e => avg_isMixLoc_eq_twoMix_L (by omega) β e)
  intro σ σ' e hwalk
  unfold isMixLoc; dsimp only
  have h1 : a_loc l < len d l σ e.1 ↔ a_loc l < len d l σ' e.1 := by
    rw [lt_len_iff_iter_ne σ, lt_len_iff_iter_ne σ']
    exact forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun hj => by rw [(hwalk j hj).1]
  have h2 : a_loc l < len d l σ (e.1 + eVecT d (l + 3) e.2) ↔
      a_loc l < len d l σ' (e.1 + eVecT d (l + 3) e.2) := by
    rw [lt_len_iff_iter_ne σ, lt_len_iff_iter_ne σ']
    exact forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun hj => by rw [(hwalk j hj).2]
  have h1' : len d l σ e.1 ≤ a_loc l ↔ len d l σ' e.1 ≤ a_loc l := by rw [← not_lt, ← not_lt, h1]
  have h2' : len d l σ (e.1 + eVecT d (l + 3) e.2) ≤ a_loc l ↔
      len d l σ' (e.1 + eVecT d (l + 3) e.2) ≤ a_loc l := by rw [← not_lt, ← not_lt, h2]
  exact or_congr (and_congr h1 h2') (and_congr h1' h2)

end

end Conjectures.EdgePublic.TothBridgeContactMeasures.PalmVarianceH
