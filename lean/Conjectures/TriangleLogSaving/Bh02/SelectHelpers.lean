import Conjectures.TriangleLogSaving.Bh02.RandomSelect

noncomputable section
namespace Bh02Proof
open Filter Topology Finset

lemma prod_factorization_le_prod_inv {r : ℕ} (_hr : r ≠ 0) (u : ℕ → ℝ)
    (hu : ∀ p ∈ r.primeFactors, 0 ≤ u p ∧ u p < 1) (N : ℕ) :
    (∑ m ∈ (Finset.Icc 1 N).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ r.primeFactors),
      ∏ p ∈ r.primeFactors, (u p) ^ (m.factorization p)) ≤
    ∏ p ∈ r.primeFactors, (1 - u p)⁻¹ := by
  let S := (Finset.Icc 1 N).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ r.primeFactors)
  let φ : ℕ → (r.primeFactors → Fin (N + 1)) := fun m p =>
    ⟨min (m.factorization p.val) N, by omega⟩
  have hφ_le : ∀ m ∈ S, ∀ p ∈ r.primeFactors, m.factorization p ≤ N := by
    intro m hm p _
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    by_cases hp : p ∣ m
    · have hpow : p ^ (m.factorization p) ≤ m :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors ‹_›).two_le
      have hlt : m.factorization p < p ^ (m.factorization p) :=
        Nat.lt_pow_self (by omega : 1 < p)
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hp]; omega
  have hφ_inj : Set.InjOn φ S := by
    intro m1 hm1 m2 hm2 heq
    have h1 : m1 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1).1).1; omega
    have h2 : m2 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm2).1).1; omega
    refine Nat.factorization_inj h1 h2 ?_
    ext p
    by_cases hp : p ∈ r.primeFactors
    · have hf := congrArg (fun f : r.primeFactors → Fin (N + 1) => (f ⟨p, hp⟩).val) heq
      dsimp only [φ] at hf
      rw [Nat.min_eq_left (hφ_le m1 hm1 p hp), Nat.min_eq_left (hφ_le m2 hm2 p hp)] at hf
      exact hf
    · have h10 : m1.factorization p = 0 := by
        by_contra hne
        exact hp ((Finset.mem_filter.mp hm1).2 p (Nat.support_factorization m1 ▸ Finsupp.mem_support_iff.mpr hne))
      have h20 : m2.factorization p = 0 := by
        by_contra hne
        exact hp ((Finset.mem_filter.mp hm2).2 p (Nat.support_factorization m2 ▸ Finsupp.mem_support_iff.mpr hne))
      rw [h10, h20]
  calc (∑ m ∈ S, ∏ p ∈ r.primeFactors, (u p) ^ (m.factorization p))
      = ∑ m ∈ S, ∏ p : r.primeFactors, (u p.val) ^ (φ m p).val := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [← Finset.prod_coe_sort r.primeFactors]
        refine Finset.prod_congr rfl fun p _ => ?_
        dsimp only [φ]
        rw [Nat.min_eq_left (hφ_le m hm p.val p.property)]
    _ = ∑ f ∈ S.image φ, ∏ p : r.primeFactors, (u p.val) ^ (f p).val :=
        (Finset.sum_image (f := fun f : r.primeFactors → Fin (N + 1) =>
          ∏ p : r.primeFactors, (u p.val) ^ (f p).val) hφ_inj).symm
    _ ≤ ∑ f : r.primeFactors → Fin (N + 1), ∏ p : r.primeFactors, (u p.val) ^ (f p).val :=
        Finset.sum_le_univ_sum_of_nonneg fun f =>
          Finset.prod_nonneg fun p _ => pow_nonneg (hu p.val p.property).1 _
    _ = ∏ p : r.primeFactors, ∑ j : Fin (N + 1), (u p.val) ^ j.val :=
        (Fintype.prod_sum (f := fun (p : r.primeFactors) (j : Fin (N + 1)) =>
          (u p.val) ^ j.val)).symm
    _ ≤ ∏ p : r.primeFactors, (1 - u p.val)⁻¹ := by
        refine Finset.prod_le_prod₀ (fun p _ =>
          Finset.sum_nonneg fun j _ => pow_nonneg (hu p.val p.property).1 _) fun p _ => ?_
        rw [Fin.sum_univ_eq_sum_range (fun j => (u p.val) ^ j)]
        have hgs := summable_geometric_of_lt_one (hu p.val p.property).1 (hu p.val p.property).2
        rw [← tsum_geometric_of_lt_one (hu p.val p.property).1 (hu p.val p.property).2]
        exact hgs.sum_le_tsum _ fun _ _ => pow_nonneg (hu p.val p.property).1 _
    _ = ∏ p ∈ r.primeFactors, (1 - u p)⁻¹ := Finset.prod_coe_sort r.primeFactors (fun p => (1 - u p)⁻¹)

lemma finset_prod_rpow_aux {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (r : ℝ) :
    (∏ a ∈ s, f a) ^ r = ∏ a ∈ s, (f a) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)),
      ih fun x hx => hf x (Finset.mem_insert_of_mem hx)]

lemma finset_sum_biUnion_le_aux {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : (∑ b ∈ t a ∪ s.biUnion t, f b) ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      rw [← Finset.sum_union_inter]
      linarith [Finset.sum_nonneg (s := t a ∩ s.biUnion t) fun b _ => hf b]
    exact h1.trans (by linarith)

lemma finset_sum_union_le_aux {α : Type*} [DecidableEq α] (s t : Finset α)
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (∑ a ∈ s ∪ t, f a) ≤ (∑ a ∈ s, f a) + ∑ a ∈ t, f a := by
  rw [← Finset.sum_union_inter]
  linarith [Finset.sum_nonneg (s := s ∩ t) fun a _ => hf a]

lemma smooth_term_bound {β δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ)
    {r : ℕ} (hP : ∀ p ∈ r.primeFactors, P0 ≤ p) :
    ∀ p ∈ r.primeFactors,
      0 ≤ qProb β p * (p : ℝ) ^ (-(1 / 5 - δ / 2)) ∧
      qProb β p * (p : ℝ) ^ (-(1 / 5 - δ / 2)) ≤ 1 / 2 := by
  intro p hp
  have hqb := qProb_bounds hδ0 hδ1 hβ p
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (by have := hP p hp; unfold P0 at this; omega : 1 ≤ p)
  have hrp : (p : ℝ) ^ (-(1 / 5 - δ / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
  refine ⟨mul_nonneg hqb.1 (by positivity), ?_⟩
  exact (mul_le_of_le_one_right hqb.1 hrp).trans hqb.2

lemma two_rpow_le_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20)
    {p : ℕ} (hp : P0 ≤ p) :
    2 * (p : ℝ) ^ (-(1 / 5 - δ / 2)) ≤ 1 := by
  have hp1 : (4096 : ℝ) ≤ (p : ℝ) := by exact_mod_cast P0_ge.trans hp
  have hexp : -(1 / 5 - δ / 2) ≤ -(1 / 6 : ℝ) := by linarith
  calc 2 * (p : ℝ) ^ (-(1 / 5 - δ / 2))
      ≤ 2 * (p : ℝ) ^ (-(1 / 6 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp) (by norm_num)
    _ ≤ 2 * (4096 : ℝ) ^ (-(1 / 6 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num) hp1 (by norm_num)) (by norm_num)
    _ = 1 / 2 := by
        rw [show (4096 : ℝ) = 4 ^ 6 by norm_num, ← Real.rpow_natCast (4 : ℝ) 6,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
    _ ≤ 1 := by norm_num

lemma gCoef_eq_gSqfree_mul {β : ℝ} (Pset : Finset ℕ) (Q : Pset → Bool)
    (hP : ∀ p ∈ Pset, p.Prime ∧ P0 ≤ p)
    {r m : ℕ} (hr : Squarefree r) (hrP : ∀ p ∈ r.primeFactors, p ∈ Pset)
    (hm : m ≠ 0) (hmr : ∀ p ∈ m.primeFactors, p ∈ r.primeFactors) :
    let Qext : ℕ → Bool := fun p => if h : p ∈ Pset then Q ⟨p, h⟩ else false
    gCoef β Qext (r * m) =
      gSqfree (qProb β) Pset Q r * ∏ p ∈ r.primeFactors, (qProb β p) ^ (m.factorization p) := by
  intro Qext
  have hr0 : r ≠ 0 := hr.ne_zero
  have hpf : (r * m).primeFactors = r.primeFactors := by
    rw [Nat.primeFactors_mul hr0 hm]
    exact Finset.union_eq_left.mpr hmr
  have hno_lt : ¬ ∃ p ∈ (r * m).primeFactors, p < P0 := by
    rw [hpf]; rintro ⟨p, hp, hlt⟩
    have := (hP p (hrP p hp)).2; omega
  unfold gCoef gSqfree
  rw [ite_eq_right (by
    rintro (h0 | ⟨p, hp, hlt⟩)
    · exact Nat.mul_ne_zero hr0 hm h0
    · exact hno_lt ⟨p, hp, hlt⟩), hpf, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpP : p ∈ Pset := hrP p hp
  have hrf : r.factorization p = 1 := by
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ r := Nat.dvd_of_mem_primeFactors hp
    have hndvd : ¬ p ^ 2 ∣ r := fun h2 => by
      have hu := hr p (by rw [sq] at h2; exact h2)
      exact hp_prime.not_isUnit hu
    have hle1 : r.factorization p ≤ 1 := by
      by_contra hgt
      exact hndvd ((Nat.Prime.pow_dvd_iff_le_factorization hp_prime hr0).mpr (by omega))
    have hge1 : 1 ≤ r.factorization p := by
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization r ▸ hp))
    omega
  rw [Nat.factorization_mul hr0 hm, Finsupp.add_apply, hrf, Nat.add_sub_cancel_left]
  simp only [Qext, dite_eq_left hpP]

lemma dOne_eq_conv {β : ℝ} (Q : ℕ → Bool) (hQP : ∀ p, Q p = true → P0 ≤ p)
    {n : ℕ} (hn : n ≠ 0) :
    dOne Q n = ∑ d ∈ n.divisors, fModel β d * gCoef β Q (n / d) := by
  have hf_mult : ∀ a b : ℕ, Nat.Coprime a b → a ≠ 0 → b ≠ 0 → fModel β (a * b) = fModel β a * fModel β b := by
    intro a b hco ha hb
    unfold fModel
    rw [ite_eq_right (Nat.mul_ne_zero ha hb), ite_eq_right ha, ite_eq_right hb, Nat.primeFactors_mul ha hb,
      Finset.prod_union hco.disjoint_primeFactors]
  have hg_mult : ∀ a b : ℕ, Nat.Coprime a b → a ≠ 0 → b ≠ 0 → gCoef β Q (a * b) = gCoef β Q a * gCoef β Q b := by
    intro a b hco ha hb
    unfold gCoef
    rw [Nat.primeFactors_mul ha hb]
    by_cases hlt : (∃ p ∈ a.primeFactors, p < P0) ∨ (∃ p ∈ b.primeFactors, p < P0)
    · rcases hlt with ⟨p, hp, h⟩ | ⟨p, hp, h⟩
      · rw [ite_eq_left (Or.inr ⟨p, Finset.mem_union_left _ hp, h⟩),
          ite_eq_left (Or.inr ⟨p, hp, h⟩), zero_mul]
      · rw [ite_eq_left (Or.inr ⟨p, Finset.mem_union_right _ hp, h⟩)]
        have hb0 : (if b = 0 ∨ ∃ p ∈ b.primeFactors, p < P0 then (0 : ℝ) else
            ∏ p ∈ b.primeFactors, -xiBool (qProb β p) (Q p) * qProb β p ^ (b.factorization p - 1)) = 0 :=
          ite_eq_left (Or.inr ⟨p, hp, h⟩)
        rw [hb0, mul_zero]
    · push Not at hlt
      have h1 : ¬ (a * b = 0 ∨ ∃ p ∈ a.primeFactors ∪ b.primeFactors, p < P0) := by
        rintro (h0 | ⟨p, hp, h⟩)
        · exact Nat.mul_ne_zero ha hb h0
        · rcases Finset.mem_union.mp hp with hp | hp
          · exact not_lt.mpr (hlt.1 p hp) h
          · exact not_lt.mpr (hlt.2 p hp) h
      have h2 : ¬ (a = 0 ∨ ∃ p ∈ a.primeFactors, p < P0) := by
        rintro (h0 | ⟨p, hp, h⟩)
        · exact ha h0
        · exact not_lt.mpr (hlt.1 p hp) h
      have h3 : ¬ (b = 0 ∨ ∃ p ∈ b.primeFactors, p < P0) := by
        rintro (h0 | ⟨p, hp, h⟩)
        · exact hb h0
        · exact not_lt.mpr (hlt.2 p hp) h
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, Finset.prod_union hco.disjoint_primeFactors]
      congr 1
      · refine Finset.prod_congr rfl fun p hp => ?_
        have hnb : ¬ p ∣ b := fun hd =>
          Finset.disjoint_left.mp hco.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hb⟩)
        rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hnb, add_zero]
      · refine Finset.prod_congr rfl fun p hp => ?_
        have hna : ¬ p ∣ a := fun hd =>
          Finset.disjoint_right.mp hco.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, ha⟩)
        rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hna, zero_add]
  have hd_mult : ∀ a b : ℕ, Nat.Coprime a b → a ≠ 0 → b ≠ 0 → dOne Q (a * b) = dOne Q a * dOne Q b := by
    intro a b _ ha hb
    unfold dOne
    rw [ite_eq_right (Nat.mul_ne_zero ha hb), ite_eq_right ha, ite_eq_right hb, Nat.primeFactors_mul ha hb]
    by_cases h1 : ∀ p ∈ a.primeFactors, Q p = false <;>
    by_cases h2 : ∀ p ∈ b.primeFactors, Q p = false
    · have h12 : ∀ p ∈ a.primeFactors ∪ b.primeFactors, Q p = false := fun p hp =>
        (Finset.mem_union.mp hp).elim (h1 p) (h2 p)
      rw [ite_eq_left h12, ite_eq_left h1, ite_eq_left h2, mul_one]
    · have h12 : ¬ ∀ p ∈ a.primeFactors ∪ b.primeFactors, Q p = false := fun ha =>
        h2 fun p hp => ha p (Finset.mem_union_right _ hp)
      rw [ite_eq_right h12, ite_eq_left h1, ite_eq_right h2, mul_zero]
    · have h12 : ¬ ∀ p ∈ a.primeFactors ∪ b.primeFactors, Q p = false := fun ha =>
        h1 fun p hp => ha p (Finset.mem_union_left _ hp)
      rw [ite_eq_right h12, ite_eq_right h1, ite_eq_left h2, zero_mul]
    · have h12 : ¬ ∀ p ∈ a.primeFactors ∪ b.primeFactors, Q p = false := fun ha =>
        h1 fun p hp => ha p (Finset.mem_union_left _ hp)
      rw [ite_eq_right h12, ite_eq_right h1, ite_eq_right h2, zero_mul]
  have hpp : ∀ p k : ℕ, p.Prime →
      dOne Q (p ^ k) = ∑ d ∈ (p ^ k).divisors, fModel β d * gCoef β Q (p ^ k / d) := by
    intro p k hp
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hdiv : ∀ j ∈ Finset.range (k + 1), p ^ k / p ^ j = p ^ (k - j) := fun j hj => by
      have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
      exact Nat.pow_div hjk hp.pos
    have hpf_pow : ∀ e : ℕ, e ≠ 0 → (p ^ e).primeFactors = {p} := fun e he =>
      Nat.primeFactors_prime_pow he hp
    cases k with
    | zero => simp [dOne, fModel, gCoef]
    | succ k =>
      have hlhs : dOne Q (p ^ (k + 1)) = if Q p = false then 1 else 0 := by
        unfold dOne
        rw [ite_eq_right (pow_ne_zero _ hp.ne_zero), hpf_pow (k + 1) (Nat.succ_ne_zero k)]
        simp
      rw [hlhs, Finset.sum_range_succ']
      simp only [pow_zero, Nat.div_one, show fModel β 1 = 1 by simp [fModel], one_mul]
      by_cases hP : p < P0
      · have hQp : Q p = false := by
          cases hqv : Q p with
          | false => rfl
          | true => have := hQP p hqv; omega
        have hf1 : ∀ j ∈ Finset.range (k + 1), fModel β (p ^ (j + 1)) = 1 := by
          intro j _
          unfold fModel
          rw [ite_eq_right (pow_ne_zero _ hp.ne_zero), hpf_pow _ (Nat.succ_ne_zero j)]
          simp [not_le.mpr hP]
        have hg0 : ∀ j : ℕ, gCoef β Q (p ^ (j + 1)) = 0 := by
          intro j
          unfold gCoef
          rw [ite_eq_left (Or.inr ⟨p, by rw [hpf_pow _ (Nat.succ_ne_zero j)]; simp, hP⟩)]
        rw [ite_eq_left hQp, hg0 k, add_zero, Finset.sum_range_succ]
        have hzeros : ∑ j ∈ Finset.range k,
            fModel β (p ^ (j + 1)) * gCoef β Q (p ^ (k + 1) / p ^ (j + 1)) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjk : j < k := Finset.mem_range.mp hj
          rw [Nat.pow_div (by omega : j + 1 ≤ k + 1) hp.pos]
          have hpos : k + 1 - (j + 1) = (k - j - 1) + 1 := by omega
          rw [hpos, hg0, mul_zero]
        rw [hzeros, zero_add, Nat.div_self (pow_pos hp.pos _), hf1 k (by simp [Finset.mem_range])]
        simp [gCoef]
      · push Not at hP
        set q := qProb β p
        set ξ := xiBool q (Q p)
        have hfg : ∀ j ∈ Finset.range (k + 1),
            fModel β (p ^ (j + 1)) * gCoef β Q (p ^ (k + 1) / p ^ (j + 1)) =
            if j = k then 1 - q else (1 - q) * (-ξ * q ^ (k - j - 1)) := by
          intro j hj
          have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
          have hf_val : fModel β (p ^ (j + 1)) = 1 - q := by
            unfold fModel
            rw [ite_eq_right (pow_ne_zero _ hp.ne_zero), hpf_pow _ (Nat.succ_ne_zero j)]
            simp [hP, q]
          rw [hf_val, Nat.pow_div (by omega : j + 1 ≤ k + 1) hp.pos]
          by_cases hje : j = k
          · subst hje; simp [gCoef]
          · simp only [hje, ↓reduceIte]
            have hpos : k + 1 - (j + 1) ≠ 0 := by omega
            unfold gCoef
            rw [ite_eq_right (by
              rintro (h0 | ⟨p', hp', hlt⟩)
              · exact pow_ne_zero _ hp.ne_zero h0
              · rw [hpf_pow _ hpos, Finset.mem_singleton] at hp'; omega),
              hpf_pow _ hpos, Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]
            have heq : k + 1 - (j + 1) - 1 = k - j - 1 := by omega
            rw [heq]
        have hg_top : gCoef β Q (p ^ (k + 1)) = -ξ * q ^ k := by
          unfold gCoef
          rw [ite_eq_right (by
            rintro (h0 | ⟨p', hp', hlt⟩)
            · exact pow_ne_zero _ hp.ne_zero h0
            · rw [hpf_pow _ (Nat.succ_ne_zero k), Finset.mem_singleton] at hp'; omega),
            hpf_pow _ (Nat.succ_ne_zero k), Finset.prod_singleton, hp.factorization_pow,
            Finsupp.single_eq_same, Nat.add_sub_cancel]
        have hgeom : ∀ m : ℕ, (∑ j ∈ Finset.range m, (1 - q) * (-ξ * q ^ (m - j - 1))) = -ξ * (1 - q ^ m) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ']
            have hlast : (1 - q) * (-ξ * q ^ (m + 1 - 0 - 1)) = -ξ * (q ^ m - q ^ (m + 1)) := by
              simp only [Nat.sub_zero, Nat.add_sub_cancel]; ring
            have hshift : (∑ j ∈ Finset.range m, (1 - q) * (-ξ * q ^ (m + 1 - (j + 1) - 1))) =
                ∑ j ∈ Finset.range m, (1 - q) * (-ξ * q ^ (m - j - 1)) :=
              Finset.sum_congr rfl fun j _ => by congr 3; omega
            rw [hlast, hshift, ih]; ring
        rw [Finset.sum_congr rfl hfg, hg_top, Finset.sum_range_succ, ite_eq_left rfl]
        have hshift : (∑ j ∈ Finset.range k, (if j = k then 1 - q else (1 - q) * (-ξ * q ^ (k - j - 1)))) =
            ∑ j ∈ Finset.range k, (1 - q) * (-ξ * q ^ (k - j - 1)) :=
          Finset.sum_congr rfl fun j hj => ite_eq_right (ne_of_lt (Finset.mem_range.mp hj))
        rw [hshift, hgeom k]
        have hxi : 1 - q - ξ = if Q p = false then 1 else 0 := by
          dsimp only [ξ, xiBool]; cases Q p <;> simp
        linarith
  have hconv_mult : ∀ a b : ℕ, Nat.Coprime a b → a ≠ 0 → b ≠ 0 →
      (∑ d ∈ (a * b).divisors, fModel β d * gCoef β Q (a * b / d)) =
      (∑ d ∈ a.divisors, fModel β d * gCoef β Q (a / d)) *
      (∑ d ∈ b.divisors, fModel β d * gCoef β Q (b / d)) := by
    intro a b hco ha hb
    have hdiv_eq : (a * b).divisors =
        (a.divisors ×ˢ b.divisors).image (fun x : ℕ × ℕ => x.1 * x.2) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨hd, _⟩
        refine ⟨Nat.gcd d a, Nat.gcd d b,
          ⟨⟨Nat.gcd_dvd_right d a, ha⟩, ⟨Nat.gcd_dvd_right d b, hb⟩⟩, ?_⟩
        exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hco).mpr hd
      · rintro ⟨d1, d2, ⟨⟨hd1, _⟩, ⟨hd2, _⟩⟩, rfl⟩
        exact ⟨mul_dvd_mul hd1 hd2, Nat.mul_ne_zero ha hb⟩
    have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ((a.divisors ×ˢ b.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨d1, d2⟩ h1 ⟨e1, e2⟩ h2 heq
      dsimp only at heq
      have h1' := Finset.mem_product.mp (Finset.mem_coe.mp h1)
      have h2' := Finset.mem_product.mp (Finset.mem_coe.mp h2)
      have hd1 : d1 ∣ a := (Nat.mem_divisors.mp h1'.1).1
      have hd2 : d2 ∣ b := (Nat.mem_divisors.mp h1'.2).1
      have he1 : e1 ∣ a := (Nat.mem_divisors.mp h2'.1).1
      have he2 : e2 ∣ b := (Nat.mem_divisors.mp h2'.2).1
      have h1e : d1 = e1 := Nat.dvd_antisymm
        ((hco.coprime_dvd_left hd1 |>.coprime_dvd_right he2).dvd_of_dvd_mul_right ⟨d2, heq.symm⟩)
        ((hco.coprime_dvd_left he1 |>.coprime_dvd_right hd2).dvd_of_dvd_mul_right ⟨e2, heq⟩)
      have hd1p : 0 < d1 := Nat.pos_of_dvd_of_pos hd1 (Nat.pos_of_ne_zero ha)
      have h2e : d2 = e2 := Nat.eq_of_mul_eq_mul_left hd1p (h1e ▸ heq)
      exact Prod.ext h1e h2e
    rw [hdiv_eq, Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => ?_
    have hd1a : d1 ∣ a := (Nat.mem_divisors.mp hd1).1
    have hd2b : d2 ∣ b := (Nat.mem_divisors.mp hd2).1
    have hd10 : d1 ≠ 0 := by rintro rfl; exact ha (zero_dvd_iff.mp hd1a)
    have hd20 : d2 ≠ 0 := by rintro rfl; exact hb (zero_dvd_iff.mp hd2b)
    have hq1 : a / d1 ≠ 0 := by
      intro h; have := Nat.mul_div_cancel' hd1a; rw [h, mul_zero] at this; exact ha this.symm
    have hq2 : b / d2 ≠ 0 := by
      intro h; have := Nat.mul_div_cancel' hd2b; rw [h, mul_zero] at this; exact hb this.symm
    have hdiv_mul : a * b / (d1 * d2) = (a / d1) * (b / d2) := by
      obtain ⟨c1, hc1⟩ := hd1a
      obtain ⟨c2, hc2⟩ := hd2b
      rw [hc1, hc2, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd10),
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd20),
        show d1 * c1 * (d2 * c2) = (d1 * d2) * (c1 * c2) by ring,
        Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pos_of_ne_zero hd10) (Nat.pos_of_ne_zero hd20))]
    rw [hdiv_mul, hf_mult d1 d2 ((hco.coprime_dvd_left hd1a).coprime_dvd_right hd2b) hd10 hd20,
      hg_mult (a / d1) (b / d2)
        ((hco.coprime_dvd_left (Nat.div_dvd_of_dvd hd1a)).coprime_dvd_right (Nat.div_dvd_of_dvd hd2b))
        hq1 hq2]
    ring
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hn) with h1 | hgt
    · rw [← h1]; simp [dOne, fModel, gCoef]
    · set p := n.minFac
      set e := n.factorization p
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have he : 1 ≤ e := Nat.pos_of_ne_zero
        (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸
          Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, hn⟩))
      set a := p ^ e
      set b := n / a
      have hadvd : a ∣ n := Nat.ordProj_dvd n p
      have hmul : a * b = n := Nat.mul_div_cancel' hadvd
      have ha0 : a ≠ 0 := pow_ne_zero _ hp.ne_zero
      have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hmul; exact hn hmul.symm
      have hco : Nat.Coprime a b := by
        refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left e
        intro hpb
        have hpow_dvd : p ^ (e + 1) ∣ n := by
          rw [pow_succ, ← hmul]; exact mul_dvd_mul_left a hpb
        have := (hp.pow_dvd_iff_le_factorization hn).mp hpow_dvd
        omega
      have ha_ge : 2 ≤ a := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
      have hb_lt : b < n := by
        calc b = 1 * b := (one_mul b).symm
          _ < a * b := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero hb0)
          _ = n := hmul
      rw [← hmul, hd_mult a b hco ha0 hb0, hconv_mult a b hco ha0 hb0,
        hpp p e hp, ih b hb_lt hb0]

lemma two_rpow_neg_gen_le_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20)
    {p : ℕ} (hp : P0 ≤ p) :
    2 * (p : ℝ) ^ (-(1 / 5 - 5 * δ / 8)) ≤ 1 := by
  have hp1 : (4096 : ℝ) ≤ (p : ℝ) := by exact_mod_cast P0_ge.trans hp
  calc 2 * (p : ℝ) ^ (-(1 / 5 - 5 * δ / 8))
      ≤ 2 * (p : ℝ) ^ (-(1 / 6 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by norm_num)
    _ ≤ 2 * (4096 : ℝ) ^ (-(1 / 6 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num) hp1 (by norm_num)) (by norm_num)
    _ = 1 / 2 := by
        rw [show (4096 : ℝ) = 4 ^ 6 by norm_num, ← Real.rpow_natCast (4 : ℝ) 6,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
    _ ≤ 1 := by norm_num

lemma prod_one_sub_q_div_p_ge (β : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20)
    (hβ : β = 2 / 5 - 2 * δ) (S : Finset ℕ) (hS : ∀ p ∈ S, P0 ≤ p) :
    1 / 2 ≤ ∏ p ∈ S, (1 - qProb β p / (p : ℝ)) := by
  have hsum : (∑ p ∈ S, qProb β p / (p : ℝ)) ≤ 1 / 2 := by
    calc (∑ p ∈ S, qProb β p / (p : ℝ))
        ≤ ∑ p ∈ S, (p : ℝ) ^ (-(8 / 5 : ℝ)) :=
          Finset.sum_le_sum fun p hp => qProb_div_le hδ0 hδ1 hβ p (hS p hp)
      _ ≤ ∑' n : ℕ, ((n + 2 ^ 20 : ℕ) : ℝ) ^ (-(8 / 5 : ℝ)) := by
          have hsumm : Summable (fun n : ℕ => ((n + 2 ^ 20 : ℕ) : ℝ) ^ (-(8 / 5 : ℝ))) :=
            (summable_nat_add_iff (2 ^ 20)).mpr (Real.summable_nat_rpow.mpr (by norm_num))
          refine (hsumm.sum_le_tsum (S.image (fun p => p - 2 ^ 20)) (fun _ _ => by positivity)).trans_eq' ?_
          · rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun p hp => ?_
              have hp20 : 2 ^ 20 ≤ p := hS p hp
              congr 2; omega
            · intro a ha b hb heq
              dsimp only at heq
              have ha20 : 2 ^ 20 ≤ a := hS a ha
              have hb20 : 2 ^ 20 ≤ b := hS b hb
              omega
      _ ≤ 2 * ((2 : ℝ) ^ 20) ^ (-(3 / 5 : ℝ)) := sum_inv_eight_fifth_le le_rfl
      _ ≤ 1 / 2 := by
          have h1 : (4096 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
          calc 2 * ((2 : ℝ) ^ 20) ^ (-(3 / 5 : ℝ))
              ≤ 2 * (4096 : ℝ) ^ (-(3 / 5 : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num) h1 (by norm_num)) (by norm_num)
            _ ≤ 2 * (4096 : ℝ) ^ (-(1 / 2 : ℝ)) := by
                refine mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (by norm_num)
            _ = 1 / 32 := by
                rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, ← Real.rpow_natCast (64 : ℝ) 2,
                  ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64)]
                norm_num
            _ ≤ 1 / 2 := by norm_num
  have hprod : ∀ T : Finset ℕ, (∀ p ∈ T, 0 ≤ qProb β p / (p : ℝ) ∧ qProb β p / (p : ℝ) ≤ 1) →
      1 - ∑ p ∈ T, qProb β p / (p : ℝ) ≤ ∏ p ∈ T, (1 - qProb β p / (p : ℝ)) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have ha0 := (hT a (Finset.mem_insert_self a T)).1
      have ha1 := (hT a (Finset.mem_insert_self a T)).2
      have ih' := ih fun p hp => hT p (Finset.mem_insert_of_mem hp)
      have hsum_nn : 0 ≤ ∑ p ∈ T, qProb β p / (p : ℝ) :=
        Finset.sum_nonneg fun p hp => (hT p (Finset.mem_insert_of_mem hp)).1
      nlinarith
  have hbound : ∀ p ∈ S, 0 ≤ qProb β p / (p : ℝ) ∧ qProb β p / (p : ℝ) ≤ 1 := by
    intro p hp
    have hqb := qProb_bounds hδ0 hδ1 hβ p
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := hS p hp; unfold P0 at this; omega : 1 ≤ p)
    exact ⟨div_nonneg hqb.1 (by linarith), (div_le_self hqb.1 hp1).trans (by linarith)⟩
  linarith [hprod S hbound]

def PsetOf (M : ℕ) : Finset ℕ := (Finset.Icc P0 M).filter Nat.Prime

def RallOf (M : ℕ) : Finset ℕ :=
  (Finset.range (M + 1)).filter fun r =>
    2 ≤ r ∧ Squarefree r ∧ ∀ p ∈ r.primeFactors, p ∈ PsetOf M

lemma RallOf_prod_mem {M : ℕ} (S : Finset ℕ) (hS : S ⊆ PsetOf M) (hne : S.Nonempty) :
    (∏ p ∈ S, p) ∈ (Finset.Icc 2 (∏ p ∈ PsetOf M, p)).filter
      (fun r => Squarefree r ∧ ∀ p ∈ r.primeFactors, p ∈ PsetOf M) := by
  have hprimes : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp (hS hp)).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hne
    calc 2 ≤ p := (hprimes p hp).two_le
      _ ≤ ∏ q ∈ S, q := Finset.single_le_prod (fun q hq => (hprimes q hq).one_le) hp
  · refine Finset.prod_le_prod_of_subset_of_one_le hS fun q hq _ =>
      (Finset.mem_filter.mp hq).2.one_le
  · refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hdvd => ?_
    -- product of distinct primes is squarefree
    have hpdvd : p ∣ ∏ q ∈ S, q := dvd_trans (dvd_mul_right p p) hdvd
    obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hpdvd
    have heq : p = q := ((Nat.prime_dvd_prime_iff_eq hp (hprimes q hq)).mp hpq)
    subst heq
    rw [← Finset.mul_prod_erase S _ hq] at hdvd
    have hdvd' : p ∣ ∏ q ∈ S.erase p, q := (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd
    obtain ⟨q', hq', hpq'⟩ := hp.prime.exists_mem_finset_dvd hdvd'
    have heq' : p = q' := (Nat.prime_dvd_prime_iff_eq hp (hprimes q' (Finset.mem_of_mem_erase hq'))).mp hpq'
    exact (Finset.mem_erase.mp hq').1 heq'.symm
  · intro p hp
    have hpdvd : p ∣ ∏ q ∈ S, q := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨q, hq, hpq⟩ := (Nat.prime_of_mem_primeFactors hp).prime.exists_mem_finset_dvd hpdvd
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) (hprimes q hq)).mp hpq
    exact heq ▸ hS hq

def RsqfreeOf (M : ℕ) : Finset ℕ :=
  ((PsetOf M).powerset.filter Finset.Nonempty).image fun S => ∏ p ∈ S, p

lemma mem_RsqfreeOf_iff {M r : ℕ} :
    r ∈ RsqfreeOf M ↔ 2 ≤ r ∧ Squarefree r ∧ ∀ p ∈ r.primeFactors, p ∈ PsetOf M := by
  unfold RsqfreeOf
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨S, ⟨hS, hne⟩, rfl⟩
    have hm := RallOf_prod_mem S hS hne
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    exact ⟨hm.1.1, hm.2.1, hm.2.2⟩
  · rintro ⟨hr2, hsq, hpf⟩
    refine ⟨r.primeFactors, ⟨hpf, ?_⟩, ?_⟩
    · refine Finset.nonempty_iff_ne_empty.mpr fun hem => ?_
      have hprod := Nat.prod_primeFactors_of_squarefree hsq
      rw [hem, Finset.prod_empty] at hprod
      omega
    · exact Nat.prod_primeFactors_of_squarefree hsq

def alphaModel (β : ℝ) : ℝ :=
  ∏' p : ℕ, if p.Prime ∧ P0 ≤ p then 1 - qProb β p / (p : ℝ) else 1

def cCoef (β : ℝ) (α₀ : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 ⌊x / (r : ℝ)⌋₊).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ r.primeFactors),
    (∏ p ∈ r.primeFactors, (qProb β p) ^ (m.factorization p)) *
      ((∑ d ∈ Finset.Icc 1 ⌊x / ((r * m : ℕ) : ℝ)⌋₊, fModel β d) - α₀ * (x / ((r * m : ℕ) : ℝ)))

def dCoef (β : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  (∑ m ∈ (Finset.Icc 1 ⌊x / (r : ℝ)⌋₊).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ r.primeFactors),
      (∏ p ∈ r.primeFactors, (qProb β p) ^ (m.factorization p)) / ((r * m : ℕ) : ℝ)) -
    (∏ p ∈ r.primeFactors, (1 - qProb β p / (p : ℝ))⁻¹) / (r : ℝ)

lemma smooth_sum_tail_le {β δ γ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20)
    (hβ : β = 2 / 5 - 2 * δ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 5)
    {r : ℕ} (hsq : Squarefree r) (hrP : ∀ p ∈ r.primeFactors, P0 ≤ p)
    {x : ℝ} (hx : 1 ≤ x) :
    |(∑ m ∈ (Finset.Icc 1 ⌊x / (r : ℝ)⌋₊).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ r.primeFactors),
        (∏ p ∈ r.primeFactors, (qProb β p) ^ (m.factorization p)) / ((r * m : ℕ) : ℝ)) -
      (∏ p ∈ r.primeFactors, (1 - qProb β p / (p : ℝ))⁻¹) / (r : ℝ)| ≤
    x ^ (γ - 1) * ∏ p ∈ r.primeFactors, (2 * (p : ℝ) ^ (-γ)) := by
  have hr : r ≠ 0 := hsq.ne_zero
  have hr0 : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hx0 : (0 : ℝ) < x := by linarith
  let u : ℕ → ℝ := fun p => qProb β p / (p : ℝ)
  let v : ℕ → ℝ := fun p => qProb β p * (p : ℝ) ^ (-γ)
  have hu : ∀ p ∈ r.primeFactors, 0 ≤ u p ∧ u p ≤ 1 / 2 := by
    intro p hp
    have hqb := qProb_bounds hδ0 hδ1 hβ p
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by have := hrP p hp; unfold P0 at this; omega : 1 ≤ p)
    exact ⟨div_nonneg hqb.1 (by linarith), (div_le_self hqb.1 hp1).trans hqb.2⟩
  have hv : ∀ p ∈ r.primeFactors, 0 ≤ v p ∧ v p ≤ 1 / 2 := by
    intro p hp
    have hqb := qProb_bounds hδ0 hδ1 hβ p
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by have := hrP p hp; unfold P0 at this; omega : 1 ≤ p)
    exact ⟨mul_nonneg hqb.1 (by positivity),
      (mul_le_of_le_one_right hqb.1 (Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith))).trans hqb.2⟩
  let N : ℕ := ⌊x / (r : ℝ)⌋₊
  let S := (Finset.Icc 1 N).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ r.primeFactors)
  let Ssum : ℝ := ∑ m ∈ S, (∏ p ∈ r.primeFactors, (qProb β p) ^ (m.factorization p)) / (m : ℝ)
  have hfinite : ∀ K : ℕ, N + 1 ≤ K →
      0 ≤ (∏ p ∈ r.primeFactors, ∑ j ∈ Finset.range K, (u p) ^ j) - Ssum ∧
      (∏ p ∈ r.primeFactors, ∑ j ∈ Finset.range K, (u p) ^ j) - Ssum ≤
        (x / (r : ℝ)) ^ (γ - 1) * ∏ p ∈ r.primeFactors, (2 : ℝ) := by
    intro K hNK
    let Box : Finset (r.primeFactors → ℕ) := Fintype.piFinset fun _ => Finset.range K
    let valOf : (r.primeFactors → ℕ) → ℕ := fun e => ∏ p : r.primeFactors, p.val ^ (e p)
    let termU : (r.primeFactors → ℕ) → ℝ := fun e => ∏ p : r.primeFactors, (u p.val) ^ (e p)
    let termV : (r.primeFactors → ℕ) → ℝ := fun e => ∏ p : r.primeFactors, (v p.val) ^ (e p)
    have hprod_aux : ∀ (w : ℕ → ℝ),
        (∏ p ∈ r.primeFactors, ∑ j ∈ Finset.range K, (w p) ^ j) =
        ∑ e ∈ Box, ∏ p : r.primeFactors, (w p.val) ^ (e p) := by
      intro w
      rw [← Finset.prod_coe_sort r.primeFactors (fun p => ∑ j ∈ Finset.range K, (w p) ^ j)]
      rw [show (∏ p : r.primeFactors, ∑ j ∈ Finset.range K, (w p.val) ^ j) =
          ∏ p : r.primeFactors, ∑ j : Fin K, (w p.val) ^ j.val from
        Finset.prod_congr rfl fun p _ => (Fin.sum_univ_eq_sum_range (fun j => (w p.val) ^ j) K).symm]
      rw [Fintype.prod_sum]
      refine Finset.sum_bij (fun (f : r.primeFactors → Fin K) _ p => (f p).val) ?_ ?_ ?_ ?_
      · intro f _
        rw [Fintype.mem_piFinset]; intro p; exact Finset.mem_range.mpr (f p).isLt
      · intro f1 _ f2 _ heq; ext p; exact congrArg (fun g => g p) heq
      · intro e he
        rw [Fintype.mem_piFinset] at he
        refine ⟨fun p => ⟨e p, Finset.mem_range.mp (he p)⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    have hprod_u : (∏ p ∈ r.primeFactors, ∑ j ∈ Finset.range K, (u p) ^ j) = ∑ e ∈ Box, termU e :=
      hprod_aux u
    have hprod_v : (∏ p ∈ r.primeFactors, ∑ j ∈ Finset.range K, (v p) ^ j) = ∑ e ∈ Box, termV e :=
      hprod_aux v
    have hval_pos : ∀ e : r.primeFactors → ℕ, 1 ≤ valOf e := fun e =>
      Finset.one_le_prod fun p _ => Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors p.property).pos
    have hval_fact : ∀ (e : r.primeFactors → ℕ) (p : r.primeFactors), (valOf e).factorization p.val = e p := by
      intro e p
      dsimp only [valOf]
      rw [Nat.factorization_prod (fun q _ => pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.property).ne_zero)]
      rw [Finset.sum_apply']
      rw [Finset.sum_eq_single p]
      · rw [(Nat.prime_of_mem_primeFactors p.property).factorization_pow, Finsupp.single_eq_same]
      · intro q _ hqp
        rw [(Nat.prime_of_mem_primeFactors q.property).factorization_pow,
          Finsupp.single_eq_of_ne (fun heq => hqp (Subtype.ext heq.symm))]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    have hval_pf : ∀ e : r.primeFactors → ℕ, ∀ q ∈ (valOf e).primeFactors, q ∈ r.primeFactors := by
      intro e q hq
      have hqd : q ∣ ∏ p : r.primeFactors, p.val ^ (e p) := Nat.dvd_of_mem_primeFactors hq
      obtain ⟨p, _, hqp⟩ := (Nat.prime_of_mem_primeFactors hq).prime.exists_mem_finset_dvd hqd
      have hq' := (Nat.prime_of_mem_primeFactors hq).prime.dvd_of_dvd_pow hqp
      have heq : q = p.val := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq)
        (Nat.prime_of_mem_primeFactors p.property)).mp hq'
      exact heq ▸ p.property
    have hterm_eq : ∀ e : r.primeFactors → ℕ,
        termU e = (∏ p ∈ r.primeFactors, (qProb β p) ^ ((valOf e).factorization p)) / (valOf e : ℝ) := by
      intro e
      dsimp only [termU, u, valOf]
      simp_rw [div_pow]
      rw [Finset.prod_div_distrib, ← Finset.prod_coe_sort r.primeFactors]
      congr 1
      · refine Finset.prod_congr rfl fun p _ => by rw [hval_fact e p]
      · push_cast; rfl
    have htermV_eq : ∀ e : r.primeFactors → ℕ,
        termV e = (∏ p ∈ r.primeFactors, (qProb β p) ^ ((valOf e).factorization p)) * (valOf e : ℝ) ^ (-γ) := by
      intro e
      dsimp only [termV, v, valOf]
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, ← Finset.prod_coe_sort r.primeFactors]
      congr 1
      · refine Finset.prod_congr rfl fun p _ => by rw [hval_fact e p]
      · push_cast
        rw [finset_prod_rpow_aux _ _ (fun p _ => by positivity)]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [← Real.rpow_natCast (p.val : ℝ) (e p), ← Real.rpow_mul (Nat.cast_nonneg _),
          ← Real.rpow_natCast ((p.val : ℝ) ^ (-γ)) (e p), ← Real.rpow_mul (Nat.cast_nonneg _)]
        ring_nf
    let A := Box.filter fun e => valOf e ≤ N
    let B := Box.filter fun e => ¬ valOf e ≤ N
    have hS_eq : Ssum = ∑ e ∈ A, termU e := by
      symm
      refine Finset.sum_bij (fun e _ => valOf e) ?_ ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hval_pos e, (Finset.mem_filter.mp he).2⟩,
          hval_pf e⟩
      · intro e1 _ e2 _ heq
        ext p
        rw [← hval_fact e1 p, ← hval_fact e2 p, heq]
      · intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
        have hmN : m ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
        have hmpf := (Finset.mem_filter.mp hm).2
        let e : r.primeFactors → ℕ := fun p => m.factorization p.val
        have hval_e : valOf e = m := by
          dsimp only [valOf, e]
          have hfm := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
          rw [Finsupp.prod] at hfm
          rw [Finset.prod_coe_sort r.primeFactors (fun p => p ^ m.factorization p)]
          conv_rhs => rw [← hfm]
          symm
          exact Finset.prod_subset (fun p hp => hmpf p (Nat.support_factorization m ▸ hp)) fun p _ hnp => by
            have hz : m.factorization p = 0 := by
              by_contra hne
              exact hnp (Finsupp.mem_support_iff.mpr hne)
            rw [hz, pow_zero]
        have he_mem : e ∈ Box := by
          rw [Fintype.mem_piFinset]
          intro p
          rw [Finset.mem_range]
          dsimp only [e]
          by_cases hpd : p.val ∣ m
          · have hpw : p.val ^ (m.factorization p.val) ≤ m :=
              Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p.val)
            have hlt : m.factorization p.val < p.val ^ (m.factorization p.val) :=
              Nat.lt_pow_self (Nat.prime_of_mem_primeFactors p.property).one_lt
            omega
          · rw [Nat.factorization_eq_zero_of_not_dvd hpd]; omega
        exact ⟨e, Finset.mem_filter.mpr ⟨he_mem, hval_e ▸ hmN⟩, hval_e⟩
      · intro e _; exact hterm_eq e
    have hsplit : (∑ e ∈ Box, termU e) - Ssum = ∑ e ∈ B, termU e := by
      rw [hS_eq]
      have := Finset.sum_filter_add_sum_filter_not Box (fun e => valOf e ≤ N) termU
      linarith
    have hnn_U : ∀ e, 0 ≤ termU e := fun e =>
      Finset.prod_nonneg fun p _ => pow_nonneg (hu p.val p.property).1 _
    have hnn_V : ∀ e, 0 ≤ termV e := fun e =>
      Finset.prod_nonneg fun p _ => pow_nonneg (hv p.val p.property).1 _
    rw [hprod_u, hsplit]
    refine ⟨Finset.sum_nonneg fun e _ => hnn_U e, ?_⟩
    calc (∑ e ∈ B, termU e)
        ≤ ∑ e ∈ B, (x / (r : ℝ)) ^ (γ - 1) * termV e := by
          refine Finset.sum_le_sum fun e he => ?_
          have hgt : N < valOf e := by have := (Finset.mem_filter.mp he).2; omega
          have hxr_lt : x / (r : ℝ) < (valOf e : ℝ) := by
            have := Nat.lt_of_floor_lt hgt
            exact this
          have hxr_pos : 0 < x / (r : ℝ) := div_pos hx0 hr0
          have hv_pos : 0 < (valOf e : ℝ) := by exact_mod_cast hval_pos e
          have hinv : (valOf e : ℝ)⁻¹ ≤ (x / (r : ℝ)) ^ (γ - 1) * (valOf e : ℝ) ^ (-γ) := by
            have h1 : (valOf e : ℝ) ^ (γ - 1) ≤ (x / (r : ℝ)) ^ (γ - 1) :=
              Real.rpow_le_rpow_of_nonpos hxr_pos hxr_lt.le (by linarith)
            calc (valOf e : ℝ)⁻¹ = (valOf e : ℝ) ^ ((γ - 1) + (-γ)) := by
                  rw [show (γ - 1) + (-γ) = (-1 : ℝ) by ring, Real.rpow_neg_one]
              _ = (valOf e : ℝ) ^ (γ - 1) * (valOf e : ℝ) ^ (-γ) := Real.rpow_add hv_pos _ _
              _ ≤ (x / (r : ℝ)) ^ (γ - 1) * (valOf e : ℝ) ^ (-γ) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
          rw [hterm_eq e, htermV_eq e, div_eq_mul_inv, mul_left_comm]
          exact mul_le_mul_of_nonneg_left hinv (Finset.prod_nonneg fun p _ =>
            pow_nonneg (qProb_bounds hδ0 hδ1 hβ p).1 _)
      _ ≤ ∑ e ∈ Box, (x / (r : ℝ)) ^ (γ - 1) * termV e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ =>
            mul_nonneg (by positivity) (hnn_V e)
      _ = (x / (r : ℝ)) ^ (γ - 1) * ∑ e ∈ Box, termV e := (Finset.mul_sum _ _ _).symm
      _ = (x / (r : ℝ)) ^ (γ - 1) * ∏ p ∈ r.primeFactors, ∑ j ∈ Finset.range K, (v p) ^ j := by
          rw [hprod_v]
      _ ≤ (x / (r : ℝ)) ^ (γ - 1) * ∏ p ∈ r.primeFactors, (2 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hprod2 : ∀ S : Finset ℕ, (∀ p ∈ S, p ∈ r.primeFactors) →
              (∏ p ∈ S, ∑ j ∈ Finset.range K, (v p) ^ j) ≤ ∏ _p ∈ S, (2 : ℝ) := by
            intro S hS; induction S using Finset.induction_on with
            | empty => simp
            | @insert p S hp ih =>
              rw [Finset.prod_insert hp, Finset.prod_insert hp]
              have hpr := hS p (Finset.mem_insert_self p S)
              have hgs := summable_geometric_of_lt_one (hv p hpr).1 (by linarith [(hv p hpr).2])
              have hle1 : (∑ j ∈ Finset.range K, (v p) ^ j) ≤ (1 - v p)⁻¹ := by
                rw [← tsum_geometric_of_lt_one (hv p hpr).1 (by linarith [(hv p hpr).2])]
                exact hgs.sum_le_tsum _ fun _ _ => pow_nonneg (hv p hpr).1 _
              have hle2 : (1 - v p)⁻¹ ≤ 2 := by
                rw [inv_le_comm₀ (by linarith [(hv p hpr).2]) (by norm_num)]
                linarith [(hv p hpr).2]
              exact mul_le_mul (hle1.trans hle2) (ih fun q hq => hS q (Finset.mem_insert_of_mem hq))
                (Finset.prod_nonneg fun q hq => Finset.sum_nonneg fun _ _ =>
                  pow_nonneg (hv q (hS q (Finset.mem_insert_of_mem hq))).1 _) (by norm_num)
          exact hprod2 r.primeFactors fun _ h => h
  have htend : Tendsto (fun K : ℕ => (∏ p ∈ r.primeFactors, ∑ j ∈ Finset.range K, (u p) ^ j) - Ssum)
      atTop (𝓝 ((∏ p ∈ r.primeFactors, (1 - u p)⁻¹) - Ssum)) := by
    have hprod_t : Tendsto (fun K : ℕ => ∏ p ∈ r.primeFactors, ∑ j ∈ Finset.range K, (u p) ^ j)
        atTop (𝓝 (∏ p ∈ r.primeFactors, (1 - u p)⁻¹)) := by
      have : ∀ T : Finset ℕ, (∀ p ∈ T, 0 ≤ u p ∧ u p ≤ 1 / 2) →
          Tendsto (fun K : ℕ => ∏ p ∈ T, ∑ j ∈ Finset.range K, (u p) ^ j)
            atTop (𝓝 (∏ p ∈ T, (1 - u p)⁻¹)) := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a T ha ih =>
          simp_rw [Finset.prod_insert ha]
          exact ((hasSum_geometric_of_lt_one (hT a (Finset.mem_insert_self a T)).1
            (by linarith [(hT a (Finset.mem_insert_self a T)).2])).tendsto_sum_nat).mul
            (ih fun p hp => hT p (Finset.mem_insert_of_mem hp))
      exact this r.primeFactors hu
    exact hprod_t.sub_const Ssum
  have h0 : 0 ≤ (∏ p ∈ r.primeFactors, (1 - u p)⁻¹) - Ssum :=
    ge_of_tendsto htend (eventually_atTop.mpr ⟨N + 1, fun K hK => (hfinite K hK).1⟩)
  have h1 : (∏ p ∈ r.primeFactors, (1 - u p)⁻¹) - Ssum ≤
      (x / (r : ℝ)) ^ (γ - 1) * ∏ p ∈ r.primeFactors, (2 : ℝ) :=
    le_of_tendsto htend (eventually_atTop.mpr ⟨N + 1, fun K hK => (hfinite K hK).2⟩)
  have hlhs_eq : |(∑ m ∈ S, (∏ p ∈ r.primeFactors, (qProb β p) ^ (m.factorization p)) / ((r * m : ℕ) : ℝ)) -
      (∏ p ∈ r.primeFactors, (1 - u p)⁻¹) / (r : ℝ)| =
      ((∏ p ∈ r.primeFactors, (1 - u p)⁻¹) - Ssum) / (r : ℝ) := by
    have hsum_div : (∑ m ∈ S, (∏ p ∈ r.primeFactors, (qProb β p) ^ (m.factorization p)) / ((r * m : ℕ) : ℝ)) =
        Ssum / (r : ℝ) := by
      dsimp only [Ssum]; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => by push_cast; rw [div_div, mul_comm (m : ℝ) (r : ℝ)]
    rw [hsum_div, ← sub_div, abs_div, abs_of_pos hr0, abs_sub_comm, abs_of_nonneg h0]
  rw [hlhs_eq]
  have hr_eq : (r : ℝ) ^ (-γ) = ∏ p ∈ r.primeFactors, (p : ℝ) ^ (-γ) := by
    have hsq_eq : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) := by
      have h := Nat.prod_primeFactors_of_squarefree hsq
      calc (r : ℝ) = ((∏ p ∈ r.primeFactors, p : ℕ) : ℝ) := by exact_mod_cast h.symm
        _ = ∏ p ∈ r.primeFactors, (p : ℝ) := by push_cast; rfl
    rw [hsq_eq, finset_prod_rpow_aux _ _ (fun _ _ => Nat.cast_nonneg _)]
  calc ((∏ p ∈ r.primeFactors, (1 - u p)⁻¹) - Ssum) / (r : ℝ)
      ≤ ((x / (r : ℝ)) ^ (γ - 1) * ∏ p ∈ r.primeFactors, (2 : ℝ)) / (r : ℝ) :=
        div_le_div_of_nonneg_right h1 hr0.le
    _ = ((x / (r : ℝ)) ^ (γ - 1) / (r : ℝ)) * ∏ p ∈ r.primeFactors, (2 : ℝ) := by ring
    _ = (x ^ (γ - 1) * (r : ℝ) ^ (-γ)) * ∏ p ∈ r.primeFactors, (2 : ℝ) := by
        congr 1
        rw [Real.div_rpow hx0.le hr0.le, div_div, ← Real.rpow_add_one hr0.ne',
          show (γ - 1) + 1 = γ by ring, div_eq_mul_inv, ← Real.rpow_neg hr0.le]
    _ = x ^ (γ - 1) * ∏ p ∈ r.primeFactors, (2 * (p : ℝ) ^ (-γ)) := by
        rw [hr_eq, mul_assoc, ← Finset.prod_mul_distrib]
        congr 1; exact Finset.prod_congr rfl fun _ _ => mul_comm _ _

lemma markov_moment_2k {Pset : Finset ℕ} {q : ℕ → ℝ}
    (hq : ∀ p ∈ Pset, 0 ≤ q p ∧ q p ≤ 1)
    (f : (Pset → Bool) → ℝ) {t B : ℝ} (ht : 0 < t) (k : ℕ)
    (hE : (∑ Q : Pset → Bool, bernWeight q Pset Q * (f Q) ^ (2 * k)) ≤ B) :
    (∑ Q ∈ Finset.univ.filter (fun Q : Pset → Bool => t < |f Q|), bernWeight q Pset Q) ≤
      B / t ^ (2 * k) := by
  have ht2k : 0 < t ^ (2 * k) := pow_pos ht _
  rw [le_div_iff₀ ht2k, mul_comm, Finset.mul_sum]
  calc (∑ Q ∈ Finset.univ.filter (fun Q : Pset → Bool => t < |f Q|),
          t ^ (2 * k) * bernWeight q Pset Q)
      ≤ ∑ Q ∈ Finset.univ.filter (fun Q : Pset → Bool => t < |f Q|),
          bernWeight q Pset Q * (f Q) ^ (2 * k) := by
        refine Finset.sum_le_sum fun Q hQ => ?_
        have hgt : t < |f Q| := (Finset.mem_filter.mp hQ).2
        have hpw : t ^ (2 * k) ≤ (f Q) ^ (2 * k) := by
          rw [show (f Q) ^ (2 * k) = |f Q| ^ (2 * k) by rw [pow_mul, pow_mul, sq_abs]]
          exact pow_le_pow_left₀ ht.le hgt.le _
        rw [mul_comm (t ^ (2 * k))]
        exact mul_le_mul_of_nonneg_left hpw (bernWeight_nonneg hq Q)
    _ ≤ ∑ Q : Pset → Bool, bernWeight q Pset Q * (f Q) ^ (2 * k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun Q _ _ =>
          mul_nonneg (bernWeight_nonneg hq Q) (by rw [pow_mul]; positivity)
    _ ≤ B := hE

lemma markov_nonneg {Pset : Finset ℕ} {q : ℕ → ℝ}
    (hq : ∀ p ∈ Pset, 0 ≤ q p ∧ q p ≤ 1)
    (f : (Pset → Bool) → ℝ) (hf : ∀ Q, 0 ≤ f Q) {t B : ℝ} (ht : 0 < t)
    (hE : (∑ Q : Pset → Bool, bernWeight q Pset Q * f Q) ≤ B) :
    (∑ Q ∈ Finset.univ.filter (fun Q : Pset → Bool => t < f Q), bernWeight q Pset Q) ≤ B / t := by
  rw [le_div_iff₀ ht, mul_comm, Finset.mul_sum]
  calc (∑ Q ∈ Finset.univ.filter (fun Q : Pset → Bool => t < f Q), t * bernWeight q Pset Q)
      ≤ ∑ Q ∈ Finset.univ.filter (fun Q : Pset → Bool => t < f Q), bernWeight q Pset Q * f Q := by
        refine Finset.sum_le_sum fun Q hQ => ?_
        rw [mul_comm t]
        exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hQ).2.le (bernWeight_nonneg hq Q)
    _ ≤ ∑ Q : Pset → Bool, bernWeight q Pset Q * f Q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun Q _ _ =>
          mul_nonneg (bernWeight_nonneg hq Q) (hf Q)
    _ ≤ B := hE

lemma sum_nat_rpow_neg_one_sub_le {γ : ℝ} (hγ : 0 < γ) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 - γ)) ≤ 1 + 1 / γ := by
  have hsumm : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-1 - γ)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
  have hsplit := hsumm.tsum_eq_zero_add
  simp only [Nat.cast_add, Nat.cast_one, zero_add, Real.one_rpow] at hsplit
  push_cast
  rw [hsplit]
  have ht := tail_rpow_sum_le (γ := 1 + γ) (by linarith) (K := 2) le_rfl
  have heq_t : (fun b : ℕ => ((b : ℝ) + 1 + 1) ^ (-1 - γ)) =
      fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (-(1 + γ)) := by
    ext n; push_cast; congr 1 <;> ring
  rw [heq_t]
  refine add_le_add_right (ht.trans_eq ?_) 1
  norm_num

lemma multipliable_one_sub_of_summable {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hf1 : ∀ n, f n ≤ 1 / 2) (hs : Summable f) :
    Multipliable (fun n => 1 - f n) := by
  have hlog_summ : Summable (fun n => Real.log (1 - f n)) := by
    refine Summable.of_norm_bounded (hs.mul_left 2) fun n => ?_
    have hpos : 0 < 1 - f n := by linarith [hf1 n]
    have hle0 : Real.log (1 - f n) ≤ 0 := Real.log_nonpos hpos.le (by linarith [hf0 n])
    rw [Real.norm_eq_abs, abs_of_nonpos hle0]
    have h1 : 1 + 2 * f n ≤ Real.exp (2 * f n) := by linarith [Real.add_one_le_exp (2 * f n)]
    have h2 : Real.exp (-(2 * f n)) ≤ 1 - f n := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hpos]
      have h3 : (1 - f n)⁻¹ ≤ 1 + 2 * f n := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        nlinarith [hf0 n, hf1 n]
      exact h3.trans h1
    have hlog := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp] at hlog
    linarith
  have h := hlog_summ.hasSum.rexp
  have heq_f : (Real.exp ∘ fun n => Real.log (1 - f n)) = fun n => 1 - f n :=
    funext fun n => Real.exp_log (by linarith [hf1 n])
  rw [heq_f] at h
  exact h.multipliable

lemma prod_PsetOf_tendsto_alphaModel {β δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20)
    (hβ : β = 2 / 5 - 2 * δ) :
    Tendsto (fun M : ℕ => ∏ p ∈ PsetOf M, (1 - qProb β p / (p : ℝ))) atTop (𝓝 (alphaModel β)) := by
  let f : ℕ → ℝ := fun p => if p.Prime ∧ P0 ≤ p then qProb β p / (p : ℝ) else 0
  have hf0 : ∀ p, 0 ≤ f p := fun p => by
    dsimp only [f]; split_ifs
    · exact div_nonneg (qProb_bounds hδ0 hδ1 hβ p).1 (Nat.cast_nonneg _)
    · exact le_rfl
  have hf1 : ∀ p, f p ≤ 1 / 2 := fun p => by
    dsimp only [f]; split_ifs with hp
    · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by have := hp.2; unfold P0 at this; omega : 1 ≤ p)
      exact (div_le_self (qProb_bounds hδ0 hδ1 hβ p).1 hp1).trans (qProb_bounds hδ0 hδ1 hβ p).2
    · norm_num
  have hfs : Summable f := by
    have hs_tail : Summable (fun n : ℕ => ((n + 2 ^ 20 : ℕ) : ℝ) ^ (-(8 / 5 : ℝ))) :=
      (summable_nat_add_iff (2 ^ 20)).mpr (Real.summable_nat_rpow.mpr (by norm_num : -(8 / 5 : ℝ) < -1))
    have hs_base : Summable (fun n : ℕ => (n : ℝ) ^ (-(8 / 5 : ℝ))) :=
      Real.summable_nat_rpow.mpr (by norm_num : -(8 / 5 : ℝ) < -1)
    refine Summable.of_nonneg_of_le hf0 (fun p => ?_) hs_base
    dsimp only [f]; split_ifs with hp
    · exact qProb_div_le hδ0 hδ1 hβ p hp.2
    · exact Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hm := multipliable_one_sub_of_summable hf0 hf1 hfs
  have hhp : HasProd (fun p : ℕ => 1 - f p) (alphaModel β) := by
    have heq : (fun p : ℕ => 1 - f p) =
        fun p => if p.Prime ∧ P0 ≤ p then 1 - qProb β p / (p : ℝ) else 1 := by
      ext p; dsimp only [f]; split_ifs <;> ring
    rw [alphaModel, ← heq]
    exact hm.hasProd
  have ht := (hhp.tendsto_prod_nat).comp (tendsto_add_atTop_nat 1)
  refine ht.congr fun M => ?_
  change (∏ p ∈ Finset.range (M + 1), (1 - f p)) = ∏ p ∈ PsetOf M, (1 - qProb β p / (p : ℝ))
  have hrew : (∏ p ∈ Finset.range (M + 1), (1 - f p)) =
      ∏ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime ∧ P0 ≤ p), (1 - f p) := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun p hp hnp => ?_
    have : ¬ (p.Prime ∧ P0 ≤ p) := fun h => hnp (Finset.mem_filter.mpr ⟨hp, h⟩)
    simp [f, this]
  rw [hrew]
  have hset : (Finset.range (M + 1)).filter (fun p => p.Prime ∧ P0 ≤ p) = PsetOf M := by
    ext p; unfold PsetOf; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h3, by omega⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h3, h1⟩
  rw [hset]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hmem := Finset.mem_filter.mp hp
  have hIcc := Finset.mem_Icc.mp hmem.1
  simp [f, hmem.2, hIcc.1]

private lemma rad_props {e : ℕ} (he0 : e ≠ 0) :
    let r : ℕ := ∏ p ∈ e.primeFactors, p
    r.primeFactors = e.primeFactors ∧ Squarefree r ∧ r ∣ e := by
  intro r
  have hpf_r : r.primeFactors = e.primeFactors := by
    have hpr : ∀ p ∈ e.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    ext p
    simp only [Nat.mem_primeFactors, r]
    constructor
    · rintro ⟨hp, hpd, _⟩
      obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hpd
      have := (Nat.prime_dvd_prime_iff_eq hp (hpr q hq)).mp hpq
      exact this ▸ Nat.mem_primeFactors.mp hq
    · intro hp
      refine ⟨hp.1, Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr hp), ?_⟩
      exact (Finset.prod_pos fun q hq => (hpr q hq).pos).ne'
  have hsq_r : Squarefree r := by
    refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hdvd => ?_
    have hpd : p ∣ r := dvd_trans (dvd_mul_right p p) hdvd
    obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hpd
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp hpq
    subst heq
    dsimp only [r] at hdvd
    rw [← Finset.mul_prod_erase e.primeFactors _ hq] at hdvd
    have hdvd' := (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd
    obtain ⟨q', hq', hpq'⟩ := hp.prime.exists_mem_finset_dvd hdvd'
    have := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq'))).mp hpq'
    exact (Finset.mem_erase.mp hq').1 this.symm
  have hr_dvd : r ∣ e := by
    have hfm := (Nat.prod_factorization_pow_eq_self he0).symm
    rw [Finsupp.prod, Nat.support_factorization e] at hfm
    rw [hfm]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hge : 1 ≤ e.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization e ▸ hp))
    exact dvd_pow_self p (by omega)
  exact ⟨hpf_r, hsq_r, hr_dvd⟩

private lemma dOne_split_e_fiber {β : ℝ} {Q : ℕ → Bool} {N M r : ℕ} (h : ℕ → ℝ)
    (hr : r ∈ RsqfreeOf M) :
    let Pset := PsetOf M
    let Qp : Pset → Bool := fun p => Q p.val
    let T := (Finset.Icc 2 N).filter fun e => ∀ p ∈ e.primeFactors, P0 ≤ p
    (∑ e ∈ T.filter (fun e => (∏ p ∈ e.primeFactors, p) = r), gCoef β Q e * h e) =
    gSqfree (qProb β) Pset Qp r *
      ∑ m ∈ (Finset.Icc 1 (N / r)).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ r.primeFactors),
        (∏ p ∈ r.primeFactors, (qProb β p) ^ (m.factorization p)) * h (r * m) := by
  intro Pset Qp T
  obtain ⟨hr2, hsq, hrP⟩ := mem_RsqfreeOf_iff.mp hr
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun m _ => r * m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    have hmul : r * m ≤ N := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (by omega : 0 < r)).mp hm.1.2
    have hpf : (r * m).primeFactors = r.primeFactors := by
      rw [Nat.primeFactors_mul (by omega) (by omega)]
      exact Finset.union_eq_left.mpr hm.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hr2.trans (Nat.le_mul_of_pos_right r hm.1.1), hmul⟩, fun p hp => ?_⟩, ?_⟩
    · rw [hpf] at hp
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (hrP p hp)).1).1
    · rw [hpf]
      exact Nat.prod_primeFactors_of_squarefree hsq
  · intro m1 _ m2 _ heq
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) heq
  · intro e he
    simp only [T, Finset.mem_filter, Finset.mem_Icc] at he
    have he0 : e ≠ 0 := by omega
    obtain ⟨hpf_r, _, hr_dvd⟩ := rad_props he0
    rw [he.2] at hpf_r hr_dvd
    refine ⟨e / r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hr_dvd) (by omega), Nat.div_le_div_right he.1.1.2⟩,
      fun p hp => ?_⟩, Nat.mul_div_cancel' hr_dvd⟩
    rw [hpf_r]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.div_dvd_of_dvd hr_dvd), he0⟩
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    have hge := gCoef_eq_gSqfree_mul (β := β) Pset Qp
      (fun q hq => ⟨(Finset.mem_filter.mp hq).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1⟩)
      hsq hrP (by omega) hm.2
    have hpf : (r * m).primeFactors = r.primeFactors := by
      rw [Nat.primeFactors_mul hsq.ne_zero (by omega)]
      exact Finset.union_eq_left.mpr hm.2
    have heq_g : gCoef β Q (r * m) = gCoef β (fun q => if hq : q ∈ Pset then Q q else false) (r * m) := by
      unfold gCoef
      split_ifs
      · rfl
      · refine Finset.prod_congr rfl fun q hq => ?_
        rw [hpf] at hq
        dsimp only
        rw [dite_eq_left (hrP q hq)]
    rw [heq_g, hge, mul_assoc]

private lemma dOne_split_e {β : ℝ} {Q : ℕ → Bool} {N M : ℕ} (hN1 : 1 ≤ N) (hM : N ≤ M) (h : ℕ → ℝ) :
    let Pset := PsetOf M
    let Qp : Pset → Bool := fun p => Q p.val
    (∑ e ∈ Finset.Icc 1 N, gCoef β Q e * h e) =
    h 1 + ∑ r ∈ RsqfreeOf M, gSqfree (qProb β) Pset Qp r *
      ∑ m ∈ (Finset.Icc 1 (N / r)).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ r.primeFactors),
        (∏ p ∈ r.primeFactors, (qProb β p) ^ (m.factorization p)) * h (r * m) := by
  intro Pset Qp
  have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext e; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    show gCoef β Q 1 = 1 by
      unfold gCoef
      rw [ite_eq_right (by simp only [one_ne_zero, Nat.primeFactors_one, Finset.notMem_empty,
        false_and, exists_false, or_self, not_false_eq_true]),
        Nat.primeFactors_one, Finset.prod_empty], one_mul]
  refine congrArg (h 1 + ·) ?_
  let T := (Finset.Icc 2 N).filter fun e => ∀ p ∈ e.primeFactors, P0 ≤ p
  have hT_eq : (∑ e ∈ Finset.Icc 2 N, gCoef β Q e * h e) = ∑ e ∈ T, gCoef β Q e * h e := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hne => ?_
    have : ¬ ∀ p ∈ e.primeFactors, P0 ≤ p := fun ha => hne (Finset.mem_filter.mpr ⟨he, ha⟩)
    push Not at this
    obtain ⟨p, hp, hlt⟩ := this
    unfold gCoef; rw [ite_eq_left (Or.inr ⟨p, hp, hlt⟩), zero_mul]
  rw [hT_eq]
  have hmaps : ∀ e ∈ T, (∏ p ∈ e.primeFactors, p) ∈ RsqfreeOf M := fun e he => by
    simp only [T, Finset.mem_filter, Finset.mem_Icc] at he
    have he0 : e ≠ 0 := by omega
    obtain ⟨hpf_r, hsq_r, _⟩ := rad_props he0
    obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < e)
    have hr2 : 2 ≤ ∏ q ∈ e.primeFactors, q :=
      (Nat.prime_of_mem_primeFactors hp).two_le.trans
        (Finset.single_le_prod (fun q hq => (Nat.prime_of_mem_primeFactors hq).one_le) hp)
    exact mem_RsqfreeOf_iff.mpr ⟨hr2, hsq_r, fun q hq => by
      rw [hpf_r] at hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨he.2 q hq, (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)).trans (he.1.2.trans hM)⟩,
        Nat.prime_of_mem_primeFactors hq⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  exact Finset.sum_congr rfl fun r hr => dOne_split_e_fiber h hr

private lemma dOne_prod_id {β : ℝ} {Q : ℕ → Bool} {M : ℕ}
    (hq_le : ∀ p ∈ PsetOf M, qProb β p ≤ 1 / 2) :
    let Pset := PsetOf M
    let Qp : Pset → Bool := fun p => Q p.val
    let αM := ∏ p ∈ Pset, (1 - qProb β p / (p : ℝ))
    αM * (1 + ∑ r ∈ RsqfreeOf M, gSqfree (qProb β) Pset Qp r *
      (∏ p ∈ r.primeFactors, (1 - qProb β p / (p : ℝ))⁻¹) / (r : ℝ)) =
    ∏ p ∈ Pset, if Q p then 1 - (p : ℝ)⁻¹ else 1 := by
  intro Pset Qp αM
  let a : ℕ → ℝ := fun p =>
    (if h : p ∈ Pset then -xiBool (qProb β p) (Qp ⟨p, h⟩) else 0) *
      (1 - qProb β p / (p : ℝ))⁻¹ / (p : ℝ)
  have h1 : (∏ p ∈ Pset, (1 + a p)) =
      1 + ∑ r ∈ RsqfreeOf M, gSqfree (qProb β) Pset Qp r *
        (∏ p ∈ r.primeFactors, (1 - qProb β p / (p : ℝ))⁻¹) / (r : ℝ) := by
    rw [Finset.prod_one_add]
    have hpow : Pset.powerset = insert ∅ (Pset.powerset.filter Finset.Nonempty) := by
      ext S; simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro h; by_cases he : S = ∅
        · exact Or.inl he
        · exact Or.inr ⟨h, Finset.nonempty_iff_ne_empty.mpr he⟩
      · rintro (rfl | ⟨h, _⟩); exact Finset.empty_subset _; exact h
    rw [hpow, Finset.sum_insert (by simp only [Finset.mem_filter, Finset.not_nonempty_empty,
      and_false, not_false_eq_true]), Finset.prod_empty]
    refine congrArg (1 + ·) ?_
    unfold RsqfreeOf
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hSsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hprimes : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp (hSsub hp)).2
      have hpf : (∏ p ∈ S, p).primeFactors = S := by
        ext p; simp only [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hp, hpd, _⟩
          obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hpd
          exact ((Nat.prime_dvd_prime_iff_eq hp (hprimes q hq)).mp hpq) ▸ hq
        · intro hp
          exact ⟨hprimes p hp, Finset.dvd_prod_of_mem _ hp, (Finset.prod_pos fun q hq => (hprimes q hq).pos).ne'⟩
      rw [gSqfree, hpf]
      dsimp only [a]
      simp_rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
      congr 1; push_cast; rfl
    · intro S1 h1 S2 h2 heq
      dsimp only at heq
      have hS1sub := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
      have hS2sub := Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
      have hpf1 : (∏ p ∈ S1, p).primeFactors = S1 := by
        ext p; simp only [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hp, hpd, _⟩
          obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hpd
          exact ((Nat.prime_dvd_prime_iff_eq hp (Finset.mem_filter.mp (hS1sub hq)).2).mp hpq) ▸ hq
        · intro hp
          exact ⟨(Finset.mem_filter.mp (hS1sub hp)).2,
            Finset.dvd_prod_of_mem _ hp,
            (Finset.prod_pos fun q hq => (Finset.mem_filter.mp (hS1sub hq)).2.pos).ne'⟩
      have hpf2 : (∏ p ∈ S2, p).primeFactors = S2 := by
        ext p; simp only [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hp, hpd, _⟩
          obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hpd
          exact ((Nat.prime_dvd_prime_iff_eq hp (Finset.mem_filter.mp (hS2sub hq)).2).mp hpq) ▸ hq
        · intro hp
          exact ⟨(Finset.mem_filter.mp (hS2sub hp)).2,
            Finset.dvd_prod_of_mem _ hp,
            (Finset.prod_pos fun q hq => (Finset.mem_filter.mp (hS2sub hq)).2.pos).ne'⟩
      rw [← hpf1, ← hpf2, heq]
  rw [← h1, show αM = ∏ p ∈ Pset, (1 - qProb β p / (p : ℝ)) from rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
  have hden : 1 - qProb β p / (p : ℝ) ≠ 0 := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
    have h2 : qProb β p / (p : ℝ) ≤ 1 / 2 :=
      (div_le_self (by unfold qProb; split_ifs <;> positivity) hp1).trans (hq_le p hp)
    linarith
  dsimp only [a, Qp, xiBool]
  simp only [dite_eq_left hp]
  have hsub : (p : ℝ) - qProb β p ≠ 0 := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
    linarith [hq_le p hp]
  cases hQ : Q p <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    field_simp [hp0, hden, hsub] <;> ring

lemma dOne_sum_eq_decomp {β α₀ : ℝ} {Q : ℕ → Bool}
    (hQP : ∀ p, Q p = true → p.Prime ∧ P0 ≤ p)
    {x : ℝ} (hx : 1 ≤ x) {M : ℕ} (hM : ⌊x⌋₊ ≤ M)
    (hq_le : ∀ p ∈ PsetOf M, qProb β p ≤ 1 / 2) :
    let Pset := PsetOf M
    let Qp : Pset → Bool := fun p => Q p.val
    let αM := ∏ p ∈ Pset, (1 - qProb β p / (p : ℝ))
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, dOne Q n) -
      (∏ p ∈ Pset, if Q p then 1 - (p : ℝ)⁻¹ else 1) * x =
    (α₀ - αM) * x * (∑ e ∈ Finset.Icc 1 ⌊x⌋₊, gCoef β Q e / (e : ℝ)) +
      αM * (x * ∑ r ∈ RsqfreeOf M, gSqfree (qProb β) Pset Qp r * dCoef β r x) +
      ((∑ d ∈ Finset.Icc 1 ⌊x⌋₊, fModel β d) - α₀ * x) +
      (∑ r ∈ RsqfreeOf M, gSqfree (qProb β) Pset Qp r * cCoef β α₀ r x) := by
  intro Pset Qp αM
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hQext_eq : ∀ p ∈ Pset, (if h : p ∈ Pset then Qp ⟨p, h⟩ else false) = Q p :=
    fun p hp => by simp [Qp, hp]
  have hswap : (∑ n ∈ Finset.Icc 1 N, dOne Q n) =
      ∑ e ∈ Finset.Icc 1 N, gCoef β Q e * ∑ d ∈ Finset.Icc 1 ⌊x / (e : ℝ)⌋₊, fModel β d := by
    have h1 : (∑ n ∈ Finset.Icc 1 N, dOne Q n) =
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, fModel β d * gCoef β Q (n / d) :=
      Finset.sum_congr rfl fun n hn =>
        dOne_eq_conv Q (fun p hp => (hQP p hp).2) (by have := (Finset.mem_Icc.mp hn).1; omega)
    rw [h1]
    have hbij : (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, fModel β d * gCoef β Q (n / d)) =
        ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N),
          gCoef β Q p.1 * fModel β p.2 := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun a _ => (a.1 / a.2, a.2)) ?_ ?_ ?_ ?_
      · rintro ⟨n, d⟩ hnd
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hnd
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hnd.2.1 (by omega)
        have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hnd.2.1) hd1
        have hmul : n / d * d = n := Nat.div_mul_cancel hnd.2.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, ?_⟩,
          Finset.mem_Icc.mpr ⟨hd1, ?_⟩⟩, by dsimp only; omega⟩
        · calc n / d ≤ n / d * d := Nat.le_mul_of_pos_right _ hd1
            _ = n := hmul
            _ ≤ N := hnd.1.2
        · calc d ≤ n / d * d := Nat.le_mul_of_pos_left _ hq1
            _ = n := hmul
            _ ≤ N := hnd.1.2
      · rintro ⟨n1, d1⟩ h1 ⟨n2, d2⟩ h2 heq
        simp only [Prod.mk.injEq] at heq
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h1 h2
        have hn : n1 = n2 := by
          calc n1 = n1 / d1 * d1 := (Nat.div_mul_cancel h1.2.1).symm
            _ = n2 / d2 * d2 := by rw [heq.1, heq.2]
            _ = n2 := Nat.div_mul_cancel h2.2.1
        exact Sigma.ext hn (heq_of_eq heq.2)
      · rintro ⟨e, d⟩ hed
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hed
        have hpos : 1 ≤ e * d := Nat.mul_pos hed.1.1.1 hed.1.2.1
        refine ⟨⟨e * d, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hed.2⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_left d e, Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hpos)⟩⟩, ?_⟩
        ext
        · exact Nat.mul_div_cancel e hed.1.2.1
        · rfl
      · rintro ⟨n, d⟩ _; exact mul_comm _ _
    rw [hbij, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun e he => ?_
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have he0 : (0 : ℝ) < e := by exact_mod_cast he1
    have hfl : ⌊x / (e : ℝ)⌋₊ = N / e := by
      have h1 : ∀ d : ℕ, d ≤ ⌊x / (e : ℝ)⌋₊ ↔ e * d ≤ N := fun d => by
        rw [Nat.le_floor_iff (by positivity), le_div_iff₀ he0, mul_comm (d : ℝ) (e : ℝ)]
        have : ((e * d : ℕ) : ℝ) = (e : ℝ) * (d : ℝ) := by push_cast; rfl
        rw [← this, ← Nat.le_floor_iff (by linarith : 0 ≤ x)]
      have h2 : ∀ d : ℕ, d ≤ N / e ↔ e * d ≤ N := fun d => by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < e), mul_comm]
      exact le_antisymm ((h2 _).mpr ((h1 _).mp le_rfl)) ((h1 _).mpr ((h2 _).mp le_rfl))
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hfilt : (Finset.Icc 1 N).filter (fun d => e * d ≤ N) = Finset.Icc 1 ⌊x / (e : ℝ)⌋₊ := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc, hfl, Nat.le_div_iff_mul_le (by omega : 0 < e)]
      constructor
      · rintro ⟨⟨hd1, _⟩, hmul⟩; exact ⟨hd1, by rwa [mul_comm]⟩
      · rintro ⟨hd1, hmul⟩
        refine ⟨⟨hd1, ?_⟩, by rwa [mul_comm]⟩
        calc d = d * 1 := (mul_one d).symm
          _ ≤ d * e := Nat.mul_le_mul_left d he1
          _ ≤ N := hmul
    rw [hfilt]
  have hsplit_e : ∀ (h : ℕ → ℝ),
      (∑ e ∈ Finset.Icc 1 N, gCoef β Q e * h e) =
      h 1 + ∑ r ∈ RsqfreeOf M, gSqfree (qProb β) Pset Qp r *
        ∑ m ∈ (Finset.Icc 1 (N / r)).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ r.primeFactors),
          (∏ p ∈ r.primeFactors, (qProb β p) ^ (m.factorization p)) * h (r * m) :=
    fun h => dOne_split_e hN1 hM h
  have hprod_id : αM * (1 + ∑ r ∈ RsqfreeOf M, gSqfree (qProb β) Pset Qp r *
        (∏ p ∈ r.primeFactors, (1 - qProb β p / (p : ℝ))⁻¹) / (r : ℝ)) =
      ∏ p ∈ Pset, if Q p then 1 - (p : ℝ)⁻¹ else 1 :=
    dOne_prod_id hq_le
  have hfl_eq : ∀ r : ℕ, 1 ≤ r → N / r = ⌊x / (r : ℝ)⌋₊ := fun r hr => by
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    refine le_antisymm ?_ ?_
    · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hr0, mul_comm]
      have : ((r * (N / r) : ℕ) : ℝ) ≤ x :=
        (by exact_mod_cast Nat.mul_div_le N r : ((r * (N / r) : ℕ) : ℝ) ≤ (N : ℝ)).trans (Nat.floor_le (by linarith))
      push_cast at this; linarith
    · rw [Nat.le_div_iff_mul_le (by omega : 0 < r), mul_comm]
      refine (Nat.le_floor_iff (by linarith : 0 ≤ x)).mpr ?_
      have := (Nat.floor_le (by positivity : 0 ≤ x / (r : ℝ)))
      rw [le_div_iff₀ hr0] at this; push_cast; linarith
  have hsplit1 := hsplit_e (fun e => (e : ℝ)⁻¹)
  have hsplit2 := hsplit_e (fun e => (∑ d ∈ Finset.Icc 1 ⌊x / (e : ℝ)⌋₊, fModel β d) - α₀ * (x / (e : ℝ)))
  simp only [Nat.cast_one, inv_one, div_one] at hsplit1 hsplit2
  have hswap2 : (∑ n ∈ Finset.Icc 1 N, dOne Q n) =
      α₀ * x * (∑ e ∈ Finset.Icc 1 N, gCoef β Q e / (e : ℝ)) +
      (∑ e ∈ Finset.Icc 1 N, gCoef β Q e *
        ((∑ d ∈ Finset.Icc 1 ⌊x / (e : ℝ)⌋₊, fModel β d) - α₀ * (x / (e : ℝ)))) := by
    rw [hswap, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => by ring
  have hd_eq : (∑ r ∈ RsqfreeOf M, gSqfree (qProb β) Pset Qp r * dCoef β r x) =
      (∑ r ∈ RsqfreeOf M, gSqfree (qProb β) Pset Qp r *
        ∑ m ∈ (Finset.Icc 1 (N / r)).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ r.primeFactors),
          (∏ p ∈ r.primeFactors, (qProb β p) ^ (m.factorization p)) * ((r * m : ℕ) : ℝ)⁻¹) -
      (∑ r ∈ RsqfreeOf M, gSqfree (qProb β) Pset Qp r *
        (∏ p ∈ r.primeFactors, (1 - qProb β p / (p : ℝ))⁻¹) / (r : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr2 : 2 ≤ r := (mem_RsqfreeOf_iff.mp hr).1
    unfold dCoef
    rw [hfl_eq r (by omega)]
    simp_rw [div_eq_mul_inv]
    ring
  have hc_eq : (∑ r ∈ RsqfreeOf M, gSqfree (qProb β) Pset Qp r * cCoef β α₀ r x) =
      ∑ r ∈ RsqfreeOf M, gSqfree (qProb β) Pset Qp r *
        ∑ m ∈ (Finset.Icc 1 (N / r)).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ r.primeFactors),
          (∏ p ∈ r.primeFactors, (qProb β p) ^ (m.factorization p)) *
            ((∑ d ∈ Finset.Icc 1 ⌊x / ((r * m : ℕ) : ℝ)⌋₊, fModel β d) - α₀ * (x / ((r * m : ℕ) : ℝ))) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr2 : 2 ≤ r := (mem_RsqfreeOf_iff.mp hr).1
    unfold cCoef
    rw [hfl_eq r (by omega)]
  have hsum_div : (∑ e ∈ Finset.Icc 1 N, gCoef β Q e / (e : ℝ)) =
      ∑ e ∈ Finset.Icc 1 N, gCoef β Q e * (e : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun _ _ => div_eq_mul_inv _ _
  rw [hswap2, hsplit2, ← hc_eq, show α₀ * x * (∑ e ∈ Finset.Icc 1 N, gCoef β Q e / (e : ℝ)) =
    (α₀ - αM) * x * (∑ e ∈ Finset.Icc 1 N, gCoef β Q e / (e : ℝ)) +
    αM * x * (∑ e ∈ Finset.Icc 1 N, gCoef β Q e / (e : ℝ)) by ring,
    hsum_div, hsplit1]
  linear_combination x * hprod_id - αM * x * hd_eq


end Bh02Proof
