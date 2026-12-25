import Conjectures.TriangleLogSaving.Bh02.ModelMain
import Conjectures.TriangleLogSaving.Bh02.SelectHelpers

noncomputable section
namespace Bh02Proof
open Complex Filter Topology MeasureTheory Set Finset

private lemma smooth_euler_prod_abs (S₀ : Finset ℕ) (hS_prime : ∀ p ∈ S₀, p.Prime)
    {γ : ℝ} (hγ : 0 < γ) :
    let eγ : ℕ → ℝ := fun m => if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p ∈ S₀ then (m : ℝ) ^ (-γ) else 0
    Summable eγ ∧
    (∑' m : ℕ, eγ m) = ∏ p ∈ S₀, (1 - (p : ℝ) ^ (-γ))⁻¹ ∧
    0 < ∏ p ∈ S₀, (1 - (p : ℝ) ^ (-γ))⁻¹ := by
  intro eγ
  have hS_lt : ∀ p ∈ S₀, 0 ≤ (p : ℝ) ^ (-γ) ∧ (p : ℝ) ^ (-γ) < 1 := fun p hp => by
    have hpr : p.Prime := hS_prime p hp
    exact ⟨by positivity, Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpr.one_lt) (by linarith)⟩
  have hpart_le : ∀ N : ℕ, (∑ m ∈ Finset.range N, eγ m) ≤ ∏ p ∈ S₀, (1 - (p : ℝ) ^ (-γ))⁻¹ := by
    intro N
    let φ : ℕ → (S₀ → Fin (N + 1)) := fun m p => ⟨min (m.factorization p.val) N, by omega⟩
    let T := (Finset.range N).filter fun m => m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p ∈ S₀
    have hsum_eq : (∑ m ∈ Finset.range N, eγ m) = ∑ m ∈ T, (m : ℝ) ^ (-γ) := by
      have : (∑ m ∈ Finset.range N, eγ m) = ∑ m ∈ T, eγ m := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnm => ?_
        dsimp only [eγ]
        exact ite_eq_right fun h => hnm (Finset.mem_filter.mpr ⟨hm, h⟩)
      rw [this]; refine Finset.sum_congr rfl fun m hm => ite_eq_left (Finset.mem_filter.mp hm).2
    have hle_exp : ∀ m ∈ T, ∀ p ∈ S₀, m.factorization p ≤ N := fun m hm p hp => by
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hm).2.1
      have hmN : m < N := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      by_cases hpd : p ∣ m
      · have hpw : p ^ (m.factorization p) ≤ m := Nat.le_of_dvd hm1 (Nat.ordProj_dvd m p)
        have hlt := Nat.lt_pow_self (hS_prime p hp).one_lt (n := m.factorization p)
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpd]; omega
    have hinj : Set.InjOn φ T := by
      intro m1 hm1 m2 hm2 heq
      have h1 := (Finset.mem_filter.mp hm1).2.1
      have h2 := (Finset.mem_filter.mp hm2).2.1
      refine Nat.factorization_inj h1 h2 ?_
      ext p
      by_cases hp : p ∈ S₀
      · have hf := congrArg (fun f : S₀ → Fin (N + 1) => (f ⟨p, hp⟩).val) heq
        dsimp only [φ] at hf
        rw [Nat.min_eq_left (hle_exp m1 hm1 p hp), Nat.min_eq_left (hle_exp m2 hm2 p hp)] at hf
        exact hf
      · have hnot : ∀ m ∈ T, m.factorization p = 0 := fun m hm => by
          by_contra hne
          have hmem : p ∈ m.primeFactors := Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hne
          exact hp ((Finset.mem_filter.mp hm).2.2 p hmem)
        rw [hnot m1 hm1, hnot m2 hm2]
    have hpow_m : ∀ m ∈ T, (m : ℝ) ^ (-γ) = ∏ p : S₀, ((p.val : ℝ) ^ (-γ)) ^ (φ m p).val := by
      intro m hm
      have hm0 := (Finset.mem_filter.mp hm).2.1
      have hfm := (Nat.prod_factorization_pow_eq_self hm0).symm
      rw [Finsupp.prod] at hfm
      have hsub : m.factorization.support ⊆ S₀ := fun p hp => by
        rw [Nat.support_factorization] at hp
        exact (Finset.mem_filter.mp hm).2.2 p hp
      have hprod_m : m = ∏ p ∈ S₀, p ^ (m.factorization p) := by
        refine hfm.trans (Finset.prod_subset hsub fun p _ hnp => ?_)
        rw [Finsupp.notMem_support_iff.mp hnp, pow_zero]
      have hprodR : (m : ℝ) = ∏ p : S₀, (p.val : ℝ) ^ (m.factorization p.val) := by
        rw [Finset.prod_coe_sort S₀ (fun p => (p : ℝ) ^ (m.factorization p))]
        exact_mod_cast hprod_m
      have hpr_rpow : ∀ (s : Finset S₀) (g : S₀ → ℝ), (∀ p ∈ s, 0 ≤ g p) →
          (∏ p ∈ s, g p) ^ (-γ) = ∏ p ∈ s, (g p) ^ (-γ) := fun s g hg => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha,
            Real.mul_rpow (hg a (Finset.mem_insert_self a s))
              (Finset.prod_nonneg fun p hp => hg p (Finset.mem_insert_of_mem hp)),
            ih fun p hp => hg p (Finset.mem_insert_of_mem hp)]
      rw [hprodR, hpr_rpow Finset.univ _ (fun _ _ => by positivity)]
      refine Finset.prod_congr rfl fun p _ => ?_
      dsimp only [φ]; rw [Nat.min_eq_left (hle_exp m hm p.val p.property),
        ← Real.rpow_natCast (p.val : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _),
        ← Real.rpow_natCast ((p.val : ℝ) ^ (-γ)), ← Real.rpow_mul (Nat.cast_nonneg _)]
      ring_nf
    rw [hsum_eq]
    calc (∑ m ∈ T, (m : ℝ) ^ (-γ))
        = ∑ m ∈ T, ∏ p : S₀, ((p.val : ℝ) ^ (-γ)) ^ (φ m p).val := Finset.sum_congr rfl hpow_m
      _ = ∑ f ∈ T.image φ, ∏ p : S₀, ((p.val : ℝ) ^ (-γ)) ^ (f p).val :=
          (Finset.sum_image (f := fun f : S₀ → Fin (N + 1) =>
            ∏ p : S₀, ((p.val : ℝ) ^ (-γ)) ^ (f p).val) hinj).symm
      _ ≤ ∑ f : S₀ → Fin (N + 1), ∏ p : S₀, ((p.val : ℝ) ^ (-γ)) ^ (f p).val :=
          Finset.sum_le_univ_sum_of_nonneg fun f => Finset.prod_nonneg fun p _ =>
            pow_nonneg (hS_lt p.val p.property).1 _
      _ = ∏ p : S₀, ∑ j : Fin (N + 1), ((p.val : ℝ) ^ (-γ)) ^ j.val :=
          (Fintype.prod_sum (f := fun (p : S₀) (j : Fin (N + 1)) =>
            ((p.val : ℝ) ^ (-γ)) ^ j.val)).symm
      _ = ∏ p ∈ S₀, ∑ j ∈ Finset.range (N + 1), ((p : ℝ) ^ (-γ)) ^ j := by
          rw [Finset.prod_congr rfl fun p _ => Fin.sum_univ_eq_sum_range (fun j => ((p.val : ℝ) ^ (-γ)) ^ j) (N + 1)]
          exact Finset.prod_coe_sort S₀ (fun p => ∑ j ∈ Finset.range (N + 1), ((p : ℝ) ^ (-γ)) ^ j)
      _ ≤ ∏ p ∈ S₀, (1 - (p : ℝ) ^ (-γ))⁻¹ := by
          have hle_p : ∀ A : Finset ℕ, (∀ p ∈ A, p ∈ S₀) →
              (∏ p ∈ A, ∑ j ∈ Finset.range (N + 1), ((p : ℝ) ^ (-γ)) ^ j) ≤
              ∏ p ∈ A, (1 - (p : ℝ) ^ (-γ))⁻¹ := fun A hA => by
            induction A using Finset.induction_on with
            | empty => simp
            | @insert p A hp ih =>
              rw [Finset.prod_insert hp, Finset.prod_insert hp]
              have hps := hA p (Finset.mem_insert_self p A)
              have hgs := summable_geometric_of_lt_one (hS_lt p hps).1 (hS_lt p hps).2
              have h1 : (∑ j ∈ Finset.range (N + 1), ((p : ℝ) ^ (-γ)) ^ j) ≤ (1 - (p : ℝ) ^ (-γ))⁻¹ := by
                rw [← tsum_geometric_of_lt_one (hS_lt p hps).1 (hS_lt p hps).2]
                exact hgs.sum_le_tsum _ fun _ _ => pow_nonneg (hS_lt p hps).1 _
              exact mul_le_mul h1 (ih fun q hq => hA q (Finset.mem_insert_of_mem hq))
                (Finset.prod_nonneg fun q hq => Finset.sum_nonneg fun _ _ =>
                  pow_nonneg (hS_lt q (hA q (Finset.mem_insert_of_mem hq))).1 _)
                (inv_nonneg.mpr (by linarith [(hS_lt p hps).2]))
          exact hle_p S₀ fun _ h => h
  have hsumm : Summable eγ :=
    summable_of_sum_range_le (fun _ => by dsimp only [eγ]; split_ifs <;> positivity) hpart_le
  have hle_tsum : (∑' m : ℕ, eγ m) ≤ ∏ p ∈ S₀, (1 - (p : ℝ) ^ (-γ))⁻¹ :=
    le_of_tendsto hsumm.hasSum.tendsto_sum_nat (Eventually.of_forall hpart_le)
  have hge_tsum : (∏ p ∈ S₀, (1 - (p : ℝ) ^ (-γ))⁻¹) ≤ ∑' m : ℕ, eγ m := by
    have hfin_K : ∀ K : ℕ, (∏ p ∈ S₀, ∑ j ∈ Finset.range K, ((p : ℝ) ^ (-γ)) ^ j) ≤ ∑' m : ℕ, eγ m := by
      intro K
      rw [← Finset.prod_coe_sort S₀ (fun p => ∑ j ∈ Finset.range K, ((p : ℝ) ^ (-γ)) ^ j)]
      simp_rw [← Fin.sum_univ_eq_sum_range]
      rw [Fintype.prod_sum]
      let val : (S₀ → Fin K) → ℕ := fun f => ∏ p : S₀, p.val ^ (f p).val
      have hval_fact : ∀ (f : S₀ → Fin K) (p : S₀), (val f).factorization p.val = (f p).val := by
        intro f p
        dsimp only [val]
        rw [Nat.factorization_prod fun q _ => pow_ne_zero _ (hS_prime q.val q.property).ne_zero]
        have hfs : ∀ (s : Finset S₀) (g : S₀ → ℕ →₀ ℕ), (∑ q ∈ s, g q) p.val = ∑ q ∈ s, g q p.val := by
          intro s g; induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
        rw [hfs Finset.univ (fun q : S₀ => (q.val ^ (f q).val).factorization)]
        have h1 : (∑ q : S₀, (q.val ^ (f q).val).factorization p.val) =
            ∑ q : S₀, if q = p then (f q).val else 0 := by
          refine Finset.sum_congr rfl fun q _ => ?_
          have hqp := hS_prime q.val q.property
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hqp.factorization,
            Finsupp.single_apply]
          by_cases he : q = p
          · subst he; simp
          · have hne : q.val ≠ p.val := fun h => he (Subtype.ext h)
            simp [he, hne]
        exact h1.trans (by simp)
      have hval_inj : Set.InjOn val Set.univ := by
        intro f1 _ f2 _ heq; funext p; apply Fin.ext
        rw [← hval_fact f1 p, ← hval_fact f2 p, heq]
      have hval_mem : ∀ f : S₀ → Fin K, val f ≠ 0 ∧ ∀ p ∈ (val f).primeFactors, p ∈ S₀ := by
        intro f
        refine ⟨(Finset.prod_pos fun q _ => pow_pos (hS_prime q.val q.property).pos _).ne',
          fun p hp => ?_⟩
        obtain ⟨q, _, hqp⟩ := (Nat.prime_of_mem_primeFactors hp).prime.exists_mem_finset_dvd
          (Nat.dvd_of_mem_primeFactors hp)
        have hd := (Nat.prime_of_mem_primeFactors hp).prime.dvd_of_dvd_pow hqp
        have heq := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp)
          (hS_prime q.val q.property)).mp hd
        rw [heq]; exact q.property
      have hterm_eq : ∀ f : S₀ → Fin K, (∏ p : S₀, ((p.val : ℝ) ^ (-γ)) ^ (f p).val) = eγ (val f) := by
        intro f; dsimp only [eγ]; rw [ite_eq_left (hval_mem f)]
        have hpr_rpow : ∀ (s : Finset S₀) (g : S₀ → ℝ), (∀ p ∈ s, 0 ≤ g p) →
            (∏ p ∈ s, g p) ^ (-γ) = ∏ p ∈ s, (g p) ^ (-γ) := fun s g hg => by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha,
              Real.mul_rpow (hg a (Finset.mem_insert_self a s))
                (Finset.prod_nonneg fun p hp => hg p (Finset.mem_insert_of_mem hp)),
              ih fun p hp => hg p (Finset.mem_insert_of_mem hp)]
        have hv : ((val f : ℕ) : ℝ) = ∏ p : S₀, (p.val : ℝ) ^ (f p).val := by
          dsimp only [val]; push_cast; rfl
        rw [hv, hpr_rpow Finset.univ _ (fun _ _ => by positivity)]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [← Real.rpow_natCast (p.val : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _),
          ← Real.rpow_natCast ((p.val : ℝ) ^ (-γ)), ← Real.rpow_mul (Nat.cast_nonneg _)]
        ring_nf
      calc (∑ f : S₀ → Fin K, ∏ p : S₀, ((p.val : ℝ) ^ (-γ)) ^ (f p).val)
          = ∑ f : S₀ → Fin K, eγ (val f) := Finset.sum_congr rfl fun f _ => hterm_eq f
        _ = ∑ m ∈ Finset.univ.image val, eγ m :=
            (Finset.sum_image (by intro f1 _ f2 _ h; exact hval_inj trivial trivial h)).symm
        _ ≤ ∑' m : ℕ, eγ m := hsumm.sum_le_tsum _ fun _ _ => by dsimp only [eγ]; split_ifs <;> positivity
    have htend : Tendsto (fun K : ℕ => ∏ p ∈ S₀, ∑ j ∈ Finset.range K, ((p : ℝ) ^ (-γ)) ^ j)
        atTop (𝓝 (∏ p ∈ S₀, (1 - (p : ℝ) ^ (-γ))⁻¹)) := by
      have : ∀ A : Finset ℕ, (∀ p ∈ A, p ∈ S₀) →
          Tendsto (fun K : ℕ => ∏ p ∈ A, ∑ j ∈ Finset.range K, ((p : ℝ) ^ (-γ)) ^ j)
            atTop (𝓝 (∏ p ∈ A, (1 - (p : ℝ) ^ (-γ))⁻¹)) := fun A hA => by
        induction A using Finset.induction_on with
        | empty => simp
        | @insert p A hp ih =>
          simp_rw [Finset.prod_insert hp]
          exact ((hasSum_geometric_of_lt_one (hS_lt p (hA p (Finset.mem_insert_self p A))).1
            (hS_lt p (hA p (Finset.mem_insert_self p A))).2).tendsto_sum_nat).mul
            (ih fun q hq => hA q (Finset.mem_insert_of_mem hq))
      exact this S₀ fun _ h => h
    exact le_of_tendsto htend (Eventually.of_forall hfin_K)
  have hpos : 0 < ∏ p ∈ S₀, (1 - (p : ℝ) ^ (-γ))⁻¹ :=
    Finset.prod_pos fun p hp => inv_pos.mpr (sub_pos.mpr (hS_lt p hp).2)
  exact ⟨hsumm, le_antisymm hle_tsum hge_tsum, hpos⟩

private lemma smooth_e0_euler_prod_from_S₀ (S₀ : Finset ℕ) (hS_prime : ∀ p ∈ S₀, p.Prime)
    (hS_iff : ∀ p : ℕ, p.Prime → (p ∈ S₀ ↔ p < P0)) {γ : ℝ} (hγ : 0 < γ) :
    let eγ : ℕ → ℝ := fun m => if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p < P0 then (m : ℝ) ^ (-γ) else 0
    Summable eγ ∧ ∃ E : ℝ, 0 < E ∧ (∑' m : ℕ, eγ m) = E := by
  intro eγ
  have heq : eγ = fun m : ℕ => if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p ∈ S₀ then (m : ℝ) ^ (-γ) else 0 := by
    funext m; dsimp only [eγ]
    exact if_congr (and_congr_right fun _ => forall₂_congr fun p hp =>
      (hS_iff p (Nat.prime_of_mem_primeFactors hp)).symm) rfl rfl
  rw [heq]
  obtain ⟨hs, hprod, hpos⟩ := smooth_euler_prod_abs S₀ hS_prime hγ
  exact ⟨hs, ∏ p ∈ S₀, (1 - (p : ℝ) ^ (-γ))⁻¹, hpos, hprod⟩

private lemma smooth_e0_euler_prod {γ : ℝ} (hγ : 0 < γ) :
    let eγ : ℕ → ℝ := fun m => if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p < P0 then (m : ℝ) ^ (-γ) else 0
    Summable eγ ∧ ∃ E : ℝ, 0 < E ∧ (∑' m : ℕ, eγ m) = E :=
  smooth_e0_euler_prod_from_S₀ ((Finset.range P0).filter Nat.Prime)
    (fun _ hp => (Finset.mem_filter.mp hp).2)
    (fun p hp => by simp only [Finset.mem_filter, Finset.mem_range, hp, and_true]) hγ

private lemma smooth_e0_euler_prod_eq (S₀ : Finset ℕ) (hS_prime : ∀ p ∈ S₀, p.Prime)
    (hS_iff : ∀ p : ℕ, p.Prime → (p ∈ S₀ ↔ p < P0)) {γ : ℝ} (hγ : 0 < γ) :
    let eγ : ℕ → ℝ := fun m => if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p < P0 then (m : ℝ) ^ (-γ) else 0
    (∑' m : ℕ, eγ m) = ∏ p ∈ S₀, (1 - (p : ℝ) ^ (-γ))⁻¹ := by
  intro eγ
  have heq : eγ = fun m : ℕ => if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p ∈ S₀ then (m : ℝ) ^ (-γ) else 0 := by
    funext m; dsimp only [eγ]
    exact if_congr (and_congr_right fun _ => forall₂_congr fun p hp =>
      (hS_iff p (Nat.prime_of_mem_primeFactors hp)).symm) rfl rfl
  rw [heq]
  exact (smooth_euler_prod_abs S₀ hS_prime hγ).2.1

private lemma invZeta_mul_e0_eq_alphaModel {δ β : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ) :
    let e0 : ℕ → ℝ := fun m => if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p < P0 then (m : ℝ) ^ (β - 1) else 0
    (invZeta (2 - (β : ℂ))).re * (∑' m : ℕ, e0 m / (m : ℝ)) = alphaModel β := by
  intro e0
  have hγ : 0 < 2 - β := by linarith
  let S₀ : Finset ℕ := (Finset.range P0).filter Nat.Prime
  have he0_eq : (fun m : ℕ => e0 m / (m : ℝ)) =
      fun m : ℕ => if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p < P0 then (m : ℝ) ^ (-(2 - β)) else 0 := by
    funext m; dsimp only [e0]
    split_ifs with h
    · have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero h.1
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hm0,
        show (β - 1) + -1 = -(2 - β) by ring]
    · simp
  have hprod_e0 : (∑' m : ℕ, e0 m / (m : ℝ)) = ∏ p ∈ S₀, (1 - (p : ℝ) ^ (-(2 - β)))⁻¹ := by
    rw [he0_eq]
    exact smooth_e0_euler_prod_eq S₀ (fun _ hp => (Finset.mem_filter.mp hp).2)
      (fun p hp => by simp only [S₀, Finset.mem_filter, Finset.mem_range, hp, and_true]) hγ
  have hs_re : 1 < (2 - (β : ℂ)).re := by simp; linarith
  have hne1 : 2 - (β : ℂ) ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have heuler := riemannZeta_eulerProduct_hasProd hs_re
  have hfactor_pos : ∀ p : ℕ, p.Prime → 0 < 1 - (p : ℝ) ^ (-(2 - β)) := fun p hp =>
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith))
  have hre_c : HasProd (fun p : Nat.Primes => (((1 - (p.val : ℝ) ^ (-(2 - β)))⁻¹ : ℝ) : ℂ))
      (riemannZeta (2 - (β : ℂ))) := heuler.congr_fun fun p => by
    have hp0 : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
    have hcp : (p.val : ℂ) ^ (-(2 - (β : ℂ))) = (((p.val : ℝ) ^ (-(2 - β)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hp0.le]; push_cast; rfl
    rw [hcp]; push_cast; rfl
  have hre_hp : HasProd (fun p : Nat.Primes => (1 - (p.val : ℝ) ^ (-(2 - β)))⁻¹)
      (riemannZeta (2 - (β : ℂ))).re := by
    have := (Complex.continuous_re.tendsto _).comp hre_c
    refine this.congr fun s => ?_
    change (∏ p ∈ s, (((1 - (p.val : ℝ) ^ (-(2 - β)))⁻¹ : ℝ) : ℂ)).re = _
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
  have hmp_p : Multipliable (fun p : Nat.Primes => (1 - (p.val : ℝ) ^ (-(2 - β)))⁻¹) :=
    hre_hp.multipliable
  have hzeta_eq_real : riemannZeta (2 - (β : ℂ)) =
      ((∏' p : Nat.Primes, (1 - (p.val : ℝ) ^ (-(2 - β)))⁻¹ : ℝ) : ℂ) := by
    have hc_hp : HasProd (fun p : Nat.Primes => (((1 - (p.val : ℝ) ^ (-(2 - β)))⁻¹ : ℝ) : ℂ))
        (((∏' p : Nat.Primes, (1 - (p.val : ℝ) ^ (-(2 - β)))⁻¹ : ℝ) : ℂ)) := by
      have := (Complex.continuous_ofReal.tendsto _).comp hmp_p.hasProd
      refine this.congr fun s => ?_
      change (((∏ p ∈ s, (1 - (p.val : ℝ) ^ (-(2 - β)))⁻¹ : ℝ) : ℂ)) = _
      exact Complex.ofReal_prod _ _
    exact hre_c.unique hc_hp
  have hhp_nat : HasProd (fun p : ℕ => if p.Prime then (1 - (p : ℝ) ^ (-(2 - β)))⁻¹ else 1)
      (∏' p : Nat.Primes, (1 - (p.val : ℝ) ^ (-(2 - β)))⁻¹) := by
    have hcomp : ((fun p : ℕ => if p.Prime then (1 - (p : ℝ) ^ (-(2 - β)))⁻¹ else 1) ∘ Subtype.val) =
        fun p : Nat.Primes => (1 - (p.val : ℝ) ^ (-(2 - β)))⁻¹ :=
      funext fun p => ite_eq_left p.property
    refine (Function.Injective.hasProd_iff Subtype.val_injective
      (f := fun p : ℕ => if p.Prime then (1 - (p : ℝ) ^ (-(2 - β)))⁻¹ else 1)
      fun p hp => ite_eq_right fun hpr => hp ⟨⟨p, hpr⟩, rfl⟩).mp ?_
    rw [hcomp]; exact hmp_p.hasProd
  have hinv_hp : HasProd (fun p : ℕ => if p.Prime then 1 - (p : ℝ) ^ (-(2 - β)) else 1)
      (invZeta (2 - (β : ℂ))).re := by
    have htp_ne : (∏' p : Nat.Primes, (1 - (p.val : ℝ) ^ (-(2 - β)))⁻¹) ≠ 0 := fun hz => by
      rw [hz, Complex.ofReal_zero] at hzeta_eq_real
      exact riemannZeta_ne_zero_of_one_lt_re hs_re hzeta_eq_real
    have h1 : HasProd (fun p : ℕ => (if p.Prime then (1 - (p : ℝ) ^ (-(2 - β)))⁻¹ else 1)⁻¹)
        (∏' p : Nat.Primes, (1 - (p.val : ℝ) ^ (-(2 - β)))⁻¹)⁻¹ := by
      have ht := (continuousAt_inv₀ htp_ne).tendsto.comp hhp_nat
      refine ht.congr fun s => ?_
      change (∏ p ∈ s, if p.Prime then (1 - (p : ℝ) ^ (-(2 - β)))⁻¹ else 1)⁻¹ = _
      exact (Finset.prod_inv_distrib (s := s) (f := fun p : ℕ => if p.Prime then (1 - (p : ℝ) ^ (-(2 - β)))⁻¹ else 1)).symm
    have h2 : HasProd (fun p : ℕ => if p.Prime then 1 - (p : ℝ) ^ (-(2 - β)) else 1)
        (∏' p : Nat.Primes, (1 - (p.val : ℝ) ^ (-(2 - β)))⁻¹)⁻¹ :=
      h1.congr_fun fun p => by
        by_cases hp : p.Prime <;> simp only [hp, ite_true, ite_false, inv_inv, inv_one]
    rw [invZeta_eq_inv hne1, hzeta_eq_real, ← Complex.ofReal_inv, Complex.ofReal_re]
    exact h2
  have hfin_hp : HasProd (fun p : ℕ => if p ∈ S₀ then (1 - (p : ℝ) ^ (-(2 - β)))⁻¹ else 1)
      (∏ p ∈ S₀, (1 - (p : ℝ) ^ (-(2 - β)))⁻¹) := by
    have heq : (∏ p ∈ S₀, if p ∈ S₀ then (1 - (p : ℝ) ^ (-(2 - β)))⁻¹ else 1) =
        ∏ p ∈ S₀, (1 - (p : ℝ) ^ (-(2 - β)))⁻¹ := Finset.prod_congr rfl fun p hp => ite_eq_left hp
    rw [← heq]
    exact hasProd_prod_of_ne_finset_one fun p hp => ite_eq_right hp
  have hmul_hp : HasProd (fun p : ℕ => if p.Prime ∧ P0 ≤ p then 1 - qProb β p / (p : ℝ) else 1)
      ((invZeta (2 - (β : ℂ))).re * ∏ p ∈ S₀, (1 - (p : ℝ) ^ (-(2 - β)))⁻¹) :=
    (hinv_hp.mul hfin_hp).congr_fun fun p => by
      by_cases hp : p.Prime
      · by_cases hP : P0 ≤ p
        · have hnS : p ∉ S₀ := fun h => by have := Finset.mem_range.mp (Finset.mem_filter.mp h).1; omega
          rw [ite_eq_left ⟨hp, hP⟩, ite_eq_left hp, ite_eq_right hnS, mul_one]
          unfold qProb; rw [ite_eq_left ⟨hp, hP⟩]
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp0]; congr 2; ring
        · have hS : p ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
          rw [ite_eq_right (fun h => hP h.2), ite_eq_left hp, ite_eq_left hS,
            mul_inv_cancel₀ (hfactor_pos p hp).ne']
      · have hnS : p ∉ S₀ := fun h => hp (Finset.mem_filter.mp h).2
        rw [ite_eq_right (fun h => hp h.1), ite_eq_right hp, ite_eq_right hnS, mul_one]
  rw [hprod_e0, alphaModel]; exact hmul_hp.tprod_eq.symm

private lemma invZeta_two_sub_re_le {δ β : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20)
    (hβ : β = 2 / 5 - 2 * δ) :
    |(invZeta (2 - (β : ℂ))).re| ≤ 3 := by
  have hre : 1 < (2 - (β : ℂ)).re := by simp; linarith
  have hne1 : 2 - (β : ℂ) ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  rw [invZeta_eq_inv hne1]
  have hmul := LSeries_one_mul_Lseries_moebius hre
  rw [LSeries_one_eq_riemannZeta hre] at hmul
  rw [← eq_inv_of_mul_eq_one_right hmul]
  have hs_m : LSeriesSummable (fun n => (ArithmeticFunction.moebius n : ℂ)) (2 - (β : ℂ)) :=
    LSeriesSummable_of_le_const_mul_rpow (x := 1) hre ⟨1, fun _ _ => by
      rw [one_mul, sub_self, Real.rpow_zero, Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one⟩
  have hshift := hs_m.tsum_eq_zero_add
  rw [LSeries.term_zero, zero_add] at hshift
  have hsr : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [LSeries, hshift]
  refine ((norm_tsum_le_tsum_norm ((summable_nat_add_iff 1).mpr hs_m).norm).trans
    (((summable_nat_add_iff 1).mpr hs_m).norm.tsum_le_tsum (fun n => ?_) hsr)).trans
    tsum_succ_rpow_neg_three_halves_le
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), norm_div, Complex.norm_intCast,
    Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
  have hmo : |(ArithmeticFunction.moebius (n + 1) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hre_ge : 3 / 2 ≤ (2 - (β : ℂ)).re := by simp; linarith
  calc |(ArithmeticFunction.moebius (n + 1) : ℝ)| / ((n + 1 : ℕ) : ℝ) ^ (2 - (β : ℂ)).re
      ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
        div_le_div₀ zero_le_one hmo (by positivity)
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos n) hre_ge)
    _ = ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [one_div, Real.rpow_neg (by positivity)]

private lemma fModel_swap_eq {β x : ℝ} {N : ℕ} (hx0 : 0 < x) (hN_eq : N = ⌊x⌋₊) :
    let e0 : ℕ → ℝ := fun m => if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p < P0 then (m : ℝ) ^ (β - 1) else 0
    (∑ d ∈ Finset.Icc 1 N, fModel β d) =
      ∑ m ∈ Finset.Icc 1 N, e0 m * ∑ k ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, f0 β k := by
  intro e0
  have h1 : (∑ d ∈ Finset.Icc 1 N, fModel β d) =
      ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ d.divisors, f0 β k * e0 (d / k) :=
    Finset.sum_congr rfl fun d hd =>
      smooth_e0_def_sum (by have := (Finset.mem_Icc.mp hd).1; omega)
  rw [h1, Finset.sum_sigma']
  have hbij : (∑ a ∈ (Finset.Icc 1 N).sigma (fun d => d.divisors), f0 β a.2 * e0 (a.1 / a.2)) =
      ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N),
        e0 p.1 * f0 β p.2 := by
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
    · rintro ⟨m, k⟩ hmk
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmk
      have hpos : 1 ≤ m * k := Nat.mul_pos hmk.1.1.1 hmk.1.2.1
      refine ⟨⟨m * k, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hmk.2⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_left k m, Nat.ne_of_gt hpos⟩⟩, ?_⟩
      ext
      · exact Nat.mul_div_cancel m hmk.1.2.1
      · rfl
    · rintro ⟨_, _⟩ _; exact mul_comm _ _
  rw [hbij, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hfl : ⌊x / (m : ℝ)⌋₊ = N / m := by
    have h1 : ∀ k : ℕ, k ≤ ⌊x / (m : ℝ)⌋₊ ↔ m * k ≤ N := fun k => by
      rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hm0, mul_comm (k : ℝ) (m : ℝ)]
      have : ((m * k : ℕ) : ℝ) = (m : ℝ) * (k : ℝ) := by push_cast; rfl
      rw [← this, ← Nat.le_floor_iff hx0.le, ← hN_eq]
    have h2 : ∀ k : ℕ, k ≤ N / m ↔ m * k ≤ N := fun k => by
      rw [Nat.le_div_iff_mul_le hm1, mul_comm]
    exact le_antisymm ((h2 _).mpr ((h1 _).mp le_rfl)) ((h1 _).mpr ((h2 _).mp le_rfl))
  rw [← Finset.sum_filter, Finset.mul_sum]
  have hfilt : (Finset.Icc 1 N).filter (fun k => m * k ≤ N) = Finset.Icc 1 ⌊x / (m : ℝ)⌋₊ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, hfl, Nat.le_div_iff_mul_le hm1]
    constructor
    · rintro ⟨⟨hk1, _⟩, hmul⟩; exact ⟨hk1, by rwa [mul_comm]⟩
    · rintro ⟨hk1, hmul⟩; refine ⟨⟨hk1, ?_⟩, by rwa [mul_comm]⟩
      calc k = k * 1 := (mul_one k).symm
        _ ≤ k * m := Nat.mul_le_mul_left k hm1
        _ ≤ N := hmul
  rw [hfilt]

private lemma fModel_main_err {β x C0 E_err γ γ' : ℝ} {N : ℕ}
    (hx0 : 0 < x) (hN_eq : N = ⌊x⌋₊) (hC0 : 0 < C0) (hγ'_eq : γ' = 1 - β + γ)
    (hbd0 : ∀ y : ℝ, 1 ≤ y → |(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f0 β n) - (invZeta (2 - (β : ℂ))).re * y| ≤ C0 * y ^ γ)
    (hse_err : Summable fun m : ℕ => if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p < P0 then (m : ℝ) ^ (-γ') else 0)
    (hprod_err : (∑' m : ℕ, if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p < P0 then (m : ℝ) ^ (-γ') else 0) = E_err) :
    let e0 : ℕ → ℝ := fun m => if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p < P0 then (m : ℝ) ^ (β - 1) else 0
    |(∑ d ∈ Finset.Icc 1 N, fModel β d) -
      (invZeta (2 - (β : ℂ))).re * x * (∑ m ∈ Finset.Icc 1 N, e0 m / (m : ℝ))| ≤
      C0 * E_err * x ^ γ := by
  intro e0
  have hswap := fModel_swap_eq (β := β) hx0 hN_eq
  rw [hswap, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ m ∈ Finset.Icc 1 N,
      |e0 m * (∑ k ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, f0 β k) -
        (invZeta (2 - (β : ℂ))).re * x * (e0 m / (m : ℝ))| ≤
      C0 * x ^ γ * (if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p < P0 then (m : ℝ) ^ (-γ') else 0) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hxm1 : 1 ≤ x / (m : ℝ) := (one_le_div hm0).mpr
      ((by exact_mod_cast (Finset.mem_Icc.mp hm).2 : (m : ℝ) ≤ (N : ℝ)).trans (by rw [hN_eq]; exact Nat.floor_le hx0.le))
    have hrew : e0 m * (∑ k ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, f0 β k) -
        (invZeta (2 - (β : ℂ))).re * x * (e0 m / (m : ℝ)) =
        e0 m * ((∑ k ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, f0 β k) -
          (invZeta (2 - (β : ℂ))).re * (x / (m : ℝ))) := by ring
    rw [hrew, abs_mul]
    dsimp only [e0]; split_ifs with hsm
    · rw [abs_of_pos (Real.rpow_pos_of_pos hm0 _)]
      calc (m : ℝ) ^ (β - 1) * |(∑ k ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, f0 β k) -
              (invZeta (2 - (β : ℂ))).re * (x / (m : ℝ))|
          ≤ (m : ℝ) ^ (β - 1) * (C0 * (x / (m : ℝ)) ^ γ) :=
            mul_le_mul_of_nonneg_left (hbd0 _ hxm1) (by positivity)
        _ = C0 * x ^ γ * ((m : ℝ) ^ (β - 1) * (m : ℝ) ^ (-γ)) := by
            rw [Real.div_rpow hx0.le hm0.le, div_eq_mul_inv, ← Real.rpow_neg hm0.le]; ring
        _ = C0 * x ^ γ * (m : ℝ) ^ (-γ') := by
            rw [← Real.rpow_add hm0, show (β - 1) + -γ = -γ' by rw [hγ'_eq]; ring]
    · simp
  calc _ ≤ ∑ m ∈ Finset.Icc 1 N,
          C0 * x ^ γ * (if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p < P0 then (m : ℝ) ^ (-γ') else 0) :=
        Finset.sum_le_sum hpt
    _ = C0 * x ^ γ * ∑ m ∈ Finset.Icc 1 N,
          (if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p < P0 then (m : ℝ) ^ (-γ') else 0) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ C0 * x ^ γ * E_err := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hprod_err]
        exact hse_err.sum_le_tsum _ fun _ _ => by split_ifs <;> positivity
    _ = C0 * E_err * x ^ γ := by ring

private lemma fModel_tail_err {β x E_err γ γ' : ℝ} {N : ℕ}
    (hx0 : 0 < x) (hN_eq : N = ⌊x⌋₊) (hγ0 : 0 < γ) (hγ_le1 : γ ≤ 1) (hγ'_eq : γ' = 1 - β + γ)
    (hiz_le : |(invZeta (2 - (β : ℂ))).re| ≤ 3)
    (hsumm_e0 : Summable fun m : ℕ =>
      (if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p < P0 then (m : ℝ) ^ (β - 1) else 0) / (m : ℝ))
    (hse_err : Summable fun m : ℕ => if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p < P0 then (m : ℝ) ^ (-γ') else 0)
    (hprod_err : (∑' m : ℕ, if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p < P0 then (m : ℝ) ^ (-γ') else 0) = E_err) :
    let e0 : ℕ → ℝ := fun m => if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p < P0 then (m : ℝ) ^ (β - 1) else 0
    |(invZeta (2 - (β : ℂ))).re * x *
      ((∑' m : ℕ, e0 m / (m : ℝ)) - ∑ m ∈ Finset.Icc 1 N, e0 m / (m : ℝ))| ≤
      3 * E_err * x ^ γ := by
  intro e0
  have hsplit_t : (∑' m : ℕ, e0 m / (m : ℝ)) - ∑ m ∈ Finset.Icc 1 N, e0 m / (m : ℝ) =
      ∑' m : ℕ, e0 (m + (N + 1)) / ((m + (N + 1) : ℕ) : ℝ) := by
    have h1 := hsumm_e0.sum_add_tsum_nat_add (N + 1)
    have h2 : (∑ m ∈ Finset.range (N + 1), e0 m / (m : ℝ)) =
        ∑ m ∈ Finset.Icc 1 N, e0 m / (m : ℝ) := by
      rw [show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      simp [e0]
    rw [h2] at h1; linarith
  rw [hsplit_t, abs_mul, abs_mul, abs_of_pos hx0,
    abs_of_nonneg (a := ∑' m : ℕ, e0 (m + (N + 1)) / ((m + (N + 1) : ℕ) : ℝ))
      (tsum_nonneg fun m => by dsimp only [e0]; split_ifs <;> positivity)]
  have hle_t : (∑' m : ℕ, e0 (m + (N + 1)) / ((m + (N + 1) : ℕ) : ℝ)) ≤ x ^ (γ - 1) * E_err := by
    have hpt : ∀ m : ℕ, e0 (m + (N + 1)) / ((m + (N + 1) : ℕ) : ℝ) ≤
        x ^ (γ - 1) * (if m + (N + 1) ≠ 0 ∧ ∀ p ∈ (m + (N + 1)).primeFactors, p < P0
          then ((m + (N + 1) : ℕ) : ℝ) ^ (-γ') else 0) := fun m => by
      dsimp only [e0]; split_ifs with hsm
      · have hm0 : (0 : ℝ) < ((m + (N + 1) : ℕ) : ℝ) := by positivity
        have hxlt : x < ((m + (N + 1) : ℕ) : ℝ) := by
          have := Nat.lt_floor_add_one x; rw [hN_eq]; push_cast; linarith
        have hinv : ((m + (N + 1) : ℕ) : ℝ)⁻¹ ≤ x ^ (γ - 1) * ((m + (N + 1) : ℕ) : ℝ) ^ (-γ) := by
          have h1 := Real.rpow_le_rpow_of_nonpos hx0 hxlt.le (by linarith only [hγ0, hγ_le1] : γ - 1 ≤ 0)
          calc ((m + (N + 1) : ℕ) : ℝ)⁻¹ = ((m + (N + 1) : ℕ) : ℝ) ^ ((γ - 1) + (-γ)) := by
                rw [show (γ - 1) + (-γ) = (-1 : ℝ) by ring, Real.rpow_neg_one]
            _ = ((m + (N + 1) : ℕ) : ℝ) ^ (γ - 1) * ((m + (N + 1) : ℕ) : ℝ) ^ (-γ) :=
                Real.rpow_add hm0 _ _
            _ ≤ x ^ (γ - 1) * ((m + (N + 1) : ℕ) : ℝ) ^ (-γ) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
        calc ((m + (N + 1) : ℕ) : ℝ) ^ (β - 1) / ((m + (N + 1) : ℕ) : ℝ)
            = ((m + (N + 1) : ℕ) : ℝ) ^ (β - 1) * ((m + (N + 1) : ℕ) : ℝ)⁻¹ := div_eq_mul_inv _ _
          _ ≤ ((m + (N + 1) : ℕ) : ℝ) ^ (β - 1) * (x ^ (γ - 1) * ((m + (N + 1) : ℕ) : ℝ) ^ (-γ)) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = x ^ (γ - 1) * (((m + (N + 1) : ℕ) : ℝ) ^ (β - 1) * ((m + (N + 1) : ℕ) : ℝ) ^ (-γ)) := by ring
          _ = x ^ (γ - 1) * ((m + (N + 1) : ℕ) : ℝ) ^ (-γ') := by
              rw [← Real.rpow_add hm0, show (β - 1) + -γ = -γ' by rw [hγ'_eq]; ring]
      · simp
    have hsh1 := (summable_nat_add_iff (N + 1)).mpr hsumm_e0
    have hsh2 := ((summable_nat_add_iff (N + 1)).mpr hse_err).mul_left (x ^ (γ - 1))
    calc _ ≤ ∑' m : ℕ, x ^ (γ - 1) *
            (if m + (N + 1) ≠ 0 ∧ ∀ p ∈ (m + (N + 1)).primeFactors, p < P0
              then ((m + (N + 1) : ℕ) : ℝ) ^ (-γ') else 0) :=
          hsh1.tsum_le_tsum hpt hsh2
      _ = x ^ (γ - 1) * ∑' m : ℕ,
            (if m + (N + 1) ≠ 0 ∧ ∀ p ∈ (m + (N + 1)).primeFactors, p < P0
              then ((m + (N + 1) : ℕ) : ℝ) ^ (-γ') else 0) := tsum_mul_left
      _ ≤ x ^ (γ - 1) * E_err := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← hprod_err]
          have hadd := hse_err.sum_add_tsum_nat_add (N + 1)
          have hnn : 0 ≤ ∑ m ∈ Finset.range (N + 1),
              (if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p < P0 then (m : ℝ) ^ (-γ') else 0) :=
            Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
          linarith
  calc |(invZeta (2 - (β : ℂ))).re| * x * (∑' m : ℕ, e0 (m + (N + 1)) / ((m + (N + 1) : ℕ) : ℝ))
      ≤ 3 * x * (x ^ (γ - 1) * E_err) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hiz_le hx0.le) hle_t
          (tsum_nonneg fun m => by dsimp only [e0]; split_ifs <;> positivity) (by positivity)
    _ = 3 * E_err * (x * x ^ (γ - 1)) := by ring
    _ = 3 * E_err * x ^ γ := by
        rw [← Real.rpow_one_add' hx0.le (by linarith only [hγ0, hγ_le1] : 1 + (γ - 1) ≠ 0),
          show 1 + (γ - 1) = γ by ring]

private lemma fModel_finish {β C0 E_err γ : ℝ} {e0 : ℕ → ℝ}
    (hC0 : 0 < C0) (hE : 0 < E_err)
    (hα_eq : (invZeta (2 - (β : ℂ))).re * (∑' m : ℕ, e0 m / (m : ℝ)) = alphaModel β)
    (hmain : ∀ x : ℝ, 1 ≤ x → |(∑ d ∈ Finset.Icc 1 ⌊x⌋₊, fModel β d) -
      (invZeta (2 - (β : ℂ))).re * x * (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, e0 m / (m : ℝ))| ≤ C0 * E_err * x ^ γ)
    (htail : ∀ x : ℝ, 1 ≤ x → |(invZeta (2 - (β : ℂ))).re * x *
      ((∑' m : ℕ, e0 m / (m : ℝ)) - ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, e0 m / (m : ℝ))| ≤ 3 * E_err * x ^ γ) :
    ∃ C_f : ℝ, 0 < C_f ∧ ∀ x : ℝ, 1 ≤ x →
      |(∑ d ∈ Finset.Icc 1 ⌊x⌋₊, fModel β d) - alphaModel β * x| ≤ C_f * x ^ γ := by
  refine ⟨(C0 + 3) * E_err, mul_pos (by linarith only [hC0]) hE, fun x hx => ?_⟩
  have hm := hmain x hx
  have ht := htail x hx
  have heq : (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, fModel β d) - alphaModel β * x =
      ((∑ d ∈ Finset.Icc 1 ⌊x⌋₊, fModel β d) -
          (invZeta (2 - (β : ℂ))).re * x * (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, e0 m / (m : ℝ))) -
      ((invZeta (2 - (β : ℂ))).re * x *
          ((∑' m : ℕ, e0 m / (m : ℝ)) - ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, e0 m / (m : ℝ))) := by
    rw [← hα_eq]; ring
  have htri : |(∑ d ∈ Finset.Icc 1 ⌊x⌋₊, fModel β d) - alphaModel β * x| ≤
      |(∑ d ∈ Finset.Icc 1 ⌊x⌋₊, fModel β d) -
          (invZeta (2 - (β : ℂ))).re * x * (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, e0 m / (m : ℝ))| +
      |(invZeta (2 - (β : ℂ))).re * x *
          ((∑' m : ℕ, e0 m / (m : ℝ)) - ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, e0 m / (m : ℝ))| := by
    rw [heq]; exact abs_sub _ _
  linarith only [htri, hm, ht]

theorem fModel_count_bound (hRH : RiemannHypothesis) {δ β : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ) :
    ∃ C_f : ℝ, 0 < C_f ∧ ∀ x : ℝ, 1 ≤ x →
      |(∑ d ∈ Finset.Icc 1 ⌊x⌋₊, fModel β d) - alphaModel β * x| ≤
        C_f * x ^ (1 / 5 - δ / 2) := by
  obtain ⟨C0, hC0, hbd0⟩ := f0_count_bound hRH hδ0 hδ1 hβ
  let e0 : ℕ → ℝ := fun m => if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p < P0 then (m : ℝ) ^ (β - 1) else 0
  let γ : ℝ := 1 / 5 - δ / 2
  have hγ0 : 0 < γ := by dsimp only [γ]; linarith
  let γ' : ℝ := 1 - β + γ
  have hγ'_pos : 0 < γ' := by dsimp only [γ']; linarith
  have h2β_pos : 0 < 2 - β := by linarith
  obtain ⟨hse_div, _⟩ := smooth_e0_euler_prod h2β_pos
  obtain ⟨hse_err, E_err, hE_err_pos, hprod_err⟩ := smooth_e0_euler_prod hγ'_pos
  have hiz_le := invZeta_two_sub_re_le hδ0 hδ1 hβ
  have hα_eq : (invZeta (2 - (β : ℂ))).re * (∑' m : ℕ, e0 m / (m : ℝ)) = alphaModel β :=
    invZeta_mul_e0_eq_alphaModel hδ0 hδ1 hβ
  have hsumm_e0 : Summable (fun m : ℕ => e0 m / (m : ℝ)) :=
    hse_div.congr fun m => by
      dsimp only [e0]
      split_ifs with h
      · have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero h.1
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hm0,
          show -(2 - β) = (β - 1) + -1 by ring]
      · simp
  exact fModel_finish (e0 := e0) hC0 hE_err_pos hα_eq
    (fun x hx => fModel_main_err (by linarith only [hx]) rfl hC0 rfl hbd0 hse_err hprod_err)
    (fun x hx => fModel_tail_err (by linarith only [hx]) rfl hγ0 (by linarith only [hδ0]) rfl hiz_le hsumm_e0 hse_err hprod_err)

end Bh02Proof
