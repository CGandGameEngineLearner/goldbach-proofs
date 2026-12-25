import Mathlib

private lemma sum_smooth_rpow_le (ps : Finset ℕ) (hps : ∀ p ∈ ps, p.Prime)
    (Q : ℕ) (α : ℝ) (hα : α < 0) :
    ∑ s ∈ (Finset.Icc 1 Q).filter (fun s => ∀ p ∈ s.primeFactors, p ∈ ps), (s : ℝ) ^ α ≤
      ∏ p ∈ ps, (1 - (p : ℝ) ^ α)⁻¹ := by
  classical
  induction ps using Finset.induction_on generalizing Q with
  | empty =>
    have hsub : (Finset.Icc 1 Q).filter (fun s => ∀ p ∈ s.primeFactors, p ∈ (∅ : Finset ℕ)) ⊆ {1} := by
      intro s hs
      have h1 : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
      have h2 := (Finset.mem_filter.mp hs).2
      rw [Finset.mem_singleton]
      by_contra hne
      have hne0 : s ≠ 0 := by omega
      have hne1 : s ≠ 1 := hne
      rcases Nat.exists_prime_and_dvd hne1 with ⟨p, hp, hd⟩
      have hm : p ∈ s.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hne0⟩
      exact Finset.notMem_empty p (h2 p hm)
    have hle : ∑ s ∈ (Finset.Icc 1 Q).filter (fun s => ∀ p ∈ s.primeFactors, p ∈ (∅ : Finset ℕ)), (s : ℝ) ^ α ≤
        ∑ s ∈ ({1} : Finset ℕ), (s : ℝ) ^ α :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    simpa using hle
  | @insert p ps hp_not ih =>
    have hpp : p.Prime := hps p (Finset.mem_insert_self p ps)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (Finset.mem_insert_of_mem hq)
    have hpr_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hpr_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
    have hr0 : (0 : ℝ) < (p : ℝ) ^ α := Real.rpow_pos_of_pos hpr_pos α
    have hr1 : (p : ℝ) ^ α < 1 := Real.rpow_lt_one_of_one_lt_of_neg hpr_gt1 hα
    let S_all := (Finset.Icc 1 Q).filter (fun s => ∀ q ∈ s.primeFactors, q ∈ insert p ps)
    let S_base := (Finset.Icc 1 Q).filter (fun s => ∀ q ∈ s.primeFactors, q ∈ ps)
    let f (e s : ℕ) : ℕ := p ^ e * s
    have hcov : S_all ⊆ (Finset.range (Q + 1)).biUnion fun e => S_base.image (f e) := by
      intro s hs
      have hsI := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
      have hsP := (Finset.mem_filter.mp hs).2
      have hs0 : s ≠ 0 := by omega
      let e := s.factorization p
      let t := s / p ^ e
      have hpe_dvd : p ^ e ∣ s := Nat.ordProj_dvd s p
      have hmul : p ^ e * t = s := Nat.mul_div_cancel' hpe_dvd
      have ht_pos : 1 ≤ t :=
        Nat.pos_of_ne_zero fun ht0 => by
          rw [ht0, mul_zero] at hmul
          omega
      have ht_le : t ≤ Q :=
        le_trans (Nat.le_mul_of_pos_left t (pow_pos hpp.pos e)) (hmul.le.trans hsI.2)
      have he_lt : e < Q + 1 := by
        have h1 : e < p ^ e := Nat.lt_pow_self hpp.one_lt
        have h2 : p ^ e ≤ s := Nat.le_of_dvd (by omega) hpe_dvd
        omega
      have hp_ndvd_t : ¬ p ∣ t := by
        intro hd
        have : p ^ (e + 1) ∣ s := by
          rw [pow_succ, ← hmul]
          exact Nat.mul_dvd_mul_left (p ^ e) hd
        have hle := (hpp.pow_dvd_iff_le_factorization hs0).mp this
        omega
      have ht_mem : t ∈ S_base := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht_pos, ht_le⟩, fun q hq => ?_⟩
        have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hq_dvd_t : q ∣ t := Nat.dvd_of_mem_primeFactors hq
        have hq_dvd_s : q ∣ s := dvd_trans hq_dvd_t (hmul ▸ dvd_mul_left t _)
        have hq_in : q ∈ insert p ps := hsP q (Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd_s, hs0⟩)
        rcases Finset.mem_insert.mp hq_in with rfl | hqps
        · exact absurd hq_dvd_t hp_ndvd_t
        · exact hqps
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_range.mpr he_lt,
        Finset.mem_image.mpr ⟨t, ht_mem, hmul⟩⟩
    have hsum_biUnion_le : ∀ (I : Finset ℕ),
        ∑ s ∈ I.biUnion (fun e => S_base.image (f e)), (s : ℝ) ^ α ≤
        ∑ e ∈ I, ∑ s ∈ S_base.image (f e), (s : ℝ) ^ α := by
      intro I
      induction I using Finset.induction_on with
      | empty => simp
      | @insert a I ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu : ∑ s ∈ S_base.image (f a) ∪ I.biUnion (fun e => S_base.image (f e)), (s : ℝ) ^ α ≤
            ∑ s ∈ S_base.image (f a), (s : ℝ) ^ α +
              ∑ s ∈ I.biUnion (fun e => S_base.image (f e)), (s : ℝ) ^ α := by
          rw [← Finset.sum_union_inter]
          have hnn : 0 ≤ ∑ s ∈ S_base.image (f a) ∩ I.biUnion (fun e => S_base.image (f e)), (s : ℝ) ^ α :=
            Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
          linarith
        linarith
    have hstep1 : ∑ s ∈ S_all, (s : ℝ) ^ α ≤
        ∑ e ∈ Finset.range (Q + 1), ∑ s ∈ S_base.image (f e), (s : ℝ) ^ α := by
      calc ∑ s ∈ S_all, (s : ℝ) ^ α
          ≤ ∑ s ∈ (Finset.range (Q + 1)).biUnion (fun e => S_base.image (f e)), (s : ℝ) ^ α :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
        _ ≤ ∑ e ∈ Finset.range (Q + 1), ∑ s ∈ S_base.image (f e), (s : ℝ) ^ α :=
            hsum_biUnion_le _
    have hstep2 : ∀ e ∈ Finset.range (Q + 1),
        ∑ s ∈ S_base.image (f e), (s : ℝ) ^ α ≤
          ((p : ℝ) ^ α) ^ e * ∑ t ∈ S_base, (t : ℝ) ^ α := by
      intro e _
      have hinj : Function.Injective (f e) := fun x y hxy =>
        Nat.eq_of_mul_eq_mul_left (pow_pos hpp.pos e) hxy
      rw [Finset.sum_image (fun x _ y _ h => hinj h), Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ => ?_
      dsimp only [f]
      rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (Nat.cast_nonneg t)]
      have hpow : ((p : ℝ) ^ e) ^ α = ((p : ℝ) ^ α) ^ e := by
        rw [← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul hpr_pos.le, mul_comm,
            Real.rpow_mul hpr_pos.le, Real.rpow_natCast]
      rw [hpow]
    have hstep3 : ∑ e ∈ Finset.range (Q + 1), ((p : ℝ) ^ α) ^ e ≤ (1 - (p : ℝ) ^ α)⁻¹ := by
      set r : ℝ := (p : ℝ) ^ α
      have h1r : 0 < 1 - r := by linarith
      have hgeom : (∑ e ∈ Finset.range (Q + 1), r ^ e) * (1 - r) = 1 - r ^ (Q + 1) :=
        geom_sum_mul_neg r (Q + 1)
      have hpow_nn : 0 ≤ r ^ (Q + 1) := pow_nonneg hr0.le _
      have hmul_le : (∑ e ∈ Finset.range (Q + 1), r ^ e) * (1 - r) ≤ 1 := by linarith
      calc ∑ e ∈ Finset.range (Q + 1), r ^ e
          ≤ 1 / (1 - r) := (le_div_iff₀ h1r).mpr hmul_le
        _ = (1 - r)⁻¹ := one_div _
    have hIH := ih hps' Q
    have hSbase_nn : 0 ≤ ∑ t ∈ S_base, (t : ℝ) ^ α :=
      Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [Finset.prod_insert hp_not]
    calc ∑ s ∈ S_all, (s : ℝ) ^ α
        ≤ ∑ e ∈ Finset.range (Q + 1), ∑ s ∈ S_base.image (f e), (s : ℝ) ^ α := hstep1
      _ ≤ ∑ e ∈ Finset.range (Q + 1), ((p : ℝ) ^ α) ^ e * ∑ t ∈ S_base, (t : ℝ) ^ α :=
          Finset.sum_le_sum hstep2
      _ = (∑ e ∈ Finset.range (Q + 1), ((p : ℝ) ^ α) ^ e) * ∑ t ∈ S_base, (t : ℝ) ^ α := by
          rw [← Finset.sum_mul]
      _ ≤ (1 - (p : ℝ) ^ α)⁻¹ * ∏ q ∈ ps, (1 - (q : ℝ) ^ α)⁻¹ :=
          mul_le_mul hstep3 hIH hSbase_nn (inv_nonneg.mpr (by linarith))

theorem Conjectures.Goldbach.RoughFiFactoredModuliPolytopeAndVaughan : (by
  classical
  let sPart (P q : ℕ) : ℕ :=
    ∏ p ∈ q.primeFactors.filter (fun p => p ≤ P), p ^ (q.factorization p)
  exact
    ((∀ δ : ℝ,
      (11 : ℝ) / 3 ≤ max (7 / 2 + 2 * δ) (4 - 4 * δ) ∧
      (max (7 / 2 + 2 * δ) (4 - 4 * δ) = 11 / 3 ↔ δ = 1 / 12)) ∧
      (1 : ℝ) / (2 * ((11 : ℝ) / 3)) = 3 / 22) ∧
    ((∀ θ : ℝ, (∃ σ : ℝ, 4 * θ - 1 / 2 < σ ∧ σ < 1 / 4 - 3 * θ / 2) ↔ θ < 3 / 22) ∧
      (∀ θ σ : ℝ, (1 : ℝ) / 8 ≤ θ → 4 * θ - 1 / 2 < σ → θ - σ < 1 / 8) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 / 22 →
        let θ : ℝ := 3 / 22 - δ
        let σ : ℝ := 1 / 22
        let α : ℝ := 13 / 22
        let β : ℝ := δ
        θ - σ < 1 / 8 ∧ θ < 3 / 22 ∧ θ + σ < 1 / 4 - θ / 2 ∧
        1 / 2 + (θ - σ) < α ∧ α + β + 3 * θ < 1)) ∧
    (∀ (Q P : ℕ) (Y ν : ℝ), 1 ≤ Q → 2 ≤ P → 0 < Y → 0 < ν → ν < 1 →
      let E : ℝ := ∏ p ∈ (Finset.Icc 2 P).filter Nat.Prime, (1 - (p : ℝ) ^ (-1 + ν))⁻¹
      (∑ q ∈ Finset.Icc 1 Q, ((sPart P q : ℝ) ^ ν)) ≤ (Q : ℝ) * E ∧
      (((Finset.Icc 1 Q).filter (fun q => Y < (sPart P q : ℝ))).card : ℝ) ≤ (Q : ℝ) * Y ^ (-ν) * E) ∧
    (∀ (x b1 θ : ℝ) (q : ℕ), 1 < x → 0 < b1 → b1 ≤ θ → 1 ≤ q → (q : ℝ) ≤ x ^ θ →
      ((q.primeFactors.filter (fun p => x ^ b1 ≤ (p : ℝ))).card : ℝ) ≤ θ / b1)) := by
  classical
  let sPart (P q : ℕ) : ℕ :=
    ∏ p ∈ q.primeFactors.filter (fun p => p ≤ P), p ^ (q.factorization p)
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro δ
      constructor
      · by_cases h : δ ≤ 1 / 12
        · exact le_trans (by linarith) (le_max_right _ _)
        · exact le_trans (by linarith) (le_max_left _ _)
      · constructor
        · intro heq
          have h1 : 7 / 2 + 2 * δ ≤ 11 / 3 := heq ▸ le_max_left _ _
          have h2 : 4 - 4 * δ ≤ 11 / 3 := heq ▸ le_max_right _ _
          linarith
        · intro hδ
          rw [hδ]
          norm_num
    · norm_num
  · refine ⟨?_, ?_, ?_⟩
    · intro θ
      constructor
      · rintro ⟨σ, h1, h2⟩
        linarith
      · intro hθ
        refine ⟨(4 * θ - 1 / 2 + (1 / 4 - 3 * θ / 2)) / 2, by linarith, by linarith⟩
    · intro θ σ hθ hσ
      linarith
    · intro δ hδ1 hδ2
      dsimp only
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro Q P Y ν hQ _hP hY hν0 hν1 E
    let ps : Finset ℕ := (Finset.Icc 2 P).filter Nat.Prime
    have hps : ∀ p ∈ ps, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
    let smoothS : Finset ℕ := (Finset.Icc 1 Q).filter (fun s => ∀ p ∈ s.primeFactors, p ∈ ps)
    have hs_dvd : ∀ q : ℕ, q ≠ 0 → sPart P q ∣ q := by
      intro q hq
      have heq : q = ∏ p ∈ q.primeFactors, p ^ q.factorization p := by
        have h := Nat.prod_factorization_pow_eq_self hq
        rw [Finsupp.prod] at h
        exact h.symm
      dsimp only [sPart]
      conv_rhs => rw [heq]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    have hs_mem : ∀ q ∈ Finset.Icc 1 Q, sPart P q ∈ smoothS := by
      intro q hq
      have hqI := Finset.mem_Icc.mp hq
      have hq0 : q ≠ 0 := by omega
      have hpos : 1 ≤ sPart P q := by
        have hpos' : 0 < sPart P q :=
          Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
        omega
      have hle : sPart P q ≤ Q := le_trans (Nat.le_of_dvd (by omega) (hs_dvd q hq0)) hqI.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, fun p hp => ?_⟩
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ sPart P q := Nat.dvd_of_mem_primeFactors hp
      have hex : ∃ r ∈ q.primeFactors.filter (fun r => r ≤ P), p ∣ r ^ q.factorization r := by
        by_contra hno
        push Not at hno
        have hcop : Nat.Coprime p (sPart P q) := by
          dsimp only [sPart]
          exact Nat.Coprime.prod_right fun r hr =>
            (hpp.coprime_iff_not_dvd).mpr (hno r hr)
        exact hpp.ne_one (Nat.eq_one_of_dvd_coprimes hcop (dvd_refl p) hpd)
      rcases hex with ⟨r, hr, hpr⟩
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
      have hrP : r ≤ P := (Finset.mem_filter.mp hr).2
      have hpeqr : p = r := ((Nat.dvd_prime hrp).mp (hpp.dvd_of_dvd_pow hpr)).resolve_left hpp.ne_one
      subst hpeqr
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, hrP⟩, hpp⟩
    have hsum1 : (∑ q ∈ Finset.Icc 1 Q, ((sPart P q : ℝ) ^ ν)) ≤ (Q : ℝ) * E := by
      have hgroup :
          ∑ q ∈ Finset.Icc 1 Q, ((sPart P q : ℝ) ^ ν) =
          ∑ s ∈ smoothS, ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => sPart P q = s), (s : ℝ) ^ ν := by
        rw [← Finset.sum_fiberwise_of_maps_to hs_mem (fun q => (sPart P q : ℝ) ^ ν)]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q hq => ?_
        rw [(Finset.mem_filter.mp hq).2]
      rw [hgroup]
      have hcard_le : ∀ s ∈ smoothS,
          (((Finset.Icc 1 Q).filter (fun q => sPart P q = s)).card : ℝ) ≤ (Q : ℝ) / (s : ℝ) := by
        intro s hs
        have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
        have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hsub : (Finset.Icc 1 Q).filter (fun q => sPart P q = s) ⊆
            (Finset.Icc 1 (Q / s)).image (fun k => s * k) := by
          intro q hq
          have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
          have hqs : sPart P q = s := (Finset.mem_filter.mp hq).2
          have hd : s ∣ q := hqs ▸ hs_dvd q (by omega)
          rcases hd with ⟨k, rfl⟩
          have hk1 : 1 ≤ k := by
            by_contra h0
            have : k = 0 := by omega
            simp [this] at hqI
          have hk2 : k ≤ Q / s := (Nat.le_div_iff_mul_le (by omega : 0 < s)).mpr (by linarith [hqI.2])
          exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk2⟩, rfl⟩
        have hc : ((Finset.Icc 1 Q).filter (fun q => sPart P q = s)).card ≤ Q / s := by
          calc ((Finset.Icc 1 Q).filter (fun q => sPart P q = s)).card
              ≤ ((Finset.Icc 1 (Q / s)).image (fun k => s * k)).card := Finset.card_le_card hsub
            _ ≤ (Finset.Icc 1 (Q / s)).card := Finset.card_image_le
            _ = Q / s := by simp
        rw [le_div_iff₀ hspos]
        have hmul_nat : (Q / s) * s ≤ Q := Nat.div_mul_le_self Q s
        have h1 : (((Finset.Icc 1 Q).filter (fun q => sPart P q = s)).card : ℝ) * (s : ℝ) ≤ ((Q / s : ℕ) : ℝ) * (s : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hspos.le
        have h2 : ((Q / s : ℕ) : ℝ) * (s : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hmul_nat
        linarith
      calc ∑ s ∈ smoothS, ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => sPart P q = s), (s : ℝ) ^ ν
          = ∑ s ∈ smoothS, (((Finset.Icc 1 Q).filter (fun q => sPart P q = s)).card : ℝ) * (s : ℝ) ^ ν := by
            refine Finset.sum_congr rfl fun s _ => by simp
        _ ≤ ∑ s ∈ smoothS, ((Q : ℝ) / (s : ℝ)) * (s : ℝ) ^ ν :=
            Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_right (hcard_le s hs) (Real.rpow_nonneg (Nat.cast_nonneg s) ν)
        _ = (Q : ℝ) * ∑ s ∈ smoothS, (s : ℝ) ^ (-1 + ν) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s hs => ?_
            have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
            have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
            rw [Real.rpow_add hspos, Real.rpow_neg_one]
            ring
        _ ≤ (Q : ℝ) * E :=
            mul_le_mul_of_nonneg_left (sum_smooth_rpow_le ps hps Q (-1 + ν) (by linarith)) (Nat.cast_nonneg Q)
    refine ⟨hsum1, ?_⟩
    have hYν : 0 < Y ^ ν := Real.rpow_pos_of_pos hY ν
    have hmarkov : (((Finset.Icc 1 Q).filter (fun q => Y < (sPart P q : ℝ))).card : ℝ) * Y ^ ν ≤
        ∑ q ∈ Finset.Icc 1 Q, ((sPart P q : ℝ) ^ ν) := by
      calc (((Finset.Icc 1 Q).filter (fun q => Y < (sPart P q : ℝ))).card : ℝ) * Y ^ ν
          = ∑ _q ∈ (Finset.Icc 1 Q).filter (fun q => Y < (sPart P q : ℝ)), Y ^ ν := by simp
        _ ≤ ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Y < (sPart P q : ℝ)), ((sPart P q : ℝ) ^ ν) :=
            Finset.sum_le_sum fun q hq =>
              Real.rpow_le_rpow hY.le (Finset.mem_filter.mp hq).2.le hν0.le
        _ ≤ ∑ q ∈ Finset.Icc 1 Q, ((sPart P q : ℝ) ^ ν) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              Real.rpow_nonneg (Nat.cast_nonneg _) ν
    have hle_div : (((Finset.Icc 1 Q).filter (fun q => Y < (sPart P q : ℝ))).card : ℝ) ≤
        ((Q : ℝ) * E) / Y ^ ν := (le_div_iff₀ hYν).mpr (le_trans hmarkov hsum1)
    rw [Real.rpow_neg hY.le]
    linarith [show ((Q : ℝ) * E) / Y ^ ν = (Q : ℝ) * (Y ^ ν)⁻¹ * E by ring]
  · intro x b1 θ q hx hb1 _hbt hq hqx
    let T : Finset ℕ := q.primeFactors.filter (fun p => x ^ b1 ≤ (p : ℝ))
    have hprod_le_q : (∏ p ∈ T, (p : ℝ)) ≤ (q : ℝ) := by
      have hd : (∏ p ∈ T, p) ∣ q := by
        calc (∏ p ∈ T, p) ∣ (∏ p ∈ q.primeFactors, p) :=
              Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
          _ ∣ q := Nat.prod_primeFactors_dvd q
      have hle_nat : (∏ p ∈ T, p) ≤ q := Nat.le_of_dvd (by omega) hd
      have hcast : ((∏ p ∈ T, p : ℕ) : ℝ) = ∏ p ∈ T, (p : ℝ) := by push_cast; rfl
      rw [← hcast]
      exact_mod_cast hle_nat
    have hpow_le_prod : (x ^ b1) ^ T.card ≤ ∏ p ∈ T, (p : ℝ) := by
      calc (x ^ b1) ^ T.card = ∏ _p ∈ T, x ^ b1 := by simp [Finset.prod_const]
        _ ≤ ∏ p ∈ T, (p : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => (Real.rpow_pos_of_pos (by linarith) b1).le)
              (fun p hp => (Finset.mem_filter.mp hp).2)
    have hrpow : x ^ (b1 * (T.card : ℝ)) ≤ x ^ θ := by
      have heq : (x ^ b1) ^ T.card = x ^ (b1 * (T.card : ℝ)) := by
        rw [← Real.rpow_natCast (x ^ b1) T.card, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ x)]
      rw [← heq]
      exact le_trans (le_trans hpow_le_prod hprod_le_q) hqx
    have hle : b1 * (T.card : ℝ) ≤ θ := (Real.rpow_le_rpow_left_iff hx).mp hrpow
    have hcard_eq :
        ((q.primeFactors.filter (fun p => x ^ b1 ≤ (p : ℝ))).card : ℝ) = (T.card : ℝ) := by
      congr 1
      have hmem_do : ∀ p : ℝ,
          p ∈ (do let a ← q.primeFactors; pure (a : ℝ)) ↔ ∃ n ∈ q.primeFactors, (n : ℝ) = p := by
        intro p
        change p ∈ q.primeFactors.sup (fun a => ({(a : ℝ)} : Finset ℝ)) ↔ _
        rw [Finset.mem_sup]
        simp [eq_comm]
      refine Finset.card_bij (fun (p : ℝ) _ => Nat.floor p) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpm, hpx⟩
        rcases (hmem_do p).mp hpm with ⟨n, hn, rfl⟩
        rw [Nat.floor_natCast]
        exact Finset.mem_filter.mpr ⟨hn, hpx⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases (hmem_do p₁).mp (Finset.mem_filter.mp hp₁).1 with ⟨n₁, _, rfl⟩
        rcases (hmem_do p₂).mp (Finset.mem_filter.mp hp₂).1 with ⟨n₂, _, rfl⟩
        simp only [Nat.floor_natCast] at heq
        rw [heq]
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnm, hnx⟩
        exact ⟨(n : ℝ), Finset.mem_filter.mpr ⟨(hmem_do (n : ℝ)).mpr ⟨n, hnm, rfl⟩, hnx⟩,
          Nat.floor_natCast n⟩
    rw [hcard_eq]
    exact (le_div_iff₀ hb1).mpr (by linarith)
