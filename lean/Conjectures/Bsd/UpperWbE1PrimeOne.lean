import Mathlib
import Conjectures.Bsd.ClosureUpperWaveBV1

open NumberField
open scoped Classical

private lemma prime_dvd_span_of_absNorm {K : Type} [Field K] [NumberField K]
    (v : Conjectures.Bsd.HwCoreMega.E1.FinPlace K) (p : ℕ)
    (hp : Nat.Prime p) (hnorm : v.asIdeal.absNorm = p) :
    v.asIdeal ∣ Ideal.span {(p : 𝓞 K)} := by
  rw [Ideal.dvd_span_singleton]
  have hcard : Nat.card (𝓞 K ⧸ v.asIdeal) = p := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hnorm]
  have : Finite (𝓞 K ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.ne_zero)
  have : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  have hfc : Fintype.card (𝓞 K ⧸ v.asIdeal) = p := by
    rwa [← Nat.card_eq_fintype_card]
  have hz : (p : 𝓞 K ⧸ v.asIdeal) = 0 := by
    rw [← hfc, ← nsmul_one]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_card (x := (1 : 𝓞 K ⧸ v.asIdeal)))
  exact (Ideal.Quotient.eq_zero_iff_mem).mp hz

private lemma fiber_finite_and_card_le {K : Type} [Field K] [NumberField K]
    (p : ℕ) (hp : Nat.Prime p) :
    let F := {v : Conjectures.Bsd.HwCoreMega.E1.PrimeOne K | v.val.asIdeal.absNorm = p}
    F.Finite ∧ F.ncard ≤ Module.finrank ℚ K := by
  intro F
  let I : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  have hI_norm : I.absNorm = p ^ Module.finrank ℚ K := by
    rw [Ideal.absNorm_span_singleton]
    have hnorm : Algebra.norm ℤ (p : 𝓞 K) = (p : ℤ) ^ Module.finrank ℚ K := by
      have hr : (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
      rw [hr, Algebra.norm_algebraMap]
      congr 1
      exact NumberField.RingOfIntegers.rank K
    rw [hnorm]
    simp [Int.natAbs_pow]
  have hfin_set : ∀ T : Finset (Conjectures.Bsd.HwCoreMega.E1.PrimeOne K),
      (∀ v ∈ T, v.val.asIdeal.absNorm = p) → T.card ≤ Module.finrank ℚ K := by
    intro T hT
    let S : Finset (Ideal (𝓞 K)) := T.image (fun v => v.val.asIdeal)
    have hScard : S.card = T.card := by
      apply Finset.card_image_of_injective
      intro a b hab
      apply Subtype.ext
      exact IsDedekindDomain.HeightOneSpectrum.ext hab
    have hpair : (S : Set (Ideal (𝓞 K))).Pairwise IsCoprime := by
      intro P hP Q hQ hne
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hQ
      exact Ideal.isCoprime_iff_sup_eq.mpr (u.val.isMaximal.coprime_of_ne w.val.isMaximal hne)
    have hprod_dvd : (∏ P ∈ S, P) ∣ I := by
      refine Ideal.dvd_iff_le.mpr ?_
      have hle_all : ∀ P ∈ S, I ≤ P := by
        intro P hP
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hP
        exact Ideal.dvd_iff_le.mp (prime_dvd_span_of_absNorm u.val p hp (hT u hu))
      rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime hpair]
      exact le_iInf fun P => le_iInf fun hP => hle_all P hP
    have hnorm_dvd : (∏ P ∈ S, P).absNorm ∣ I.absNorm := by
      obtain ⟨J, hJ⟩ := hprod_dvd
      rw [hJ, map_mul]
      exact dvd_mul_right _ _
    have hprod_norm : (∏ P ∈ S, P).absNorm = p ^ S.card := by
      rw [map_prod]
      have hall : ∀ P ∈ S, P.absNorm = p := by
        intro P hP
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hP
        exact hT u hu
      rw [Finset.prod_congr rfl hall, Finset.prod_const]
    rw [hprod_norm, hI_norm] at hnorm_dvd
    have hpow_le : p ^ S.card ≤ p ^ Module.finrank ℚ K :=
      Nat.le_of_dvd (pow_pos hp.pos _) hnorm_dvd
    rw [← hScard]
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le
  have hfin : F.Finite := by
    by_contra hinf
    obtain ⟨T, hTF, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank ℚ K + 1)
    have hle := hfin_set T (fun v hv => hTF hv)
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card F hfin]
  exact hfin_set hfin.toFinset (fun v hv => hfin.mem_toFinset.mp hv)

private lemma ncard_finset_biUnion_le {α β : Type*} (s : Finset α) (t : α → Set β)
    (ht : ∀ a ∈ s, (t a).Finite) :
    (⋃ a ∈ s, t a).ncard ≤ ∑ a ∈ s, (t a).ncard := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, Finset.sum_insert ha]
      have hta : (t a).Finite := ht a (Finset.mem_insert_self a s)
      have hts : (⋃ b ∈ s, t b).Finite :=
        s.finite_toSet.biUnion fun b hb => ht b (Finset.mem_insert_of_mem hb)
      calc (t a ∪ ⋃ b ∈ s, t b).ncard
          ≤ (t a).ncard + (⋃ b ∈ s, t b).ncard := Set.ncard_union_le _ _
        _ ≤ (t a).ncard + ∑ b ∈ s, (t b).ncard :=
            Nat.add_le_add_left (ih fun b hb => ht b (Finset.mem_insert_of_mem hb)) _

theorem Conjectures.Bsd.UpperWbE1PrimeOne : (Conjectures.Bsd.UpperWaveBV1.WaveBE1PrimeOne) := by
  intro K _ _ x hx
  let P : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  let F : ℕ → Set (Conjectures.Bsd.HwCoreMega.E1.PrimeOne K) :=
    fun p => {v | v.val.asIdeal.absNorm = p}
  have hsub : Conjectures.Bsd.HwCoreMega.E1.PrimeOne.uptoSet K x ⊆ ⋃ p ∈ P, F p := by
    intro v hv
    have hp : Nat.Prime v.val.asIdeal.absNorm := v.property
    have hle : (v.val.asIdeal.absNorm : ℝ) ≤ x := hv
    have hle_nat : v.val.asIdeal.absNorm ≤ ⌊x⌋₊ := Nat.le_floor hle
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hle_nat⟩, hp⟩) rfl
  have hfin_F : ∀ p ∈ P, (F p).Finite :=
    fun p hp => (fiber_finite_and_card_le p (Finset.mem_filter.mp hp).2).1
  have hfin_union : (⋃ p ∈ P, F p).Finite := P.finite_toSet.biUnion hfin_F
  have hfin_upto : (Conjectures.Bsd.HwCoreMega.E1.PrimeOne.uptoSet K x).Finite :=
    hfin_union.subset hsub
  refine ⟨hfin_upto, ?_⟩
  have hcard_le_nat : (Conjectures.Bsd.HwCoreMega.E1.PrimeOne.uptoSet K x).ncard ≤
      Module.finrank ℚ K * ⌊x⌋₊ := by
    calc (Conjectures.Bsd.HwCoreMega.E1.PrimeOne.uptoSet K x).ncard
        ≤ (⋃ p ∈ P, F p).ncard := Set.ncard_le_ncard hsub hfin_union
      _ ≤ ∑ p ∈ P, (F p).ncard := ncard_finset_biUnion_le P F hfin_F
      _ ≤ ∑ _p ∈ P, Module.finrank ℚ K :=
          Finset.sum_le_sum fun p hp => (fiber_finite_and_card_le p (Finset.mem_filter.mp hp).2).2
      _ = P.card * Module.finrank ℚ K := by simp
      _ = Module.finrank ℚ K * P.card := mul_comm _ _
      _ ≤ Module.finrank ℚ K * ⌊x⌋₊ := by
          apply Nat.mul_le_mul_left
          calc P.card ≤ (Finset.Icc 1 ⌊x⌋₊).card := Finset.card_filter_le _ _
            _ = ⌊x⌋₊ := by simp
  calc ((Conjectures.Bsd.HwCoreMega.E1.PrimeOne.uptoSet K x).ncard : ℝ)
      ≤ ((Module.finrank ℚ K * ⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hcard_le_nat
    _ = (Module.finrank ℚ K : ℝ) * (⌊x⌋₊ : ℝ) := by push_cast; rfl
    _ ≤ (Module.finrank ℚ K : ℝ) * x := by
        apply mul_le_mul_of_nonneg_left (Nat.floor_le hx) (Nat.cast_nonneg _)
