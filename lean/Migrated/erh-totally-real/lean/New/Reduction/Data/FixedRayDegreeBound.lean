import New.Reduction.Data.FixedRayLevelWindow
import New.Reduction.Data.PrincipalRayGenerator
import Lib.Adelic.Adeles.LocalFactors

/-!
# Size of the varying ray class field over a fixed base

Reduce integral unit ideles into the finite ring of integers modulo q. The
kernel is precisely the specified ray units. Passing to the idele class
quotient costs at most the ordinary class number of the totally complex base.
The relative different divides the modulus times the relative degree.
These bounds and the fixed support of the roots of unity show that the sieve
parameter for the ray modulo `u ^ t` grows at most linearly in `t`.
-/

noncomputable section
open scoped Classical Topology Pointwise
open NumberField Subgroup Valued Module Finset Real

namespace New

/-- The index of the local ray conditions on integral unit ideles divides the
order of the units of the ordinary residue ring. -/
theorem finiteRayUnits_relIndex_dvd (B : Type) [Field B] [NumberField B] (q : ℕ) [NeZero q] :
    (finiteRayUnits B q).relIndex (idelesUnitOff ∅) ∣
      Nat.card ((𝓞 B ⧸ Ideal.span {(q : 𝓞 B)})ˣ) := by
  let I : Ideal (𝓞 B) := Ideal.span {(q : 𝓞 B)}
  have hI : I ≠ ⊥ := by
    simpa [I, Ideal.span_singleton_eq_bot] using (Nat.cast_ne_zero.mpr (NeZero.ne q) : (q : 𝓞 B) ≠ 0)
  let U := idelesUnitOff (K := B) ∅
  let V := finiteRayUnits B q
  obtain ⟨ρ, _, hρ, _⟩ := exists_reduction_and_idele_generator hI
  let toO : U →* Ô B :=
    { toFun := fun x ↦ ⟨x.val.val, mem_Ô.mpr fun w ↦ (mem_idelesUnitOff.mp x.property w (by simp)).le⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let f := (ρ.toMonoidHom.comp toO).toHomUnits
  have hk : f.ker = V.subgroupOf U := by
    ext a
    change f a = 1 ↔ a.val ∈ V
    rw [Units.ext_iff]
    change ρ (toO a) = 1 ↔ _
    rw [← sub_eq_zero, ← map_one ρ, ← map_sub, hρ]
    rw [show I.map (algebraMap (𝓞 B) (Ô B)) = Ideal.span {(q : Ô B)} by simp [I, Ideal.map_span]]
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨b,hb⟩ w
      refine ⟨mem_idelesUnitOff.mp a.property w (by simp), ?_⟩
      have he := congrArg (fun t : Ô B ↦ t.val w) hb
      change a.val.val w - 1 = q * b.val w at he
      rw [he, map_mul]
      exact mul_le_of_le_one_right' (mem_Ô.mp b.property w)
    · intro ha
      have hs : ∀ w : FinPlace B, Valued.v (((toO a).val - 1) w) ≤ Valued.v ((q : 𝔸f B) w) :=
        fun w ↦ (ha w).2
      obtain ⟨b,hb,h⟩ := exists_eq_mul_iff_v_le.mpr hs
      exact ⟨⟨b,hb⟩, Subtype.ext h⟩
  change (V.subgroupOf U).index ∣ _
  rw [← hk, index_ker]
  exact card_subgroup_dvd_card f.range

/-- A ray of modulus q over a totally complex field B has relative degree at
most h_B times q to the absolute degree of B. -/
theorem localRay_finrank_le (B : Type) [Field B] [NumberField B] [IsTotallyComplex B] [Algebra B Ω]
    (q : ℕ) [NeZero q] :
    finrank B (localRayFixedField B q) ≤ classNumber B * q ^ finrank ℚ B := by
  let I : Ideal (𝓞 B) := Ideal.span {(q : 𝓞 B)}
  have hI : I ≠ ⊥ := by
    simpa [I, Ideal.span_singleton_eq_bot] using (Nat.cast_ne_zero.mpr (NeZero.ne q) : (q : 𝓞 B) ≠ 0)
  have : Finite (𝓞 B ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  let Γ := Gal(Ω/B)
  let f := artinMap (K := B) Γ
  let U := idelesUnitOff (K := B) ∅
  let V := finiteRayUnits B q
  let A := principalIdele.range ⊔ V
  have hclass : (A ⊔ U).index ∣ classNumber B := by
    obtain ⟨c,hc⟩ := exists_idele_classGroup_hom (K := B)
    exact (index_dvd_of_le (hc.trans_le (sup_le_sup le_sup_left le_rfl))).trans
      (by rw [index_ker, classNumber, ← Nat.card_eq_fintype_card]; exact card_subgroup_dvd_card c.range)
  have hmap : A.map f = V.map f := by
    rw [show A = principalIdele.range ⊔ V from rfl, Subgroup.map_sup]
    suffices h : principalIdele.range.map f = ⊥ by rw [h, bot_sup_eq]
    rw [Subgroup.map_eq_bot_iff]
    rintro _ ⟨a,rfl⟩
    exact artinMap_principalIdele_eq_one_of_isTotallyPositive (Cohomology.isTotallyPositive_of_isTotallyComplex a.val)
  have hd : (V.map f).index ∣ classNumber B * Nat.card ((𝓞 B ⧸ I)ˣ) := by
    rw [← hmap]
    apply (A.index_map_dvd (artinMap_surjective Γ)).trans
    rw [← relIndex_mul_index (show A ≤ A ⊔ U from le_sup_left), relIndex_sup_left, mul_comm]
    exact Nat.mul_dvd_mul hclass ((relIndex_dvd_of_le_left U (show V ≤ A from le_sup_right)).trans
      (finiteRayUnits_relIndex_dvd B q))
  have hdegree : finrank B (localRayFixedField B q) = (V.map f).index := by
    unfold localRayFixedField
    rw [finrank_fixedFieldOf, localRaySubgroup_eq_artin_preimage B (NeZero.ne q)]
    exact index_comap_of_surjective _ QuotientGroup.mk_surjective
  rw [hdegree]
  refine (Nat.le_of_dvd (Nat.mul_pos (classNumber_pos B) Nat.card_pos) hd).trans
    (Nat.mul_le_mul_left _ ?_)
  calc
    Nat.card ((𝓞 B ⧸ I)ˣ) ≤ Nat.card (𝓞 B ⧸ I) := Nat.card_le_card_of_injective _ Units.val_injective
    _ = I.absNorm := by rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    _ = q ^ finrank ℚ B := by simp only [I, Ideal.absNorm_span_natCast, RingOfIntegers.rank]

section Different

-- The trace argument is the ramified-prime case of the release's
-- GlobalTheory.DifferentBound.natCast_mul_finrank_mem_differentIdeal.
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

private theorem algebraMap_intTrace_eq_sum (x : 𝓞 L) :
    algebraMap (𝓞 K) (𝓞 L) (Algebra.intTrace (𝓞 K) (𝓞 L) x) = ∑ σ : L ≃ₐ[K] L, σ • x := by
  apply FaithfulSMul.algebraMap_injective (𝓞 L) L
  set_option synthInstance.maxHeartbeats 100000 in
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 K) K L,
    Algebra.algebraMap_intTrace (L := L), trace_eq_sum_automorphisms, map_sum]
  rfl

private theorem not_pow_dvd_different (n : ℕ) (hn : 0 < n) (P Q : Ideal (𝓞 L)) [hP : P.IsMaximal] (m : ℕ) (hnP : (n : 𝓞 L) ∈ P)
    (hPQ : P ⊔ Q = ⊤) (h : Ideal.span {((n * Module.finrank K L : ℕ) : 𝓞 L)} = P ^ m * Q) :
    ¬ P ^ m ∣ differentIdeal (𝓞 K) (𝓞 L) := by
  classical
  have hco : IsCoprime (P ^ m) Q := (Ideal.isCoprime_iff_sup_eq.2 hPQ).pow_left
  obtain ⟨a, ha, x, hx, hax⟩ := Submodule.mem_sup.1
    ((Ideal.eq_top_iff_one _).1 (Ideal.isCoprime_iff_sup_eq.1 hco))
  refine not_dvd_differentIdeal_of_intTrace_notMem (𝓞 K)
    (p := Ideal.span {((n * Module.finrank K L : ℕ) : 𝓞 K)}) (P ^ m) Q ?_ x hx ?_
  · rw [Ideal.map_span, Set.image_singleton, map_natCast, h]
  intro htr
  have hle : Ideal.span {((n * Module.finrank K L : ℕ) : 𝓞 L)} ≤ P ^ m := h ▸ Ideal.mul_le_left
  have h1 : ∑ σ : L ≃ₐ[K] L, σ • x ∈ P ^ m := by
    rw [← algebraMap_intTrace_eq_sum]
    apply hle
    have := Ideal.mem_map_of_mem (algebraMap (𝓞 K) (𝓞 L)) htr
    rwa [Ideal.map_span, Set.image_singleton, map_natCast] at this
  set S := MulAction.stabilizer (L ≃ₐ[K] L) P
  have h2 : ∀ σ : L ≃ₐ[K] L, σ • x - (if σ ∈ S then 1 else 0) ∈ P ^ m := by
    intro σ
    split_ifs with hσ
    · have h3 : σ • a ∈ σ • P ^ m := Ideal.smul_mem_pointwise_smul σ a _ ha
      rw [smul_pow', MulAction.mem_stabilizer_iff.1 hσ] at h3
      have h4 : σ • x - 1 = -(σ • a) := by
        rw [← smul_one σ, ← hax, smul_add]; ring
      rw [h4]
      exact neg_mem h3
    · rw [sub_zero]
      have h3 : σ • x ∈ σ • Q := Ideal.smul_mem_pointwise_smul σ x _ hx
      have h4 : σ • Ideal.span {((n * Module.finrank K L : ℕ) : 𝓞 L)} =
          Ideal.span {((n * Module.finrank K L : ℕ) : 𝓞 L)} := by
        rw [Ideal.pointwise_smul_def, Ideal.map_span, Set.image_singleton, map_natCast]
      have h5 : P ^ m ∣ (σ • P) ^ m * σ • Q := by
        rw [← smul_pow', ← smul_mul', ← h, h4]
        exact Ideal.dvd_iff_le.2 hle
      have hM : (σ • P).IsMaximal := by
        rw [Ideal.pointwise_smul_def]
        exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv (L ≃ₐ[K] L) (𝓞 L) σ)
      have h6 : IsCoprime P (σ • P) :=
        Ideal.isCoprime_iff_sup_eq.2 (hP.coprime_of_ne hM fun e => hσ (MulAction.mem_stabilizer_iff.2 e.symm))
      exact Ideal.dvd_iff_le.1 ((h6.pow).dvd_of_dvd_mul_left h5) h3
  have h7 : ((Nat.card S : ℕ) : 𝓞 L) ∈ P ^ m := by
    have h8 := sub_mem h1 (Ideal.sum_mem _ fun σ (_ : σ ∈ Finset.univ) => h2 σ)
    rw [Finset.sum_sub_distrib, sub_sub_cancel, Finset.sum_boole] at h8
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h9 : ((Module.finrank K L : ℕ) : 𝓞 L) ∈ P ^ m := by
    obtain ⟨c, hc⟩ := S.card_subgroup_dvd_card
    rw [← IsGalois.card_aut_eq_finrank, hc, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ h7
  have h10 : P ^ m * P ∣ P ^ m * Q := by
    rw [← h, Ideal.dvd_span_singleton, Nat.cast_mul, mul_comm (n : 𝓞 L)]
    exact Ideal.mul_mem_mul h9 hnP
  have h0 : P ^ m ≠ 0 := by
    intro e
    rw [e, zero_mul, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero] at h
    exact (Nat.mul_pos hn Module.finrank_pos).ne' h
  have h11 := Ideal.dvd_iff_le.1 ((mul_dvd_mul_iff_left h0).1 h10)
  exact hP.ne_top (by rw [← hPQ, sup_eq_left.2 h11])

end Different

/-- The relative different of the actual ray divides the modulus times the relative
degree. At primes away from the modulus this uses its local Artin description. -/
theorem localRay_mem_different (B : Type) [Field B] [NumberField B] [Algebra B Ω]
    (q : ℕ) [NeZero q] :
    let H := localRayFixedField B q
    ((q * finrank B H : ℕ) : 𝓞 H) ∈ differentIdeal (𝓞 B) (𝓞 H) := by
  classical
  let H := localRayFixedField B q
  have : (Subgroup.closure (localRayArtinLifts B q)).topologicalClosure.Normal := by
    rw [localRaySubgroup_eq_artin_preimage B (NeZero.ne q)]
    infer_instance
  have : IsGalois B H := isGalois_fixedFieldOf _
  have hD : differentIdeal (𝓞 B) (𝓞 H) ≠ 0 := differentIdeal_ne_bot
  have hI : Ideal.span {((q * finrank B H : ℕ) : 𝓞 H)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
    exact (Nat.mul_pos (NeZero.pos q) finrank_pos).ne'
  rw [← Ideal.dvd_span_singleton, UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hD]
  intro P hP
  have := Ideal.isPrime_of_prime hP
  have := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
  by_cases hpq : (q : 𝓞 H) ∈ P
  · obtain ⟨Q, hPQ, h⟩ := Ideal.eq_prime_pow_mul_coprime hI P
    exact (emultiplicity_lt_iff_not_dvd.2
      (not_pow_dvd_different B H q (NeZero.pos q) P Q _ hpq hPQ h)).le.trans
      (le_emultiplicity_of_pow_dvd ⟨Q, h⟩)
  · let w : FinPlace H := ⟨P, inferInstance, hP.ne_zero⟩
    have hw : (q : 𝓞 B) ∉ (w.below B).asIdeal := by
      intro h
      apply hpq
      simpa using (Ideal.mem_comap.mp h : algebraMap (𝓞 B) (𝓞 H) q ∈ P)
    have hu := localRay_ramificationIdx_eq_one B q w hw
    rw [emultiplicity_eq_zero.2
      (not_dvd_differentIdeal_iff.mpr (Ideal.ramificationIdx_eq_one_iff.mp hu))]
    exact zero_le

/-- The relative different bounds the root discriminant by the base root
discriminant times the modulus and relative degree. -/
theorem localRay_log_rootDiscr_le (B : Type) [Field B] [NumberField B] [Algebra B Ω]
    (q : ℕ) [NeZero q] :
    let H := localRayFixedField B q
    log (rootDiscr H) ≤ log (rootDiscr B) + log (q * finrank B H : ℕ) := by
  let H := localRayFixedField B q
  let m := q * finrank B H
  have hm : 0 < m := Nat.mul_pos (NeZero.pos q) finrank_pos
  have hd := Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem _).mpr (localRay_mem_different B q))
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hd
  have hdisc : (discr H).natAbs ≤ m ^ finrank ℚ H * (discr B).natAbs ^ finrank B H := by
    rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow B (𝓞 B) H (𝓞 H)]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (pow_pos hm _) hd)
  have pos (F : Type) [Field F] [NumberField F] : (0 : ℝ) < (discr F).natAbs :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero F))
  have bound := log_le_log (pos H) (Nat.cast_le.mpr hdisc)
  push_cast at bound
  rw [log_mul (by positivity) (by positivity [pos B]), log_pow, log_pow] at bound
  change log (rootDiscr H) ≤ log (rootDiscr B) + log (m : ℝ)
  rw [levelWindow_log_rootDiscr_eq, levelWindow_log_rootDiscr_eq, div_le_iff₀ (Nat.cast_pos.mpr finrank_pos)]
  have hdeg : (finrank ℚ H : ℝ) = finrank ℚ B * finrank B H :=
    by exact_mod_cast (finrank_mul_finrank ℚ B H).symm
  have hn : (finrank ℚ B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  convert bound using 1
  rw [hdeg]
  field_simp
  ring

/-- The torsion order costs at most one absolute degree times the product of
the bad primes, including the possible factor two at an unramified place. -/
theorem localRay_torsionOrder_le (B : Type) [Field B] [NumberField B] [Algebra B Ω]
    (q : ℕ) [NeZero q] :
    let H := localRayFixedField B q
    Units.torsionOrder H ≤ finrank ℚ H * ∏ p ∈ levelRayBad B q, p := by
  let H := localRayFixedField B q
  let G := Units.torsionOrder H
  have gpos : 0 < G := Units.torsionOrder_pos _
  obtain ⟨ζ, hζ⟩ := level_exists_torsionOrder_root H
  have hφ : G.totient ≤ finrank ℚ H := by
    simpa only [Nat.lcm_self] using hζ.lcm_totient_le_finrank hζ
      (K := ℚ) (Polynomial.cyclotomic.irreducible_rat (by simpa only [Nat.lcm_self] using gpos))
  have hs : G.primeFactors ⊆ levelRayBad B q := by
    intro p hp
    rcases mem_insert.mp (level_torsion_prime_support H hp) with rfl | h
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (mem_insert_of_mem (localRay_discr_primeFactors_subset B q h))
  have hr : (∏ p ∈ G.primeFactors, p) ≤ ∏ p ∈ levelRayBad B q, p :=
    Nat.le_of_dvd (prod_pos fun p hp ↦ (levelRayBad_prime B q p hp).pos)
      (prod_dvd_prod_of_subset _ _ id hs)
  calc
    G ≤ G * ∏ p ∈ G.primeFactors, (p - 1) :=
      Nat.le_mul_of_pos_right _ (prod_pos fun p hp ↦ by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega)
    _ = G.totient * ∏ p ∈ G.primeFactors, p := (Nat.totient_mul_prod_primeFactors G).symm
    _ ≤ _ := Nat.mul_le_mul hφ hr

/-- On the positive powers of a fixed rational modulus, the logarithmic size
used by the simultaneous sieve grows at most linearly in the exponent. -/
theorem levelRaySize_pow_bound (B : Type) [Field B] [NumberField B] [IsTotallyComplex B]
    [Algebra B Ω] (u : ℕ) [NeZero u] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℕ, 0 < t →
      0 ≤ levelRaySize B (u^t) ∧ levelRaySize B (u^t) ≤ C * (1 + t) := by
  let S := levelRayBad B u
  let R := ∏ p ∈ S, p
  let d := finrank ℚ B
  let a : ℝ := 1 + S.card + 2 * log d + 3 * log (classNumber B) + log (rootDiscr B) + 3 * log R
  let b : ℝ := (3 * d + 1) * log u
  let C := max 1 (max a b)
  refine ⟨C, le_max_left .., ?_⟩
  intro t ht
  let q := u^t
  let H := localRayFixedField B q
  let n := finrank B H
  let N := finrank ℚ H
  let G := Units.torsionOrder H
  have hr : 0 < R := prod_pos fun p hp ↦ (levelRayBad_prime B u p hp).pos
  have hr' : (0 : ℝ) < R := Nat.cast_pos.mpr hr
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr finrank_pos
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr finrank_pos
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr finrank_pos
  have hG : (0 : ℝ) < G := Nat.cast_pos.mpr (Units.torsionOrder_pos H)
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hc : (0 : ℝ) < classNumber B := Nat.cast_pos.mpr (classNumber_pos B)
  have hS : levelRayBad B q = S := by simp only [S, q, levelRayBad, Nat.primeFactors_pow _ ht.ne']
  have hlogq : log (q : ℝ) = t * log u := by simp only [q, Nat.cast_pow, log_pow]
  have hN_eq : N = d*n := (finrank_mul_finrank ℚ B H).symm
  have hlogN : log (N : ℝ) = log d + log n := by rw [hN_eq, Nat.cast_mul, log_mul hd.ne' hn.ne']
  have hlogn := log_le_log hn (Nat.cast_le.mpr (localRay_finrank_le B q))
  rw [Nat.cast_mul, Nat.cast_pow, log_mul hc.ne' (pow_pos hq _).ne', log_pow] at hlogn
  change log (n : ℝ) ≤ log (classNumber B) + d * log q at hlogn
  have hrd := localRay_log_rootDiscr_le B q
  change log (rootDiscr H) ≤ log (rootDiscr B) + log ((q*n : ℕ) : ℝ) at hrd
  rw [Nat.cast_mul, log_mul hq.ne' hn.ne'] at hrd
  have horder := localRay_torsionOrder_le B q
  change G ≤ N * ∏ p ∈ levelRayBad B q, p at horder
  rw [hS] at horder
  have hlogG := log_le_log hG (Nat.cast_le.mpr (show G ≤ N*R from horder))
  rw [Nat.cast_mul, log_mul hN.ne' hr'.ne'] at hlogG
  have hsupp : (discr H).natAbs.primeFactors ⊆ S := by
    rw [← hS]
    exact fun p hp ↦ mem_insert_of_mem (mem_insert_of_mem (localRay_discr_primeFactors_subset B q hp))
  have hramPos : 0 < levelRamProduct H := prod_pos fun _ h ↦ (Nat.prime_of_mem_primeFactors h).pos
  have hram := log_le_log (Nat.cast_pos.mpr hramPos)
    (Nat.cast_le.mpr (Nat.le_of_dvd hr (prod_dvd_prod_of_subset _ _ id hsupp)))
  change log (levelRamProduct H : ℝ) ≤ log R at hram
  have hsize : levelRaySize B q = 1 + #S + log (N : ℝ) + log (rootDiscr H) +
      log (levelRamProduct H) + (log (G : ℝ) + log (R : ℝ)) := by
    change 1 + #(levelRayBad B q) + _ + _ + _ +
        log ((G * ∏ p ∈ levelRayBad B q, p : ℕ) : ℝ) = _
    rw [hS]
    rw [Nat.cast_mul, log_mul hG.ne' hr'.ne']
  change 0 ≤ levelRaySize B q ∧ levelRaySize B q ≤ C * (1 + t)
  rw [hsize]
  constructor
  · have lpos (m : ℕ) (hm : 0 < m) : 0 ≤ log (m : ℝ) := log_nonneg (Nat.one_le_cast.mpr hm)
    linarith only [Nat.cast_nonneg (α := ℝ) #S, levelWindow_log_rootDiscr_nonneg H,
      lpos N finrank_pos, lpos G (Units.torsionOrder_pos H), lpos R hr, lpos _ hramPos]
  · have ha : a ≤ C := (le_max_left a b).trans (le_max_right 1 _)
    have hb : b ≤ C := (le_max_right a b).trans (le_max_right 1 _)
    calc
      _ ≤ a + b*t := by
        dsimp only [a, b]
        rw [hlogq] at hlogn hrd
        linarith only [hlogN, hlogn, hrd, hlogG, hram]
      _ ≤ C * (1+t) := by linarith only [ha, mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) t)]

end New
