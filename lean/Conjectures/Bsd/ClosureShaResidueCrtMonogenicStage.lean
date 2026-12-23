import Mathlib

namespace ClosureShaResidueCrtMonogenicStageProof

open Polynomial

private lemma isCoprime_shift_of_disjoint_roots {k : Type*} [Field k] [IsAlgClosed k]
    {f g : Polynomial k} (hf : f.Monic) (hg : g.Monic) {a b : k}
    (hdisj : ∀ r s : k, f.IsRoot r → g.IsRoot s → r + a ≠ s + b) :
    IsCoprime (f.comp (X - C a)) (g.comp (X - C b)) := by
  classical
  have hf' : (f.comp (X - C a)).Monic :=
    hf.comp (monic_X_sub_C a) (by simp)
  have hno : ∀ z : k, ¬ ((f.comp (X - C a)).IsRoot z ∧ (g.comp (X - C b)).IsRoot z) := by
    intro z ⟨hr1, hr2⟩
    rw [IsRoot.def, eval_comp, eval_sub, eval_X, eval_C] at hr1 hr2
    exact hdisj (z - a) (z - b) hr1 hr2 (by ring)
  by_contra hnc
  have hgcd_nu : ¬ IsUnit (EuclideanDomain.gcd (f.comp (X - C a)) (g.comp (X - C b))) := by
    intro hu
    exact hnc (EuclideanDomain.gcd_isUnit_iff.mp hu)
  have hdeg : (EuclideanDomain.gcd (f.comp (X - C a)) (g.comp (X - C b))).degree ≠ 0 := by
    intro hd0
    exact hgcd_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr hd0)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
  have hz1 : (f.comp (X - C a)).IsRoot z := by
    obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left (f.comp (X - C a)) (g.comp (X - C b))
    rw [IsRoot.def, hq, eval_mul, hz, zero_mul]
  have hz2 : (g.comp (X - C b)).IsRoot z := by
    obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right (f.comp (X - C a)) (g.comp (X - C b))
    rw [IsRoot.def, hq, eval_mul, hz, zero_mul]
  exact hno z ⟨hz1, hz2⟩

private lemma exists_notMem_finset_algClosed {k : Type*} [Field k] [IsAlgClosed k]
    (s : Finset k) : ∃ z : k, z ∉ s := by
  classical
  by_cases hs : s.Nonempty
  · let P : Polynomial k := (s.prod fun a => X - C a) + 1
    have hmon : (s.prod fun a => X - C a).Monic :=
      monic_prod_of_monic s _ fun a _ => monic_X_sub_C a
    have hdeg_prod : (s.prod fun a => X - C a).natDegree = s.card := by
      rw [natDegree_prod_of_monic s _ fun a _ => monic_X_sub_C a]
      simp [natDegree_X_sub_C]
    have hdegP : P.degree ≠ 0 := by
      have hpos : 0 < (s.prod fun a => X - C a).natDegree := by
        rw [hdeg_prod]; exact hs.card_pos
      have hdeg1 : (1 : Polynomial k).degree < (s.prod fun a => X - C a).degree := by
        rw [degree_one, Polynomial.degree_eq_natDegree hmon.ne_zero]
        exact_mod_cast hpos
      have hdeg_eq : P.degree = (s.prod fun a => X - C a).degree :=
        degree_add_eq_left_of_degree_lt hdeg1
      rw [hdeg_eq, Polynomial.degree_eq_natDegree hmon.ne_zero]
      exact_mod_cast Nat.ne_of_gt hpos
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root P hdegP
    refine ⟨z, fun hzs => ?_⟩
    have hev : P.eval z = 1 := by
      simp only [P, eval_add, eval_one, eval_prod, eval_sub, eval_X, eval_C]
      rw [Finset.prod_eq_zero hzs (sub_self z), zero_add]
    rw [IsRoot.def, hev] at hz
    exact one_ne_zero hz
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    exact ⟨0, by simp [hs]⟩

private lemma exists_shift_disjoint {k : Type*} [Field k] [IsAlgClosed k]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Polynomial k) (hf : ∀ i, (f i).Monic) :
    ∃ c : ι → k, Pairwise (fun i j =>
      ∀ r s : k, (f i).IsRoot r → (f j).IsRoot s → r + c i ≠ s + c j) := by
  classical
  have hfin : ∀ (m : ℕ) (g : Fin m → Polynomial k), (∀ i, (g i).Monic) →
      ∃ c : Fin m → k, Pairwise (fun i j => ∀ r s : k, (g i).IsRoot r → (g j).IsRoot s →
        r + c i ≠ s + c j) := by
    intro m
    induction m with
    | zero => intro g _; exact ⟨Fin.elim0, fun i => i.elim0⟩
    | succ m ih =>
      intro g hg
      obtain ⟨c0, hc0⟩ := ih (fun i : Fin m => g i.castSucc) (fun i => hg i.castSucc)
      let bad : Finset k :=
        Finset.univ.biUnion fun i : Fin m =>
          (g i.castSucc).roots.toFinset.biUnion fun r =>
            (g (Fin.last m)).roots.toFinset.image fun s => r + c0 i - s
      obtain ⟨c_last, hnot⟩ := exists_notMem_finset_algClosed bad
      let c : Fin (m + 1) → k := Fin.snoc c0 c_last
      refine ⟨c, ?_⟩
      intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
        intro hij r s hr hs
      · exact absurd rfl hij
      · intro hEq
        apply hnot
        simp only [bad, Finset.mem_biUnion, Finset.mem_univ, true_and, Multiset.mem_toFinset,
          Finset.mem_image]
        refine ⟨j', s, (mem_roots (hg j'.castSucc).ne_zero).mpr hs,
          r, (mem_roots (hg (Fin.last m)).ne_zero).mpr hr, ?_⟩
        simp only [c, Fin.snoc_last, Fin.snoc_castSucc] at hEq
        linear_combination -hEq
      · intro hEq
        apply hnot
        simp only [bad, Finset.mem_biUnion, Finset.mem_univ, true_and, Multiset.mem_toFinset,
          Finset.mem_image]
        refine ⟨i', r, (mem_roots (hg i'.castSucc).ne_zero).mpr hr,
          s, (mem_roots (hg (Fin.last m)).ne_zero).mpr hs, ?_⟩
        simp only [c, Fin.snoc_last, Fin.snoc_castSucc] at hEq
        linear_combination hEq
      · have hij' : i' ≠ j' := fun h => hij (congrArg Fin.castSucc h)
        simpa [c, Fin.snoc_castSucc] using hc0 hij' r s hr hs
  let e := Fintype.equivFin ι
  obtain ⟨c, hc⟩ := hfin (Fintype.card ι) (fun i => f (e.symm i)) (fun i => hf (e.symm i))
  refine ⟨fun i => c (e i), ?_⟩
  intro i j hij r s hr hs
  have hne : e i ≠ e j := fun h => hij (e.injective h)
  exact hc hne r s (by simpa using hr) (by simpa using hs)

private lemma exists_crt_poly {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ι → Polynomial k) (hcop : Pairwise (fun i j => IsCoprime (Q i) (Q j))) (i : ι) :
    ∃ H : Polynomial k, (Q i ∣ H - 1) ∧ ∀ j : ι, j ≠ i → Q j ∣ H := by
  let P_other : Polynomial k := (Finset.univ.erase i).prod Q
  have hcop_prod : IsCoprime (Q i) P_other := by
    refine IsCoprime.prod_right fun j hj => ?_
    exact hcop (Finset.ne_of_mem_erase hj).symm
  obtain ⟨u, v, huv⟩ := hcop_prod
  refine ⟨v * P_other, ?_, ?_⟩
  · refine ⟨-u, ?_⟩
    linear_combination huv
  · intro j hji
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem Q hj) v

private lemma inf_eq_mul_of_isCoprime {S : Type*} [CommRing S] {I J : Ideal S}
    (h : IsCoprime I J) : I ⊓ J = I * J := by
  apply le_antisymm
  · intro x ⟨hxI, hxJ⟩
    have hsup : I ⊔ J = ⊤ := Ideal.isCoprime_iff_sup_eq.mp h
    have h1 : (1 : S) ∈ I ⊔ J := by rw [hsup]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    have hx : x = a * x + x * b := by linear_combination -x * hab
    rw [hx]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul ha hxJ) (Ideal.mul_mem_mul hxI hb)
  · exact Ideal.mul_le_inf

private lemma inf_finset_eq_prod_of_pairwise_coprime {S : Type*} [CommRing S]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (I : ι → Ideal S)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (I i) (I j)) :
    s.inf I = s.prod I := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.inf_insert, Finset.prod_insert ha]
    have hcop_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (I i) (I j) :=
      fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    rw [ih hcop_s]
    have hcop_a : IsCoprime (I a) (s.prod I) :=
      IsCoprime.prod_right fun j hj =>
        hcop a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))
    exact inf_eq_mul_of_isCoprime hcop_a

private lemma aeval_mem_adjoin_singleton {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (a : A) (G : Polynomial R) : Polynomial.aeval a G ∈ Algebra.adjoin R {a} := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial m r =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (Subalgebra.algebraMap_mem _ r) (pow_mem (Algebra.subset_adjoin (Set.mem_singleton a)) m)

private lemma ideal_map_le_smul_top {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (m : Ideal R) :
    (Ideal.map (algebraMap R A) m).restrictScalars R ≤ m • (⊤ : Submodule R A) := by
  have hmul : ∀ (c : A) (y : A), y ∈ m • (⊤ : Submodule R A) → c * y ∈ m • (⊤ : Submodule R A) := by
    intro c y hy
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro r hr z _
      have heq : c * (r • z) = r • (c * z) := by rw [Algebra.smul_def, Algebra.smul_def]; ring
      rw [heq]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro x y hx hy
      rw [mul_add]
      exact add_mem hx hy
  intro x hx
  change x ∈ Ideal.map (algebraMap R A) m at hx
  rw [Ideal.map] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨r, hr, rfl⟩
    have heq : algebraMap R A r = r • (1 : A) := by rw [Algebra.smul_def, mul_one]
    rw [heq]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · exact zero_mem _
  · intro u v _ _ hu hv; exact add_mem hu hv
  · intro c u _ hu; exact hmul c u hu

end ClosureShaResidueCrtMonogenicStageProof

theorem Conjectures.Bsd.ClosureShaResidueCrtMonogenicStage : (∀ (K : Type) [Field K] [NumberField K]
  (p : Nat.Primes) [Fact p.val.Prime]
  (R : Type) [CommRing R] [IsLocalRing R]
  [IsAlgClosed (IsLocalRing.ResidueField R)]
  (A : Type) [CommRing A] [Algebra R A] [Module.Finite R A]
  (φ : NumberField.RingOfIntegers K →+* A)
  (ι : Type) [Fintype ι] [DecidableEq ι]
  (P : ι → Ideal (NumberField.RingOfIntegers K))
  (n : ι → ℕ) (s : ι → NumberField.RingOfIntegers K)
  (F : ι → Polynomial ℤ),
  (∀ i, (P i).IsPrime ∧ P i ≠ ⊥ ∧ 0 < n i) →
  Pairwise (fun i j => P i ≠ P j) →
  (∏ i, P i ^ n i) =
    Ideal.span ({(p.val : NumberField.RingOfIntegers K)} :
      Set (NumberField.RingOfIntegers K)) →
  (∀ i, (F i).Monic ∧ Polynomial.aeval (s i) (F i) ∈ P i) →
  (∀ i (z : NumberField.RingOfIntegers K), ∃ G : Polynomial ℤ,
    z - Polynomial.aeval (s i) G ∈ P i ^ n i) →
  (p.val : R) ∈ IsLocalRing.maximalIdeal R →
  Algebra.adjoin R (Set.range φ) = ⊤ →
  ∃ lam : ι → R, ∃ x : NumberField.RingOfIntegers K,
    ∃ E : ι → NumberField.RingOfIntegers K,
    Pairwise (fun i j =>
      IsCoprime
        ((((F i).map (Int.castRingHom (IsLocalRing.ResidueField R))) ^ n i).comp
          (Polynomial.X - Polynomial.C (IsLocalRing.residue R (lam i))))
        ((((F j).map (Int.castRingHom (IsLocalRing.ResidueField R))) ^ n j).comp
          (Polynomial.X - Polynomial.C (IsLocalRing.residue R (lam j))))) ∧
    (∀ i, x - s i ∈ P i ^ n i) ∧
    (∀ i j, E i - (if i = j then 1 else 0) ∈ P j ^ n j) ∧
    (let a : A := φ x + (∑ i, algebraMap R A (lam i) * φ (E i));
     (∀ z : A, ∃ G : Polynomial R, z - Polynomial.aeval a G ∈
       Ideal.map (algebraMap R A) (IsLocalRing.maximalIdeal R)) ∧
     Algebra.adjoin R {a} = ⊤)) := by
  intro K _ _ p _ R _ _ _ A _ _ _ φ ι _ _ P n s F hP hPne hprod hF hgen hpR hadj
  let k := IsLocalRing.ResidueField R
  let fbar : ι → Polynomial k := fun i => (F i).map (Int.castRingHom k)
  have hfbar_monic : ∀ i, (fbar i).Monic := fun i => (hF i).1.map (Int.castRingHom k)
  obtain ⟨c, hc⟩ := ClosureShaResidueCrtMonogenicStageProof.exists_shift_disjoint fbar hfbar_monic
  have hlam_ex : ∀ i : ι, ∃ r : R, IsLocalRing.residue R r = c i :=
    fun i => IsLocalRing.residue_surjective (c i)
  choose lam hlam using hlam_ex
  have hQcop : Pairwise (fun i j =>
      IsCoprime
        (((fbar i) ^ n i).comp (Polynomial.X - Polynomial.C (IsLocalRing.residue R (lam i))))
        (((fbar j) ^ n j).comp (Polynomial.X - Polynomial.C (IsLocalRing.residue R (lam j))))) := by
    intro i j hij
    rw [Polynomial.pow_comp, Polynomial.pow_comp, hlam i, hlam j]
    have h1 := ClosureShaResidueCrtMonogenicStageProof.isCoprime_shift_of_disjoint_roots
      (hfbar_monic i) (hfbar_monic j) (hc hij)
    exact IsCoprime.pow_right (IsCoprime.pow_left h1)
  have hPmax : ∀ i : ι, (P i).IsMaximal :=
    fun i => (hP i).1.isMaximal (hP i).2.1
  have hPcop : Pairwise (fun i j => IsCoprime (P i ^ n i) (P j ^ n j)) := by
    intro i j hij
    have h1 : IsCoprime (P i) (P j) := Ideal.isCoprime_iff_sup_eq.mpr
      ((hPmax i).coprime_of_ne (hPmax j) (hPne hij))
    exact IsCoprime.pow_right (IsCoprime.pow_left h1)
  obtain ⟨x, hx⟩ : ∃ x : NumberField.RingOfIntegers K, ∀ i : ι, x - s i ∈ P i ^ n i :=
    Ideal.exists_forall_sub_mem_ideal (I := fun i => P i ^ n i) hPcop s
  have hE_ex : ∀ i : ι, ∃ e : NumberField.RingOfIntegers K,
      ∀ j : ι, e - (if i = j then 1 else 0) ∈ P j ^ n j := fun i =>
    Ideal.exists_forall_sub_mem_ideal (I := fun j => P j ^ n j) hPcop
      (fun j => if i = j then (1 : NumberField.RingOfIntegers K) else 0)
  choose E hE using hE_ex
  refine ⟨lam, x, E, hQcop, hx, hE, ?_⟩
  intro a
  let I : Ideal A := Ideal.map (algebraMap R A) (IsLocalRing.maximalIdeal R)
  have hphi_p : φ (p.val : NumberField.RingOfIntegers K) ∈ I := by
    have heq : φ (p.val : NumberField.RingOfIntegers K) = algebraMap R A (p.val : R) := by
      simp
    rw [heq]
    exact Ideal.mem_map_of_mem _ hpR
  have hmem_I_of_all : ∀ y : NumberField.RingOfIntegers K,
      (∀ j : ι, y ∈ P j ^ n j) → φ y ∈ I := by
    intro y hy
    have hinf : y ∈ Finset.univ.inf (fun j : ι => P j ^ n j) := by
      rw [Finset.inf_eq_iInf]
      exact Ideal.mem_iInf.mpr fun j => Ideal.mem_iInf.mpr fun _ => hy j
    rw [ClosureShaResidueCrtMonogenicStageProof.inf_finset_eq_prod_of_pairwise_coprime Finset.univ _
      (fun i _ j _ hij => hPcop hij), hprod] at hinf
    rw [Ideal.mem_span_singleton] at hinf
    obtain ⟨q, hq⟩ := hinf
    rw [hq, map_mul]
    exact I.mul_mem_right _ hphi_p
  let π : A →+* A ⧸ I := Ideal.Quotient.mk I
  have hpi_zero : ∀ y : NumberField.RingOfIntegers K,
      (∀ j : ι, y ∈ P j ^ n j) → π (φ y) = 0 := fun y hy =>
    (Ideal.Quotient.eq_zero_iff_mem).mpr (hmem_I_of_all y hy)
  have hpi_sumE : (∑ i : ι, π (φ (E i))) = 1 := by
    rw [← map_sum, ← map_sum, ← sub_eq_zero, ← map_one π, ← map_one φ, ← map_sub, ← map_sub]
    apply hpi_zero
    intro j
    have heq : (∑ i : ι, E i) - 1 = ∑ i : ι, (E i - if i = j then 1 else 0) := by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j]
      simp
    rw [heq]
    exact Ideal.sum_mem _ fun i _ => hE i j
  have hpi_E_mul_ne : ∀ i j : ι, i ≠ j → π (φ (E i)) * π (φ (E j)) = 0 := by
    intro i j hij
    rw [← map_mul, ← map_mul]
    apply hpi_zero
    intro m
    by_cases hmi : i = m
    · subst hmi
      have hj : E j ∈ P i ^ n i := by simpa [hij.symm] using hE j i
      exact Ideal.mul_mem_left _ _ hj
    · have hi : E i ∈ P m ^ n m := by simpa [hmi] using hE i m
      exact Ideal.mul_mem_right _ _ hi
  have hpi_E_idem : ∀ i : ι, π (φ (E i)) * π (φ (E i)) = π (φ (E i)) := by
    intro i
    have h1 : π (φ (E i)) * π (φ (E i)) - π (φ (E i)) = π (φ (E i * (E i - 1))) := by
      simp [mul_sub]
    rw [← sub_eq_zero, h1]
    apply hpi_zero
    intro j
    by_cases hij : i = j
    · subst hij
      have h1' : E i - 1 ∈ P i ^ n i := by simpa using hE i i
      exact Ideal.mul_mem_left _ _ h1'
    · have h1' : E i ∈ P j ^ n j := by simpa [hij] using hE i j
      exact Ideal.mul_mem_right _ _ h1'
  have hpi_aE : ∀ i : ι, π a * π (φ (E i)) =
      (π (φ (s i)) + π (algebraMap R A (lam i))) * π (φ (E i)) := by
    intro i
    have hxE : π (φ x) * π (φ (E i)) = π (φ (s i)) * π (φ (E i)) := by
      rw [← sub_eq_zero, ← sub_mul, ← map_sub, ← map_sub, ← map_mul, ← map_mul]
      apply hpi_zero
      intro j
      by_cases hij : i = j
      · subst hij
        exact Ideal.mul_mem_right _ _ (hx i)
      · have hj : E i ∈ P j ^ n j := by simpa [hij] using hE i j
        exact Ideal.mul_mem_left _ _ hj
    have hsum_lam : (∑ j : ι, π (algebraMap R A (lam j)) * π (φ (E j))) * π (φ (E i)) =
        π (algebraMap R A (lam i)) * π (φ (E i)) := by
      rw [Finset.sum_mul]
      have hterm : ∀ j : ι,
          π (algebraMap R A (lam j)) * π (φ (E j)) * π (φ (E i)) =
            if j = i then π (algebraMap R A (lam i)) * π (φ (E i)) else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji; rw [if_pos rfl, mul_assoc, hpi_E_idem]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hji), mul_assoc, hpi_E_mul_ne j i hji, mul_zero]
      simp_rw [hterm]
      simp
    have ha_eq : π a = π (φ x) + ∑ j : ι, π (algebraMap R A (lam j)) * π (φ (E j)) := by
      simp [a, map_add, map_sum, map_mul]
    rw [ha_eq, add_mul, hxE, hsum_lam, add_mul]
  have hpoly_lift : ∀ P : Polynomial k, ∃ G : Polynomial R,
      G.map (IsLocalRing.residue R) = P := fun P =>
    Polynomial.map_surjective _ IsLocalRing.residue_surjective P
  let kToQ : k →+* A ⧸ I :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal R) (π.comp (algebraMap R A))
      (fun r hr => (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_map_of_mem _ hr))
  have hkToQ_res : ∀ r : R, kToQ (IsLocalRing.residue R r) = π (algebraMap R A r) :=
    fun _ => rfl
  have hQ_eval_lift : ∀ (G : Polynomial R),
      π (Polynomial.aeval a G) = Polynomial.eval₂ kToQ (π a) (G.map (IsLocalRing.residue R)) := by
    intro G
    induction G using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
    | monomial m r =>
      simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.eval₂_monomial,
        map_mul, map_pow, hkToQ_res]
  have h_eval2_mul_E : ∀ (i : ι) (H : Polynomial k),
      Polynomial.eval₂ kToQ (π a) H * π (φ (E i)) =
        Polynomial.eval₂ kToQ (π (φ (s i)) + kToQ (IsLocalRing.residue R (lam i))) H * π (φ (E i)) := by
    intro i H
    induction H using Polynomial.induction_on' with
    | add p q hp hq => simp [Polynomial.eval₂_add, add_mul, hp, hq]
    | monomial m r =>
      simp only [Polynomial.eval₂_monomial]
      have hpow : ∀ m : ℕ, (π a) ^ m * π (φ (E i)) =
          (π (φ (s i)) + kToQ (IsLocalRing.residue R (lam i))) ^ m * π (φ (E i)) := by
        intro m
        induction m with
        | zero => simp
        | succ m' ih =>
          calc (π a) ^ (m' + 1) * π (φ (E i))
              = π a * ((π a) ^ m' * π (φ (E i))) := by rw [pow_succ']; ring
            _ = π a * ((π (φ (s i)) + kToQ (IsLocalRing.residue R (lam i))) ^ m' * π (φ (E i))) := by rw [ih]
            _ = (π (φ (s i)) + kToQ (IsLocalRing.residue R (lam i))) ^ m' * (π a * π (φ (E i))) := by ring
            _ = (π (φ (s i)) + kToQ (IsLocalRing.residue R (lam i))) ^ m' *
                  ((π (φ (s i)) + kToQ (IsLocalRing.residue R (lam i))) * π (φ (E i))) := by
                rw [hpi_aE i, hkToQ_res]
            _ = (π (φ (s i)) + kToQ (IsLocalRing.residue R (lam i))) ^ (m' + 1) * π (φ (E i)) := by
                rw [pow_succ']; ring
      rw [mul_assoc, hpow m, ← mul_assoc]
  have h_eval2_comp : ∀ (P1 P2 : Polynomial k) (u : A ⧸ I),
      Polynomial.eval₂ kToQ u (P1.comp P2) = Polynomial.eval₂ kToQ (Polynomial.eval₂ kToQ u P2) P1 := by
    intro P1 P2 u
    simpa using Polynomial.eval₂_comp (f := kToQ) (p := P1) (q := P2) (x := u)
  have h_eval2_int : ∀ (G : Polynomial ℤ) (y : NumberField.RingOfIntegers K),
      Polynomial.eval₂ kToQ (π (φ y)) (G.map (Int.castRingHom k)) =
        π (φ (Polynomial.aeval y G)) := by
    intro G y
    rw [Polynomial.eval₂_map, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.hom_eval₂]
    congr 1
    apply RingHom.ext
    intro z
    simp
  let Q : ι → Polynomial k := fun i =>
    ((fbar i) ^ n i).comp (Polynomial.X - Polynomial.C (IsLocalRing.residue R (lam i)))
  have hQ_kills_E : ∀ i : ι, Polynomial.eval₂ kToQ (π a) (Q i) * π (φ (E i)) = 0 := by
    intro i
    rw [h_eval2_mul_E i (Q i)]
    have hcomp : Polynomial.eval₂ kToQ (π (φ (s i)) + kToQ (IsLocalRing.residue R (lam i))) (Q i) =
        (π (φ (Polynomial.aeval (s i) (F i)))) ^ n i := by
      simp only [Q, h_eval2_comp, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
      have hsub : π (φ (s i)) + kToQ (IsLocalRing.residue R (lam i)) -
          kToQ (IsLocalRing.residue R (lam i)) = π (φ (s i)) := add_sub_cancel_right _ _
      rw [hsub, Polynomial.eval₂_pow]
      congr 1
      exact h_eval2_int (F i) (s i)
    rw [hcomp, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
    apply hpi_zero
    intro j
    by_cases hij : i = j
    · subst hij
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (hF i).2 (n i))
    · have hj : E i ∈ P j ^ n j := by simpa [hij] using hE i j
      exact Ideal.mul_mem_left _ _ hj
  have hE_is_poly : ∀ i : ι, ∃ H : Polynomial k, Polynomial.eval₂ kToQ (π a) H = π (φ (E i)) := by
    intro i
    obtain ⟨H, hH1, hH0⟩ := ClosureShaResidueCrtMonogenicStageProof.exists_crt_poly Q hQcop i
    refine ⟨H, ?_⟩
    have hmul : Polynomial.eval₂ kToQ (π a) H * (∑ j : ι, π (φ (E j))) = π (φ (E i)) := by
      rw [Finset.mul_sum]
      have hterm : ∀ j : ι, Polynomial.eval₂ kToQ (π a) H * π (φ (E j)) =
          if j = i then π (φ (E i)) else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji
          obtain ⟨q, hq⟩ := hH1
          have hHeq : H = Q j * q + 1 := by linear_combination hq
          rw [if_pos rfl, hHeq, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one,
            right_distrib, one_mul, mul_comm (Polynomial.eval₂ kToQ (π a) (Q j)), mul_assoc,
            hQ_kills_E j, mul_zero, zero_add]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hji)]
          obtain ⟨q, hq⟩ := hH0 j hji
          rw [hq, Polynomial.eval₂_mul, mul_comm (Polynomial.eval₂ kToQ (π a) (Q j)), mul_assoc,
            hQ_kills_E j, mul_zero]
      simp_rw [hterm]
      simp
    rwa [hpi_sumE, mul_one] at hmul
  have hphi_is_poly : ∀ y : NumberField.RingOfIntegers K,
      ∃ H : Polynomial k, Polynomial.eval₂ kToQ (π a) H = π (φ y) := by
    intro y
    have hterm : ∀ i : ι, ∃ H : Polynomial k,
        Polynomial.eval₂ kToQ (π a) H = π (φ y) * π (φ (E i)) := by
      intro i
      obtain ⟨G, hG⟩ := hgen i y
      obtain ⟨Hi, hHi⟩ := hE_is_poly i
      let Gi : Polynomial k :=
        (G.map (Int.castRingHom k)).comp (Polynomial.X - Polynomial.C (IsLocalRing.residue R (lam i)))
      refine ⟨Gi * Hi, ?_⟩
      rw [Polynomial.eval₂_mul, hHi, h_eval2_mul_E i Gi]
      have hGeq : Polynomial.eval₂ kToQ (π (φ (s i)) + kToQ (IsLocalRing.residue R (lam i))) Gi =
          π (φ (Polynomial.aeval (s i) G)) := by
        simp only [Gi, h_eval2_comp, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
        have hsub : π (φ (s i)) + kToQ (IsLocalRing.residue R (lam i)) -
            kToQ (IsLocalRing.residue R (lam i)) = π (φ (s i)) := add_sub_cancel_right _ _
        rw [hsub]
        exact h_eval2_int G (s i)
      rw [hGeq]
      symm
      rw [← sub_eq_zero, ← sub_mul, ← map_sub, ← map_sub, ← map_mul, ← map_mul]
      apply hpi_zero
      intro j
      by_cases hij : i = j
      · subst hij
        exact Ideal.mul_mem_right _ _ hG
      · have hj : E i ∈ P j ^ n j := by simpa [hij] using hE i j
        exact Ideal.mul_mem_left _ _ hj
    choose H hH using hterm
    refine ⟨∑ i : ι, H i, ?_⟩
    have hsum : Polynomial.eval₂ kToQ (π a) (∑ i : ι, H i) = ∑ i : ι, Polynomial.eval₂ kToQ (π a) (H i) :=
      map_sum (Polynomial.eval₂RingHom kToQ (π a)) H Finset.univ
    rw [hsum]
    simp_rw [hH]
    rw [← Finset.mul_sum, hpi_sumE, mul_one]
  have hmod_poly : ∀ z : A, ∃ G : Polynomial R, z - Polynomial.aeval a G ∈ I := by
    intro z
    have hz : z ∈ Algebra.adjoin R (Set.range φ) := by rw [hadj]; trivial
    refine Algebra.adjoin_induction (p := fun w _ => ∃ G : Polynomial R, w - Polynomial.aeval a G ∈ I)
      ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨y, rfl⟩
      obtain ⟨H, hH⟩ := hphi_is_poly y
      obtain ⟨G, hG⟩ := hpoly_lift H
      refine ⟨G, ?_⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change π (φ y - Polynomial.aeval a G) = 0
      rw [map_sub, hQ_eval_lift G, hG, hH, sub_self]
    · exact fun r => ⟨Polynomial.C r, by simp⟩
    · intro x y _ _ ⟨Gx, hx⟩ ⟨Gy, hy⟩
      refine ⟨Gx + Gy, ?_⟩
      rw [map_add]
      have hdecomp : x + y - (Polynomial.aeval a Gx + Polynomial.aeval a Gy) =
          (x - Polynomial.aeval a Gx) + (y - Polynomial.aeval a Gy) := by ring
      rw [hdecomp]
      exact I.add_mem hx hy
    · intro x y _ _ ⟨Gx, hx⟩ ⟨Gy, hy⟩
      refine ⟨Gx * Gy, ?_⟩
      rw [map_mul]
      have hdecomp : x * y - Polynomial.aeval a Gx * Polynomial.aeval a Gy =
          (x - Polynomial.aeval a Gx) * y + Polynomial.aeval a Gx * (y - Polynomial.aeval a Gy) := by ring
      rw [hdecomp]
      exact I.add_mem (I.mul_mem_right y hx) (I.mul_mem_left _ hy)
  refine ⟨hmod_poly, ?_⟩
  let N : Submodule R A := (Algebra.adjoin R {a}).toSubmodule
  have hsup : (⊤ : Submodule R A) ≤ N ⊔ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R A)) := by
    intro z _
    obtain ⟨G, hG⟩ := hmod_poly z
    have ha_mem : Polynomial.aeval a G ∈ N :=
      ClosureShaResidueCrtMonogenicStageProof.aeval_mem_adjoin_singleton a G
    have hsmul := ClosureShaResidueCrtMonogenicStageProof.ideal_map_le_smul_top (A := A) (IsLocalRing.maximalIdeal R)
    have hz_eq : z = Polynomial.aeval a G + (z - Polynomial.aeval a G) := by ring
    rw [hz_eq]
    exact Submodule.add_mem_sup ha_mem (hsmul hG)
  have hNtop : N = ⊤ := by
    have hjac : IsLocalRing.maximalIdeal R ≤ Ideal.jacobson (⊥ : Ideal R) := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    have hle : (⊤ : Submodule R A) ≤ N :=
      Submodule.le_of_le_smul_of_le_jacobson_bot (Module.Finite.fg_top (R := R) (M := A)) hjac hsup
    exact top_le_iff.mp hle
  ext z
  simp only [Algebra.mem_top, iff_true]
  change z ∈ N
  rw [hNtop]
  trivial
