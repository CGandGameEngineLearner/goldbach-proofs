import Conjectures.Goldbach.GouFunctionFieldGoldbach.PolynomialGoldbachR7Part01

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.PolynomialGoldbachR7Part02
section
section
namespace PolynomialGoldbach
open Polynomial Filter
open scoped BigOperators
noncomputable section
noncomputable local instance (pg : Prop) : Decidable pg := Classical.propDecidable pg
noncomputable local instance (Tg : Type*) : DecidableEq Tg := Classical.decEq Tg


variable {F : Type} [Field F] [Fintype F]






set_option maxRecDepth 4096 in
def coprimeMuPhiSum (D : Polynomial F) (j : ℕ) : ℝ :=
  ∑ C ∈ (monics F j).filter (fun C => IsCoprime C D), polyMu C / polyPhi C



set_option maxRecDepth 4096 in
def coprimeMuPhiPartial (D : Polynomial F) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), coprimeMuPhiSum D j




set_option maxRecDepth 4096 in
theorem neg_weighted_coprimeMuPhiSum_eq (D : Polynomial F) (K : ℕ) :
    - (∑ j ∈ Finset.Icc 1 K, (j : ℝ) * coprimeMuPhiSum D j) =
      (∑ r ∈ Finset.range K, coprimeMuPhiPartial D r) - (K : ℝ) * coprimeMuPhiPartial D K := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, neg_add, ih, Finset.sum_range_succ]
    have hstep : coprimeMuPhiPartial D (k + 1) =
        coprimeMuPhiPartial D k + coprimeMuPhiSum D (k + 1) := by
      unfold coprimeMuPhiPartial
      rw [Finset.sum_range_succ]
    rw [hstep]
    push_cast
    ring



set_option maxRecDepth 4096 in
def singularCoeff (D f : Polynomial F) : ℝ :=
  if f.Monic then
    (1 / (Fintype.card F : ℝ) ^ f.natDegree) *
      ∑ C ∈ (monicDivisors f).filter (fun C => IsCoprime C D),
        polyMu C * (Fintype.card F : ℝ) ^ C.natDegree / polyPhi C
  else 0


set_option maxRecDepth 4096 in
theorem singularCoeff_one (D : Polynomial F) : singularCoeff D 1 = 1 := by
  unfold singularCoeff
  simp only [monic_one, ↓reduceIte, natDegree_one, pow_zero, div_one, one_mul, monicDivisors_one]
  have h1 : (Finset.filter (fun C => IsCoprime C D) {1}) = {1} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl; exact isCoprime_one_left
  rw [h1, Finset.sum_singleton, polyMu_one, polyPhi_one]
  norm_num


set_option maxRecDepth 4096 in
theorem singularCoeff_mul_of_isCoprime (D : Polynomial F) {a b : Polynomial F}
    (ha : a.Monic) (hb : b.Monic) (hc : IsCoprime a b) :
    singularCoeff D (a * b) = singularCoeff D a * singularCoeff D b := by
  unfold singularCoeff
  have hmon : (a * b).Monic := ha.mul hb
  simp only [hmon, ha, hb, ↓reduceIte, natDegree_mul ha.ne_zero hb.ne_zero, pow_add]
  have hsum : ∑ C ∈ (monicDivisors (a * b)).filter (fun C => IsCoprime C D),
        polyMu C * (Fintype.card F : ℝ) ^ C.natDegree / polyPhi C =
      (∑ C1 ∈ (monicDivisors a).filter (fun C => IsCoprime C D),
        polyMu C1 * (Fintype.card F : ℝ) ^ C1.natDegree / polyPhi C1) *
      (∑ C2 ∈ (monicDivisors b).filter (fun C => IsCoprime C D),
        polyMu C2 * (Fintype.card F : ℝ) ^ C2.natDegree / polyPhi C2) := by
    rw [Finset.sum_filter, sum_monicDivisors_mul_of_coprime ha hb hc]
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro C1 hC1
    apply Finset.sum_congr rfl
    intro C2 hC2
    have h1 := (mem_monicDivisors ha.ne_zero).mp hC1
    have h2 := (mem_monicDivisors hb.ne_zero).mp hC2
    have hcop12 : IsCoprime C1 C2 := by
      obtain ⟨u, v, huv⟩ := hc
      obtain ⟨k1, rfl⟩ := h1.2
      obtain ⟨k2, rfl⟩ := h2.2
      exact ⟨u * k1, v * k2, by linear_combination huv⟩
    have hcopD : IsCoprime (C1 * C2) D ↔ IsCoprime C1 D ∧ IsCoprime C2 D :=
      IsCoprime.mul_left_iff
    by_cases hc1 : IsCoprime C1 D
    · by_cases hc2 : IsCoprime C2 D
      · have hc12 : IsCoprime (C1 * C2) D := hcopD.mpr ⟨hc1, hc2⟩
        simp only [hc1, hc2, hc12, ↓reduceIte, polyMu_mul_of_isCoprime h1.1 h2.1 hcop12,
          polyPhi_mul_of_isCoprime h1.1 h2.1 hcop12, natDegree_mul h1.1.ne_zero h2.1.ne_zero, pow_add]
        ring
      · have hc12 : ¬IsCoprime (C1 * C2) D := fun h => hc2 (hcopD.mp h).2
        simp [hc2, hc12]
    · have hc12 : ¬IsCoprime (C1 * C2) D := fun h => hc1 (hcopD.mp h).1
      simp [hc1, hc12]
  rw [hsum]
  ring



set_option maxRecDepth 4096 in
theorem sum_monics_singularCoeff (D : Polynomial F) (r : ℕ) :
    ∑ f ∈ monics F r, singularCoeff D f = coprimeMuPhiPartial D r := by
  let q := (Fintype.card F : ℝ)
  have hq0 : q ≠ 0 := by dsimp [q]; positivity

  let allC := (Finset.range (r + 1)).biUnion (fun j => (monics F j).filter (fun C => IsCoprime C D))
  have hlhs : ∑ f ∈ monics F r, singularCoeff D f =
      ∑ f ∈ monics F r, ∑ C ∈ allC,
        if C ∣ f then (polyMu C * q ^ C.natDegree / polyPhi C) / q ^ r else 0 := by
    apply Finset.sum_congr rfl
    intro f hf
    obtain ⟨hfm, hfd⟩ := (mem_monics f r).mp hf
    unfold singularCoeff
    simp only [hfm, ↓reduceIte, hfd]
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hsub : (monicDivisors f).filter (fun C => IsCoprime C D) = allC.filter (· ∣ f) := by
      ext C
      simp only [Finset.mem_filter, mem_monicDivisors hfm.ne_zero, allC, Finset.mem_biUnion,
        Finset.mem_range, mem_monics]
      constructor
      · rintro ⟨⟨hCm, hCd⟩, hCcop⟩
        refine ⟨⟨C.natDegree, ?_, ⟨hCm, rfl⟩, hCcop⟩, hCd⟩
        have := natDegree_le_of_dvd hCd hfm.ne_zero
        omega
      · rintro ⟨⟨_, _, ⟨hCm, _⟩, hCcop⟩, hCd⟩
        exact ⟨⟨hCm, hCd⟩, hCcop⟩
    rw [hsub]
    apply Finset.sum_congr rfl
    intro C _
    dsimp [q]; ring
  rw [hlhs, Finset.sum_comm]
  have hinner : ∀ C ∈ allC,
      (∑ f ∈ monics F r, if C ∣ f then (polyMu C * q ^ C.natDegree / polyPhi C) / q ^ r else 0) =
        polyMu C / polyPhi C := by
    intro C hC
    obtain ⟨j, hj, hCj⟩ := Finset.mem_biUnion.mp hC
    obtain ⟨hCm, hCcop⟩ := Finset.mem_filter.mp hCj
    obtain ⟨hCmon, hCdeg⟩ := (mem_monics C j).mp hCm
    have hle : C.natDegree ≤ r := by
      have := Finset.mem_range.mp hj; omega
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((monics F r).filter (fun f => C ∣ f)).card = Fintype.card F ^ (r - C.natDegree) := by
      have h0 := card_monic_residue C 0 r hCmon hle
      simpa only [sub_zero] using h0
    rw [hcard]
    have hpow : (Fintype.card F ^ (r - C.natDegree) : ℝ) * q ^ C.natDegree = q ^ r := by
      dsimp [q]
      rw [← pow_add, Nat.sub_add_cancel hle]
    push_cast
    calc q ^ (r - C.natDegree) * (polyMu C * q ^ C.natDegree / polyPhi C / q ^ r)
        = (polyMu C / polyPhi C) * ((q ^ (r - C.natDegree) * q ^ C.natDegree) / q ^ r) := by ring
      _ = (polyMu C / polyPhi C) * (q ^ r / q ^ r) := by rw [← pow_add, Nat.sub_add_cancel hle]
      _ = polyMu C / polyPhi C := by rw [div_self (pow_ne_zero r hq0), mul_one]
  rw [Finset.sum_congr rfl hinner]
  unfold coprimeMuPhiPartial coprimeMuPhiSum allC
  rw [Finset.sum_biUnion]
  intro i _ j _ hij
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro C hCi hCj
  have hi := ((mem_monics C i).mp (Finset.mem_filter.mp hCi).1).2
  have hj := ((mem_monics C j).mp (Finset.mem_filter.mp hCj).1).2
  exact hij (hi.symm.trans hj)



set_option maxRecDepth 4096 in
theorem singularCoeff_prime_pow (D : Polynomial F) {p : Polynomial F}
    (hp : p.Monic) (hpi : Irreducible p) (hq : 2 ≤ Fintype.card F) {e : ℕ} (he : 1 ≤ e) :
    singularCoeff D (p ^ e) =
      if p ∣ D then 1 / ((Fintype.card F : ℝ) ^ p.natDegree) ^ e
      else - (1 / (((Fintype.card F : ℝ) ^ p.natDegree) ^ e * ((Fintype.card F : ℝ) ^ p.natDegree - 1))) := by
  let Q : ℝ := (Fintype.card F : ℝ) ^ p.natDegree
  have hqR : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
  have hpdeg : 1 ≤ p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hpi)
  have hQ2 : 2 ≤ Q := by
    dsimp [Q]
    calc (2 : ℝ) ≤ (Fintype.card F : ℝ) ^ 1 := by simpa
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hpdeg
  have hQ0 : Q ≠ 0 := by linarith
  have hQ1 : Q - 1 ≠ 0 := by linarith
  have hpe_mon : (p ^ e).Monic := hp.pow e
  have hpe_deg : (p ^ e).natDegree = e * p.natDegree := natDegree_pow p e
  unfold singularCoeff
  simp only [hpe_mon, ↓reduceIte, hpe_deg, monicDivisors_prime_pow hp hpi e]
  have hpowQ : (Fintype.card F : ℝ) ^ (e * p.natDegree) = Q ^ e := by
    dsimp [Q]; rw [mul_comm, pow_mul]
  rw [hpowQ]
  have hpd_p : primeDivisors p = {p} := by
    ext r
    rw [mem_primeDivisors hp.ne_zero, Finset.mem_singleton]
    constructor
    · rintro ⟨hrm, hri, hrd⟩
      exact eq_of_monic_of_associated hrm hp (hri.associated_of_dvd hpi hrd)
    · rintro rfl
      exact ⟨hp, hpi, dvd_rfl⟩
  have hmu_p : polyMu p = -1 := by
    simp [polyMu, hp, hpi.squarefree, hpd_p]
  have hphi_p : polyPhi p = Q - 1 := by
    rw [polyPhi_sqfree_eq_prod hp hpi.squarefree, hpd_p, Finset.prod_singleton]
  have hmu_ge2 : ∀ j : ℕ, 2 ≤ j → polyMu (p ^ j) = 0 := by
    intro j hj
    apply polyMu_eq_zero_of_not_squarefree
    intro hsq
    have hd : p * p ∣ p ^ j := by
      rw [← sq]; exact pow_dvd_pow p hj
    exact hpi.not_isUnit (hsq p hd)

  rw [Finset.sum_filter, Finset.sum_image]
  ·                                           
    have hsplit : ∑ j ∈ Finset.range (e + 1),
        (if IsCoprime (p ^ j) D then polyMu (p ^ j) * (Fintype.card F : ℝ) ^ (p ^ j).natDegree / polyPhi (p ^ j) else 0) =
        (if IsCoprime (1 : Polynomial F) D then polyMu (1 : Polynomial F) * (Fintype.card F : ℝ) ^ (1 : Polynomial F).natDegree / polyPhi (1 : Polynomial F) else 0) +
        (if IsCoprime p D then polyMu p * (Fintype.card F : ℝ) ^ p.natDegree / polyPhi p else 0) := by
      obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest : ∑ x ∈ Finset.range m,
          (if IsCoprime (p ^ (x + 1 + 1)) D then
            polyMu (p ^ (x + 1 + 1)) * (Fintype.card F : ℝ) ^ (p ^ (x + 1 + 1)).natDegree / polyPhi (p ^ (x + 1 + 1))
          else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        rw [hmu_ge2 (x + 1 + 1) (by omega)]
        simp
      rw [hrest, zero_add, pow_zero, pow_one, add_comm]
    rw [hsplit, ite_eq_left isCoprime_one_left, polyMu_one, polyPhi_one, natDegree_one, pow_zero,
      mul_one, div_one, hmu_p, hphi_p]
    by_cases hpd : p ∣ D
    · have hncop : ¬IsCoprime p D := fun hc => hpi.not_isUnit (hc.isUnit_of_dvd' dvd_rfl hpd)
      rw [ite_eq_right hncop, ite_eq_left hpd]
      ring
    · have hcop : IsCoprime p D := hpi.coprime_iff_not_dvd.mpr hpd
      rw [ite_eq_left hcop, ite_eq_right hpd]
      change 1 / Q ^ e * (1 + -1 * Q / (Q - 1)) = -(1 / (Q ^ e * (Q - 1)))
      field_simp
      ring
  · intro i _ j _ heq
    have := congrArg natDegree heq
    rw [natDegree_pow, natDegree_pow] at this
    exact Nat.eq_of_mul_eq_mul_right hpdeg this



set_option maxRecDepth 4096 in
theorem hasSum_singularCoeff_prime_pow (D : Polynomial F) {p : Polynomial F}
    (hp : p.Monic) (hpi : Irreducible p) (hq : 3 ≤ Fintype.card F) :
    HasSum (fun e : ℕ => singularCoeff D (p ^ e)) (localFactor D p) := by
  let Q : ℝ := (Fintype.card F : ℝ) ^ p.natDegree
  have hq2 : 2 ≤ Fintype.card F := by omega
  have hqR : (3 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
  have hpdeg : 1 ≤ p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hpi)
  have hQ3 : 3 ≤ Q := by
    dsimp [Q]
    calc (3 : ℝ) ≤ (Fintype.card F : ℝ) ^ 1 := by simpa
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hpdeg
  have hQ0 : 0 < Q := by linarith
  have hQi0 : 0 ≤ Q⁻¹ := inv_nonneg.mpr hQ0.le
  have hQi1 : Q⁻¹ < 1 := (inv_lt_one₀ hQ0).mpr (by linarith)
  have hgeom : HasSum (fun e : ℕ => (Q⁻¹) ^ e) (1 - Q⁻¹)⁻¹ :=
    hasSum_geometric_of_lt_one hQi0 hQi1
  by_cases hpd : p ∣ D
  · have hfn : (fun e : ℕ => singularCoeff D (p ^ e)) = (fun e : ℕ => (Q⁻¹) ^ e) := by
      funext e
      cases e with
      | zero => simp [singularCoeff_one]
      | succ k =>
        rw [singularCoeff_prime_pow D hp hpi hq2 (Nat.succ_pos k), ite_eq_left hpd,
          inv_pow, one_div]
    have hval : localFactor D p = (1 - Q⁻¹)⁻¹ := by
      simp [localFactor, hp, hpi, hpd, Q, one_div]
    rw [hfn, hval]
    exact hgeom
  ·                                                                           
    have hshift : HasSum (fun k : ℕ => singularCoeff D (p ^ (k + 1))) (-(1 / (Q - 1) ^ 2)) := by
      have hfn : (fun k : ℕ => singularCoeff D (p ^ (k + 1))) =
          (fun k : ℕ => (-(Q⁻¹ / (Q - 1))) * (Q⁻¹) ^ k) := by
        funext k
        rw [singularCoeff_prime_pow D hp hpi hq2 (Nat.succ_pos k), ite_eq_right hpd]
        change -(1 / (Q ^ (k + 1) * (Q - 1))) = -(Q⁻¹ / (Q - 1)) * (Q⁻¹) ^ k
        rw [pow_succ', inv_pow]
        have hQne : Q ≠ 0 := hQ0.ne'
        have hQ1ne : Q - 1 ≠ 0 := by linarith
        field_simp
      rw [hfn]
      have hmul := hgeom.mul_left (-(Q⁻¹ / (Q - 1)))
      have htarget : -(Q⁻¹ / (Q - 1)) * (1 - Q⁻¹)⁻¹ = -(1 / (Q - 1) ^ 2) := by
        have hQne : Q ≠ 0 := hQ0.ne'
        have hQ1ne : Q - 1 ≠ 0 := by linarith
        field_simp
      rwa [htarget] at hmul
    have hval : localFactor D p = 1 + -(1 / (Q - 1) ^ 2) := by
      simp [localFactor, hp, hpi, hpd, Q, sub_eq_add_neg]
    rw [hval]
    rw [← hasSum_nat_add_iff' 1]
    simpa [singularCoeff_one, Finset.sum_range_one] using hshift






set_option maxRecDepth 4096 in
def boxProd (S : Finset (Polynomial F)) (N : ℕ) (e : S → Fin (N + 1)) : Polynomial F :=
  ∏ p : S, (p : Polynomial F) ^ (e p : ℕ)


omit [Fintype F] in
set_option maxRecDepth 4096 in
theorem boxProd_monic {S : Finset (Polynomial F)} (hS : ∀ p ∈ S, p.Monic ∧ Irreducible p)
    (N : ℕ) (e : S → Fin (N + 1)) : (boxProd S N e).Monic := by
  unfold boxProd
  exact monic_prod_of_monic _ _ (fun p _ => (hS p p.2).1.pow _)


omit [Fintype F] in
set_option maxRecDepth 4096 in
private theorem prime_dvd_finset_prod {ι : Type*} {t : Finset ι} {p : Polynomial F}
    {f : ι → Polynomial F} (hp : Prime p) (hd : p ∣ ∏ i ∈ t, f i) :
    ∃ i ∈ t, p ∣ f i := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hd
    exact (hp.not_isUnit (isUnit_of_dvd_one hd)).elim
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha] at hd
    rcases hp.dvd_or_dvd hd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · obtain ⟨i, hi, hpi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩


omit [Fintype F] in
set_option maxRecDepth 4096 in
theorem boxProd_injective {S : Finset (Polynomial F)} (hS : ∀ p ∈ S, p.Monic ∧ Irreducible p)
    (N : ℕ) : Function.Injective (boxProd S N) := by
  intro e1 e2 heq
  funext p
  apply Fin.ext
  by_contra hne

  have haux : ∀ (a b : S → Fin (N + 1)), boxProd S N a = boxProd S N b → ¬ ((a p : ℕ) < (b p : ℕ)) := by
    intro a b hab hlt
    have hpm := (hS p p.2).1
    have hpi := (hS p p.2).2
    have hsplit_a : boxProd S N a = (p : Polynomial F) ^ (a p : ℕ) *
        ∏ r ∈ Finset.univ.erase p, (r : Polynomial F) ^ (a r : ℕ) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)).symm
    have hsplit_b : boxProd S N b = (p : Polynomial F) ^ (b p : ℕ) *
        ∏ r ∈ Finset.univ.erase p, (r : Polynomial F) ^ (b r : ℕ) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)).symm
    rw [hsplit_a, hsplit_b] at hab
    have hdiff : (b p : ℕ) = (a p : ℕ) + ((b p : ℕ) - (a p : ℕ)) := (Nat.add_sub_of_le hlt.le).symm
    rw [hdiff, pow_add, mul_assoc] at hab
    have hcancel := mul_left_cancel₀ (pow_ne_zero _ hpm.ne_zero) hab
    have hpd : (p : Polynomial F) ∣ ∏ r ∈ Finset.univ.erase p, (r : Polynomial F) ^ (a r : ℕ) := by
      rw [hcancel]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.sub_pos_of_lt hlt).ne') _
    have hnot : ¬ (p : Polynomial F) ∣ ∏ r ∈ Finset.univ.erase p, (r : Polynomial F) ^ (a r : ℕ) := by
      intro hd
      obtain ⟨r, hr, hpr⟩ := prime_dvd_finset_prod hpi.prime hd
      have hpr1 : (p : Polynomial F) ∣ (r : Polynomial F) := hpi.prime.dvd_of_dvd_pow hpr
      have hreq : (p : Polynomial F) = (r : Polynomial F) :=
        eq_of_monic_of_associated hpm (hS r r.2).1 (hpi.associated_of_dvd (hS r r.2).2 hpr1)
      exact (Finset.ne_of_mem_erase hr) (Subtype.ext hreq.symm)
    exact hnot hpd
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact haux e1 e2 heq hlt
  · exact haux e2 e1 heq.symm hgt


omit [Fintype F] in

set_option maxRecDepth 4096 in
theorem sum_boxProd_eq_prod_sum {S : Finset (Polynomial F)}
    (hS : ∀ p ∈ S, p.Monic ∧ Irreducible p) (N : ℕ)
    (g : Polynomial F → ℝ) (hg1 : g 1 = 1)
    (hgmul : ∀ {a b : Polynomial F}, a.Monic → b.Monic → IsCoprime a b → g (a * b) = g a * g b) :
    ∑ e : S → Fin (N + 1), g (boxProd S N e) =
      ∏ p ∈ S, ∑ k ∈ Finset.range (N + 1), g (p ^ k) := by
  have hgprod : ∀ (e : S → Fin (N + 1)),
      g (boxProd S N e) = ∏ p : S, g ((p : Polynomial F) ^ (e p : ℕ)) := by
    intro e
    unfold boxProd

    have hsub : ∀ (t : Finset S),
        g (∏ p ∈ t, (p : Polynomial F) ^ (e p : ℕ)) = ∏ p ∈ t, g ((p : Polynomial F) ^ (e p : ℕ)) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp [hg1]
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih]
        have ham : ((a : Polynomial F) ^ (e a : ℕ)).Monic := (hS a a.2).1.pow _
        have htm : (∏ p ∈ t, (p : Polynomial F) ^ (e p : ℕ)).Monic :=
          monic_prod_of_monic t _ (fun p _ => (hS p p.2).1.pow _)
        have hcop : IsCoprime ((a : Polynomial F) ^ (e a : ℕ)) (∏ p ∈ t, (p : Polynomial F) ^ (e p : ℕ)) := by
          apply IsCoprime.pow_left
          apply (hS a a.2).2.coprime_iff_not_dvd.mpr
          intro hd
          obtain ⟨r, hr, har⟩ := prime_dvd_finset_prod (hS a a.2).2.prime hd
          have har1 : (a : Polynomial F) ∣ (r : Polynomial F) := (hS a a.2).2.prime.dvd_of_dvd_pow har
          have haeq : (a : Polynomial F) = (r : Polynomial F) :=
            eq_of_monic_of_associated (hS a a.2).1 (hS r r.2).1
              ((hS a a.2).2.associated_of_dvd (hS r r.2).2 har1)
          exact ha (Subtype.ext haeq ▸ hr)
        exact hgmul ham htm hcop
    exact hsub Finset.univ
  simp_rw [hgprod]
  rw [← Fintype.prod_sum (fun (p : S) (k : Fin (N + 1)) => g ((p : Polynomial F) ^ (k : ℕ)))]
  rw [Finset.prod_coe_sort S (fun p => ∑ k : Fin (N + 1), g (p ^ (k : ℕ)))]
  apply Finset.prod_congr rfl
  intro p _
  rw [Fin.sum_univ_eq_sum_range (fun k => g (p ^ k))]




set_option maxRecDepth 4096 in
theorem mem_image_boxProd_of_primeDivisors_subset {S : Finset (Polynomial F)}
    (_hS : ∀ p ∈ S, p.Monic ∧ Irreducible p) (N : ℕ) {f : Polynomial F}
    (hf : f.Monic) (hsub : primeDivisors f ⊆ S) (hdeg : f.natDegree ≤ N) :
    f ∈ Finset.univ.image (boxProd S N) := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases h0 : f.natDegree = 0
    · have hf1 : f = 1 := eq_one_of_monic_natDegree_zero hf h0
      subst hf1
      refine Finset.mem_image.mpr ⟨fun _ => ⟨0, Nat.succ_pos N⟩, Finset.mem_univ _, ?_⟩
      simp [boxProd]
    · have hnotu : ¬IsUnit f := fun hu => h0 (natDegree_eq_zero_of_isUnit hu)
      obtain ⟨p0, hp0i, hp0d⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hf.ne_zero
      let p := normalize p0
      have hpm : p.Monic := monic_normalize hp0i.ne_zero
      have hpi : Irreducible p := (associated_normalize p0).irreducible hp0i
      have hpd : p ∣ f := (associated_normalize p0).dvd_iff_dvd_left.mp hp0d
      have hpS : p ∈ S := hsub ((mem_primeDivisors hf.ne_zero).mpr ⟨hpm, hpi, hpd⟩)

      have hsplit : ∃ (k : ℕ) (h : Polynomial F), 0 < k ∧ h.Monic ∧ ¬ p ∣ h ∧ f = p ^ k * h := by

        let ks := (Finset.range (f.natDegree + 1)).filter (fun k => p ^ k ∣ f)
        have hks_ne : ks.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hpd⟩⟩
        let k := ks.max' hks_ne
        have hkmem := Finset.mem_filter.mp (Finset.max'_mem ks hks_ne)
        have hkpos : 0 < k := by
          have h1 : 1 ∈ ks := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hpd⟩
          have := Finset.le_max' ks 1 h1; omega
        obtain ⟨h, hh⟩ := hkmem.2
        have hhm : h.Monic := (hpm.pow k).of_mul_monic_left (hh ▸ hf)
        have hnd : ¬ p ∣ h := by
          intro hph
          obtain ⟨r, hr⟩ := hph
          have hdvd1 : p ^ (k + 1) ∣ f := ⟨r, by rw [hh, hr, pow_succ]; ring⟩
          have hdeg1 := natDegree_le_of_dvd hdvd1 hf.ne_zero
          rw [natDegree_pow] at hdeg1
          have hpd1 : 1 ≤ p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hpi)
          have hkle : k + 1 ≤ f.natDegree := by nlinarith
          have hmem1 : k + 1 ∈ ks := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdvd1⟩
          have := Finset.le_max' ks (k + 1) hmem1; omega
        exact ⟨k, h, hkpos, hhm, hnd, hh⟩
      obtain ⟨k, h, hk, hhm, hnd, hfeq⟩ := hsplit
      have hppos : 0 < p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hpi)
      have hdeg_split : f.natDegree = k * p.natDegree + h.natDegree := by
        rw [hfeq, natDegree_mul (pow_ne_zero k hpm.ne_zero) hhm.ne_zero, natDegree_pow]
      have hkp : 0 < k * p.natDegree := Nat.mul_pos hk hppos
      have hlt : h.natDegree < n := by omega
      have hsub_h : primeDivisors h ⊆ S := by
        intro r hr
        have hr' := (mem_primeDivisors hhm.ne_zero).mp hr
        exact hsub ((mem_primeDivisors hf.ne_zero).mpr ⟨hr'.1, hr'.2.1, hr'.2.2.trans ⟨p ^ k, by rw [mul_comm, hfeq]⟩⟩)
      obtain ⟨e, _, he⟩ := Finset.mem_image.mp (ih h.natDegree hlt hhm hsub_h (by omega) rfl)
      have hep0 : (e ⟨p, hpS⟩ : ℕ) = 0 := by
        by_contra hne0
        have hd : p ∣ boxProd S N e := by
          unfold boxProd
          exact (dvd_pow_self p hne0).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨p, hpS⟩ : S)))
        exact hnd (he ▸ hd)
      have hklt : k < N + 1 := by nlinarith
      let e' : S → Fin (N + 1) := fun r => if r = ⟨p, hpS⟩ then ⟨k, hklt⟩ else e r
      refine Finset.mem_image.mpr ⟨e', Finset.mem_univ _, ?_⟩
      unfold boxProd
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨p, hpS⟩ : S))]
      have hhead : (e' ⟨p, hpS⟩ : ℕ) = k := by simp [e']
      have htail : ∏ r ∈ (Finset.univ : Finset S).erase ⟨p, hpS⟩, (r : Polynomial F) ^ (e' r : ℕ) = h := by
        have hcongr : ∏ r ∈ (Finset.univ : Finset S).erase ⟨p, hpS⟩, (r : Polynomial F) ^ (e' r : ℕ) =
            ∏ r ∈ (Finset.univ : Finset S).erase ⟨p, hpS⟩, (r : Polynomial F) ^ (e r : ℕ) := by
          apply Finset.prod_congr rfl
          intro r hr
          simp [e', Finset.ne_of_mem_erase hr]
        rw [hcongr, ← he]
        unfold boxProd
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨p, hpS⟩ : S)), hep0, pow_zero, one_mul]
      rw [hhead, htail, hfeq]




set_option maxRecDepth 4096 in
theorem sum_abs_singularCoeff_weighted_le {D : Polynomial F} (hD : D ≠ 0)
    (hq : 9 ≤ Fintype.card F) (T : Finset (Polynomial F)) :
    ∑ f ∈ T, |singularCoeff D f| * (Real.sqrt (Fintype.card F)) ^ f.natDegree ≤
      8 * (2 : ℝ) ^ D.natDegree := by
  let q : ℝ := Fintype.card F
  let R : ℝ := Real.sqrt q
  have hq9 : (9 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast hq
  have hq0 : 0 < q := by linarith
  have hR3 : 3 ≤ R := by
    dsimp [R]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hR0 : 0 < R := by linarith
  have hRsq : R ^ 2 = q := Real.sq_sqrt hq0.le

  let Tm := T.filter Polynomial.Monic
  have hTm_eq : ∑ f ∈ T, |singularCoeff D f| * R ^ f.natDegree =
      ∑ f ∈ Tm, |singularCoeff D f| * R ^ f.natDegree := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro f hf hfm
    have hnm : ¬f.Monic := fun h => hfm (Finset.mem_filter.mpr ⟨hf, h⟩)
    simp [singularCoeff, hnm]
  rw [hTm_eq]
  let N := Tm.sup Polynomial.natDegree
  let S := Tm.biUnion primeDivisors
  have hS : ∀ p ∈ S, p.Monic ∧ Irreducible p := by
    intro p hp
    obtain ⟨f, hf, hpf⟩ := Finset.mem_biUnion.mp hp
    have hfm := (Finset.mem_filter.mp hf).2
    have h' := (mem_primeDivisors hfm.ne_zero).mp hpf
    exact ⟨h'.1, h'.2.1⟩
  have hsub : Tm ⊆ Finset.univ.image (boxProd S N) := by
    intro f hf
    have hfm := (Finset.mem_filter.mp hf).2
    exact mem_image_boxProd_of_primeDivisors_subset hS N hfm
      (Finset.subset_biUnion_of_mem primeDivisors hf)
      (Finset.le_sup (f := Polynomial.natDegree) hf)
  let g : Polynomial F → ℝ := fun f => |singularCoeff D f| * R ^ f.natDegree
  have hg_nonneg : ∀ f, 0 ≤ g f := fun f => by dsimp [g]; positivity
  have hg1 : g 1 = 1 := by simp [g, singularCoeff_one]
  have hgmul : ∀ {a b : Polynomial F}, a.Monic → b.Monic → IsCoprime a b → g (a * b) = g a * g b := by
    intro a b ha hb hc
    dsimp [g]
    rw [singularCoeff_mul_of_isCoprime D ha hb hc, abs_mul, natDegree_mul ha.ne_zero hb.ne_zero, pow_add]
    ring
  have hbox_le : ∑ f ∈ Tm, g f ≤ ∏ p ∈ S, ∑ k ∈ Finset.range (N + 1), g (p ^ k) := by
    calc ∑ f ∈ Tm, g f
        ≤ ∑ f ∈ Finset.univ.image (boxProd S N), g f :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f _ _ => hg_nonneg f)
      _ = ∑ e : S → Fin (N + 1), g (boxProd S N e) :=
          Finset.sum_image (fun e1 _ e2 _ h => boxProd_injective hS N h)
      _ = ∏ p ∈ S, ∑ k ∈ Finset.range (N + 1), g (p ^ k) :=
          sum_boxProd_eq_prod_sum hS N g hg1 hgmul

  have hlocal : ∀ p ∈ S,
      ∑ k ∈ Finset.range (N + 1), g (p ^ k) ≤
        if p ∣ D then (2 : ℝ) else Real.exp (4 / R ^ (3 * p.natDegree)) := by
    intro p hp
    have hpm := (hS p hp).1
    have hpi := (hS p hp).2
    have hpd1 : 1 ≤ p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hpi)
    let Rp : ℝ := R ^ p.natDegree
    have hRp3 : 3 ≤ Rp := by
      dsimp [Rp]
      calc (3 : ℝ) ≤ R ^ 1 := by simpa
        _ ≤ _ := pow_le_pow_right₀ (by linarith) hpd1
    have hRp0 : 0 < Rp := by linarith
    have hQeq : (Fintype.card F : ℝ) ^ p.natDegree = Rp ^ 2 := by
      dsimp [Rp]; rw [← pow_mul, mul_comm, pow_mul, hRsq]
    have hRpi0 : 0 ≤ Rp⁻¹ := inv_nonneg.mpr hRp0.le
    have hRpi1 : Rp⁻¹ < 1 := (inv_lt_one₀ hRp0).mpr (by linarith)
    have hgeom_le : ∑ k ∈ Finset.range (N + 1), (Rp⁻¹) ^ k ≤ (1 - Rp⁻¹)⁻¹ :=
      (summable_geometric_of_lt_one hRpi0 hRpi1).sum_le_tsum _ (fun _ _ => by positivity)
      |>.trans_eq (tsum_geometric_of_lt_one hRpi0 hRpi1)
    by_cases hpd : p ∣ D
    · rw [ite_eq_left hpd]
      have hterm : ∀ k ∈ Finset.range (N + 1), g (p ^ k) = (Rp⁻¹) ^ k := by
        intro k _
        cases k with
        | zero => simp [g, singularCoeff_one]
        | succ m =>
          dsimp [g]
          rw [singularCoeff_prime_pow D hpm hpi (by omega) (Nat.succ_pos m), ite_eq_left hpd,
            natDegree_pow, hQeq, abs_of_nonneg (by positivity)]
          have h1 : R ^ ((m + 1) * p.natDegree) = Rp ^ (m + 1) := by
            dsimp [Rp]; rw [mul_comm, pow_mul]
          rw [h1, inv_pow]
          have hRpne : Rp ≠ 0 := hRp0.ne'
          field_simp
          dsimp [Rp]
          simp only [← pow_mul]
          congr 1; ring
      rw [Finset.sum_congr rfl hterm]
      have hinv2 : (1 - Rp⁻¹)⁻¹ ≤ 2 := by
        have : 1 / 2 ≤ 1 - Rp⁻¹ := by
          have : Rp⁻¹ ≤ 1 / 3 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hRp3
          linarith
        exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
      exact hgeom_le.trans hinv2
    · rw [ite_eq_right hpd]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, hg1]
      have hterm : ∀ m ∈ Finset.range N,
          g (p ^ (m + 1)) = (Rp⁻¹ / (Rp ^ 2 - 1)) * (Rp⁻¹) ^ m := by
        intro m _
        dsimp [g]
        rw [singularCoeff_prime_pow D hpm hpi (by omega) (Nat.succ_pos m), ite_eq_right hpd,
          natDegree_pow, hQeq, abs_neg, abs_of_nonneg (div_nonneg zero_le_one (mul_nonneg (by positivity) (by nlinarith)))]
        have h1 : R ^ ((m + 1) * p.natDegree) = Rp ^ (m + 1) := by
          dsimp [Rp]; rw [mul_comm, pow_mul]
        rw [h1, inv_pow, pow_succ']
        have hRpne : Rp ≠ 0 := hRp0.ne'
        have hRp2ne : Rp ^ 2 - 1 ≠ 0 := by nlinarith
        field_simp
        dsimp [Rp]
        simp only [← pow_mul, ← pow_add]
        congr 1; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hgeomN : ∑ m ∈ Finset.range N, (Rp⁻¹) ^ m ≤ (1 - Rp⁻¹)⁻¹ :=
        (summable_geometric_of_lt_one hRpi0 hRpi1).sum_le_tsum _ (fun _ _ => by positivity)
        |>.trans_eq (tsum_geometric_of_lt_one hRpi0 hRpi1)
      have hbound : (Rp⁻¹ / (Rp ^ 2 - 1)) * (1 - Rp⁻¹)⁻¹ ≤ 4 / Rp ^ 3 := by
        have h1 : (Rp⁻¹ / (Rp ^ 2 - 1)) * (1 - Rp⁻¹)⁻¹ = 1 / ((Rp ^ 2 - 1) * (Rp - 1)) := by
          have hRpne : Rp ≠ 0 := hRp0.ne'
          have hRp1ne : Rp - 1 ≠ 0 := by linarith
          have hRp2ne : Rp ^ 2 - 1 ≠ 0 := by nlinarith
          field_simp
        rw [h1]
        have hden : Rp ^ 3 ≤ 4 * ((Rp ^ 2 - 1) * (Rp - 1)) := by
          nlinarith [sq_nonneg (Rp - 3)]
        rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
        linarith
      have hstep : (Rp⁻¹ / (Rp ^ 2 - 1)) * ∑ m ∈ Finset.range N, (Rp⁻¹) ^ m + 1 ≤ 1 + 4 / Rp ^ 3 := by
        have hmul := mul_le_mul_of_nonneg_left hgeomN (div_nonneg hRpi0 (by nlinarith : 0 ≤ Rp ^ 2 - 1))
        linarith
      have hRp3eq : Rp ^ 3 = R ^ (3 * p.natDegree) := by
        dsimp [Rp]; rw [mul_comm, pow_mul]
      rw [← hRp3eq]
      exact hstep.trans (by linarith [Real.add_one_le_exp (4 / Rp ^ 3)])

  let Sdiv := S.filter (· ∣ D)
  let Scop := S.filter (fun p => ¬ p ∣ D)
  have hprod_le : ∏ p ∈ S, ∑ k ∈ Finset.range (N + 1), g (p ^ k) ≤
      (∏ p ∈ Sdiv, (2 : ℝ)) * (∏ p ∈ Scop, Real.exp (4 / R ^ (3 * p.natDegree))) := by
    have h1 : ∏ p ∈ S, ∑ k ∈ Finset.range (N + 1), g (p ^ k) ≤
        ∏ p ∈ S, (if p ∣ D then (2 : ℝ) else Real.exp (4 / R ^ (3 * p.natDegree))) := by
      gcongr with p hp
      exact hlocal p hp
    refine h1.trans_eq ?_
    rw [← Finset.prod_filter_mul_prod_filter_not S (· ∣ D)]
    congr 1
    · exact Finset.prod_congr rfl (fun p hp => ite_eq_left (Finset.mem_filter.mp hp).2)
    · exact Finset.prod_congr rfl (fun p hp => ite_eq_right (Finset.mem_filter.mp hp).2)
  have hSdiv_le : ∏ p ∈ Sdiv, (2 : ℝ) ≤ (2 : ℝ) ^ D.natDegree := by
    rw [Finset.prod_const]
    have hsubD : Sdiv ⊆ primeDivisors D := by
      intro p hp
      obtain ⟨hpS, hpd⟩ := Finset.mem_filter.mp hp
      exact (mem_primeDivisors hD).mpr ⟨(hS p hpS).1, (hS p hpS).2, hpd⟩
    exact pow_le_pow_right₀ (by norm_num) ((Finset.card_le_card hsubD).trans (card_primeDivisors_le hD))

  have hexp_sum_le : ∑ p ∈ Scop, 4 / R ^ (3 * p.natDegree) ≤ 2 := by
    let degs := Scop.image natDegree
    have hmem : ∀ p ∈ Scop, p.natDegree ∈ degs := fun p hp => Finset.mem_image_of_mem _ hp
    have hdeg_pos : ∀ m ∈ degs, 1 ≤ m := by
      intro m hm
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
      exact natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (hS p (Finset.mem_filter.mp hp).1).2)
    have hshell : ∀ m ∈ degs,
        ∑ p ∈ Scop.filter (fun p => p.natDegree = m), 4 / R ^ (3 * p.natDegree) ≤ 4 * (R⁻¹) ^ m := by
      intro m _
      let v := Scop.filter (fun p => p.natDegree = m)
      have hcard : v.card ≤ Fintype.card F ^ m :=
        (Finset.card_le_card (show v ⊆ monics F m from fun p hp =>
          (mem_monics p m).mpr ⟨(hS p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1,
            (Finset.mem_filter.mp hp).2⟩)).trans (card_monics_le m)
      calc ∑ p ∈ v, 4 / R ^ (3 * p.natDegree)
          = (v.card : ℝ) * (4 / R ^ (3 * m)) := by
            rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])]
            simp
        _ ≤ q ^ m * (4 / R ^ (3 * m)) := by gcongr; dsimp [q]; exact_mod_cast hcard
        _ = 4 * (R⁻¹) ^ m := by
            rw [← hRsq, ← pow_mul, inv_pow]
            have h3 : 3 * m = 2 * m + m := by ring
            rw [h3, pow_add]
            have hRne : R ≠ 0 := hR0.ne'
            field_simp
    have hRi0 : 0 ≤ R⁻¹ := inv_nonneg.mpr hR0.le
    have hRi1 : R⁻¹ < 1 := (inv_lt_one₀ hR0).mpr (by linarith)
    let offsets := degs.image (fun m => m - 1)
    calc ∑ p ∈ Scop, 4 / R ^ (3 * p.natDegree)
        = ∑ m ∈ degs, ∑ p ∈ Scop.filter (fun p => p.natDegree = m), 4 / R ^ (3 * p.natDegree) :=
          (Finset.sum_fiberwise_of_maps_to hmem _).symm
      _ ≤ ∑ m ∈ degs, 4 * (R⁻¹) ^ m := Finset.sum_le_sum hshell
      _ = (4 * R⁻¹) * ∑ j ∈ offsets, (R⁻¹) ^ j := by
          symm
          rw [Finset.mul_sum, Finset.sum_image]
          · apply Finset.sum_congr rfl
            intro m hm
            have hm1 := hdeg_pos m hm
            rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hm1]
          · intro i hi j hj he
            have hi1 := hdeg_pos i hi; have hj1 := hdeg_pos j hj
            change i - 1 = j - 1 at he; omega
      _ ≤ (4 * R⁻¹) * ∑' j : ℕ, (R⁻¹) ^ j :=
          mul_le_mul_of_nonneg_left
            ((summable_geometric_of_lt_one hRi0 hRi1).sum_le_tsum _ (fun _ _ => by positivity))
            (by positivity)
      _ = (4 * R⁻¹) * (1 - R⁻¹)⁻¹ := by rw [tsum_geometric_of_lt_one hRi0 hRi1]
      _ ≤ 2 := by
          have hRi3 : R⁻¹ ≤ 1 / 3 := by
            rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hR3
          have hden : 2 / 3 ≤ 1 - R⁻¹ := by linarith
          have hinv : (1 - R⁻¹)⁻¹ ≤ 3 / 2 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
          have hmul : 4 * R⁻¹ ≤ 4 / 3 := by linarith
          nlinarith
  have hScop_le : ∏ p ∈ Scop, Real.exp (4 / R ^ (3 * p.natDegree)) ≤ 8 := by
    rw [← Real.exp_sum]
    have hexp2 : Real.exp 2 ≤ 8 := by
      have he1 : Real.exp 1 ≤ 2.72 := le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num)
      calc Real.exp 2 = Real.exp (1 + 1) := by norm_num
        _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
        _ ≤ 2.72 * 2.72 := mul_le_mul he1 he1 (Real.exp_pos 1).le (by norm_num)
        _ ≤ 8 := by norm_num
    exact (Real.exp_le_exp.mpr hexp_sum_le).trans hexp2
  calc ∑ f ∈ Tm, g f
      ≤ (∏ p ∈ Sdiv, (2 : ℝ)) * (∏ p ∈ Scop, Real.exp (4 / R ^ (3 * p.natDegree))) :=
        hbox_le.trans hprod_le
    _ ≤ (2 : ℝ) ^ D.natDegree * 8 :=
        mul_le_mul hSdiv_le hScop_le (Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)) (by positivity)
    _ = 8 * (2 : ℝ) ^ D.natDegree := by ring



set_option maxRecDepth 4096 in
theorem abs_coprimeMuPhiPartial_le {D : Polynomial F} (hD : D ≠ 0)
    (hq : 9 ≤ Fintype.card F) (r : ℕ) :
    |coprimeMuPhiPartial D r| ≤ 8 * (2 : ℝ) ^ D.natDegree * (Real.sqrt (Fintype.card F))⁻¹ ^ r := by
  let R := Real.sqrt (Fintype.card F : ℝ)
  have hq0 : 0 < (Fintype.card F : ℝ) := by exact_mod_cast (show 0 < Fintype.card F by omega)
  have hR0 : 0 < R := Real.sqrt_pos.mpr hq0
  have h1 : |coprimeMuPhiPartial D r| * R ^ r ≤ 8 * (2 : ℝ) ^ D.natDegree := by
    rw [← sum_monics_singularCoeff D r]
    calc |∑ f ∈ monics F r, singularCoeff D f| * R ^ r
        ≤ (∑ f ∈ monics F r, |singularCoeff D f|) * R ^ r :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ f ∈ monics F r, |singularCoeff D f| * R ^ f.natDegree := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro f hf
          rw [((mem_monics f r).mp hf).2]
      _ ≤ 8 * (2 : ℝ) ^ D.natDegree := sum_abs_singularCoeff_weighted_le hD hq (monics F r)
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (R⁻¹) ^ r)
  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hR0.ne', one_pow, mul_one] at h2
  exact h2



set_option maxRecDepth 4096 in
theorem summable_abs_singularCoeff {D : Polynomial F} (hD : D ≠ 0)
    (hq : 9 ≤ Fintype.card F) :
    Summable (fun f : Polynomial F => |singularCoeff D f|) := by
  apply summable_of_sum_le (fun _ => abs_nonneg _) (c := 8 * (2 : ℝ) ^ D.natDegree)
  intro T
  have hq9 : (9 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
  have hR1 : 1 ≤ Real.sqrt (Fintype.card F : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  calc ∑ f ∈ T, |singularCoeff D f|
      ≤ ∑ f ∈ T, |singularCoeff D f| * (Real.sqrt (Fintype.card F)) ^ f.natDegree :=
        Finset.sum_le_sum (fun f _ => le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR1))
    _ ≤ 8 * (2 : ℝ) ^ D.natDegree := sum_abs_singularCoeff_weighted_le hD hq T



set_option maxRecDepth 4096 in
theorem sum_abs_singularCoeff_gt_le {D : Polynomial F} (hD : D ≠ 0)
    (hq : 9 ≤ Fintype.card F) (M : ℕ) (T : Finset (Polynomial F))
    (hT : ∀ f ∈ T, M < f.natDegree) :
    ∑ f ∈ T, |singularCoeff D f| ≤
      8 * (2 : ℝ) ^ D.natDegree * (Real.sqrt (Fintype.card F))⁻¹ ^ (M + 1) := by
  let R := Real.sqrt (Fintype.card F : ℝ)
  have hq9 : (9 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
  have hR1 : 1 ≤ R := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hR0 : 0 < R := by linarith
  have h1 : (∑ f ∈ T, |singularCoeff D f|) * R ^ (M + 1) ≤ 8 * (2 : ℝ) ^ D.natDegree := by
    rw [Finset.sum_mul]
    calc ∑ f ∈ T, |singularCoeff D f| * R ^ (M + 1)
        ≤ ∑ f ∈ T, |singularCoeff D f| * R ^ f.natDegree :=
          Finset.sum_le_sum (fun f hf =>
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 (hT f hf)) (abs_nonneg _))
      _ ≤ 8 * (2 : ℝ) ^ D.natDegree := sum_abs_singularCoeff_weighted_le hD hq T
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (R⁻¹) ^ (M + 1))
  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hR0.ne', one_pow, mul_one] at h2
  exact h2



set_option maxRecDepth 4096 in
theorem hasSum_coprimeMuPhiPartial {D : Polynomial F} (hD : D ≠ 0)
    (hq : 9 ≤ Fintype.card F) :
    HasSum (coprimeMuPhiPartial D) (∏' p : Polynomial F, localFactor D p) := by
  let R := Real.sqrt (Fintype.card F : ℝ)
  have hq3 : 3 ≤ Fintype.card F := by omega
  have hq9 : (9 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
  have hR3 : 3 ≤ R := by
    dsimp [R]; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by linarith)
  have hR0 : 0 < R := by linarith
  have hRi0 : 0 ≤ R⁻¹ := inv_nonneg.mpr hR0.le
  have hRi1 : R⁻¹ < 1 := (inv_lt_one₀ hR0).mpr (by linarith)

  have hsum_h : Summable (coprimeMuPhiPartial D) := by
    apply Summable.of_norm_bounded (g := fun r => 8 * (2 : ℝ) ^ D.natDegree * (R⁻¹) ^ r)
    · exact (summable_geometric_of_lt_one hRi0 hRi1).mul_left _
    · intro r; exact abs_coprimeMuPhiPartial_le hD hq r
  have hsum_a : Summable (singularCoeff D) :=
    (summable_abs_singularCoeff hD hq).of_norm_bounded (fun _ => le_rfl)

  have heq_tsum : ∑' r : ℕ, coprimeMuPhiPartial D r = ∑' f : Polynomial F, singularCoeff D f := by
    have hlim_L : Tendsto (fun M => ∑ r ∈ Finset.range (M + 1), coprimeMuPhiPartial D r) atTop
        (nhds (∑' r : ℕ, coprimeMuPhiPartial D r)) :=
      (hsum_h.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have hlim_R : Tendsto (fun M => ∑ r ∈ Finset.range (M + 1), coprimeMuPhiPartial D r) atTop
        (nhds (∑' f : Polynomial F, singularCoeff D f)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hhas : Tendsto (fun s : Finset (Polynomial F) => ∑ f ∈ s, singularCoeff D f) atTop
          (nhds (∑' f : Polynomial F, singularCoeff D f)) := hsum_a.hasSum
      rw [Metric.tendsto_atTop] at hhas
      obtain ⟨T0, hT0⟩ := hhas ε hε
      let M0 := T0.sup Polynomial.natDegree
      refine ⟨M0, fun M hM => ?_⟩
      let BM := (Finset.range (M + 1)).biUnion (monics F)
      have hBM_sum : ∑ r ∈ Finset.range (M + 1), coprimeMuPhiPartial D r =
          ∑ f ∈ BM, singularCoeff D f := by
        symm
        rw [Finset.sum_biUnion]
        · apply Finset.sum_congr rfl
          intro r _; exact sum_monics_singularCoeff D r
        · intro i _ j _ hij
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro f hfi hfj
          exact hij (((mem_monics f i).mp hfi).2.symm.trans ((mem_monics f j).mp hfj).2)
      rw [hBM_sum]

      have hsub : T0.filter Polynomial.Monic ⊆ BM := by
        intro f hf
        obtain ⟨hfT0, hfm⟩ := Finset.mem_filter.mp hf
        have hdeg : f.natDegree ≤ M := (Finset.le_sup (f := Polynomial.natDegree) hfT0).trans hM
        exact Finset.mem_biUnion.mpr ⟨f.natDegree, Finset.mem_range.mpr (by omega),
          (mem_monics f _).mpr ⟨hfm, rfl⟩⟩
      have hsame : ∑ f ∈ BM, singularCoeff D f = ∑ f ∈ T0 ∪ BM, singularCoeff D f := by
        apply Finset.sum_subset Finset.subset_union_right
        intro f hf hnot
        have hfT0 : f ∈ T0 := (Finset.mem_union.mp hf).resolve_right hnot
        have hnm : ¬f.Monic := fun h => hnot (hsub (Finset.mem_filter.mpr ⟨hfT0, h⟩))
        simp [singularCoeff, hnm]
      rw [hsame]
      exact hT0 (T0 ∪ BM) Finset.subset_union_left
    exact tendsto_nhds_unique hlim_L hlim_R

  have heq_prod : ∑' f : Polynomial F, singularCoeff D f = ∏' p : Polynomial F, localFactor D p := by

    let SM : ℕ → Finset (Polynomial F) := fun M =>
      ((Finset.range (M + 1)).biUnion (monics F)).filter Irreducible
    have hSM : ∀ M, ∀ p ∈ SM M, p.Monic ∧ Irreducible p := by
      intro M p hp
      obtain ⟨h1, hi⟩ := Finset.mem_filter.mp hp
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h1
      exact ⟨((mem_monics p k).mp hk).1, hi⟩

    have hlim_prod : Tendsto (fun M => ∏ p ∈ SM M, localFactor D p) atTop
        (nhds (∏' p : Polynomial F, localFactor D p)) := by
      have hhp : Tendsto (fun s : Finset (Polynomial F) => ∏ b ∈ s, localFactor D b) atTop
          (nhds (∏' p : Polynomial F, localFactor D p)) := (singular_hasProd hD hq3).multipliable.hasProd
      rw [Metric.tendsto_atTop] at hhp
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨T0, hT0⟩ := hhp ε hε
      refine ⟨T0.sup Polynomial.natDegree, fun M hM => ?_⟩
      have hsub : T0.filter (fun p => p.Monic ∧ Irreducible p) ⊆ SM M := by
        intro p hp
        obtain ⟨hpT0, hpm, hpi⟩ := Finset.mem_filter.mp hp
        have hdeg : p.natDegree ≤ M := (Finset.le_sup (f := Polynomial.natDegree) hpT0).trans hM
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
          ⟨p.natDegree, Finset.mem_range.mpr (by omega), (mem_monics p _).mpr ⟨hpm, rfl⟩⟩, hpi⟩
      have hsame : ∏ p ∈ SM M, localFactor D p = ∏ p ∈ T0 ∪ SM M, localFactor D p := by
        apply Finset.prod_subset Finset.subset_union_right
        intro p hp hnot
        have hpT0 : p ∈ T0 := (Finset.mem_union.mp hp).resolve_right hnot
        have hnp : ¬(p.Monic ∧ Irreducible p) := fun h => hnot (hsub (Finset.mem_filter.mpr ⟨hpT0, h⟩))
        simp [localFactor, hnp]
      rw [hsame]
      exact hT0 (T0 ∪ SM M) Finset.subset_union_left

    have hdiff_le : ∀ M : ℕ,
        |(∑' f : Polynomial F, singularCoeff D f) - ∏ p ∈ SM M, localFactor D p| ≤
          8 * (2 : ℝ) ^ D.natDegree * (R⁻¹) ^ (M + 1) := by
      intro M

      have hlim_N : Tendsto (fun N => ∏ p ∈ SM M, ∑ k ∈ Finset.range (N + 1), singularCoeff D (p ^ k))
          atTop (nhds (∏ p ∈ SM M, localFactor D p)) := by
        have hgen : ∀ (t : Finset (Polynomial F)), (∀ p ∈ t, p.Monic ∧ Irreducible p) →
            Tendsto (fun N => ∏ p ∈ t, ∑ k ∈ Finset.range (N + 1), singularCoeff D (p ^ k))
              atTop (nhds (∏ p ∈ t, localFactor D p)) := by
          intro t ht
          induction t using Finset.induction_on with
          | empty => simp
          | @insert a t ha ih =>
            simp_rw [Finset.prod_insert ha]
            have ha' := ht a (Finset.mem_insert_self a t)
            have ht' : ∀ p ∈ t, p.Monic ∧ Irreducible p := fun p hp => ht p (Finset.mem_insert_of_mem hp)
            exact (((hasSum_singularCoeff_prime_pow D ha'.1 ha'.2 hq3).tendsto_sum_nat).comp
              (tendsto_add_atTop_nat 1)).mul (ih ht')
        exact hgen (SM M) (hSM M)
      apply le_of_tendsto (tendsto_const_nhds.sub hlim_N).abs
      filter_upwards [Filter.Ici_mem_atTop M] with N hNM

      let U := Finset.univ.image (boxProd (SM M) N)
      have hU_eq : (∏ p ∈ SM M, ∑ k ∈ Finset.range (N + 1), singularCoeff D (p ^ k)) =
          ∑ f ∈ U, singularCoeff D f := by
        symm
        rw [Finset.sum_image (fun e1 _ e2 _ h => boxProd_injective (hSM M) N h)]
        exact sum_boxProd_eq_prod_sum (hSM M) N (singularCoeff D) (singularCoeff_one D)
          (fun ha hb hc => singularCoeff_mul_of_isCoprime D ha hb hc)
      rw [hU_eq]

      have ha_lim : Tendsto (fun T : Finset (Polynomial F) => ∑ f ∈ T, singularCoeff D f) atTop (nhds (∑' f : Polynomial F, singularCoeff D f)) := hsum_a.hasSum
      apply le_of_tendsto ((ha_lim.sub tendsto_const_nhds).abs)
      filter_upwards [Filter.Ici_mem_atTop U] with T hUT
      rw [← Finset.sum_sdiff hUT, add_sub_cancel_right]

      let Tm := (T \ U).filter Polynomial.Monic
      have hTm : ∑ f ∈ T \ U, singularCoeff D f = ∑ f ∈ Tm, singularCoeff D f := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro f hf hnot
        have hnm : ¬f.Monic := fun h => hnot (Finset.mem_filter.mpr ⟨hf, h⟩)
        simp [singularCoeff, hnm]
      rw [hTm]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply sum_abs_singularCoeff_gt_le hD hq M Tm
      intro f hf
      obtain ⟨hfTU, hfm⟩ := Finset.mem_filter.mp hf
      have hfnotU := (Finset.mem_sdiff.mp hfTU).2
      by_contra! hle
      have hsubM : primeDivisors f ⊆ SM M := by
        intro p hp
        have hp' := (mem_primeDivisors hfm.ne_zero).mp hp
        have hpdeg : p.natDegree ≤ M := (natDegree_le_of_dvd hp'.2.2 hfm.ne_zero).trans hle
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
          ⟨p.natDegree, Finset.mem_range.mpr (by omega), (mem_monics p _).mpr ⟨hp'.1, rfl⟩⟩, hp'.2.1⟩
      exact hfnotU (mem_image_boxProd_of_primeDivisors_subset (hSM M) N hfm hsubM (hle.trans hNM))

    have hzero : Tendsto (fun M => 8 * (2 : ℝ) ^ D.natDegree * (R⁻¹) ^ (M + 1)) atTop (nhds 0) := by
      have h1 : Tendsto (fun M : ℕ => (R⁻¹) ^ (M + 1)) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hRi0 hRi1).comp (tendsto_add_atTop_nat 1)
      simpa using h1.const_mul (8 * (2 : ℝ) ^ D.natDegree)
    have hlim_abs : Tendsto (fun M => |(∑' f : Polynomial F, singularCoeff D f) - ∏ p ∈ SM M, localFactor D p|)
        atTop (nhds |(∑' f : Polynomial F, singularCoeff D f) - ∏' p : Polynomial F, localFactor D p|) :=
      (tendsto_const_nhds.sub hlim_prod).abs
    have hle0 : |(∑' f : Polynomial F, singularCoeff D f) - ∏' p : Polynomial F, localFactor D p| ≤ 0 :=
      le_of_tendsto_of_tendsto hlim_abs hzero (Eventually.of_forall hdiff_le)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
  rw [← heq_prod, ← heq_tsum]
  exact hsum_h.hasSum









set_option maxRecDepth 4096 in
theorem singular_series_main_term_error {D : Polynomial F} (hD : D ≠ 0)
    (hq : 9 ≤ Fintype.card F) (K : ℕ) :
    |(- ∑ j ∈ Finset.Icc 1 K, (j : ℝ) * coprimeMuPhiSum D j) -
        ∏' p : Polynomial F, localFactor D p| ≤
      16 * ((K : ℝ) + 1) * (2 : ℝ) ^ D.natDegree * (Real.sqrt (Fintype.card F))⁻¹ ^ K := by
  let R := Real.sqrt (Fintype.card F : ℝ)
  have hq9 : (9 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
  have hR3 : 3 ≤ R := by
    dsimp [R]; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by linarith)
  have hR0 : 0 < R := by linarith
  have hRi0 : 0 ≤ R⁻¹ := inv_nonneg.mpr hR0.le
  have hRi1 : R⁻¹ < 1 := (inv_lt_one₀ hR0).mpr (by linarith)
  rw [neg_weighted_coprimeMuPhiSum_eq]
  have hhas := hasSum_coprimeMuPhiPartial hD hq

  have htail_has : HasSum (fun m : ℕ => coprimeMuPhiPartial D (m + K))
      ((∏' p : Polynomial F, localFactor D p) - ∑ r ∈ Finset.range K, coprimeMuPhiPartial D r) := by
    rw [hasSum_nat_add_iff K]
    simpa [sub_add_cancel] using hhas
  have htail_bound : |(∏' p : Polynomial F, localFactor D p) -
      ∑ r ∈ Finset.range K, coprimeMuPhiPartial D r| ≤
      12 * (2 : ℝ) ^ D.natDegree * (R⁻¹) ^ K := by
    rw [← htail_has.tsum_eq]
    have hdom : Summable (fun m : ℕ => 8 * (2 : ℝ) ^ D.natDegree * (R⁻¹) ^ (m + K)) := by
      have : (fun m : ℕ => 8 * (2 : ℝ) ^ D.natDegree * (R⁻¹) ^ (m + K)) =
          (fun m : ℕ => (8 * (2 : ℝ) ^ D.natDegree * (R⁻¹) ^ K) * (R⁻¹) ^ m) := by
        funext m; rw [pow_add]; ring
      rw [this]
      exact (summable_geometric_of_lt_one hRi0 hRi1).mul_left _
    have hnorm : |∑' m : ℕ, coprimeMuPhiPartial D (m + K)| ≤
        ∑' m : ℕ, 8 * (2 : ℝ) ^ D.natDegree * (R⁻¹) ^ (m + K) := by
      have h1 := norm_tsum_le_tsum_norm (f := fun m : ℕ => coprimeMuPhiPartial D (m + K))
        (hdom.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun m => by simpa [Real.norm_eq_abs] using abs_coprimeMuPhiPartial_le hD hq (m + K)))
      refine h1.trans (Summable.tsum_le_tsum (fun m => abs_coprimeMuPhiPartial_le hD hq (m + K)) ?_ hdom)
      exact hdom.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => abs_coprimeMuPhiPartial_le hD hq (m + K))
    have htsum_eq : ∑' m : ℕ, 8 * (2 : ℝ) ^ D.natDegree * (R⁻¹) ^ (m + K) =
        8 * (2 : ℝ) ^ D.natDegree * (R⁻¹) ^ K * (1 - R⁻¹)⁻¹ := by
      have : (fun m : ℕ => 8 * (2 : ℝ) ^ D.natDegree * (R⁻¹) ^ (m + K)) =
          (fun m : ℕ => (8 * (2 : ℝ) ^ D.natDegree * (R⁻¹) ^ K) * (R⁻¹) ^ m) := by
        funext m; rw [pow_add]; ring
      rw [this, tsum_mul_left, tsum_geometric_of_lt_one hRi0 hRi1]
    have hinv : (1 - R⁻¹)⁻¹ ≤ 3 / 2 := by
      have hRi3 : R⁻¹ ≤ 1 / 3 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hR3
      exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
    calc |∑' m : ℕ, coprimeMuPhiPartial D (m + K)|
        ≤ 8 * (2 : ℝ) ^ D.natDegree * (R⁻¹) ^ K * (1 - R⁻¹)⁻¹ := hnorm.trans_eq htsum_eq
      _ ≤ 8 * (2 : ℝ) ^ D.natDegree * (R⁻¹) ^ K * (3 / 2) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 12 * (2 : ℝ) ^ D.natDegree * (R⁻¹) ^ K := by ring
  have hK_bound : |(K : ℝ) * coprimeMuPhiPartial D K| ≤
      (K : ℝ) * (8 * (2 : ℝ) ^ D.natDegree * (R⁻¹) ^ K) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg K)]
    exact mul_le_mul_of_nonneg_left (abs_coprimeMuPhiPartial_le hD hq K) (Nat.cast_nonneg K)
  have hre : (∑ r ∈ Finset.range K, coprimeMuPhiPartial D r) - (K : ℝ) * coprimeMuPhiPartial D K -
      ∏' p : Polynomial F, localFactor D p =
      -((∏' p : Polynomial F, localFactor D p) - ∑ r ∈ Finset.range K, coprimeMuPhiPartial D r) -
        (K : ℝ) * coprimeMuPhiPartial D K := by ring
  rw [hre]
  calc |-((∏' p : Polynomial F, localFactor D p) - ∑ r ∈ Finset.range K, coprimeMuPhiPartial D r) -
          (K : ℝ) * coprimeMuPhiPartial D K|
      ≤ |-((∏' p : Polynomial F, localFactor D p) - ∑ r ∈ Finset.range K, coprimeMuPhiPartial D r)| +
          |(K : ℝ) * coprimeMuPhiPartial D K| := abs_sub _ _
    _ = |(∏' p : Polynomial F, localFactor D p) - ∑ r ∈ Finset.range K, coprimeMuPhiPartial D r| +
          |(K : ℝ) * coprimeMuPhiPartial D K| := by rw [abs_neg]
    _ ≤ 12 * (2 : ℝ) ^ D.natDegree * (R⁻¹) ^ K +
          (K : ℝ) * (8 * (2 : ℝ) ^ D.natDegree * (R⁻¹) ^ K) := add_le_add htail_bound hK_bound
    _ ≤ 16 * ((K : ℝ) + 1) * (2 : ℝ) ^ D.natDegree * (R⁻¹) ^ K := by
        have hpos : 0 ≤ (2 : ℝ) ^ D.natDegree * (R⁻¹) ^ K := by positivity
        nlinarith [Nat.cast_nonneg (α := ℝ) K]


end
end PolynomialGoldbach

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.PolynomialGoldbachR7Part03
section
section
namespace PolynomialGoldbach
open Polynomial
open scoped BigOperators
noncomputable section
noncomputable local instance (pg : Prop) : Decidable pg := Classical.propDecidable pg
noncomputable local instance (Tg : Type*) : DecidableEq Tg := Classical.decEq Tg


variable {F : Type} [Field F] [Fintype F]





omit [Fintype F] in
set_option maxRecDepth 4096 in
private theorem degree_lt_coe_iff {p : Polynomial F} {L : ℕ} :
    p.degree < (L : WithBot ℕ) ↔ ∀ m, L ≤ m → p.coeff m = 0 := by
  constructor
  · intro h m hm
    exact coeff_eq_zero_of_degree_lt (h.trans_le (WithBot.coe_le_coe.mpr hm))
  · intro h
    by_cases hp : p = 0
    · simp [hp]
    · rw [degree_eq_natDegree hp]
      apply WithBot.coe_lt_coe.mpr
      by_contra! hle
      exact leadingCoeff_ne_zero.mpr hp (h p.natDegree hle)



set_option maxRecDepth 4096 in
def coprimeGoldbachSum (N : Polynomial F) (n : ℕ) : ℝ :=
  ∑ f ∈ (monics F n).filter (fun f => IsCoprime f N), weight f * weight (N - f)




set_option maxRecDepth 4096 in
theorem coprime_goldbach_eq_divisor_sum {d : ℕ} (hd : 3 ≤ d) {N : Polynomial F}
    (hN : N ∈ monics F d) :
    coprimeGoldbachSum N (d - 1) =
      - ∑ j ∈ Finset.Icc 1 d, (j : ℝ) *
          ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C * ∑ f ∈ (monics F (d - 1)).filter (fun f => C ∣ N - f ∧ IsCoprime f N),
              weight f := by
  obtain ⟨hNm, hNd⟩ := (mem_monics N d).mp hN
  have hexpand : coprimeGoldbachSum N (d - 1) =
      - ∑ f ∈ (monics F (d - 1)).filter (fun f => IsCoprime f N),
          ∑ C ∈ ((Finset.Icc 1 d).biUnion (fun j => (monics F j).filter (fun C => IsCoprime C N))),
            if C ∣ N - f then (C.natDegree : ℝ) * polyMu C * weight f else 0 := by
    unfold coprimeGoldbachSum
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro f hf
    obtain ⟨hfm, hfcop⟩ := Finset.mem_filter.mp hf
    obtain ⟨hfmon, hfdeg⟩ := (mem_monics f (d - 1)).mp hfm
    have hlt : f.natDegree < N.natDegree := by omega
    have hgm : (N - f).Monic := hNm.sub_of_left (degree_lt_degree hlt)
    have hgd : (N - f).natDegree = d := (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hNd
    rw [weight_eq_neg_sum_polyMu_mul_natDegree hgm (by omega), mul_neg, Finset.mul_sum]
    congr 1
    let U := (Finset.Icc 1 d).biUnion (fun j => (monics F j).filter (fun C => IsCoprime C N))
    rw [← Finset.sum_filter]
    have hset : (monicDivisors (N - f)).filter (fun C => 1 ≤ C.natDegree) = U.filter (· ∣ N - f) := by
      ext C
      simp only [Finset.mem_filter, mem_monicDivisors hgm.ne_zero, U, Finset.mem_biUnion,
        Finset.mem_Icc, mem_monics]
      constructor
      · rintro ⟨⟨hCm, hCd⟩, hC1⟩
        have hCle : C.natDegree ≤ d := hgd ▸ natDegree_le_of_dvd hCd hgm.ne_zero
        have hCcop : IsCoprime C N := by
          obtain ⟨u, v, huv⟩ := hfcop
          obtain ⟨q, hq⟩ := hCd
          exact ⟨-u * q, u + v, by linear_combination huv + u * hq⟩
        exact ⟨⟨C.natDegree, ⟨hC1, hCle⟩, ⟨hCm, rfl⟩, hCcop⟩, hCd⟩
      · rintro ⟨⟨j, ⟨hj1, _⟩, ⟨hCm, hCj⟩, _⟩, hCd⟩
        exact ⟨⟨hCm, hCd⟩, by omega⟩
    have hdrop : ∑ C ∈ monicDivisors (N - f), weight f * (polyMu C * (C.natDegree : ℝ)) =
        ∑ C ∈ (monicDivisors (N - f)).filter (fun C => 1 ≤ C.natDegree),
          weight f * (polyMu C * (C.natDegree : ℝ)) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro C hC hnot
      have h0 : C.natDegree = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hC, by omega⟩)
      simp [h0]
    rw [hdrop, hset]
    apply Finset.sum_congr rfl
    intro C _
    ring
  rw [hexpand, Finset.sum_comm]
  congr 1
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro C hC
    have hCj : C.natDegree = j := ((mem_monics C j).mp (Finset.mem_filter.mp hC).1).2
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : ((monics F (d - 1)).filter (fun f => IsCoprime f N)).filter (fun f => C ∣ N - f) =
        (monics F (d - 1)).filter (fun f => C ∣ N - f ∧ IsCoprime f N) := by
      ext f; simp only [Finset.mem_filter]; tauto
    rw [hfilt]
    apply Finset.sum_congr rfl
    intro f _
    rw [hCj]; ring
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro C hCi hCj
    have hi := ((mem_monics C i).mp (Finset.mem_filter.mp hCi).1).2
    have hj := ((mem_monics C j).mp (Finset.mem_filter.mp hCj).1).2
    exact hij (hi.symm.trans hj)




set_option maxRecDepth 4096 in
theorem noncoprime_residue_weight_le {d : ℕ} (hd : 3 ≤ d) {N : Polynomial F}
    (hN : N ∈ monics F d) (C : Polynomial F) :
    ∑ f ∈ (monics F (d - 1)).filter (fun f => C ∣ N - f ∧ ¬IsCoprime f N), weight f ≤
      (d : ℝ) ^ 2 := by
  obtain ⟨hNm, hNd⟩ := (mem_monics N d).mp hN
  let A := (monics F (d - 1)).filter (fun f => C ∣ N - f ∧ ¬IsCoprime f N)
  let B := A.filter (fun f => weight f ≠ 0)
  have hAB : ∑ f ∈ A, weight f = ∑ f ∈ B, weight f := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro f hf hnot
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hf, hne⟩)
  have hBsub : B ⊆ (primeDivisors N).image (fun p => p ^ ((d - 1) / p.natDegree)) := by
    intro f hf
    obtain ⟨hfA, hwf⟩ := Finset.mem_filter.mp hf
    obtain ⟨hfm, _, hncop⟩ := Finset.mem_filter.mp hfA
    obtain ⟨hfmon, hfdeg⟩ := (mem_monics f (d - 1)).mp hfm
    unfold weight at hwf
    split_ifs at hwf with h
    · obtain ⟨p, k, hpm, hpi, hk, rfl⟩ := h
      have hpd : p ∣ N := by
        by_contra hnd
        have hcop : IsCoprime p N := hpi.coprime_iff_not_dvd.mpr hnd
        exact hncop hcop.pow_left
      have hpN : p ∈ primeDivisors N := (mem_primeDivisors hNm.ne_zero).mpr ⟨hpm, hpi, hpd⟩
      have hdeg : k * p.natDegree = d - 1 := by rw [← natDegree_pow, hfdeg]
      have hppos : 0 < p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hpi)
      have hk_eq : (d - 1) / p.natDegree = k := by
        rw [← hdeg, Nat.mul_div_cancel k hppos]
      exact Finset.mem_image.mpr ⟨p, hpN, by rw [hk_eq]⟩
    · exact (hwf rfl).elim
  have hBcard : B.card ≤ d := by
    calc B.card ≤ ((primeDivisors N).image (fun p => p ^ ((d - 1) / p.natDegree))).card :=
          Finset.card_le_card hBsub
      _ ≤ (primeDivisors N).card := Finset.card_image_le
      _ ≤ N.natDegree := card_primeDivisors_le hNm.ne_zero
      _ = d := hNd
  rw [hAB]
  calc ∑ f ∈ B, weight f
      ≤ ∑ _f ∈ B, (d : ℝ) := by
        apply Finset.sum_le_sum
        intro f hf
        have hfm := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
        have hfdeg := ((mem_monics f (d - 1)).mp hfm).2
        have hle : weight f ≤ f.natDegree := by
          unfold weight
          split_ifs with h
          · obtain ⟨k, _, _, hk, he⟩ := Classical.choose_spec h
            have hdeg := congrArg natDegree he
            rw [natDegree_pow] at hdeg
            exact_mod_cast (show (Classical.choose h).natDegree ≤ f.natDegree by
              calc (Classical.choose h).natDegree = 1 * (Classical.choose h).natDegree := by simp
                _ ≤ k * (Classical.choose h).natDegree := Nat.mul_le_mul_right _ hk
                _ = f.natDegree := hdeg.symm)
          · positivity
        exact hle.trans (by rw [hfdeg]; exact_mod_cast Nat.sub_le d 1)
    _ = (B.card : ℝ) * (d : ℝ) := by simp
    _ ≤ (d : ℝ) * (d : ℝ) := by gcongr
    _ = (d : ℝ) ^ 2 := by ring



set_option maxRecDepth 4096 in
def polyDegLt (F : Type) [Field F] [Fintype F] (L : ℕ) : Finset (Polynomial F) :=
  (Finset.univ : Finset (Fin L → F)).image (fun a => ∑ i : Fin L, monomial i.val (a i))


set_option maxRecDepth 4096 in
theorem mem_polyDegLt {L : ℕ} (w : Polynomial F) :
    w ∈ polyDegLt F L ↔ w.degree < (L : WithBot ℕ) := by
  have coeff_formula (a : Fin L → F) (j : ℕ) :
      (∑ i : Fin L, monomial i.val (a i)).coeff j = if hj : j < L then a ⟨j, hj⟩ else 0 := by
    rw [finsetSum_coeff]
    simp only [coeff_monomial, Finsupp.single_apply]
    by_cases hj : j < L
    · simp only [dite_eq_left hj]
      rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin L)]
      · simp
      · intro b _ hb
        simp [show b.val ≠ j from fun e => hb (Fin.ext e)]
      · simp
    · have hne (b : Fin L) : b.val ≠ j := fun e => hj (e ▸ b.isLt)
      simp [hj, hne]
  constructor
  · intro hw
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
    apply degree_lt_coe_iff.mpr
    intro j hj
    rw [coeff_formula]
    simp [Nat.not_lt_of_ge hj]
  · intro hdeg
    refine Finset.mem_image.mpr ⟨fun i => w.coeff i.val, Finset.mem_univ _, ?_⟩
    ext j
    rw [coeff_formula]
    by_cases hj : j < L
    · simp [hj]
    · simp [hj, degree_lt_coe_iff.mp hdeg j (Nat.le_of_not_lt hj)]


set_option maxRecDepth 4096 in
theorem card_polyDegLt (L : ℕ) : (polyDegLt F L).card = Fintype.card F ^ L := by
  unfold polyDegLt
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b he
    funext i
    have hc := congrArg (fun p : Polynomial F => p.coeff i.val) he
    have hcoe (j : Fin L) : j.val = i.val ↔ j = i := ⟨Fin.ext, fun h => congrArg Fin.val h⟩
    simpa [finsetSum_coeff, coeff_monomial, Finsupp.single_apply, hcoe] using hc



set_option maxRecDepth 4096 in
theorem affine_goldbach_parameterization {d j k : ℕ} (hd : 3 ≤ d) (hjk : k + 1 ≤ j) (hjd : j ≤ d)
    {N B Q : Polynomial F} (hN : N ∈ monics F d) (hB : B ∈ monics F (d - j))
    (hQ : Q ∈ monics F k) (hBQ : IsCoprime B Q) (hBQN : IsCoprime (B * Q) N) :
    let n := d - 1
    let L := j - k - 1
    ∃ (b₁ b₂ : Polynomial F),
      b₁ ∈ monics F j ∧ b₂ ∈ monics F (n - k) ∧
      Q * b₂ + B * b₁ = N ∧
      IsCoprime Q b₁ ∧
      (∀ w ∈ polyDegLt F L,
        Q * w + b₁ ∈ monics F j ∧
        -B * w + b₂ ∈ monics F (n - k) ∧
        B * (Q * w + b₁) = N - Q * (-B * w + b₂) ∧
        (IsCoprime (Q * w + b₁) N ↔ IsCoprime (-B * w + b₂) N)) ∧
      (∀ C ∈ monics F j, ∀ Z ∈ monics F (n - k), B * C = N - Q * Z →
        ∃! w, w ∈ polyDegLt F L ∧ Q * w + b₁ = C ∧ -B * w + b₂ = Z) := by
  intro n L
  obtain ⟨hNm, hNd⟩ := (mem_monics N d).mp hN
  obtain ⟨hBm, hBd⟩ := (mem_monics B (d - j)).mp hB
  obtain ⟨hQm, hQd⟩ := (mem_monics Q k).mp hQ
  obtain ⟨s, t, hst⟩ := hBQ
  let u := (s * N) %ₘ Q
  have hu_lt : u.degree < (k : WithBot ℕ) := by
    have hlt := degree_modByMonic_lt (s * N) hQm
    rwa [degree_eq_natDegree hQm.ne_zero, hQd] at hlt
  have hQ_dvd : Q ∣ N - B * u := by
    have hmod : Q ∣ u - s * N := dvd_modByMonic_sub (s * N) Q
    obtain ⟨r, hr⟩ := hmod
    refine ⟨t * N - B * r, ?_⟩
    linear_combination -N * hst - B * hr
  have hBu_lt : (B * u).degree < N.degree := by
    rw [degree_eq_natDegree hNm.ne_zero, hNd]
    by_cases hu0 : u = 0
    · simp [hu0]
    · rw [degree_mul, degree_eq_natDegree hBm.ne_zero, hBd]
      have hdeg_add : ((d - j : ℕ) : WithBot ℕ) + u.degree < ((d - j + k : ℕ) : WithBot ℕ) := by
        rw [Nat.cast_add]
        exact WithBot.add_lt_add_left WithBot.coe_ne_bot hu_lt
      have hle_d : d - j + k ≤ d := by omega
      exact hdeg_add.trans_le (WithBot.coe_le_coe.mpr hle_d)
  have hNBu_mon : (N - B * u).Monic := hNm.sub_of_left hBu_lt
  have hNBu_deg : (N - B * u).natDegree = d := by
    rw [natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hBu_lt), hNd]
  let R₀ := (N - B * u) /ₘ Q
  have hR₀_info := monic_divByMonic_of_dvd hNBu_mon hQm hQ_dvd
  have hR₀m : R₀.Monic := hR₀_info.1
  have hR₀mul : Q * R₀ = N - B * u := hR₀_info.2.1
  have hR₀d : R₀.natDegree = d - k := by
    have hsum := hR₀_info.2.2
    rw [hQd, hNBu_deg] at hsum
    dsimp [R₀]
    omega
  let α : F := (R₀ - B * X ^ (j - k)).coeff (n - k)
  let V₀ : Polynomial F := X ^ (j - k) + C (α - 1) * X ^ L
  have hL_lt : L < j - k := by dsimp [L]; omega
  have hV₀_lt : (C (α - 1) * X ^ L).degree < (X ^ (j - k) : Polynomial F).degree := by
    rw [degree_X_pow]
    exact (degree_C_mul_X_pow_le L (α - 1)).trans_lt (WithBot.coe_lt_coe.mpr hL_lt)
  have hV₀_mon : V₀.Monic := (monic_X_pow (j - k)).add_of_left hV₀_lt
  have hV₀_deg : V₀.natDegree = j - k := by
    dsimp [V₀]
    rw [natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hV₀_lt), natDegree_X_pow]
  let b₁ := u + Q * V₀
  let b₂ := R₀ - B * V₀
  have hQV₀_mon : (Q * V₀).Monic := hQm.mul hV₀_mon
  have hQV₀_deg : (Q * V₀).natDegree = j := by
    rw [natDegree_mul hQm.ne_zero hV₀_mon.ne_zero, hQd, hV₀_deg]; omega
  have hb₁_mem : b₁ ∈ monics F j := by
    rw [mem_monics]
    have hlt : u.degree < (Q * V₀).degree := by
      rw [degree_eq_natDegree hQV₀_mon.ne_zero, hQV₀_deg]
      have hkj : k ≤ j := by omega
      exact hu_lt.trans_le (WithBot.coe_le_coe.mpr hkj)
    exact ⟨hQV₀_mon.add_of_right hlt,
      (natDegree_eq_of_degree_eq (degree_add_eq_right_of_degree_lt hlt)).trans hQV₀_deg⟩
  have hb₂_mem : b₂ ∈ monics F (n - k) := by
    rw [mem_monics]
    have hR₀BX_deg : (R₀ - B * X ^ (j - k)).degree < ((d - k : ℕ) : WithBot ℕ) := by
      have hBXm : (B * X ^ (j - k)).Monic := hBm.mul (monic_X_pow _)
      have hBXd : (B * X ^ (j - k)).natDegree = d - k := by
        rw [natDegree_mul hBm.ne_zero (monic_X_pow _).ne_zero, hBd, natDegree_X_pow]; omega
      apply degree_lt_coe_iff.mpr
      intro m hm
      rw [coeff_sub]
      rcases eq_or_lt_of_le hm with rfl | hgt
      · rw [← hR₀d, ← leadingCoeff, hR₀m.leadingCoeff, hR₀d, ← hBXd, ← leadingCoeff, hBXm.leadingCoeff, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
    have hb₂_eq : b₂ = (R₀ - B * X ^ (j - k)) - C (α - 1) * (B * X ^ L) := by
      dsimp [b₂, V₀]; ring
    have hBXL_mon : (B * X ^ L).Monic := hBm.mul (monic_X_pow L)
    have hBXL_deg : (B * X ^ L).natDegree = n - k := by
      rw [natDegree_mul hBm.ne_zero (monic_X_pow L).ne_zero, hBd, natDegree_X_pow]; dsimp [n, L]; omega
    have hb₂_coeff_top : b₂.coeff (n - k) = 1 := by
      rw [hb₂_eq, coeff_sub, coeff_C_mul]
      have hlc : (B * X ^ L).coeff (n - k) = 1 := by
        rw [← hBXL_deg]; exact hBXL_mon.leadingCoeff
      rw [hlc, mul_one]
      change α - (α - 1) = 1
      ring
    have hb₂_deg_le : b₂.natDegree ≤ n - k := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro m hm
      rw [hb₂_eq, coeff_sub, coeff_C_mul]
      have h1 : (R₀ - B * X ^ (j - k)).coeff m = 0 :=
        degree_lt_coe_iff.mp hR₀BX_deg m (by dsimp [n] at hm; omega)
      have h2 : (B * X ^ L).coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h1, h2, mul_zero, sub_zero]
    have hb₂_deg : b₂.natDegree = n - k :=
      le_antisymm hb₂_deg_le (le_natDegree_of_ne_zero (by rw [hb₂_coeff_top]; exact one_ne_zero))
    refine ⟨?_, hb₂_deg⟩
    change b₂.coeff b₂.natDegree = 1
    rw [hb₂_deg, hb₂_coeff_top]
  have hbez : Q * b₂ + B * b₁ = N := by
    dsimp [b₁, b₂]
    calc Q * (R₀ - B * V₀) + B * (u + Q * V₀)
        = Q * R₀ + B * u := by ring
      _ = (N - B * u) + B * u := by rw [hR₀mul]
      _ = N := by ring
  have hQb₁ : IsCoprime Q b₁ := by
    have hQN : IsCoprime Q N := (IsCoprime.mul_left_iff.mp hBQN).2
    obtain ⟨x, y, hxy⟩ := hQN
    refine ⟨x + y * b₂, y * B, ?_⟩
    linear_combination hxy + y * hbez
  refine ⟨b₁, b₂, hb₁_mem, hb₂_mem, hbez, hQb₁, ?_, ?_⟩
  · intro w hw
    have hw_lt : w.degree < (L : WithBot ℕ) := (mem_polyDegLt w).mp hw
    obtain ⟨hb₁m, hb₁d⟩ := (mem_monics b₁ j).mp hb₁_mem
    obtain ⟨hb₂m, hb₂d⟩ := (mem_monics b₂ (n - k)).mp hb₂_mem
    have hQw_lt : (Q * w).degree < b₁.degree := by
      rw [degree_eq_natDegree hb₁m.ne_zero, hb₁d]
      by_cases hw0 : w = 0
      · simp [hw0]
      · rw [degree_mul, degree_eq_natDegree hQm.ne_zero, hQd]
        have h1 : ((k : ℕ) : WithBot ℕ) + w.degree < ((k + L : ℕ) : WithBot ℕ) := by
          rw [Nat.cast_add]; exact WithBot.add_lt_add_left WithBot.coe_ne_bot hw_lt
        have hkLj : k + L ≤ j := by dsimp [L]; omega
        exact h1.trans_le (WithBot.coe_le_coe.mpr hkLj)
    have hBw_lt : (-B * w).degree < b₂.degree := by
      rw [degree_eq_natDegree hb₂m.ne_zero, hb₂d, neg_mul, degree_neg]
      by_cases hw0 : w = 0
      · simp [hw0]
      · rw [degree_mul, degree_eq_natDegree hBm.ne_zero, hBd]
        have h1 : ((d - j : ℕ) : WithBot ℕ) + w.degree < ((d - j + L : ℕ) : WithBot ℕ) := by
          rw [Nat.cast_add]; exact WithBot.add_lt_add_left WithBot.coe_ne_bot hw_lt
        have hle : d - j + L ≤ n - k := by dsimp [n, L]; omega
        exact h1.trans_le (WithBot.coe_le_coe.mpr hle)
    have hCmem : Q * w + b₁ ∈ monics F j := by
      rw [mem_monics]
      exact ⟨hb₁m.add_of_right hQw_lt,
        (natDegree_eq_of_degree_eq (degree_add_eq_right_of_degree_lt hQw_lt)).trans hb₁d⟩
    have hZmem : -B * w + b₂ ∈ monics F (n - k) := by
      rw [mem_monics]
      exact ⟨hb₂m.add_of_right hBw_lt,
        (natDegree_eq_of_degree_eq (degree_add_eq_right_of_degree_lt hBw_lt)).trans hb₂d⟩
    have hrel : B * (Q * w + b₁) = N - Q * (-B * w + b₂) := by linear_combination hbez
    have hcop_iff : IsCoprime (Q * w + b₁) N ↔ IsCoprime (-B * w + b₂) N := by
      have hBN : IsCoprime B N := (IsCoprime.mul_left_iff.mp hBQN).1
      have hQN : IsCoprime Q N := (IsCoprime.mul_left_iff.mp hBQN).2
      constructor
      · intro hCN
        have hBCN : IsCoprime (B * (Q * w + b₁)) N := hBN.mul_left hCN
        obtain ⟨x, y, hxy⟩ := hBCN
        refine ⟨-x * Q, y + x, ?_⟩
        linear_combination hxy - x * hrel
      · intro hZN
        have hQZN : IsCoprime (Q * (-B * w + b₂)) N := hQN.mul_left hZN
        obtain ⟨x, y, hxy⟩ := hQZN
        refine ⟨-x * B, y + x, ?_⟩
        linear_combination hxy - x * hrel
    exact ⟨hCmem, hZmem, hrel, hcop_iff⟩
  · intro C hC Z hZ hBC
    obtain ⟨hCm, hCd⟩ := (mem_monics C j).mp hC
    obtain ⟨hZm, hZd⟩ := (mem_monics Z (n - k)).mp hZ
    obtain ⟨hb₂m, hb₂d⟩ := (mem_monics b₂ (n - k)).mp hb₂_mem
    have hdiff : B * (C - b₁) = Q * (b₂ - Z) := by linear_combination hBC - hbez
    have hQB : IsCoprime Q B := ⟨t, s, by linear_combination hst⟩
    have hQ_dvd_C : Q ∣ C - b₁ := hQB.dvd_of_dvd_mul_left ⟨b₂ - Z, hdiff⟩
    obtain ⟨w, hw⟩ := hQ_dvd_C
    have hCeq : Q * w + b₁ = C := by linear_combination -hw
    have hZeq : -B * w + b₂ = Z := by
      have hQmul : Q * (b₂ - Z) = Q * (B * w) := by
        rw [← hdiff, hw]; ring
      have hsub := mul_left_cancel₀ hQm.ne_zero hQmul
      linear_combination hsub
    have hw_mem : w ∈ polyDegLt F L := by
      rw [mem_polyDegLt]
      by_cases hw0 : w = 0
      · simp [hw0]
      · have hBw_eq : B * w = b₂ - Z := by linear_combination -hZeq
        have hb₂Z_lt : (b₂ - Z).degree < ((n - k : ℕ) : WithBot ℕ) := by
          apply degree_lt_coe_iff.mpr
          intro m hm
          rw [coeff_sub]
          rcases eq_or_lt_of_le hm with rfl | hgt
          · rw [← hb₂d, ← leadingCoeff, hb₂m.leadingCoeff, hb₂d, ← hZd, ← leadingCoeff, hZm.leadingCoeff, sub_self]
          · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
        rw [← hBw_eq, degree_mul, degree_eq_natDegree hBm.ne_zero, hBd,
          degree_eq_natDegree hw0] at hb₂Z_lt
        have hlt_nat : d - j + w.natDegree < n - k := by
          rw [← Nat.cast_add] at hb₂Z_lt
          exact WithBot.coe_lt_coe.mp hb₂Z_lt
        rw [degree_eq_natDegree hw0]
        apply WithBot.coe_lt_coe.mpr
        dsimp [n, L] at *; omega
    refine ⟨w, ⟨hw_mem, hCeq, hZeq⟩, ?_⟩
    rintro w' ⟨_, hC', _⟩
    have hQw : Q * w' = Q * w := by linear_combination hC' - hCeq
    exact mul_left_cancel₀ hQm.ne_zero hQw








set_option maxRecDepth 4096 in
def SawinShortDivisorEstimate : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
  Odd q → 10^200 < q →
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ d : ℕ, 25 ≤ d → ∀ N ∈ monics F d,
    let n := d - 1
    let K := 5 * n / 6
    ∀ j : ℕ, 1 ≤ j → j ≤ K → ∀ C ∈ monics F j,
      IsCoprime C N → Squarefree C →
      |(∑ f ∈ (monics F n).filter (fun f => C ∣ N - f), weight f) -
        (q : ℝ) ^ n / polyPhi C| ≤
        C₁ * (352 * Real.exp 1) ^ (n - j) * (q : ℝ) ^ (((n - j : ℕ) : ℝ) / 2)





set_option maxRecDepth 4096 in
def AffineMobiusEstimate : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
  Odd q → 10^200 < q →
  ∀ (D : Polynomial F) (L : ℕ) (a₁ b₁ : Polynomial F),
    D ≠ 0 → a₁ ≠ 0 → IsCoprime a₁ b₁ →
    a₁.natDegree + L ≤ b₁.natDegree →
    (|∑ w ∈ polyDegLt F L,
        if IsCoprime (a₁ * w + b₁) D then polyMu (a₁ * w + b₁) else 0| ≤
      (10 : ℝ) ^ (L + 2 * b₁.natDegree + D.natDegree + 1) *
        (q : ℝ) ^ ((3 : ℝ) * L / 4 + 3)) ∧
    (∀ (a₂ b₂ : Polynomial F),
      a₂ ≠ 0 → IsCoprime a₁ a₂ → IsCoprime (a₁ * a₂) D →
      a₁ * b₂ - a₂ * b₁ = D →
      a₂.natDegree + L ≤ b₂.natDegree →
      |∑ w ∈ polyDegLt F L,
        if IsCoprime (a₁ * w + b₁) D ∧ IsCoprime (a₂ * w + b₂) D then
          polyMu (a₁ * w + b₁) * polyMu (a₂ * w + b₂) else 0| ≤
      (10 : ℝ) ^ (L + 2 * (b₁.natDegree + b₂.natDegree) + D.natDegree + 1) *
        (q : ℝ) ^ ((3 : ℝ) * L / 4 + 3))



set_option maxRecDepth 4096 in
theorem long_divisor_sum_bound
    (hMob : AffineMobiusEstimate)
    (F : Type) [Field F] [Fintype F] (hodd : Odd (Fintype.card F)) (hq : 10^200 < Fintype.card F)
    {d : ℕ} (hd : 25 ≤ d) {N : Polynomial F} (hN : N ∈ monics F d) :
    let n := d - 1
    let K := 5 * n / 6
    let q := (Fintype.card F : ℝ)
    |∑ j ∈ Finset.Icc (K + 1) d, (j : ℝ) *
        ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
          polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N),
            weight f| ≤
      2 * q ^ 3 * q ^ ((23 : ℝ) * d / 24) := by
  intro n K q
  obtain ⟨hNm, hNd⟩ := (mem_monics N d).mp hN
  have hqR : (10 : ℝ) ^ 200 < q := by dsimp [q]; exact_mod_cast hq
  have hq0 : 0 < q := lt_trans (by positivity) hqR
  have hq1 : 1 ≤ q := by linarith
  have hMobF := hMob F hodd hq

  have hblock : ∀ (j k : ℕ), K + 1 ≤ j → j ≤ d → k ≤ n / 2 →
      let pairs := ((monics F (d - j) ×ˢ monics F k).filter
        (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N))
      (∑ BQ ∈ pairs, |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
          (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
          polyMu CZ.1| ≤
        q ^ 3 * (10 : ℝ) ^ (6 * d) * q ^ ((11 : ℝ) * d / 12)) ∧
      (∑ BQ ∈ pairs, |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
          (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
          polyMu CZ.1 * polyMu CZ.2| ≤
        q ^ 3 * (10 : ℝ) ^ (6 * d) * q ^ ((11 : ℝ) * d / 12)) := by
    intro j k hjlo hjhi hkle pairs
    have hjk : k + 1 ≤ j := by dsimp [K, n] at *; omega
    let L := j - k - 1
    have h3L : n ≤ 3 * L + 3 := by dsimp [L, K, n] at *; omega
    have hcards : (pairs.card : ℝ) ≤ q ^ (d - j + k) := by
      have h1 : pairs.card ≤ (monics F (d - j) ×ˢ monics F k).card := Finset.card_filter_le _ _
      rw [Finset.card_product, card_monics, card_monics, ← pow_add] at h1
      dsimp [q]; exact_mod_cast h1
    have h_exp_L : q ^ (d - j + k) * q ^ ((3 : ℝ) * L / 4 + 3) ≤ q ^ 3 * q ^ ((11 : ℝ) * d / 12) := by
      rw [← Real.rpow_natCast q (d - j + k), ← Real.rpow_add hq0,
        show q ^ 3 * q ^ ((11 : ℝ) * d / 12) = q ^ ((3 : ℝ) + (11 : ℝ) * d / 12) by
          rw [← Real.rpow_natCast q 3, ← Real.rpow_add hq0]; norm_num]
      apply Real.rpow_le_rpow_of_exponent_le hq1
      have hsum_nat : d - j + k + L = n := by dsimp [n, L]; omega
      have hsum_R : ((d - j + k : ℕ) : ℝ) + (L : ℝ) = (n : ℝ) := by exact_mod_cast hsum_nat
      have h3L_R : (n : ℝ) ≤ 3 * (L : ℝ) + 3 := by exact_mod_cast h3L
      have hn_R : (n : ℝ) + 1 = (d : ℝ) := by dsimp [n]; exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ d)
      linarith
    have hper : ∀ BQ ∈ pairs,
        (|∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N), polyMu CZ.1| ≤
          (10 : ℝ) ^ (6 * d) * q ^ ((3 : ℝ) * L / 4 + 3)) ∧
        (|∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
            polyMu CZ.1 * polyMu CZ.2| ≤
          (10 : ℝ) ^ (6 * d) * q ^ ((3 : ℝ) * L / 4 + 3)) := by
      intro BQ hBQ
      obtain ⟨hBQm, hBQcop, hBQN⟩ := Finset.mem_filter.mp hBQ
      obtain ⟨hB, hQ⟩ := Finset.mem_product.mp hBQm
      obtain ⟨hBm, hBd⟩ := (mem_monics BQ.1 (d - j)).mp hB
      obtain ⟨hQm, hQd⟩ := (mem_monics BQ.2 k).mp hQ
      obtain ⟨b₁, b₂, hb₁, hb₂, hbez, hQb₁, hfwd, hbij⟩ :=
        affine_goldbach_parameterization (by omega) hjk hjhi hN hB hQ hBQcop hBQN
      obtain ⟨hb₁m, hb₁d⟩ := (mem_monics b₁ j).mp hb₁
      obtain ⟨hb₂m, hb₂d⟩ := (mem_monics b₂ (n - k)).mp hb₂

      have hreindex (g : Polynomial F → Polynomial F → ℝ) :
          (∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N), g CZ.1 CZ.2) =
          ∑ w ∈ polyDegLt F L,
            if IsCoprime (BQ.2 * w + b₁) N then g (BQ.2 * w + b₁) (-BQ.1 * w + b₂) else 0 := by
        rw [← Finset.sum_filter]
        symm
        apply Finset.sum_bij (fun w _ => (BQ.2 * w + b₁, -BQ.1 * w + b₂))
        · intro w hw
          obtain ⟨hwL, hcop1⟩ := Finset.mem_filter.mp hw
          obtain ⟨hCm, hZm, hrel, hiff⟩ := hfwd w hwL
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hCm, hZm⟩, hrel, hiff.mp hcop1⟩
        · intro w1 _ w2 _ heq
          have h1 : BQ.2 * w1 + b₁ = BQ.2 * w2 + b₁ := congrArg Prod.fst heq
          exact mul_left_cancel₀ hQm.ne_zero (add_right_cancel h1)
        · intro CZ hCZ
          obtain ⟨hCZm, hrel, hcop2⟩ := Finset.mem_filter.mp hCZ
          obtain ⟨hC, hZ⟩ := Finset.mem_product.mp hCZm
          obtain ⟨w, ⟨hwL, hCeq, hZeq⟩, _⟩ := hbij CZ.1 hC CZ.2 hZ hrel
          have hcop1 : IsCoprime (BQ.2 * w + b₁) N := (hfwd w hwL).2.2.2.mpr (hZeq.symm ▸ hcop2)
          exact ⟨w, Finset.mem_filter.mpr ⟨hwL, hcop1⟩, Prod.ext hCeq hZeq⟩
        · intro _ _; rfl
      have hQb₁_deg : BQ.2.natDegree + L ≤ b₁.natDegree := by rw [hQd, hb₁d]; dsimp [L]; omega
      have hnegB_ne : -BQ.1 ≠ 0 := neg_ne_zero.mpr hBm.ne_zero
      have hnegB_deg : (-BQ.1).natDegree + L ≤ b₂.natDegree := by
        rw [natDegree_neg, hBd, hb₂d]; dsimp [n, L]; omega
      have hcop12 : IsCoprime BQ.2 (-BQ.1) := by
        obtain ⟨u, v, huv⟩ := hBQcop
        exact ⟨v, -u, by linear_combination huv⟩
      have hcop12N : IsCoprime (BQ.2 * (-BQ.1)) N := by
        have h1 : IsCoprime (-BQ.1 * BQ.2) N := by
          obtain ⟨u, v, huv⟩ := hBQN
          exact ⟨-u, v, by linear_combination huv⟩
        simpa [mul_comm] using h1
      have hdet : BQ.2 * b₂ - (-BQ.1) * b₁ = N := by linear_combination hbez
      have hM := hMobF N L BQ.2 b₁ hNm.ne_zero hQm.ne_zero hQb₁ hQb₁_deg
      constructor
      · rw [hreindex (fun C _ => polyMu C)]
        refine hM.1.trans ?_
        have hexp1 : L + 2 * b₁.natDegree + N.natDegree + 1 ≤ 6 * d := by
          rw [hb₁d, hNd]; dsimp [L]; omega
        gcongr
        norm_num
      · have h2eq : (∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
            polyMu CZ.1 * polyMu CZ.2) =
            ∑ w ∈ polyDegLt F L,
              if IsCoprime (BQ.2 * w + b₁) N ∧ IsCoprime (-BQ.1 * w + b₂) N then
                polyMu (BQ.2 * w + b₁) * polyMu (-BQ.1 * w + b₂) else 0 := by
          rw [hreindex (fun C Z => polyMu C * polyMu Z)]
          apply Finset.sum_congr rfl
          intro w hw
          have hiff := (hfwd w hw).2.2.2
          by_cases h1 : IsCoprime (BQ.2 * w + b₁) N
          · simp only [h1, hiff.mp h1, and_self, ↓reduceIte]
          · simp only [h1, false_and, ↓reduceIte]
        rw [h2eq]
        refine (hM.2 (-BQ.1) b₂ hnegB_ne hcop12 hcop12N hdet hnegB_deg).trans ?_
        have hexp2 : L + 2 * (b₁.natDegree + b₂.natDegree) + N.natDegree + 1 ≤ 6 * d := by
          rw [hb₁d, hb₂d, hNd]; dsimp [L, n]; omega
        gcongr
        norm_num
    constructor
    · calc ∑ BQ ∈ pairs, |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N), polyMu CZ.1|
          ≤ ∑ _BQ ∈ pairs, (10 : ℝ) ^ (6 * d) * q ^ ((3 : ℝ) * L / 4 + 3) :=
            Finset.sum_le_sum (fun BQ hBQ => (hper BQ hBQ).1)
        _ = (pairs.card : ℝ) * ((10 : ℝ) ^ (6 * d) * q ^ ((3 : ℝ) * L / 4 + 3)) := by simp
        _ ≤ q ^ (d - j + k) * ((10 : ℝ) ^ (6 * d) * q ^ ((3 : ℝ) * L / 4 + 3)) := by gcongr
        _ = (10 : ℝ) ^ (6 * d) * (q ^ (d - j + k) * q ^ ((3 : ℝ) * L / 4 + 3)) := by ring
        _ ≤ (10 : ℝ) ^ (6 * d) * (q ^ 3 * q ^ ((11 : ℝ) * d / 12)) := by gcongr
        _ = q ^ 3 * (10 : ℝ) ^ (6 * d) * q ^ ((11 : ℝ) * d / 12) := by ring
    · calc ∑ BQ ∈ pairs, |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
            polyMu CZ.1 * polyMu CZ.2|
          ≤ ∑ _BQ ∈ pairs, (10 : ℝ) ^ (6 * d) * q ^ ((3 : ℝ) * L / 4 + 3) :=
            Finset.sum_le_sum (fun BQ hBQ => (hper BQ hBQ).2)
        _ = (pairs.card : ℝ) * ((10 : ℝ) ^ (6 * d) * q ^ ((3 : ℝ) * L / 4 + 3)) := by simp
        _ ≤ q ^ (d - j + k) * ((10 : ℝ) ^ (6 * d) * q ^ ((3 : ℝ) * L / 4 + 3)) := by gcongr
        _ = (10 : ℝ) ^ (6 * d) * (q ^ (d - j + k) * q ^ ((3 : ℝ) * L / 4 + 3)) := by ring
        _ ≤ (10 : ℝ) ^ (6 * d) * (q ^ 3 * q ^ ((11 : ℝ) * d / 12)) := by gcongr
        _ = q ^ 3 * (10 : ℝ) ^ (6 * d) * q ^ ((11 : ℝ) * d / 12) := by ring

  have hj_bound : ∀ j ∈ Finset.Icc (K + 1) d,
      |∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
        polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f| ≤
      2 * (d : ℝ) ^ 2 * q ^ 3 * (10 : ℝ) ^ (6 * d) * q ^ ((11 : ℝ) * d / 12) := by
    intro j hj
    obtain ⟨hjlo, hjhi⟩ := Finset.mem_Icc.mp hj

    have hreindex_half (M : ℕ) (hMle : M ≤ n / 2) (wfn : Polynomial F → Polynomial F → Polynomial F → ℝ)
        (hwfn_mul : ∀ Q C Z, wfn Q C Z = wfn Q C Z) :
        (∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
          polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N),
            ∑ Q ∈ (monicDivisors f).filter (fun Q => Q.natDegree ≤ M), wfn Q C (f /ₘ Q)) =
        ∑ k ∈ Finset.range (M + 1),
          ∑ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
            (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
            ∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
              (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
              polyMu CZ.1 * wfn BQ.2 CZ.1 CZ.2 := by

      let LHS_set := ((monics F j).filter (fun C => IsCoprime C N)).sigma (fun C =>
        ((monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N)).sigma (fun f =>
          (monicDivisors f).filter (fun Q => Q.natDegree ≤ M)))
      let RHS_set := (Finset.range (M + 1)).sigma (fun k =>
        ((monics F (d - j) ×ˢ monics F k).filter
          (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)).sigma (fun BQ =>
            (monics F j ×ˢ monics F (n - k)).filter
              (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N)))
      have hL : (∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
          polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N),
            ∑ Q ∈ (monicDivisors f).filter (fun Q => Q.natDegree ≤ M), wfn Q C (f /ₘ Q)) =
          ∑ x ∈ LHS_set, polyMu x.1 * wfn x.2.2 x.1 (x.2.1 /ₘ x.2.2) := by
        dsimp [LHS_set]
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro C _
        rw [Finset.mul_sum, Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro f _
        rw [Finset.mul_sum]
      have hR : (∑ k ∈ Finset.range (M + 1),
          ∑ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
            (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
            ∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
              (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
              polyMu CZ.1 * wfn BQ.2 CZ.1 CZ.2) =
          ∑ y ∈ RHS_set, polyMu y.2.2.1 * wfn y.2.1.2 y.2.2.1 y.2.2.2 := by
        dsimp [RHS_set]
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_sigma]
      rw [hL, hR]
      apply Finset.sum_bij (fun x _ =>
        ⟨x.2.2.natDegree, ⟨((N - x.2.1) /ₘ x.1, x.2.2), (x.1, x.2.1 /ₘ x.2.2)⟩⟩)
      · intro x hx
        rcases x with ⟨C, f, Q⟩
        simp only [LHS_set, Finset.mem_sigma, Finset.mem_filter] at hx
        obtain ⟨⟨hC, hCN⟩, ⟨⟨hf, hCdiv, hfN⟩, ⟨hQdiv, hQle⟩⟩⟩ := hx
        obtain ⟨hCm, hCd⟩ := (mem_monics C j).mp hC
        obtain ⟨hfm, hfd⟩ := (mem_monics f n).mp hf
        have hQ' := (mem_monicDivisors hfm.ne_zero).mp hQdiv
        have hlt : f.natDegree < N.natDegree := by rw [hfd, hNd]; dsimp [n]; omega
        have hgm : (N - f).Monic := hNm.sub_of_left (degree_lt_degree hlt)
        have hgd : (N - f).natDegree = d := (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hNd
        have hBinfo := monic_divByMonic_of_dvd hgm hCm hCdiv
        have hZinfo := monic_divByMonic_of_dvd hfm hQ'.1 hQ'.2
        have hBmem : (N - f) /ₘ C ∈ monics F (d - j) := (mem_monics _ _).mpr ⟨hBinfo.1, by omega⟩
        have hQmem : Q ∈ monics F Q.natDegree := (mem_monics _ _).mpr ⟨hQ'.1, rfl⟩
        have hZmem : f /ₘ Q ∈ monics F (n - Q.natDegree) := (mem_monics _ _).mpr ⟨hZinfo.1, by omega⟩
        have hBC : ((N - f) /ₘ C) * C = N - Q * (f /ₘ Q) := by
          rw [mul_comm, hBinfo.2.1, hZinfo.2.1]
        have hQN : IsCoprime Q N := by
          obtain ⟨u, v, huv⟩ := hfN
          obtain ⟨r, hr⟩ := hQ'.2
          exact ⟨u * r, v, by linear_combination huv - u * hr⟩
        have hZN : IsCoprime (f /ₘ Q) N := by
          obtain ⟨u, v, huv⟩ := hfN
          exact ⟨u * Q, v, by linear_combination huv + u * hZinfo.2.1⟩
        have hBN : IsCoprime ((N - f) /ₘ C) N := by
          obtain ⟨u, v, huv⟩ := hfN
          exact ⟨-u * C, u + v, by linear_combination huv - u * hBinfo.2.1⟩
        have hBQ : IsCoprime ((N - f) /ₘ C) Q := by
          obtain ⟨u, v, huv⟩ := hQN
          exact ⟨v * C, u + v * (f /ₘ Q), by linear_combination huv + v * hBC⟩
        simp only [RHS_set, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_product]
        exact ⟨by omega, ⟨⟨⟨hBmem, hQmem⟩, hBQ, hBN.mul_left hQN⟩, ⟨⟨hC, hZmem⟩, hBC, hZN⟩⟩⟩
      · intro x1 hx1 x2 hx2 heq
        rcases x1 with ⟨C1, f1, Q1⟩
        rcases x2 with ⟨C2, f2, Q2⟩
        simp only [LHS_set, Finset.mem_sigma, Finset.mem_filter] at hx1 hx2
        have hfm1 := ((mem_monics f1 n).mp hx1.2.1.1).1
        have hfm2 := ((mem_monics f2 n).mp hx2.2.1.1).1
        have hQ1 := (mem_monicDivisors hfm1.ne_zero).mp hx1.2.2.1
        have hQ2 := (mem_monicDivisors hfm2.ne_zero).mp hx2.2.2.1
        have hZ1 := (monic_divByMonic_of_dvd hfm1 hQ1.1 hQ1.2).2.1
        have hZ2 := (monic_divByMonic_of_dvd hfm2 hQ2.1 hQ2.2).2.1
        have hQeq : Q1 = Q2 := by
          have := congrArg (fun y : Σ _ : ℕ, Σ BQ : Polynomial F × Polynomial F, Polynomial F × Polynomial F => y.2.1.2) heq
          exact this
        have hCeq : C1 = C2 := by
          have := congrArg (fun y : Σ _ : ℕ, Σ BQ : Polynomial F × Polynomial F, Polynomial F × Polynomial F => y.2.2.1) heq
          exact this
        have hZeq : f1 /ₘ Q1 = f2 /ₘ Q2 := by
          have := congrArg (fun y : Σ _ : ℕ, Σ BQ : Polynomial F × Polynomial F, Polynomial F × Polynomial F => y.2.2.2) heq
          exact this
        have hfeq : f1 = f2 := by rw [← hZ1, ← hZ2, hZeq, hQeq]
        subst hCeq hQeq hfeq
        rfl
      · intro y hy
        rcases y with ⟨k, ⟨B, Q⟩, ⟨C, Z⟩⟩
        simp only [RHS_set, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_product] at hy
        obtain ⟨hk, ⟨⟨⟨hB, hQ⟩, hBQ, hBQN⟩, ⟨⟨hC, hZ⟩, hBC, hZN⟩⟩⟩ := hy
        obtain ⟨hBm, hBd⟩ := (mem_monics B (d - j)).mp hB
        obtain ⟨hQm, hQd⟩ := (mem_monics Q k).mp hQ
        obtain ⟨hCm, hCd⟩ := (mem_monics C j).mp hC
        obtain ⟨hZm, hZd⟩ := (mem_monics Z (n - k)).mp hZ
        let f := Q * Z
        have hfm : f.Monic := hQm.mul hZm
        have hfd : f.natDegree = n := by
          rw [natDegree_mul hQm.ne_zero hZm.ne_zero, hQd, hZd]; omega
        have hfmem : f ∈ monics F n := (mem_monics f n).mpr ⟨hfm, hfd⟩
        have hQN : IsCoprime Q N := (IsCoprime.mul_left_iff.mp hBQN).2
        have hBN : IsCoprime B N := (IsCoprime.mul_left_iff.mp hBQN).1
        have hfN : IsCoprime f N := hQN.mul_left hZN
        have hCdiv : C ∣ N - f := ⟨B, by linear_combination -hBC⟩
        have hCN : IsCoprime C N := by
          obtain ⟨u, v, huv⟩ := hfN
          exact ⟨-u * B, u + v, by linear_combination huv - u * hBC⟩
        have hQdiv : Q ∈ (monicDivisors f).filter (fun Q => Q.natDegree ≤ M) :=
          Finset.mem_filter.mpr ⟨(mem_monicDivisors hfm.ne_zero).mpr ⟨hQm, dvd_mul_right Q Z⟩, by omega⟩
        have hZ_div : f /ₘ Q = Z := by
          have hinfo := (monic_divByMonic_of_dvd hfm hQm (dvd_mul_right Q Z)).2.1
          exact mul_left_cancel₀ hQm.ne_zero hinfo
        have hB_div : (N - f) /ₘ C = B := by
          have hlt : f.natDegree < N.natDegree := by rw [hfd, hNd]; dsimp [n]; omega
          have hgm : (N - f).Monic := hNm.sub_of_left (degree_lt_degree hlt)
          have hinfo := (monic_divByMonic_of_dvd hgm hCm hCdiv).2.1
          exact mul_left_cancel₀ hCm.ne_zero (hinfo.trans (by linear_combination -hBC))
        refine ⟨⟨C, f, Q⟩, ?_, ?_⟩
        · simp only [LHS_set, Finset.mem_sigma, Finset.mem_filter]
          exact ⟨⟨hC, hCN⟩, ⟨⟨hfmem, hCdiv, hfN⟩, Finset.mem_filter.mp hQdiv⟩⟩
        · simp only [hQd, hB_div, hZ_div]
      · intro _ _; rfl

    have hswitch : (∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
        polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) =
        - (∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N),
              ∑ Q ∈ (monicDivisors f).filter (fun Q => Q.natDegree ≤ n / 2),
                polyMu Q * (Q.natDegree : ℝ))
        - (∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N),
              ∑ Q ∈ (monicDivisors f).filter (fun Q => Q.natDegree ≤ (n - 1) / 2),
                polyMu (f /ₘ Q) * ((n - Q.natDegree : ℕ) : ℝ)) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro C _
      rw [← mul_neg, ← mul_sub, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro f hf
      obtain ⟨hfm, hfd⟩ := (mem_monics f n).mp (Finset.mem_filter.mp hf).1
      have hsw := weight_divisor_switch hfm hfd (by dsimp [n]; omega)
      linarith
    rw [hswitch]
    rw [hreindex_half (n / 2) le_rfl (fun Q _ _ => polyMu Q * (Q.natDegree : ℝ)) (fun _ _ _ => rfl)]
    rw [hreindex_half ((n - 1) / 2) (by omega) (fun Q _ Z => polyMu Z * ((n - Q.natDegree : ℕ) : ℝ)) (fun _ _ _ => rfl)]

    have hS1 : |∑ k ∈ Finset.range (n / 2 + 1),
        ∑ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
          (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
          ∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
            polyMu CZ.1 * (polyMu BQ.2 * (BQ.2.natDegree : ℝ))| ≤
        (d : ℝ) ^ 2 * q ^ 3 * (10 : ℝ) ^ (6 * d) * q ^ ((11 : ℝ) * d / 12) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ Finset.range (n / 2 + 1),
            |∑ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
              (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
              ∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
                polyMu CZ.1 * (polyMu BQ.2 * (BQ.2.natDegree : ℝ))|
          ≤ ∑ _k ∈ Finset.range (n / 2 + 1),
              (d : ℝ) * (q ^ 3 * (10 : ℝ) ^ (6 * d) * q ^ ((11 : ℝ) * d / 12)) := by
            apply Finset.sum_le_sum
            intro k hk
            have hkle : k ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hinner : ∀ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
                (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
                |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                  (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
                  polyMu CZ.1 * (polyMu BQ.2 * (BQ.2.natDegree : ℝ))| ≤
                (d : ℝ) * |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                  (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N), polyMu CZ.1| := by
              intro BQ hBQ
              have hQd : BQ.2.natDegree = k :=
                ((mem_monics BQ.2 k).mp (Finset.mem_product.mp (Finset.mem_filter.mp hBQ).1).2).2
              rw [← Finset.sum_mul, abs_mul, abs_mul, hQd, show |(k : ℝ)| = (k : ℝ) from abs_of_nonneg (Nat.cast_nonneg k)]
              calc |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                      (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N), polyMu CZ.1| *
                    (|polyMu BQ.2| * (k : ℝ))
                  ≤ |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                      (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N), polyMu CZ.1| *
                    (1 * (d : ℝ)) := by
                    gcongr
                    · exact abs_polyMu_le_one BQ.2
                    · exact_mod_cast (show k ≤ d by dsimp [n] at *; omega)
                _ = _ := by ring
            refine (Finset.sum_le_sum hinner).trans ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hblock j k hjlo hjhi hkle).1 (by positivity)
        _ = ((n / 2 + 1 : ℕ) : ℝ) * ((d : ℝ) * (q ^ 3 * (10 : ℝ) ^ (6 * d) * q ^ ((11 : ℝ) * d / 12))) := by simp
        _ ≤ (d : ℝ) * ((d : ℝ) * (q ^ 3 * (10 : ℝ) ^ (6 * d) * q ^ ((11 : ℝ) * d / 12))) := by
            gcongr; exact_mod_cast (show n / 2 + 1 ≤ d by dsimp [n]; omega)
        _ = _ := by ring
    have hS2 : |∑ k ∈ Finset.range ((n - 1) / 2 + 1),
        ∑ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
          (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
          ∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
            polyMu CZ.1 * (polyMu CZ.2 * ((n - BQ.2.natDegree : ℕ) : ℝ))| ≤
        (d : ℝ) ^ 2 * q ^ 3 * (10 : ℝ) ^ (6 * d) * q ^ ((11 : ℝ) * d / 12) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
            |∑ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
              (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
              ∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
                polyMu CZ.1 * (polyMu CZ.2 * ((n - BQ.2.natDegree : ℕ) : ℝ))|
          ≤ ∑ _k ∈ Finset.range ((n - 1) / 2 + 1),
              (d : ℝ) * (q ^ 3 * (10 : ℝ) ^ (6 * d) * q ^ ((11 : ℝ) * d / 12)) := by
            apply Finset.sum_le_sum
            intro k hk
            have hkle : k ≤ n / 2 := by
              have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hinner : ∀ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
                (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
                |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                  (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
                  polyMu CZ.1 * (polyMu CZ.2 * ((n - BQ.2.natDegree : ℕ) : ℝ))| ≤
                (d : ℝ) * |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                  (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
                  polyMu CZ.1 * polyMu CZ.2| := by
              intro BQ hBQ
              have hQd : BQ.2.natDegree = k :=
                ((mem_monics BQ.2 k).mp (Finset.mem_product.mp (Finset.mem_filter.mp hBQ).1).2).2
              have hfactor : (∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                  (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
                  polyMu CZ.1 * (polyMu CZ.2 * ((n - BQ.2.natDegree : ℕ) : ℝ))) =
                  ((n - k : ℕ) : ℝ) * ∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                    (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
                    polyMu CZ.1 * polyMu CZ.2 := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro CZ _; rw [hQd]; ring
              rw [hfactor, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              gcongr
              exact_mod_cast (show n - k ≤ d by dsimp [n]; omega)
            refine (Finset.sum_le_sum hinner).trans ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hblock j k hjlo hjhi hkle).2 (by positivity)
        _ = (((n - 1) / 2 + 1 : ℕ) : ℝ) * ((d : ℝ) * (q ^ 3 * (10 : ℝ) ^ (6 * d) * q ^ ((11 : ℝ) * d / 12))) := by simp
        _ ≤ (d : ℝ) * ((d : ℝ) * (q ^ 3 * (10 : ℝ) ^ (6 * d) * q ^ ((11 : ℝ) * d / 12))) := by
            gcongr; exact_mod_cast (show (n - 1) / 2 + 1 ≤ d by dsimp [n]; omega)
        _ = _ := by ring
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    exact (add_le_add hS1 hS2).trans_eq (by ring)

  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ Finset.Icc (K + 1) d, |(j : ℝ) *
          ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f|
      ≤ ∑ _j ∈ Finset.Icc (K + 1) d,
          (d : ℝ) * (2 * (d : ℝ) ^ 2 * q ^ 3 * (10 : ℝ) ^ (6 * d) * q ^ ((11 : ℝ) * d / 12)) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
        exact mul_le_mul (by exact_mod_cast (Finset.mem_Icc.mp hj).2) (hj_bound j hj)
          (abs_nonneg _) (by positivity)
    _ = ((Finset.Icc (K + 1) d).card : ℝ) *
          ((d : ℝ) * (2 * (d : ℝ) ^ 2 * q ^ 3 * (10 : ℝ) ^ (6 * d) * q ^ ((11 : ℝ) * d / 12))) := by simp
    _ ≤ (d : ℝ) * ((d : ℝ) * (2 * (d : ℝ) ^ 2 * q ^ 3 * (10 : ℝ) ^ (6 * d) * q ^ ((11 : ℝ) * d / 12))) := by
        gcongr
        exact_mod_cast (show (Finset.Icc (K + 1) d).card ≤ d by rw [Nat.card_Icc]; omega)
    _ = 2 * q ^ 3 * ((d : ℝ) ^ 4 * (10 : ℝ) ^ (6 * d) * q ^ ((11 : ℝ) * d / 12)) := by ring
    _ ≤ 2 * q ^ 3 * q ^ ((23 : ℝ) * d / 24) := by
        gcongr
        exact absorb_prefactors hq d






set_option maxRecDepth 4096 in
theorem target_of_sawin_and_affine_mobius
    (hSawin : SawinShortDivisorEstimate)
    (hMob : AffineMobiusEstimate) : Target := by
  classical
  intro F instF instFin q hodd hq
  obtain ⟨C₁, hC₁pos, hSawinF⟩ := hSawin F hodd hq
  let C : ℝ := max ((24 : ℝ) ^ 2 + (2 : ℝ) ^ 24) (1 + 1 + C₁ + 16 + 2 * (q : ℝ) ^ 3)
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hCpos, ?_⟩
  intro d hd N hN
  have hN' : N ∈ monics F d := hN
  obtain ⟨hNm, hNd⟩ := (mem_monics N d).mp hN'
  have hq3 : 3 ≤ Fintype.card F := by omega
  have hq9 : 9 ≤ Fintype.card F := by omega
  have hqR : (10 : ℝ) ^ 200 < (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := lt_trans (by positivity) hqR
  have hq1 : 1 ≤ (q : ℝ) := by linarith

  change |(∑ f ∈ monics F (d - 1), weight f * weight (N - f)) -
      (q : ℝ) ^ (d - 1) * ∏' p : Polynomial F, localFactor N p| ≤
    C * (q : ℝ) ^ ((23 : ℝ) * d / 24)
  by_cases hd24 : d ≤ 24
  ·                                                                                 
    have hq_small : (q : ℝ) ^ (d - 1) ≤ (q : ℝ) ^ ((23 : ℝ) * d / 24) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hq1
      have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ d)
      have h2 : (d : ℝ) ≤ 24 := by exact_mod_cast hd24
      linarith
    have hsum_le : |∑ f ∈ monics F (d - 1), weight f * weight (N - f)| ≤ (24 : ℝ) ^ 2 * (q : ℝ) ^ (d - 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ f ∈ monics F (d - 1), |weight f * weight (N - f)|
          ≤ ∑ _f ∈ monics F (d - 1), (24 : ℝ) ^ 2 := by
            apply Finset.sum_le_sum
            intro f hf
            obtain ⟨hfm, hfd⟩ := (mem_monics f (d - 1)).mp hf
            have hlt : f.natDegree < N.natDegree := by omega
            have hgd : (N - f).natDegree = d := (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hNd
            have hw (g : Polynomial F) : 0 ≤ weight g ∧ weight g ≤ g.natDegree := by
              unfold weight
              split_ifs with h
              · obtain ⟨k, _, _, hk, he⟩ := Classical.choose_spec h
                refine ⟨by positivity, ?_⟩
                have hdeg := congrArg natDegree he
                rw [natDegree_pow] at hdeg
                exact_mod_cast (show (Classical.choose h).natDegree ≤ g.natDegree by
                  calc (Classical.choose h).natDegree = 1 * (Classical.choose h).natDegree := by simp
                    _ ≤ k * (Classical.choose h).natDegree := Nat.mul_le_mul_right _ hk
                    _ = g.natDegree := hdeg.symm)
              · simp
            obtain ⟨hf0, hfu⟩ := hw f
            obtain ⟨hg0, hgu⟩ := hw (N - f)
            rw [abs_of_nonneg (mul_nonneg hf0 hg0), sq]
            exact mul_le_mul (hfu.trans (by rw [hfd]; exact_mod_cast (show d - 1 ≤ 24 by omega)))
              (hgu.trans (by rw [hgd]; exact_mod_cast hd24)) hg0 (by norm_num)
        _ = ((monics F (d - 1)).card : ℝ) * (24 : ℝ) ^ 2 := by simp
        _ = (24 : ℝ) ^ 2 * (q : ℝ) ^ (d - 1) := by rw [card_monics]; push_cast; ring
    have hsing_le : |(q : ℝ) ^ (d - 1) * ∏' p : Polynomial F, localFactor N p| ≤
        (2 : ℝ) ^ 24 * (q : ℝ) ^ (d - 1) := by
      have hpos := singular_positive hNm.ne_zero hq3
      rw [abs_of_nonneg (mul_nonneg (by positivity) hpos.le)]
      have hS_le : ∏' p : Polynomial F, localFactor N p ≤ (2 : ℝ) ^ d := by
        rw [(singular_hasProd hNm.ne_zero hq3).tprod_eq]
        have hbase_le : ∏' p : Polynomial F, baseFactor p ≤ 1 := by
          apply le_of_tendsto (baseFactor_hasProd hq3).multipliable.hasProd
          filter_upwards with s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert p s hp ih =>
            rw [Finset.prod_insert hp]
            have hbp : 0 ≤ baseFactor p := (baseFactor_pos hq3 p).le
            have hb1 : baseFactor p ≤ 1 := by
              unfold baseFactor; split_ifs; exact sub_le_self _ (by positivity); rfl
            exact (mul_le_mul_of_nonneg_left ih hbp).trans (by simpa using hb1)
        have hboost_le : ∏ p ∈ primeDivisors N, divisorBoost p ≤ (2 : ℝ) ^ d := by
          have h1 : ∏ p ∈ primeDivisors N, divisorBoost p ≤ (2 : ℝ) ^ (primeDivisors N).card := by
            have hbound : ∀ p ∈ primeDivisors N, 0 ≤ divisorBoost p ∧ divisorBoost p ≤ 2 := by
              intro p hp
              have hpi := ((mem_primeDivisors hNm.ne_zero).mp hp).2.1
              have hpdeg : 1 ≤ p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hpi)
              have hx : (3 : ℝ) ≤ (Fintype.card F : ℝ) ^ p.natDegree := by
                calc (3 : ℝ) ≤ (Fintype.card F : ℝ) ^ 1 := by simpa using (show (3 : ℝ) ≤ q by linarith)
                  _ ≤ _ := pow_le_pow_right₀ hq1 hpdeg
              unfold divisorBoost
              exact ⟨div_nonneg (by linarith) (by linarith), (div_le_iff₀ (by linarith)).mpr (by linarith)⟩
            clear hbase_le
            generalize primeDivisors N = S at hbound ⊢
            induction S using Finset.induction_on with
            | empty => simp
            | @insert p s hp ih =>
              rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, pow_succ']
              have hps := hbound p (Finset.mem_insert_self p s)
              have ih' := ih (fun r hr => hbound r (Finset.mem_insert_of_mem hr))
              have hnn : 0 ≤ ∏ r ∈ s, divisorBoost r :=
                Finset.prod_nonneg (fun r hr => (hbound r (Finset.mem_insert_of_mem hr)).1)
              exact mul_le_mul hps.2 ih' hnn (by norm_num)
          exact h1.trans (pow_le_pow_right₀ (by norm_num) ((card_primeDivisors_le hNm.ne_zero).trans hNd.le))
        have hboost_nonneg : 0 ≤ ∏ p ∈ primeDivisors N, divisorBoost p := by
          apply Finset.prod_nonneg
          intro p hp
          have hpi := ((mem_primeDivisors hNm.ne_zero).mp hp).2.1
          have hpdeg : 1 ≤ p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hpi)
          have hx : (3 : ℝ) ≤ (Fintype.card F : ℝ) ^ p.natDegree := by
            calc (3 : ℝ) ≤ (Fintype.card F : ℝ) ^ 1 := by simpa using (show (3 : ℝ) ≤ q by linarith)
              _ ≤ _ := pow_le_pow_right₀ hq1 hpdeg
          unfold divisorBoost
          exact div_nonneg (by linarith) (by linarith)
        exact (mul_le_mul_of_nonneg_right hbase_le hboost_nonneg).trans (by simpa using hboost_le)
      calc (q : ℝ) ^ (d - 1) * ∏' p : Polynomial F, localFactor N p
          ≤ (q : ℝ) ^ (d - 1) * (2 : ℝ) ^ d := mul_le_mul_of_nonneg_left hS_le (by positivity)
        _ ≤ (q : ℝ) ^ (d - 1) * (2 : ℝ) ^ 24 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hd24) (by positivity)
        _ = (2 : ℝ) ^ 24 * (q : ℝ) ^ (d - 1) := by ring
    calc |(∑ f ∈ monics F (d - 1), weight f * weight (N - f)) -
            (q : ℝ) ^ (d - 1) * ∏' p : Polynomial F, localFactor N p|
        ≤ |∑ f ∈ monics F (d - 1), weight f * weight (N - f)| +
            |(q : ℝ) ^ (d - 1) * ∏' p : Polynomial F, localFactor N p| := abs_sub _ _
      _ ≤ (24 : ℝ) ^ 2 * (q : ℝ) ^ (d - 1) + (2 : ℝ) ^ 24 * (q : ℝ) ^ (d - 1) := add_le_add hsum_le hsing_le
      _ = ((24 : ℝ) ^ 2 + (2 : ℝ) ^ 24) * (q : ℝ) ^ (d - 1) := by ring
      _ ≤ C * (q : ℝ) ^ ((23 : ℝ) * d / 24) :=
          mul_le_mul (le_max_left _ _) hq_small (by positivity) hCpos.le
  ·                                                         
    have hd25 : 25 ≤ d := by omega
    let n := d - 1
    let K := 5 * n / 6
    have hK_le : K ≤ d := by dsimp [K, n]; omega

    have hnoncop : |(∑ f ∈ monics F n, weight f * weight (N - f)) - coprimeGoldbachSum N n| ≤
        (q : ℝ) ^ ((23 : ℝ) * d / 24) := by
      have hsplit_cop : ∑ f ∈ monics F n, weight f * weight (N - f) =
          coprimeGoldbachSum N n +
            ∑ f ∈ (monics F n).filter (fun f => ¬IsCoprime f N), weight f * weight (N - f) := by
        unfold coprimeGoldbachSum
        exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hsplit_cop, add_sub_cancel_left]
      have hfilt_eq : (monics F n).filter (fun f => ¬IsCoprime f N) =
          (monics F n).filter (fun f => ¬IsCoprime f (N - f)) := by
        ext f
        simp only [Finset.mem_filter]
        refine and_congr_right (fun _ => not_congr ?_)
        constructor
        · rintro ⟨u, v, huv⟩; exact ⟨u + v, v, by linear_combination huv⟩
        · rintro ⟨u, v, huv⟩; exact ⟨u - v, v, by linear_combination huv⟩
      rw [hfilt_eq]
      have hnn : 0 ≤ ∑ f ∈ (monics F n).filter (fun f => ¬IsCoprime f (N - f)), weight f * weight (N - f) := by
        apply Finset.sum_nonneg
        intro f _
        have hw0 (g : Polynomial F) : 0 ≤ weight g := by unfold weight; split_ifs <;> positivity
        exact mul_nonneg (hw0 f) (hw0 (N - f))
      rw [abs_of_nonneg hnn]
      have hle1 := noncoprime_contribution_le_one (n := n) (by dsimp [n]; omega)
        (by rw [hNd]; dsimp [n]; omega) (monics F n) (fun f hf => ((mem_monics f n).mp hf).2)
      exact hle1.trans (Real.one_le_rpow hq1 (by positivity))

    have hsplit_K : coprimeGoldbachSum N n =
        (- ∑ j ∈ Finset.Icc 1 K, (j : ℝ) *
            ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
              polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) -
        (∑ j ∈ Finset.Icc (K + 1) d, (j : ℝ) *
            ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
              polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) := by
      rw [coprime_goldbach_eq_divisor_sum hd hN']
      have hIcc_union : Finset.Icc 1 d = Finset.Icc 1 K ∪ Finset.Icc (K + 1) d := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hIcc_disj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) d) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
      rw [hIcc_union, Finset.sum_union hIcc_disj]
      ring

    let shortSum : ℝ := - ∑ j ∈ Finset.Icc 1 K, (j : ℝ) *
      ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
        polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f
    let mainApprox : ℝ := (q : ℝ) ^ n * (- ∑ j ∈ Finset.Icc 1 K, (j : ℝ) * coprimeMuPhiSum N j)
    have hshort_err : |shortSum - mainApprox| ≤ (1 + C₁) * (q : ℝ) ^ ((23 : ℝ) * d / 24) := by
      have hdiff_eq : shortSum - mainApprox =
          - ∑ j ∈ Finset.Icc 1 K, (j : ℝ) *
              ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
                polyMu C *
                  ((∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) -
                    (q : ℝ) ^ n / polyPhi C) := by
        dsimp [shortSum, mainApprox, coprimeMuPhiSum]
        rw [mul_neg, Finset.mul_sum]
        rw [show -(∑ j ∈ Finset.Icc 1 K, (j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) -
            -(∑ j ∈ Finset.Icc 1 K, (q : ℝ) ^ n * ((j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
              polyMu C / polyPhi C)) =
            -(∑ j ∈ Finset.Icc 1 K, ((j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
              polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f -
              (q : ℝ) ^ n * ((j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
                polyMu C / polyPhi C))) by rw [Finset.sum_sub_distrib]; ring]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [show (q : ℝ) ^ n * ((j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C / polyPhi C) =
            (j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
              polyMu C * ((q : ℝ) ^ n / polyPhi C) by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro C _; ring]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro C _; ring
      rw [hdiff_eq, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hj_short : ∀ j ∈ Finset.Icc 1 K,
          |(j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C * ((∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) -
              (q : ℝ) ^ n / polyPhi C)| ≤
          (1 + C₁) * ((d : ℝ) ^ 3 * (10 : ℝ) ^ (6 * d) * (q : ℝ) ^ ((11 : ℝ) * d / 12)) := by
        intro j hj
        obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.mp hj
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
        have hC_bound : ∀ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            |polyMu C * ((∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) -
              (q : ℝ) ^ n / polyPhi C)| ≤
            (d : ℝ) ^ 2 + C₁ * (352 * Real.exp 1) ^ (n - j) * (q : ℝ) ^ (((n - j : ℕ) : ℝ) / 2) := by
          intro C hC
          obtain ⟨hCm, hCN⟩ := Finset.mem_filter.mp hC
          by_cases hsq : Squarefree C
          · rw [abs_mul]
            have hmu1 : |polyMu C| ≤ 1 := abs_polyMu_le_one C
            have hres_split : (∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) =
                (∑ f ∈ (monics F n).filter (fun f => C ∣ N - f), weight f) -
                  ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ ¬IsCoprime f N), weight f := by
              have h1 : ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f), weight f =
                  (∑ f ∈ ((monics F n).filter (fun f => C ∣ N - f)).filter (fun f => IsCoprime f N), weight f) +
                  ∑ f ∈ ((monics F n).filter (fun f => C ∣ N - f)).filter (fun f => ¬IsCoprime f N), weight f :=
                (Finset.sum_filter_add_sum_filter_not _ _ _).symm
              have hf1 : ((monics F n).filter (fun f => C ∣ N - f)).filter (fun f => IsCoprime f N) =
                  (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N) := by
                ext f; simp only [Finset.mem_filter]; tauto
              have hf2 : ((monics F n).filter (fun f => C ∣ N - f)).filter (fun f => ¬IsCoprime f N) =
                  (monics F n).filter (fun f => C ∣ N - f ∧ ¬IsCoprime f N) := by
                ext f; simp only [Finset.mem_filter]; tauto
              rw [hf1, hf2] at h1
              linarith
            have htrim_nn : 0 ≤ ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ ¬IsCoprime f N), weight f :=
              Finset.sum_nonneg (fun f _ => by unfold weight; split_ifs <;> positivity)
            have htrim := noncoprime_residue_weight_le hd hN' C
            have hsaw := hSawinF d hd25 N hN' j hj1 hjK C hCm hCN hsq
            have herr : |(∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) -
                (q : ℝ) ^ n / polyPhi C| ≤
                (d : ℝ) ^ 2 + C₁ * (352 * Real.exp 1) ^ (n - j) * (q : ℝ) ^ (((n - j : ℕ) : ℝ) / 2) := by
              rw [hres_split]
              have hre : (∑ f ∈ (monics F n).filter (fun f => C ∣ N - f), weight f) -
                  (∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ ¬IsCoprime f N), weight f) -
                  (q : ℝ) ^ n / polyPhi C =
                  ((∑ f ∈ (monics F n).filter (fun f => C ∣ N - f), weight f) - (q : ℝ) ^ n / polyPhi C) -
                  (∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ ¬IsCoprime f N), weight f) := by ring
              rw [hre]
              calc |_ - _| ≤ |_| + |_| := abs_sub _ _
                _ = |_| + (∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ ¬IsCoprime f N), weight f) := by
                    rw [abs_of_nonneg htrim_nn]
                _ ≤ C₁ * (352 * Real.exp 1) ^ (n - j) * (q : ℝ) ^ (((n - j : ℕ) : ℝ) / 2) + (d : ℝ) ^ 2 :=
                    (add_le_add hsaw htrim)
                _ = _ := by ring
            exact (mul_le_mul_of_nonneg_right hmu1 (abs_nonneg _)).trans (by simpa using herr)
          · rw [polyMu_eq_zero_of_not_squarefree hsq, zero_mul, abs_zero]
            positivity
        have hsumC : |∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C * ((∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) -
              (q : ℝ) ^ n / polyPhi C)| ≤
            (q : ℝ) ^ j * ((d : ℝ) ^ 2 + C₁ * (352 * Real.exp 1) ^ (n - j) * (q : ℝ) ^ (((n - j : ℕ) : ℝ) / 2)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc _ ≤ ∑ _C ∈ (monics F j).filter (fun C => IsCoprime C N),
                ((d : ℝ) ^ 2 + C₁ * (352 * Real.exp 1) ^ (n - j) * (q : ℝ) ^ (((n - j : ℕ) : ℝ) / 2)) :=
                Finset.sum_le_sum hC_bound
            _ = (((monics F j).filter (fun C => IsCoprime C N)).card : ℝ) *
                  ((d : ℝ) ^ 2 + C₁ * (352 * Real.exp 1) ^ (n - j) * (q : ℝ) ^ (((n - j : ℕ) : ℝ) / 2)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (q : ℝ) ^ j * _ := by
                gcongr
                have hc : ((monics F j).filter (fun C => IsCoprime C N)).card ≤ Fintype.card F ^ j :=
                  (Finset.card_filter_le _ _).trans (card_monics_le j)
                exact_mod_cast hc
        have hqj_le : (q : ℝ) ^ j ≤ (q : ℝ) ^ ((11 : ℝ) * d / 12) := by
          rw [← Real.rpow_natCast]
          apply Real.rpow_le_rpow_of_exponent_le hq1
          have : 12 * j ≤ 11 * d := by dsimp [K, n] at *; omega
          have : 12 * (j : ℝ) ≤ 11 * (d : ℝ) := by exact_mod_cast this
          linarith
        have hqnj_le : (q : ℝ) ^ j * (q : ℝ) ^ (((n - j : ℕ) : ℝ) / 2) ≤ (q : ℝ) ^ ((11 : ℝ) * d / 12) := by
          rw [← Real.rpow_natCast (q : ℝ) j, ← Real.rpow_add hq0]
          apply Real.rpow_le_rpow_of_exponent_le hq1
          have h1 : 12 * (n + j) ≤ 22 * d := by dsimp [K, n] at *; omega
          have h2 : ((n - j : ℕ) : ℝ) + (j : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by dsimp [K, n] at *; omega)
          have h3 : 12 * ((n : ℝ) + (j : ℝ)) ≤ 22 * (d : ℝ) := by exact_mod_cast h1
          linarith
        have h352_le : (352 * Real.exp 1) ^ (n - j) ≤ (10 : ℝ) ^ (6 * d) := by
          have he : 352 * Real.exp 1 ≤ (10 : ℝ) ^ 6 := by
            have he1 : Real.exp 1 ≤ 3 := (le_of_lt Real.exp_one_lt_d9).trans (by norm_num)
            linarith
          calc (352 * Real.exp 1) ^ (n - j)
              ≤ ((10 : ℝ) ^ 6) ^ (n - j) := pow_le_pow_left₀ (by positivity) he _
            _ ≤ ((10 : ℝ) ^ 6) ^ d := pow_le_pow_right₀ (by norm_num) (by dsimp [n]; omega)
            _ = (10 : ℝ) ^ (6 * d) := (pow_mul _ _ _).symm
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
        have h10_ge : (1 : ℝ) ≤ (10 : ℝ) ^ (6 * d) := one_le_pow₀ (by norm_num)
        calc (j : ℝ) * |∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
              polyMu C * ((∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) -
                (q : ℝ) ^ n / polyPhi C)|
            ≤ (d : ℝ) * ((q : ℝ) ^ j * ((d : ℝ) ^ 2 + C₁ * (352 * Real.exp 1) ^ (n - j) * (q : ℝ) ^ (((n - j : ℕ) : ℝ) / 2))) := by
              exact mul_le_mul (by exact_mod_cast (hjK.trans hK_le)) hsumC (abs_nonneg _) (by positivity)
          _ = (d : ℝ) ^ 3 * (q : ℝ) ^ j +
              C₁ * ((d : ℝ) * (352 * Real.exp 1) ^ (n - j) * ((q : ℝ) ^ j * (q : ℝ) ^ (((n - j : ℕ) : ℝ) / 2))) := by ring
          _ ≤ (d : ℝ) ^ 3 * ((10 : ℝ) ^ (6 * d) * (q : ℝ) ^ ((11 : ℝ) * d / 12)) +
              C₁ * ((d : ℝ) ^ 3 * (10 : ℝ) ^ (6 * d) * (q : ℝ) ^ ((11 : ℝ) * d / 12)) := by
              apply add_le_add
              · calc (d : ℝ) ^ 3 * (q : ℝ) ^ j
                    ≤ (d : ℝ) ^ 3 * (q : ℝ) ^ ((11 : ℝ) * d / 12) := mul_le_mul_of_nonneg_left hqj_le (by positivity)
                  _ = (d : ℝ) ^ 3 * (1 * (q : ℝ) ^ ((11 : ℝ) * d / 12)) := by ring
                  _ ≤ (d : ℝ) ^ 3 * ((10 : ℝ) ^ (6 * d) * (q : ℝ) ^ ((11 : ℝ) * d / 12)) := by gcongr
              · apply mul_le_mul_of_nonneg_left _ hC₁pos.le
                have hd3 : (d : ℝ) ≤ (d : ℝ) ^ 3 := by
                  calc (d : ℝ) = (d : ℝ) ^ 1 := by simp
                    _ ≤ (d : ℝ) ^ 3 := pow_le_pow_right₀ hd1 (by decide)
                exact mul_le_mul (mul_le_mul hd3 h352_le (by positivity) (by positivity))
                  hqnj_le (by positivity) (by positivity)
          _ = (1 + C₁) * ((d : ℝ) ^ 3 * (10 : ℝ) ^ (6 * d) * (q : ℝ) ^ ((11 : ℝ) * d / 12)) := by ring
      calc ∑ j ∈ Finset.Icc 1 K, |(j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
              polyMu C * ((∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) -
                (q : ℝ) ^ n / polyPhi C)|
          ≤ ∑ _j ∈ Finset.Icc 1 K, (1 + C₁) * ((d : ℝ) ^ 3 * (10 : ℝ) ^ (6 * d) * (q : ℝ) ^ ((11 : ℝ) * d / 12)) :=
            Finset.sum_le_sum hj_short
        _ = ((Finset.Icc 1 K).card : ℝ) * ((1 + C₁) * ((d : ℝ) ^ 3 * (10 : ℝ) ^ (6 * d) * (q : ℝ) ^ ((11 : ℝ) * d / 12))) := by simp
        _ ≤ (d : ℝ) * ((1 + C₁) * ((d : ℝ) ^ 3 * (10 : ℝ) ^ (6 * d) * (q : ℝ) ^ ((11 : ℝ) * d / 12))) := by
            gcongr; exact_mod_cast (show (Finset.Icc 1 K).card ≤ d by rw [Nat.card_Icc]; omega)
        _ = (1 + C₁) * ((d : ℝ) ^ 4 * (10 : ℝ) ^ (6 * d) * (q : ℝ) ^ ((11 : ℝ) * d / 12)) := by ring
        _ ≤ (1 + C₁) * (q : ℝ) ^ ((23 : ℝ) * d / 24) := by gcongr; exact absorb_prefactors hq d

    have hmain_err : |mainApprox - (q : ℝ) ^ n * ∏' p : Polynomial F, localFactor N p| ≤
        16 * (q : ℝ) ^ ((23 : ℝ) * d / 24) := by
      dsimp [mainApprox]
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ) ^ n)]
      have hss := singular_series_main_term_error hNm.ne_zero hq9 K
      rw [hNd] at hss
      have hq_exp : (q : ℝ) ^ n * (Real.sqrt (q : ℝ))⁻¹ ^ K ≤ (q : ℝ) ^ ((11 : ℝ) * d / 12) := by
        have hsqrt : (Real.sqrt (q : ℝ))⁻¹ ^ K = (q : ℝ) ^ (-(K : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hq0.le, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
          congr 1; ring
        rw [hsqrt, ← Real.rpow_natCast (q : ℝ) n, ← Real.rpow_add hq0]
        apply Real.rpow_le_rpow_of_exponent_le hq1
        have hK_lo : 12 * n - 6 * K ≤ 11 * d := by dsimp [K, n]; omega
        have hK_lo_R : 12 * (n : ℝ) - 6 * (K : ℝ) ≤ 11 * (d : ℝ) := by
          have : 12 * n ≤ 11 * d + 6 * K := by dsimp [K, n]; omega
          have h' : 12 * (n : ℝ) ≤ 11 * (d : ℝ) + 6 * (K : ℝ) := by exact_mod_cast this
          linarith
        linarith
      have h2d : ((K : ℝ) + 1) * (2 : ℝ) ^ d ≤ (d : ℝ) ^ 4 * (10 : ℝ) ^ (6 * d) := by
        have hK1 : (K : ℝ) + 1 ≤ (d : ℝ) ^ 4 := by
          have h1 : (K : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (show K + 1 ≤ d by dsimp [K, n]; omega)
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
          calc (K : ℝ) + 1 ≤ (d : ℝ) := h1
            _ = (d : ℝ) ^ 1 := by simp
            _ ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ hd1 (by decide)
        have h2 : (2 : ℝ) ^ d ≤ (10 : ℝ) ^ (6 * d) := by
          calc (2 : ℝ) ^ d ≤ ((10 : ℝ) ^ 6) ^ d := by gcongr; norm_num
            _ = (10 : ℝ) ^ (6 * d) := (pow_mul _ _ _).symm
        exact mul_le_mul hK1 h2 (by positivity) (by positivity)
      calc (q : ℝ) ^ n * |(-∑ j ∈ Finset.Icc 1 K, (j : ℝ) * coprimeMuPhiSum N j) -
            ∏' p : Polynomial F, localFactor N p|
          ≤ (q : ℝ) ^ n * (16 * ((K : ℝ) + 1) * (2 : ℝ) ^ d * (Real.sqrt (q : ℝ))⁻¹ ^ K) :=
            mul_le_mul_of_nonneg_left hss (by positivity)
        _ = 16 * (((K : ℝ) + 1) * (2 : ℝ) ^ d) * ((q : ℝ) ^ n * (Real.sqrt (q : ℝ))⁻¹ ^ K) := by ring
        _ ≤ 16 * ((d : ℝ) ^ 4 * (10 : ℝ) ^ (6 * d)) * (q : ℝ) ^ ((11 : ℝ) * d / 12) := by gcongr
        _ = 16 * ((d : ℝ) ^ 4 * (10 : ℝ) ^ (6 * d) * (q : ℝ) ^ ((11 : ℝ) * d / 12)) := by ring
        _ ≤ 16 * (q : ℝ) ^ ((23 : ℝ) * d / 24) := by gcongr; exact absorb_prefactors hq d

    have hlong_err := long_divisor_sum_bound hMob F hodd hq hd25 hN'

    have htotal : (∑ f ∈ monics F n, weight f * weight (N - f)) -
        (q : ℝ) ^ n * ∏' p : Polynomial F, localFactor N p =
        ((∑ f ∈ monics F n, weight f * weight (N - f)) - coprimeGoldbachSum N n) +
        (shortSum - mainApprox) +
        (mainApprox - (q : ℝ) ^ n * ∏' p : Polynomial F, localFactor N p) -
        (∑ j ∈ Finset.Icc (K + 1) d, (j : ℝ) *
          ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) := by
      dsimp [shortSum] at *; linarith [hsplit_K]
    rw [htotal]
    have htri : ∀ a b c e : ℝ, |a + b + c - e| ≤ |a| + |b| + |c| + |e| := by
      intro a b c e
      calc |a + b + c - e| ≤ |a + b + c| + |e| := abs_sub _ _
        _ ≤ |a + b| + |c| + |e| := by linarith [abs_add_le (a + b) c]
        _ ≤ |a| + |b| + |c| + |e| := by linarith [abs_add_le a b]
    refine (htri _ _ _ _).trans ?_
    have hsum_le : (1 + (1 + C₁) + 16 + 2 * (q : ℝ) ^ 3) * (q : ℝ) ^ ((23 : ℝ) * d / 24) ≤
        C * (q : ℝ) ^ ((23 : ℝ) * d / 24) := by
      gcongr
      exact (show 1 + (1 + C₁) + 16 + 2 * (q : ℝ) ^ 3 = 1 + 1 + C₁ + 16 + 2 * (q : ℝ) ^ 3 by ring).le.trans
        (le_max_right _ _)
    linarith


end
end PolynomialGoldbach

end
end
