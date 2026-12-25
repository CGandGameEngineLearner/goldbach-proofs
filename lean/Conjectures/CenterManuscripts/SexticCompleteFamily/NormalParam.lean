import Mathlib

/-! Parameter recovery for the sextic resultant family:
    from resultant(g, f) = 0 over an integrally closed domain B where d = 17*(2^N - 1) is a non-unit,
    recover the unique common root u in B dividing 8 with d | u - 7.
    Common-monic / normal-parameter skeleton adapted from
    CGandGameEngineLearner/goldbach-proofs at 6ac06bbbd (Apache-2.0). -/

open Polynomial

namespace SCF
noncomputable section

private lemma common_monic {B : Type} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    {g f : B[X]} (hg : g.Monic) (h0 : g.resultant f = 0) :
    ∃ a : B[X], a.Monic ∧ a ∣ g ∧ a ∣ f ∧ a.natDegree ≠ 0 ∧
      ∀ b : B[X], b.Monic → b ∣ g → b ∣ f → b ∣ a := by
  classical
  let j := algebraMap B (FractionRing B)
  have hj : Function.Injective j := IsFractionRing.injective B (FractionRing B)
  have h : ¬ IsCoprime (g.map j) (f.map j) := by
    intro hc
    apply resultant_ne_zero _ _ hc
    rw [natDegree_map_eq_of_injective hj, natDegree_map_eq_of_injective hj,
      resultant_map_map, h0, map_zero]
  let c := EuclideanDomain.gcd (g.map j) (f.map j)
  have hc : ¬ IsUnit c := fun hh => h (EuclideanDomain.gcd_isUnit_iff.mp hh)
  have h1 : c ∣ g.map j := EuclideanDomain.gcd_dvd_left _ _
  have h2 : c ∣ f.map j := EuclideanDomain.gcd_dvd_right _ _
  have hn : c ≠ 0 := ne_zero_of_dvd_ne_zero (hg.map j).ne_zero h1
  let d := c * C c.leadingCoeff⁻¹
  have hd : d.Monic := monic_mul_leadingCoeff_inv hn
  have hdc : d ∣ c := by
    refine ⟨C c.leadingCoeff, ?_⟩
    dsimp [d]
    rw [mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hn), C_1, mul_one]
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (FractionRing B) hg (hdc.trans h1)
  rw [hd, C_1, mul_one] at ha
  change a.map j = d at ha
  have am : a.Monic := Polynomial.monic_of_injective hj (ha.symm ▸ hd : (a.map j).Monic)
  refine ⟨a, am, (Polynomial.map_dvd_map j hj am).mp ?_, (Polynomial.map_dvd_map j hj am).mp ?_, ?_, ?_⟩
  · rw [show a.map j = d from ha]; exact hdc.trans h1
  · rw [show a.map j = d from ha]; exact hdc.trans h2
  · intro h0
    have au : a = 1 := by
      have ha0 : a.coeff 0 = 1 := by simpa [Monic, leadingCoeff, h0] using am
      rw [eq_C_of_natDegree_eq_zero h0, ha0, C_1]
    have d1 : d = 1 := by rw [← ha, au, Polynomial.map_one]
    apply hc
    apply isUnit_of_dvd_one
    exact ⟨C c.leadingCoeff⁻¹, d1.symm⟩
  · intro b hb hbg hbf
    apply (Polynomial.map_dvd_map j hj hb).mp
    rw [ha]
    exact dvd_mul_of_dvd_left (EuclideanDomain.dvd_gcd (Polynomial.map_dvd j hbg)
      (Polynomial.map_dvd j hbf)) _

private lemma normal_parameter {B : Type} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    {g f : B[X]} (hg : g.Monic) (h0 : g.resultant f = 0)
    {m r : B} (hn : ¬ IsUnit m) (q l k : B[X])
    (hid : l * f + k * g = X - C r + C m * q) :
    ∃! u : B, eval u f = 0 ∧ eval u g = 0 ∧ u ∣ eval 0 f ∧ m ∣ u - r := by
  obtain ⟨a, ha, ag, af, an, amax⟩ := common_monic hg h0
  have ad : a ∣ X - C r + C m * q := hid ▸ dvd_add (dvd_mul_of_dvd_right af l) (dvd_mul_of_dvd_right ag k)
  have adeg : a.natDegree = 1 := by
    by_contra he
    have hgt : (X - C r).degree < a.degree := degree_lt_degree (by rw [natDegree_X_sub_C]; omega)
    have hrem := (modByMonic_eq_zero_iff_dvd ha).mpr ad
    rw [add_modByMonic, (modByMonic_eq_self_iff ha).mpr hgt, C_mul', smul_modByMonic] at hrem
    have eq := congrArg (fun p : B[X] => p.coeff 1) hrem
    simp [smul_eq_C_mul] at eq
    apply hn
    apply isUnit_of_dvd_one
    refine ⟨-((q %ₘ a).coeff 1), ?_⟩
    linear_combination eq
  obtain ⟨u, hu⟩ : ∃ u : B, a = X - C u := by
    refine ⟨-(a.coeff 0), ?_⟩
    rw [map_neg, sub_neg_eq_add]
    exact ha.eq_X_add_C adeg
  rw [hu] at ag af ad amax
  have ht := (dvd_iff_isRoot.mp ad : eval u _ = 0)
  rw [IsRoot, eval_add, eval_sub, eval_X, eval_C, eval_mul, eval_C] at ht
  refine ⟨u, ⟨dvd_iff_isRoot.mp af, dvd_iff_isRoot.mp ag, ?_, ⟨-eval u q, ?_⟩⟩, ?_⟩
  · obtain ⟨w, hw⟩ := af
    refine ⟨-eval 0 w, ?_⟩
    simp [hw]
  · linear_combination ht
  · rintro v ⟨hvf, hvg, _, _⟩
    have h := amax (X - C v) (monic_X_sub_C v) (dvd_iff_isRoot.mpr hvg) (dvd_iff_isRoot.mpr hvf)
    simpa [IsRoot, sub_eq_zero] using dvd_iff_isRoot.mp h

/-! ## Arithmetic of d = 17 * (2^N - 1) -/

theorem not_dvd_mersenne {p N k : ℕ} [Fact p.Prime] (_hN : N.Prime)
    (h2k : (2 : ZMod p) ^ k = 1) (h2ne : (2 : ZMod p) ≠ 1) (hcop : Nat.Coprime N k) :
    ¬ (p : ℤ) ∣ (2 : ℤ) ^ N - 1 := by
  intro hd
  have h0 : (((2 : ℤ) ^ N - 1 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  push_cast at h0
  have h2N : (2 : ZMod p) ^ N = 1 := sub_eq_zero.mp h0
  have hdN : orderOf (2 : ZMod p) ∣ N := orderOf_dvd_iff_pow_eq_one.mpr h2N
  have hdk : orderOf (2 : ZMod p) ∣ k := orderOf_dvd_iff_pow_eq_one.mpr h2k
  have hd1 : orderOf (2 : ZMod p) ∣ 1 := by
    have hgcd := Nat.dvd_gcd hdN hdk
    rwa [hcop.gcd_eq_one] at hgcd
  have ho1 : orderOf (2 : ZMod p) = 1 := Nat.dvd_one.mp hd1
  exact h2ne (orderOf_eq_one_iff.mp ho1)

theorem d_coprime_prime {N p k : ℕ} (hp : p.Prime) (hN : N.Prime)
    (hp17 : ¬ (p : ℤ) ∣ 17)
    (h2k : (2 : ZMod p) ^ k = 1) (h2ne : (2 : ZMod p) ≠ 1) (hcop : Nat.Coprime N k) :
    IsCoprime (p : ℤ) (17 * ((2 : ℤ) ^ N - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpz : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  rw [hpz.coprime_iff_not_dvd]
  intro hd
  rcases hpz.dvd_or_dvd hd with h1 | h2
  · exact hp17 h1
  · exact not_dvd_mersenne hN h2k h2ne hcop h2

theorem d_coprime_two {N : ℕ} (hN : 1 ≤ N) : IsCoprime (2 : ℤ) (17 * ((2 : ℤ) ^ N - 1)) := by
  have hp : Prime (2 : ℤ) := Int.prime_two
  rw [hp.coprime_iff_not_dvd]
  intro hd
  rcases hp.dvd_or_dvd hd with h17 | hm
  · norm_num at h17
  · have h2N : (2 : ℤ) ∣ (2 : ℤ) ^ N := dvd_pow_self 2 (by omega)
    have h1 : (2 : ℤ) ∣ 1 := by
      obtain ⟨u, hu⟩ := h2N
      obtain ⟨v, hv⟩ := hm
      exact ⟨u - v, by linarith⟩
    norm_num at h1

theorem d_coprime_3 {N : ℕ} (hN : N.Prime) (h5 : 5 ≤ N) :
    IsCoprime (3 : ℤ) (17 * ((2 : ℤ) ^ N - 1)) :=
  d_coprime_prime (p := 3) (k := 2) (by decide) hN (by norm_num) (by decide) (by decide)
    ((hN.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))

theorem d_coprime_5 {N : ℕ} (hN : N.Prime) (h5 : 5 ≤ N) :
    IsCoprime (5 : ℤ) (17 * ((2 : ℤ) ^ N - 1)) :=
  d_coprime_prime (p := 5) (k := 4) (by decide) hN (by norm_num) (by decide) (by decide)
    ((hN.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))

theorem d_coprime_7 {N : ℕ} (hN : N.Prime) (h5 : 5 ≤ N) :
    IsCoprime (7 : ℤ) (17 * ((2 : ℤ) ^ N - 1)) :=
  d_coprime_prime (p := 7) (k := 3) (by decide) hN (by norm_num) (by decide) (by decide)
    ((hN.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))

theorem d_coprime_23 {N : ℕ} (hN : N.Prime) (h11 : N ≠ 11) :
    IsCoprime (23 : ℤ) (17 * ((2 : ℤ) ^ N - 1)) :=
  d_coprime_prime (p := 23) (k := 11) (by decide) hN (by norm_num) (by decide) (by decide)
    ((Nat.coprime_primes hN (by decide : Nat.Prime 11)).mpr h11)

theorem d_coprime_107 {N : ℕ} (hN : N.Prime) (h5 : 5 ≤ N) (h53 : N ≠ 53) :
    IsCoprime (107 : ℤ) (17 * ((2 : ℤ) ^ N - 1)) := by
  have h2 : Nat.Coprime N 2 :=
    (hN.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h53c : Nat.Coprime N 53 := (Nat.coprime_primes hN (by decide : Nat.Prime 53)).mpr h53
  have h106 : Nat.Coprime N 106 := by
    rw [show (106 : ℕ) = 2 * 53 by decide]
    exact h2.mul_right h53c
  exact d_coprime_prime (p := 107) (k := 106) (by decide) hN (by norm_num) (by decide) (by decide) h106

theorem d_coprime_bezout {N : ℕ} (hN : N.Prime) (h5 : 5 ≤ N) (h11 : N ≠ 11) (h53 : N ≠ 53) :
    IsCoprime (797364000 : ℤ) (17 * ((2 : ℤ) ^ N - 1)) := by
  rw [show (797364000 : ℤ) = 2 ^ 5 * 3 ^ 4 * 5 ^ 3 * 23 * 107 by norm_num]
  exact ((((d_coprime_two (by omega)).pow_left.mul_left
    (d_coprime_3 hN h5).pow_left).mul_left
    (d_coprime_5 hN h5).pow_left).mul_left
    (d_coprime_23 hN h11)).mul_left
    (d_coprime_107 hN h5 h53)

theorem sexticNormalParameter {B : Type} [CommRing B] [IsDomain B] [CharZero B]
    [IsIntegrallyClosed B] {N : ℕ} (hN : N.Prime) (h5 : 5 ≤ N) (h11 : N ≠ 11) (h53 : N ≠ 53)
    {a b : ℤ} (ha : (17 * ((2 : ℤ) ^ N - 1)) ∣ 7 * a - 45000)
    (hb : (17 * ((2 : ℤ) ^ N - 1)) ∣ 7 * b - 27000)
    (hn : ¬ IsUnit ((17 * ((2 : ℤ) ^ N - 1) : ℤ) : B)) (e : ℕ) (x y : B) :
    let d : ℤ := 17 * ((2 : ℤ) ^ N - 1)
    let U : B[X] := Polynomial.X
    let V : B[X] := (U - 1) * (U - 2)
    let g := V ^ 2 * (U ^ 2 + Polynomial.C ((d : B) * e) * U + 1) - Polynomial.C ((a : B) + d * x) * U
    let f := V ^ 3 - Polynomial.C ((b : B) + d * y) * U
    Polynomial.resultant g f = 0 →
    ∃! u : B, Polynomial.eval u f = 0 ∧ Polynomial.eval u g = 0 ∧ u ∣ 8 ∧ (d : B) ∣ u - 7 := by
  intro d U V g f hres
  have hgm : g.Monic := by
    unfold g V U
    have hm1 : (X - 1 : B[X]).Monic := by rw [← C_1]; exact monic_X_sub_C (1 : B)
    have hm2 : (X - 2 : B[X]).Monic := by rw [← C_ofNat]; exact monic_X_sub_C (2 : B)
    have hmV : ((X - 1 : B[X]) * (X - 2)).Monic := hm1.mul hm2
    have hmQ : (X ^ 2 + C ((d : B) * e) * X + 1 : B[X]).Monic := by
      have hm12 : (X ^ 2 + C ((d : B) * e) * X : B[X]).Monic := by
        apply (monic_X_pow 2).add_of_left
        rw [degree_X_pow]
        refine lt_of_le_of_lt (degree_mul_le _ _) ?_
        calc (C ((d : B) * e)).degree + (X : B[X]).degree ≤ 0 + 1 := add_le_add degree_C_le degree_X_le
          _ < (2 : WithBot ℕ) := by decide
      apply hm12.add_of_left
      rw [degree_eq_natDegree hm12.ne_zero]
      have hnd : (X ^ 2 + C ((d : B) * e) * X : B[X]).natDegree = 2 := by
        rw [natDegree_add_eq_left_of_natDegree_lt]
        · exact natDegree_X_pow 2
        · rw [natDegree_X_pow]
          refine lt_of_le_of_lt natDegree_mul_le ?_
          rw [natDegree_C, natDegree_X]; decide
      rw [hnd]
      exact lt_of_le_of_lt degree_one_le (by decide)
    have hmp : (((X - 1 : B[X]) * (X - 2)) ^ 2 * (X ^ 2 + C ((d : B) * e) * X + 1)).Monic :=
      (hmV.pow 2).mul hmQ
    apply hmp.sub_of_left
    have hdegV : ((X - 1 : B[X]) * (X - 2)).natDegree = 2 := by
      rw [hm1.natDegree_mul' hm2.ne_zero]
      have d1 : (X - 1 : B[X]).natDegree = 1 := by rw [← C_1]; exact natDegree_X_sub_C (1 : B)
      have d2 : (X - 2 : B[X]).natDegree = 1 := by rw [← C_ofNat]; exact natDegree_X_sub_C (2 : B)
      rw [d1, d2]
    have hdegQ : (X ^ 2 + C ((d : B) * e) * X + 1 : B[X]).natDegree = 2 := by
      have hnd : (X ^ 2 + C ((d : B) * e) * X : B[X]).natDegree = 2 := by
        rw [natDegree_add_eq_left_of_natDegree_lt]
        · exact natDegree_X_pow 2
        · rw [natDegree_X_pow]
          refine lt_of_le_of_lt natDegree_mul_le ?_
          rw [natDegree_C, natDegree_X]; decide
      rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one, hnd]; decide), hnd]
    have hdegP : (((X - 1 : B[X]) * (X - 2)) ^ 2 * (X ^ 2 + C ((d : B) * e) * X + 1)).natDegree = 6 := by
      rw [(hmV.pow 2).natDegree_mul' hmQ.ne_zero, natDegree_pow, hdegV, hdegQ]
    rw [degree_eq_natDegree hmp.ne_zero, hdegP]
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    calc (C ((a : B) + d * x)).degree + (X : B[X]).degree ≤ 0 + 1 := add_le_add degree_C_le degree_X_le
      _ < (6 : WithBot ℕ) := by decide
  have he0 : eval 0 f = (8 : B) := by
    simp [f, V, U]; ring
  obtain ⟨qa, hqa⟩ := ha
  obtain ⟨qb, hqb⟩ := hb
  obtain ⟨μ, t, hμt⟩ := d_coprime_bezout hN h5 h11 h53
  let L0 : B[X] := C (-142817008 : B) + C (-20031879 : B) * X + C (-3260775 : B) * X ^ 2 +
    C (-155379 : B) * X ^ 3 + C (-155267 : B) * X ^ 4
  let K0 : B[X] := C (86293016 : B) + C (10870734 : B) * X + C (2949905 : B) * X ^ 2 +
    C (-310422 : B) * X ^ 3 + C (155267 : B) * X ^ 4
  have hid0 : L0 * (C 7 * V ^ 3 - C 27000 * X) +
      K0 * (C 7 * V ^ 2 * (X ^ 2 + 1) - C 45000 * X) = C (797364000 : B) * (X - C 7) := by
    simp only [L0, K0, V, U, map_neg, map_ofNat]
    ring
  have haB : (7 : B) * (a : B) = 45000 + (d : B) * (qa : B) := by
    have : (7 : ℤ) * a = 45000 + d * qa := by linarith
    exact_mod_cast this
  have hbB : (7 : B) * (b : B) = 27000 + (d : B) * (qb : B) := by
    have : (7 : ℤ) * b = 27000 + d * qb := by linarith
    exact_mod_cast this
  have hμtB : (μ : B) * (797364000 : B) = 1 - (d : B) * (t : B) := by
    have : μ * 797364000 = 1 - d * t := by linear_combination hμt
    exact_mod_cast this
  have hf7 : C 7 * f = (C 7 * V ^ 3 - C 27000 * X) + C (d : B) * (-(C (qb : B) + C 7 * C y) * X) := by
    unfold f U
    have hC : C (7 : B) * C ((b : B) + (d : B) * y) = C 27000 + C (d : B) * (C (qb : B) + C 7 * C y) := by
      rw [← C_mul, mul_add, hbB, map_add, map_mul, map_add, map_mul, map_mul]
      simp only [map_ofNat]; ring
    calc C 7 * (V ^ 3 - C ((b : B) + d * y) * X)
        = C 7 * V ^ 3 - (C 7 * C ((b : B) + d * y)) * X := by ring
      _ = C 7 * V ^ 3 - (C 27000 + C (d : B) * (C (qb : B) + C 7 * C y)) * X := by rw [hC]
      _ = (C 7 * V ^ 3 - C 27000 * X) + C (d : B) * (-(C (qb : B) + C 7 * C y) * X) := by ring
  have hg7 : C 7 * g = (C 7 * V ^ 2 * (X ^ 2 + 1) - C 45000 * X) +
      C (d : B) * (C 7 * V ^ 2 * C (e : B) * X - (C (qa : B) + C 7 * C x) * X) := by
    unfold g U
    have hC : C (7 : B) * C ((a : B) + (d : B) * x) = C 45000 + C (d : B) * (C (qa : B) + C 7 * C x) := by
      rw [← C_mul, mul_add, haB, map_add, map_mul, map_add, map_mul, map_mul]
      simp only [map_ofNat]; ring
    calc C 7 * (V ^ 2 * (X ^ 2 + C ((d : B) * e) * X + 1) - C ((a : B) + d * x) * X)
        = C 7 * V ^ 2 * (X ^ 2 + 1) + C (d : B) * (C 7 * V ^ 2 * C (e : B) * X) -
            (C 7 * C ((a : B) + d * x)) * X := by rw [C_mul]; ring
      _ = C 7 * V ^ 2 * (X ^ 2 + 1) + C (d : B) * (C 7 * V ^ 2 * C (e : B) * X) -
            (C 45000 + C (d : B) * (C (qa : B) + C 7 * C x)) * X := by rw [hC]
      _ = (C 7 * V ^ 2 * (X ^ 2 + 1) - C 45000 * X) +
            C (d : B) * (C 7 * V ^ 2 * C (e : B) * X - (C (qa : B) + C 7 * C x) * X) := by ring
  let q : B[X] := -C (t : B) * (X - C 7) +
    C (μ : B) * (L0 * (-(C (qb : B) + C 7 * C y) * X) +
      K0 * (C 7 * V ^ 2 * C (e : B) * X - (C (qa : B) + C 7 * C x) * X))
  have hid : (C (μ : B) * L0 * C 7) * f + (C (μ : B) * K0 * C 7) * g = X - C 7 + C (d : B) * q := by
    have hμC : C (μ : B) * C (797364000 : B) = 1 - C (d : B) * C (t : B) := by
      rw [← C_mul, hμtB, map_sub, map_one, map_mul]
    calc (C (μ : B) * L0 * C 7) * f + (C (μ : B) * K0 * C 7) * g
        = C (μ : B) * (L0 * (C 7 * f) + K0 * (C 7 * g)) := by ring
      _ = C (μ : B) * ((L0 * (C 7 * V ^ 3 - C 27000 * X) +
            K0 * (C 7 * V ^ 2 * (X ^ 2 + 1) - C 45000 * X)) +
          C (d : B) * (L0 * (-(C (qb : B) + C 7 * C y) * X) +
            K0 * (C 7 * V ^ 2 * C (e : B) * X - (C (qa : B) + C 7 * C x) * X))) := by
          rw [hf7, hg7]; ring
      _ = (C (μ : B) * C (797364000 : B)) * (X - C 7) +
          C (d : B) * (C (μ : B) * (L0 * (-(C (qb : B) + C 7 * C y) * X) +
            K0 * (C 7 * V ^ 2 * C (e : B) * X - (C (qa : B) + C 7 * C x) * X))) := by
          rw [hid0]; simp only [map_ofNat]; ring
      _ = X - C 7 + C (d : B) * q := by
          rw [hμC]; unfold q; ring
  have result := normal_parameter hgm hres hn q (C (μ : B) * L0 * C 7) (C (μ : B) * K0 * C 7) hid
  simp only [he0] at result
  exact result

end
end SCF
