import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.Common.DPart7

/-!
# Sharp $p$-adic Pole Counting via Fatou's Lemma and the Ultrametric Gauss Norm

Upgrades Borel–Dwork's `quantitative_expansion` (`56 * M_p` at fixed ratio `14/13` with
trivial archimedean bound `q^L`) to an exact, $C$-independent pole-counting theorem
`sharp_pole_bound`:

Suppose `T : ℕ → ℤ` has an integer-coefficient rational zeta series `P / Q`, satisfies
- an existential archimedean bound `∀ s ≥ 1, |(T s : ℝ)| ≤ C_arch * A^s` (`1 ≤ A`), and
- a $p$-adic cap `capped (fun s => (T s : ℂ_[p])) R_p B` at ANY `R_p > A` (`1 ≤ B`).

Then:
1. By **Fatou's lemma** (`fatou_int_polys`), the reduced coprime polynomials `P, Q ∈ ℚ[X]`
   with `P(0) = Q(0) = 1` automatically lie in `ℤ[X]`.
2. By `GFGStep.visible_pole`, every reciprocal root `α_i` of `P` and `β_j` of `Q` satisfies
   `‖α_i‖ ≤ A` and `‖β_j‖ ≤ A`, so `|(P.leadingCoeff : ℝ)| ≤ A ^ P.natDegree` and
   `|(Q.leadingCoeff : ℝ)| ≤ A ^ Q.natDegree`.
3. By the product formula (`product_lower`) and the **ultrametric Gauss norm**
   (`gauss_norm_poly_mul_ps`) applied to `P * U_N = G_N - v * W_N`,
   `(R_p / A) ^ P.natDegree ≤ B` and `(R_p / A) ^ Q.natDegree ≤ B`.
4. Consequently,
   `|(T 1 : ℝ)| ≤ (2 * (Real.log B / Real.log (R_p / A))) * A`.
-/

noncomputable section
open scoped Classical BigOperators Topology
open Polynomial Finset Filter Dwork TgfqtShortProof

namespace LongDivisor

section FatouLemma

theorem coeff_finset_sum_poly {R ι : Type} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- Clearing denominators of a polynomial in `ℚ[X]` gives an integer multiple in `ℤ[X]`. -/
theorem exists_int_poly_mul_rat (P : ℚ[X]) :
    ∃ (D : ℕ) (P₀ : ℤ[X]), 0 < D ∧
      P₀.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * P := by
  let D : ℕ := ∏ i ∈ P.support, (P.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (P.coeff i).pos
  have hdiv : ∀ i, (P.coeff i).den ∣ D := fun i => by
    by_cases hi : i ∈ P.support
    · exact Finset.dvd_prod_of_mem _ hi
    · have h0 : P.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      rw [h0, Rat.zero_den]
      exact one_dvd D
  let c : ℕ → ℤ := fun i => (P.coeff i).num * ((D / (P.coeff i).den : ℕ) : ℤ)
  have hc_cast : ∀ i, (c i : ℚ) = (D : ℚ) * P.coeff i := fun i => by
    unfold c
    set r : ℚ := P.coeff i
    have hd_pos : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    have hmul : ((D / r.den : ℕ) : ℚ) * (r.den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hdiv i)
    push_cast
    calc
      (r.num : ℚ) * ((D / r.den : ℕ) : ℚ)
        = ((D / r.den : ℕ) : ℚ) * (r.den : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) := by
            field_simp [hd_pos]
      _ = (D : ℚ) * r := by rw [hmul, Rat.num_div_den r]
  let P₀ : ℤ[X] := ∑ i ∈ P.support, Polynomial.monomial i (c i)
  refine ⟨D, P₀, hD_pos, ?_⟩
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  unfold P₀
  rw [coeff_finset_sum_poly]
  by_cases hi : i ∈ P.support
  · rw [Finset.sum_eq_single i]
    · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same, Int.coe_castRingHom]
      exact hc_cast i
    · intro j _ hji
      simp [Polynomial.coeff_monomial, hji]
    · intro hni
      exact absurd hi hni
  · have h0 : P.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
    rw [Finset.sum_eq_zero]
    · simp [h0]
    · intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [Polynomial.coeff_monomial, hji]

/-- Elementary Fatou's lemma: if `F ∈ ℤ[[X]]` with `F(0) = 1` satisfies `Q * F = P` for
coprime `P, Q ∈ ℚ[X]` with `Q(0) = 1`, then `P` and `Q` already have integer coefficients. -/
theorem fatou_int_polys {a : ℕ → ℤ} (h0 : a 0 = 1) {P Q : ℚ[X]}
    (hcop : IsCoprime P Q) (hQ0 : Q.coeff 0 = 1)
    (hQF : (Q : PS ℚ) * PowerSeries.mk (fun k => (a k : ℚ)) = (P : PS ℚ)) :
    ∃ P' Q' : ℤ[X],
      P'.map (Int.castRingHom ℚ) = P ∧
      Q'.map (Int.castRingHom ℚ) = Q ∧
      P'.coeff 0 = 1 ∧ Q'.coeff 0 = 1 := by
  obtain ⟨D, q₀, hD_pos, hq₀⟩ := exists_int_poly_mul_rat Q
  have hq₀_0 : q₀.coeff 0 = (D : ℤ) := by
    have h := congrArg (fun f : ℚ[X] => f.coeff 0) hq₀
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, hQ0, mul_one, Int.coe_castRingHom] at h
    exact Int.cast_injective (α := ℚ) (by simpa using h)
  have hq₀_0_mem : 0 ∈ q₀.support := by
    rw [Polynomial.mem_support_iff, hq₀_0]
    exact Int.natCast_ne_zero.mpr hD_pos.ne'
  -- Divide `q₀` by `g := gcd_{i ∈ support} |q₀.coeff i| : ℕ` to get a primitive `q ∈ ℤ[X]`.
  let gNat : ℕ := q₀.support.gcd fun i => (q₀.coeff i).natAbs
  have hg_dvd_nat : ∀ i, gNat ∣ (q₀.coeff i).natAbs := fun i => by
    by_cases hi : i ∈ q₀.support
    · exact Finset.gcd_dvd hi
    · rw [Polynomial.notMem_support_iff.mp hi, Int.natAbs_zero]
      exact dvd_zero gNat
  have hg_pos : 0 < gNat := by
    apply Nat.pos_of_ne_zero
    intro h0g
    have hd0 := hg_dvd_nat 0
    rw [h0g, zero_dvd_iff, hq₀_0, Int.natAbs_natCast] at hd0
    exact hD_pos.ne' hd0
  let g : ℤ := (gNat : ℤ)
  have hg_dvd : ∀ i, g ∣ q₀.coeff i := fun i => Int.natCast_dvd.mpr (hg_dvd_nat i)
  let q : ℤ[X] := ∑ i ∈ q₀.support, Polynomial.monomial i (q₀.coeff i / g)
  have hq_mul : Polynomial.C g * q = q₀ := by
    ext i
    rw [Polynomial.coeff_C_mul]
    unfold q
    rw [coeff_finset_sum_poly]
    by_cases hi : i ∈ q₀.support
    · rw [Finset.sum_eq_single i]
      · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same]
        exact Int.mul_ediv_cancel' (hg_dvd i)
      · intro j _ hji
        simp [Polynomial.coeff_monomial, hji]
      · intro hni
        exact absurd hi hni
    · have hz : q₀.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      rw [Finset.sum_eq_zero]
      · simp [hz]
      · intro j hj
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        simp [Polynomial.coeff_monomial, hji]
  have hq_prim_prime : ∀ ℓ : ℕ, Nat.Prime ℓ → ∃ k : ℕ, ¬ ((ℓ : ℤ) ∣ q.coeff k) := by
    intro ℓ hℓ
    by_contra hall
    push Not at hall
    have hdiv_g : gNat * ℓ ∣ gNat := by
      unfold gNat
      rw [Finset.dvd_gcd_iff]
      intro i _
      have hmul_i : q₀.coeff i = g * q.coeff i := by
        have := congrArg (fun f : ℤ[X] => f.coeff i) hq_mul
        rw [Polynomial.coeff_C_mul] at this
        exact this.symm
      rw [hmul_i, Int.natAbs_mul, show g.natAbs = gNat from Int.natAbs_natCast gNat]
      exact Nat.mul_dvd_mul_left gNat (Int.natCast_dvd.mp (hall i))
    have hle : gNat * ℓ ≤ gNat := Nat.le_of_dvd hg_pos hdiv_g
    have h2 : 2 ≤ ℓ := hℓ.two_le
    nlinarith
  have hq_0_pos : 0 < q.coeff 0 := by
    have h := congrArg (fun f : ℤ[X] => f.coeff 0) hq_mul
    rw [Polynomial.coeff_C_mul, hq₀_0] at h
    have hg0 : (0 : ℤ) < g := Int.natCast_pos.mpr hg_pos
    have hD0 : (0 : ℤ) < (D : ℤ) := Int.natCast_pos.mpr hD_pos
    nlinarith
  have hq_map : q.map (Int.castRingHom ℚ) = Polynomial.C ((q.coeff 0 : ℤ) : ℚ) * Q := by
    have h1 := congrArg (Polynomial.map (Int.castRingHom ℚ)) hq_mul
    rw [Polynomial.map_mul, Polynomial.map_C, hq₀] at h1
    have hg_ne : ((g : ℤ) : ℚ) ≠ 0 := by
      unfold g; exact_mod_cast hg_pos.ne'
    have hD_eq : ((D : ℕ) : ℚ) = ((g : ℤ) : ℚ) * ((q.coeff 0 : ℤ) : ℚ) := by
      have h := congrArg (fun f : ℤ[X] => f.coeff 0) hq_mul
      rw [Polynomial.coeff_C_mul, hq₀_0] at h
      exact_mod_cast h.symm
    rw [hD_eq, map_mul, mul_assoc] at h1
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hg_ne) h1
  -- Build `p ∈ ℤ[X]` from `(q : PS ℤ) * PowerSeries.mk a`.
  let F_int : PS ℤ := PowerSeries.mk a
  let p_ps : PS ℤ := (q : PS ℤ) * F_int
  have hp_ps_map : PowerSeries.map (Int.castRingHom ℚ) p_ps =
      ((Polynomial.C ((q.coeff 0 : ℤ) : ℚ) * P : ℚ[X]) : PS ℚ) := by
    unfold p_ps F_int
    rw [map_mul]
    have hq_ps : PowerSeries.map (Int.castRingHom ℚ) (q : PS ℤ) =
        ((q.map (Int.castRingHom ℚ) : ℚ[X]) : PS ℚ) := by
      ext k
      rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]
    have hF_ps : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk a) =
        PowerSeries.mk (fun k => (a k : ℚ)) := by
      ext k; simp
    rw [hq_ps, hF_ps, hq_map, Polynomial.coe_mul, mul_assoc, hQF, ← Polynomial.coe_mul]
  let p : ℤ[X] := PowerSeries.trunc (P.natDegree + 1) p_ps
  have hp_ps_eq : (p : PS ℤ) = p_ps := by
    ext k
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hk
    · rfl
    · apply Int.cast_injective (α := ℚ)
      have h1 := congrArg (PowerSeries.coeff k) hp_ps_map
      rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k), mul_zero] at h1
      simpa using h1.symm
  have hp_map : p.map (Int.castRingHom ℚ) = Polynomial.C ((q.coeff 0 : ℤ) : ℚ) * P := by
    ext k
    have h1 := congrArg (PowerSeries.coeff k) hp_ps_map
    rw [← hp_ps_eq, PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe] at h1
    simpa only [Polynomial.coeff_map] using h1
  -- Prove `q.coeff 0 = 1` by contradiction on any prime factor `ℓ ∣ q.coeff 0`.
  have hq0_eq_one : q.coeff 0 = 1 := by
    by_contra hne
    obtain ⟨ℓ, hℓ_prime, hℓ_dvd_nat⟩ := Nat.exists_prime_and_dvd (by omega : (q.coeff 0).natAbs ≠ 1)
    have hℓ_int_prime : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ_prime
    have hℓ_dvd_q0 : (ℓ : ℤ) ∣ q.coeff 0 := Int.natCast_dvd.mpr hℓ_dvd_nat
    obtain ⟨u_rat, v_rat, huv_rat⟩ := hcop
    obtain ⟨Du, u, hDu_pos, hu_map⟩ := exists_int_poly_mul_rat u_rat
    obtain ⟨Dv, v, hDv_pos, hv_map⟩ := exists_int_poly_mul_rat v_rat
    let u' : ℤ[X] := Polynomial.C (Dv : ℤ) * u
    let v' : ℤ[X] := Polynomial.C (Du : ℤ) * v
    let M : ℤ := (Du : ℤ) * (Dv : ℤ) * q.coeff 0
    have hM_ne : M ≠ 0 := by
      have : (0 : ℤ) < Du := Int.natCast_pos.mpr hDu_pos
      have : (0 : ℤ) < Dv := Int.natCast_pos.mpr hDv_pos
      positivity
    have huv_int : u' * p + v' * q = Polynomial.C M := by
      apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, u', v', M,
        hu_map, hv_map, hp_map, hq_map, Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
      have h1 : (Polynomial.C (Dv : ℚ) * (Polynomial.C (Du : ℚ) * u_rat)) *
            (Polynomial.C ((q.coeff 0 : ℤ) : ℚ) * P) +
          (Polynomial.C (Du : ℚ) * (Polynomial.C (Dv : ℚ) * v_rat)) *
            (Polynomial.C ((q.coeff 0 : ℤ) : ℚ) * Q) =
          Polynomial.C ((Du : ℚ) * (Dv : ℚ) * ((q.coeff 0 : ℤ) : ℚ)) * (u_rat * P + v_rat * Q) := by
        simp only [map_mul]
        ring
      rw [h1, huv_rat, mul_one]
    let G : PS ℤ := (u' : PS ℤ) * F_int + (v' : PS ℤ)
    have hqG : (q : PS ℤ) * G = (Polynomial.C M : PS ℤ) := by
      unfold G
      calc
        (q : PS ℤ) * ((u' : PS ℤ) * F_int + (v' : PS ℤ))
          = (u' : PS ℤ) * ((q : PS ℤ) * F_int) + (v' : PS ℤ) * (q : PS ℤ) := by ring
        _ = (u' : PS ℤ) * p_ps + (v' : PS ℤ) * (q : PS ℤ) := rfl
        _ = (u' : PS ℤ) * (p : PS ℤ) + (v' : PS ℤ) * (q : PS ℤ) := by rw [hp_ps_eq]
        _ = ((u' * p + v' * q : ℤ[X]) : PS ℤ) := by simp
        _ = (Polynomial.C M : PS ℤ) := by rw [huv_int]
    have hG0_ne : PowerSeries.coeff 0 G ≠ 0 := by
      intro hG0
      have h := congrArg (PowerSeries.coeff 0) hqG
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff,
        hG0, mul_zero, Polynomial.coeff_coe, Polynomial.coeff_C_zero] at h
      exact hM_ne h.symm
    have hex_t : ∃ t : ℕ, ∃ n : ℕ, ¬ ((ℓ : ℤ) ^ (t + 1) ∣ PowerSeries.coeff n G) := by
      refine ⟨(PowerSeries.coeff 0 G).natAbs, 0, fun hdvd => ?_⟩
      have hpos_int : (0 : ℤ) < ((PowerSeries.coeff 0 G).natAbs : ℤ) :=
        Int.natCast_pos.mpr (Int.natAbs_pos.mpr hG0_ne)
      have hle := Int.le_of_dvd hpos_int (Int.dvd_natAbs.mpr hdvd)
      have hlt : (PowerSeries.coeff 0 G).natAbs < ℓ ^ ((PowerSeries.coeff 0 G).natAbs + 1) := by
        calc
          (PowerSeries.coeff 0 G).natAbs < 2 ^ (PowerSeries.coeff 0 G).natAbs := Nat.lt_two_pow_self
          _ ≤ 2 ^ ((PowerSeries.coeff 0 G).natAbs + 1) :=
            Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
          _ ≤ ℓ ^ ((PowerSeries.coeff 0 G).natAbs + 1) := Nat.pow_le_pow_left hℓ_prime.two_le _
      have hle' : ((ℓ ^ ((PowerSeries.coeff 0 G).natAbs + 1) : ℕ) : ℤ) ≤
          ((PowerSeries.coeff 0 G).natAbs : ℤ) := by simpa using hle
      exact (not_lt_of_ge (Int.ofNat_le.mp hle')) hlt
    let t : ℕ := Nat.find hex_t
    have ht_spec : ∃ n : ℕ, ¬ ((ℓ : ℤ) ^ (t + 1) ∣ PowerSeries.coeff n G) := Nat.find_spec hex_t
    have ht_all : ∀ n : ℕ, (ℓ : ℤ) ^ t ∣ PowerSeries.coeff n G := by
      cases ht_eq : t with
      | zero => intro n; simp
      | succ t' =>
        have hmin := Nat.find_min hex_t (show t' < t by omega)
        push Not at hmin
        exact hmin
    let m : ℕ := Nat.find ht_spec
    have hm_spec : ¬ ((ℓ : ℤ) ^ (t + 1) ∣ PowerSeries.coeff m G) := Nat.find_spec ht_spec
    have hm_lt : ∀ r < m, (ℓ : ℤ) ^ (t + 1) ∣ PowerSeries.coeff r G := fun r hr =>
      not_not.mp (Nat.find_min ht_spec hr)
    have hex_k : ∃ k : ℕ, ¬ ((ℓ : ℤ) ∣ q.coeff k) := hq_prim_prime ℓ hℓ_prime
    let k : ℕ := Nat.find hex_k
    have hk_spec : ¬ ((ℓ : ℤ) ∣ q.coeff k) := Nat.find_spec hex_k
    have hk_lt : ∀ j < k, (ℓ : ℤ) ∣ q.coeff j := fun j hj =>
      not_not.mp (Nat.find_min hex_k hj)
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      rw [this] at hk_spec
      exact hk_spec hℓ_dvd_q0
    have hcoeff_zero : PowerSeries.coeff (k + m) ((q : PS ℤ) * G) = 0 := by
      rw [hqG, Polynomial.coeff_coe, Polynomial.coeff_C, ite_eq_right (by omega : k + m ≠ 0)]
    rw [PowerSeries.coeff_mul] at hcoeff_zero
    have hmem_km : (k, m) ∈ Finset.HasAntidiagonal.antidiagonal (k + m) :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    rw [← Finset.add_sum_erase _ _ hmem_km] at hcoeff_zero
    have hrest_dvd : (ℓ : ℤ) ^ (t + 1) ∣
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (k + m)).erase (k, m),
          PowerSeries.coeff x.1 (q : PS ℤ) * PowerSeries.coeff x.2 G := by
      refine Finset.dvd_sum fun x hx => ?_
      have hne_km : x ≠ (k, m) := (Finset.mem_erase.mp hx).1
      have hsum_km : x.1 + x.2 = k + m :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      rw [Polynomial.coeff_coe]
      by_cases hlt : x.1 < k
      · rw [pow_succ']
        exact mul_dvd_mul (hk_lt x.1 hlt) (ht_all x.2)
      · have hgt : k < x.1 := by
          by_contra hle
          exact hne_km (Prod.ext (by omega) (by omega))
        exact dvd_mul_of_dvd_right (hm_lt x.2 (by omega)) _
    have hterm_dvd : (ℓ : ℤ) ^ (t + 1) ∣ q.coeff k * PowerSeries.coeff m G := by
      have heq : q.coeff k * PowerSeries.coeff m G =
          -(∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (k + m)).erase (k, m),
            PowerSeries.coeff x.1 (q : PS ℤ) * PowerSeries.coeff x.2 G) := by
        rw [Polynomial.coeff_coe] at hcoeff_zero
        linarith
      rw [heq]
      exact dvd_neg.mpr hrest_dvd
    obtain ⟨c, hc⟩ := ht_all m
    have hc_ndvd : ¬ ((ℓ : ℤ) ∣ c) := by
      intro hdc
      apply hm_spec
      rw [hc, pow_succ]
      exact mul_dvd_mul_left ((ℓ : ℤ) ^ t) hdc
    rw [hc, pow_succ, ← mul_assoc, mul_comm (q.coeff k), mul_assoc] at hterm_dvd
    have hpow_ne : ((ℓ : ℤ) ^ t) ≠ 0 := pow_ne_zero t (Int.natCast_ne_zero.mpr hℓ_prime.ne_zero)
    have hdiv_prod : (ℓ : ℤ) ∣ q.coeff k * c := (mul_dvd_mul_iff_left hpow_ne).mp hterm_dvd
    rcases hℓ_int_prime.dvd_or_dvd hdiv_prod with h1 | h2
    · exact hk_spec h1
    · exact hc_ndvd h2
  have hp0 : p.coeff 0 = 1 := by
    have h := congrArg (PowerSeries.coeff 0) hp_ps_eq
    rw [Polynomial.coeff_coe] at h
    rw [h]
    unfold p_ps F_int
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff,
      Polynomial.coeff_coe, PowerSeries.coeff_mk, hq0_eq_one, h0, one_mul]
  refine ⟨p, q, ?_, ?_, hp0, hq0_eq_one⟩
  · rw [hp_map, hq0_eq_one]; simp
  · rw [hq_map, hq0_eq_one]; simp

end FatouLemma

section ArchimedeanRoots

/-- Factoring coprime integer polynomials `P, Q` with `P(0) = Q(0) = 1` over `ℂ` and
applying `GFGStep.visible_pole` bounds `|P.leadingCoeff| ≤ A^(deg P)`,
`|Q.leadingCoeff| ≤ A^(deg Q)`, and `|T 1| ≤ (deg P + deg Q) * A`. -/
theorem leadingCoeff_bound_of_arch {T a : ℕ → ℤ}
    (hZ : IsZeta (fun k => (T k : ℚ)) (PowerSeries.mk (fun k => (a k : ℚ))))
    {P Q : ℤ[X]} (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1)
    (hcop : IsCoprime (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ)))
    (hQF : ((Q.map (Int.castRingHom ℚ) : ℚ[X]) : PS ℚ) *
        PowerSeries.mk (fun k => (a k : ℚ)) = ((P.map (Int.castRingHom ℚ) : ℚ[X]) : PS ℚ))
    {C_arch A : ℝ} (hC : 0 ≤ C_arch) (hA : 1 ≤ A)
    (harch : ∀ s : ℕ, 1 ≤ s → |(T s : ℝ)| ≤ C_arch * A ^ s) :
    |(P.leadingCoeff : ℝ)| ≤ A ^ P.natDegree ∧
    |(Q.leadingCoeff : ℝ)| ≤ A ^ Q.natDegree ∧
    |(T 1 : ℝ)| ≤ ((P.natDegree : ℝ) + (Q.natDegree : ℝ)) * A ∧
    expansion (fun k => (T k : ℝ)) ((P.natDegree : ℝ) + (Q.natDegree : ℝ)) := by
  let iQ : ℚ →+* ℂ := algebraMap ℚ ℂ
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  let Qc : ℂ[X] := Q.map (Int.castRingHom ℂ)
  have hPc_eq : Pc = (P.map (Int.castRingHom ℚ)).map iQ := by
    unfold Pc; rw [Polynomial.map_map]; congr 1
  have hQc_eq : Qc = (Q.map (Int.castRingHom ℚ)).map iQ := by
    unfold Qc; rw [Polynomial.map_map]; congr 1
  have hcopC : IsCoprime Pc Qc := by
    rw [hPc_eq, hQc_eq]; exact hcop.map (Polynomial.mapRingHom iQ)
  have hPc0 : Pc.coeff 0 = 1 := by simp [Pc, hP0]
  have hQc0 : Qc.coeff 0 = 1 := by simp [Qc, hQ0]
  have hPc_deg : Pc.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hQc_deg : Qc.natDegree = Q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective Q
  obtain ⟨r, hr_deg, α, hα_prod⟩ := factor_polynomial hPc0
  obtain ⟨s, hs_deg, β, hβ_prod⟩ := factor_polynomial hQc0
  have hrP : r = P.natDegree := hr_deg.trans hPc_deg
  have hsQ : s = Q.natDegree := hs_deg.trans hQc_deg
  have hα_zeta : IsZeta (powers α) (Pc : PS ℂ) := by
    refine IsZeta.of_coeff (by rwa [Polynomial.coeff_coe]) ?_
    rintro (_ | k)
    · simp
    · simp only [Polynomial.coeff_coe]
      exact (newton_identity hα_prod k).symm
  have hβ_zeta : IsZeta (powers β) (Qc : PS ℂ) := by
    refine IsZeta.of_coeff (by rwa [Polynomial.coeff_coe]) ?_
    rintro (_ | k)
    · simp
    · simp only [Polynomial.coeff_coe]
      exact (newton_identity hβ_prod k).symm
  have hZ_C : IsZeta (fun k => ((T k : ℝ) : ℂ))
      (PowerSeries.map iQ (PowerSeries.mk (fun k => (a k : ℚ)))) := by
    have hh := hZ.map iQ
    have ht : (fun k => iQ (T k : ℚ)) = (fun k => ((T k : ℝ) : ℂ)) := by
      ext k; simp [iQ]
    rwa [ht] at hh
  have hQF_C : (Qc : PS ℂ) * PowerSeries.map iQ (PowerSeries.mk (fun k => (a k : ℚ))) = (Pc : PS ℂ) := by
    have hmap := congrArg (PowerSeries.map iQ) hQF
    rw [map_mul] at hmap
    have hcoe (R : ℚ[X]) : PowerSeries.map iQ (R : PS ℚ) = (R.map iQ : PS ℂ) := by
      ext k; rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]
    rw [hcoe, hcoe, ← hPc_eq, ← hQc_eq] at hmap
    exact hmap
  have hT_eq : ∀ k : ℕ, 1 ≤ k →
      ((T k : ℝ) : ℂ) = ∑ j : Fin s, β j ^ k - ∑ i : Fin r, α i ^ k := by
    intro k hk
    have hx := hβ_zeta.mul hZ_C
    rw [hQF_C] at hx
    have he := hx.same hα_zeta hk
    simp only [powers, Finset.sum_neg_distrib] at he
    linear_combination he
  have hcoeff_prod : ∀ {m : ℕ} (γ : Fin m → ℂ),
      (∏ i : Fin m, eulerFactor (γ i)).coeff m = (-1 : ℂ) ^ m * ∏ i : Fin m, γ i := by
    intro m γ
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      set R := ∏ i : Fin m, eulerFactor (γ i.succ)
      have hRdeg : R.natDegree ≤ m := by
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        calc
          ∑ i : Fin m, (eulerFactor (γ i.succ)).natDegree
            ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ =>
                (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
                  ((Polynomial.natDegree_mul_le).trans (by simp)))
          _ = m := by simp
      have hmul : eulerFactor (γ 0) * R =
          R - Polynomial.C (γ 0) * (Polynomial.X * R) := by
        unfold eulerFactor; ring
      rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < m + 1),
        zero_sub, ih (fun i => γ i.succ), pow_succ']
      ring
  have hP_lead : Pc.coeff r = (-1 : ℂ) ^ r * ∏ i : Fin r, α i := by
    rw [hα_prod]; exact hcoeff_prod α
  have hQ_lead : Qc.coeff s = (-1 : ℂ) ^ s * ∏ j : Fin s, β j := by
    rw [hβ_prod]; exact hcoeff_prod β
  have hPc_ne : Pc ≠ 0 := fun h => by rw [h, Polynomial.coeff_zero] at hPc0; exact zero_ne_one hPc0
  have hQc_ne : Qc ≠ 0 := fun h => by rw [h, Polynomial.coeff_zero] at hQc0; exact zero_ne_one hQc0
  have hα_ne : ∀ i : Fin r, α i ≠ 0 := by
    intro i hi
    have h0 : Pc.coeff r = 0 := by
      rw [hP_lead, Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]
    rw [hr_deg] at h0
    exact Polynomial.leadingCoeff_ne_zero.mpr hPc_ne h0
  have hβ_ne : ∀ j : Fin s, β j ≠ 0 := by
    intro j hj
    have h0 : Qc.coeff s = 0 := by
      rw [hQ_lead, Finset.prod_eq_zero (Finset.mem_univ j) hj, mul_zero]
    rw [hs_deg] at h0
    exact Polynomial.leadingCoeff_ne_zero.mpr hQc_ne h0
  have hdisj : ∀ (i : Fin r) (j : Fin s), α i ≠ β j := by
    intro i j hij
    obtain ⟨u, v, huv⟩ := hcopC
    have hinv := congrArg (Polynomial.eval (α i)⁻¹) huv
    have hP_eval : Pc.eval (α i)⁻¹ = 0 := by
      rw [hα_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      unfold eulerFactor
      simp [mul_inv_cancel₀ (hα_ne i)]
    have hQ_eval : Qc.eval (α i)⁻¹ = 0 := by
      rw [hβ_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      unfold eulerFactor
      simp [← hij, mul_inv_cancel₀ (hα_ne i)]
    simp [hP_eval, hQ_eval] at hinv
  let z : Fin r ⊕ Fin s → ℂ := Sum.elim α β
  let c : Fin r ⊕ Fin s → ℂ := Sum.elim (fun _ => -1) (fun _ => 1)
  have hsum_eq : ∀ k : ℕ, 1 ≤ k →
      ‖∑ x : Fin r ⊕ Fin s, c x * z x ^ k‖ ≤ C_arch * A ^ k := by
    intro k hk
    have he : ∑ x : Fin r ⊕ Fin s, c x * z x ^ k = ((T k : ℝ) : ℂ) := by
      rw [hT_eq k hk, Fintype.sum_sum_type]
      simp [c, z, sub_eq_add_neg, add_comm]
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    exact harch k hk
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  have hα_bd : ∀ i : Fin r, ‖α i‖ ≤ A := by
    intro i
    apply GFGStep.visible_pole Finset.univ z c hC hA_pos hsum_eq
      (Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_univ _, rfl⟩)
    unfold TgfqtShortProof.coeff
    rw [Fintype.sum_sum_type]
    have h2 : ∑ j : Fin s, (if z (Sum.inr j) = z (Sum.inl i) then c (Sum.inr j) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [z, (hdisj i j).symm]
    rw [h2, add_zero]
    have h1 : ∑ i' : Fin r, (if z (Sum.inl i') = z (Sum.inl i) then c (Sum.inl i') else 0) =
        -(((Finset.univ.filter fun i' : Fin r => α i' = α i).card : ℕ) : ℂ) := by
      calc
        ∑ i' : Fin r, (if z (Sum.inl i') = z (Sum.inl i) then c (Sum.inl i') else 0)
          = ∑ i' : Fin r, (if α i' = α i then (-1 : ℂ) else 0) :=
            Finset.sum_congr rfl fun i' _ => by simp only [z, c, Sum.elim_inl]; split_ifs <;> simp [*]
        _ = -(((Finset.univ.filter fun i' : Fin r => α i' = α i).card : ℕ) : ℂ) := by
            simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    rw [h1, neg_ne_zero, Nat.cast_ne_zero]
    have hne_card : (Finset.univ.filter fun i' : Fin r => α i' = α i).Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    exact (Finset.card_pos.mpr hne_card).ne'
  have hβ_bd : ∀ j : Fin s, ‖β j‖ ≤ A := by
    intro j
    apply GFGStep.visible_pole Finset.univ z c hC hA_pos hsum_eq
      (Finset.mem_image.mpr ⟨Sum.inr j, Finset.mem_univ _, rfl⟩)
    unfold TgfqtShortProof.coeff
    rw [Fintype.sum_sum_type]
    have h1 : ∑ i : Fin r, (if z (Sum.inl i) = z (Sum.inr j) then c (Sum.inl i) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [z, hdisj i j]
    rw [h1, zero_add]
    have h2 : ∑ j' : Fin s, (if z (Sum.inr j') = z (Sum.inr j) then c (Sum.inr j') else 0) =
        (((Finset.univ.filter fun j' : Fin s => β j' = β j).card : ℕ) : ℂ) := by
      calc
        ∑ j' : Fin s, (if z (Sum.inr j') = z (Sum.inr j) then c (Sum.inr j') else 0)
          = ∑ j' : Fin s, (if β j' = β j then (1 : ℂ) else 0) :=
            Finset.sum_congr rfl fun j' _ => by simp only [z, c, Sum.elim_inr]; split_ifs <;> simp [*]
        _ = (((Finset.univ.filter fun j' : Fin s => β j' = β j).card : ℕ) : ℂ) := by
            simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h2, Nat.cast_ne_zero]
    have hne_card : (Finset.univ.filter fun j' : Fin s => β j' = β j).Nonempty :=
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
    exact (Finset.card_pos.mpr hne_card).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlead : (P.leadingCoeff : ℂ) = Pc.coeff r := by
      rw [Polynomial.leadingCoeff, hrP]
      unfold Pc
      rw [Polynomial.coeff_map, Int.coe_castRingHom]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_intCast, hlead, hP_lead,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
    calc
      ∏ i : Fin r, ‖α i‖ ≤ ∏ _i : Fin r, A := by
        gcongr with i
        exact hα_bd i
      _ = A ^ r := by simp
      _ = A ^ P.natDegree := by rw [hrP]
  · have hlead : (Q.leadingCoeff : ℂ) = Qc.coeff s := by
      rw [Polynomial.leadingCoeff, hsQ]
      unfold Qc
      rw [Polynomial.coeff_map, Int.coe_castRingHom]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_intCast, hlead, hQ_lead,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
    calc
      ∏ j : Fin s, ‖β j‖ ≤ ∏ _j : Fin s, A := by
        gcongr with j
        exact hβ_bd j
      _ = A ^ s := by simp
      _ = A ^ Q.natDegree := by rw [hsQ]
  · rw [← Real.norm_eq_abs, ← Complex.norm_real, hT_eq 1 le_rfl]
    simp only [pow_one]
    have hsum1 : ‖∑ j : Fin s, β j‖ ≤ (Q.natDegree : ℝ) * A := by
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ j : Fin s, ‖β j‖ ≤ ∑ _j : Fin s, A := Finset.sum_le_sum fun j _ => hβ_bd j
        _ = (s : ℝ) * A := by simp
        _ = (Q.natDegree : ℝ) * A := by rw [hsQ]
    have hsum2 : ‖∑ i : Fin r, α i‖ ≤ (P.natDegree : ℝ) * A := by
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ i : Fin r, ‖α i‖ ≤ ∑ _i : Fin r, A := Finset.sum_le_sum fun i _ => hα_bd i
        _ = (r : ℝ) * A := by simp
        _ = (P.natDegree : ℝ) * A := by rw [hrP]
    have htri := norm_sub_le (∑ j : Fin s, β j) (∑ i : Fin r, α i)
    linarith
  · refine ⟨Fin r ⊕ Fin s, Finset.univ, z, c, ?_, ?_⟩
    · rw [Fintype.sum_sum_type]
      simp [c, hrP, hsQ]
    · intro k hk
      rw [hT_eq k hk, Fintype.sum_sum_type]
      simp [c, z, sub_eq_add_neg, add_comm]

end ArchimedeanRoots

section PadicGaussNorm

variable {p : ℕ} [Fact p.Prime]

/-- Ultrametric Gauss norm lower bound: for any `P ∈ ℤ[X]` with `P(0) = 1`, any `0 < r' < R`,
and any power series `U ∈ ℂ_[p][[X]]` with `U(0) = 1` and `‖U_k‖ * R^k ≤ K`, there is an
index `n ≤ P.natDegree + K₀` (with `K₀` depending ONLY on `K, r', R`) at which
`‖(P * U)_n‖ * r'^n ≥ ‖P.leadingCoeff‖ * r'^(deg P)`. -/
theorem gauss_norm_poly_mul_ps (P : ℤ[X]) (hP0 : P.coeff 0 = 1)
    {r' R K : ℝ} (hr' : 0 < r') (hr'R : r' < R) (hK : 0 < K) :
    ∃ K₀ : ℕ, ∀ U : PS ℂ_[p], PowerSeries.constantCoeff U = 1 →
      (∀ k : ℕ, ‖PowerSeries.coeff k U‖ * R ^ k ≤ K) →
      ∃ n : ℕ, n ≤ P.natDegree + K₀ ∧
        ‖(P.leadingCoeff : ℂ_[p])‖ * r' ^ P.natDegree ≤
          ‖PowerSeries.coeff n (((P.map (Int.castRingHom ℂ_[p]) : ℂ_[p][X]) : PS ℂ_[p]) * U)‖ * r' ^ n := by
  have hR : 0 < R := hr'.trans hr'R
  have hratio_lt : r' / R < 1 := (div_lt_one hR).mpr hr'R
  have hratio_nn : 0 ≤ r' / R := div_nonneg hr'.le hR.le
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / K by positivity) hratio_lt
  refine ⟨K₀, fun U hU0 hU => ?_⟩
  have hU_tail : ∀ k, K₀ ≤ k → ‖PowerSeries.coeff k U‖ * r' ^ k < 1 := by
    intro k hk
    have hpow : (r' / R) ^ k ≤ (r' / R) ^ K₀ := pow_le_pow_of_le_one hratio_nn hratio_lt.le hk
    have h1 : ‖PowerSeries.coeff k U‖ * r' ^ k = (‖PowerSeries.coeff k U‖ * R ^ k) * (r' / R) ^ k := by
      rw [div_pow]; field_simp [pow_ne_zero k hR.ne']
    rw [h1]
    calc
      (‖PowerSeries.coeff k U‖ * R ^ k) * (r' / R) ^ k
        ≤ K * (r' / R) ^ K₀ := mul_le_mul (hU k) hpow (pow_nonneg hratio_nn k) hK.le
      _ < K * (1 / K) := mul_lt_mul_of_pos_left hK₀ hK
      _ = 1 := by field_simp [hK.ne']
  let fU : ℕ → ℝ := fun k => ‖PowerSeries.coeff k U‖ * r' ^ k
  have hfU0 : fU 0 = 1 := by
    unfold fU; rw [PowerSeries.coeff_zero_eq_constantCoeff, hU0, norm_one, pow_zero, mul_one]
  let S_U : Finset ℕ := Finset.range (K₀ + 1)
  have hSU_ne : S_U.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos K₀)⟩
  let M_U : ℝ := S_U.sup' hSU_ne fU
  have hMU_ge1 : 1 ≤ M_U := by
    rw [← hfU0]
    exact Finset.le_sup' fU (Finset.mem_range.mpr (Nat.succ_pos K₀))
  have hMU_all : ∀ k : ℕ, fU k ≤ M_U := fun k => by
    by_cases hk : k < K₀ + 1
    · exact Finset.le_sup' fU (Finset.mem_range.mpr hk)
    · exact (hU_tail k (by omega)).le.trans hMU_ge1
  let T_U : Finset ℕ := S_U.filter fun k => fU k = M_U
  have hTU_ne : T_U.Nonempty := by
    obtain ⟨k, hk, hfk⟩ := Finset.exists_mem_eq_sup' hSU_ne fU
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hfk.symm⟩⟩
  let k_star : ℕ := T_U.max' hTU_ne
  have hk_mem : k_star ∈ T_U := Finset.max'_mem T_U hTU_ne
  have hk_le : k_star ≤ K₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
  have hk_eq : fU k_star = M_U := (Finset.mem_filter.mp hk_mem).2
  have hk_gt : ∀ k : ℕ, k_star < k → fU k < M_U := by
    intro k hk
    by_cases hkS : k ∈ S_U
    · refine lt_of_le_of_ne (hMU_all k) fun heq => ?_
      have hle := Finset.le_max' T_U k (Finset.mem_filter.mpr ⟨hkS, heq⟩)
      omega
    · exact (hU_tail k (by simp [S_U] at hkS; omega)).trans_le hMU_ge1
  let Pcp : ℂ_[p][X] := P.map (Int.castRingHom ℂ_[p])
  let fP : ℕ → ℝ := fun j => ‖Pcp.coeff j‖ * r' ^ j
  have hfP_lead : fP P.natDegree = ‖(P.leadingCoeff : ℂ_[p])‖ * r' ^ P.natDegree := by
    unfold fP Pcp
    rw [Polynomial.coeff_map, Polynomial.leadingCoeff, Int.coe_castRingHom]
  have hfP0 : fP 0 = 1 := by
    unfold fP Pcp; simp [hP0]
  let S_P : Finset ℕ := Finset.range (P.natDegree + 1)
  have hSP_ne : S_P.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let M_P : ℝ := S_P.sup' hSP_ne fP
  have hMP_ge1 : 1 ≤ M_P := by
    rw [← hfP0]; exact Finset.le_sup' fP (Finset.mem_range.mpr (Nat.succ_pos _))
  have hMP_lead : ‖(P.leadingCoeff : ℂ_[p])‖ * r' ^ P.natDegree ≤ M_P := by
    rw [← hfP_lead]; exact Finset.le_sup' fP (Finset.mem_range.mpr (Nat.lt_succ_self _))
  have hMP_all : ∀ j : ℕ, fP j ≤ M_P := fun j => by
    by_cases hj : j < P.natDegree + 1
    · exact Finset.le_sup' fP (Finset.mem_range.mpr hj)
    · have h0 : Pcp.coeff j = 0 := by
        unfold Pcp; rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      unfold fP; rw [h0, norm_zero, zero_mul]; linarith
  let T_P : Finset ℕ := S_P.filter fun j => fP j = M_P
  have hTP_ne : T_P.Nonempty := by
    obtain ⟨j, hj, hfj⟩ := Finset.exists_mem_eq_sup' hSP_ne fP
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hfj.symm⟩⟩
  let j_star : ℕ := T_P.max' hTP_ne
  have hj_mem : j_star ∈ T_P := Finset.max'_mem T_P hTP_ne
  have hj_le : j_star ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1)
  have hj_eq : fP j_star = M_P := (Finset.mem_filter.mp hj_mem).2
  have hj_gt : ∀ j : ℕ, j_star < j → fP j < M_P := by
    intro j hj
    by_cases hjS : j ∈ S_P
    · refine lt_of_le_of_ne (hMP_all j) fun heq => ?_
      have hle := Finset.le_max' T_P j (Finset.mem_filter.mpr ⟨hjS, heq⟩)
      omega
    · have h0 : Pcp.coeff j = 0 := by
        unfold Pcp; rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (by simp [S_P] at hjS; omega), map_zero]
      unfold fP; rw [h0, norm_zero, zero_mul]; linarith
  refine ⟨j_star + k_star, Nat.add_le_add hj_le hk_le, ?_⟩
  rw [PowerSeries.coeff_mul]
  have hmem : (j_star, k_star) ∈ Finset.HasAntidiagonal.antidiagonal (j_star + k_star) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  rw [← Finset.add_sum_erase _ _ hmem]
  set main : ℂ_[p] := PowerSeries.coeff j_star (Pcp : PS ℂ_[p]) * PowerSeries.coeff k_star U
  set rest : ℂ_[p] := ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (j_star + k_star)).erase (j_star, k_star),
      PowerSeries.coeff x.1 (Pcp : PS ℂ_[p]) * PowerSeries.coeff x.2 U
  have hmain_norm : ‖main‖ * r' ^ (j_star + k_star) = M_P * M_U := by
    unfold main
    rw [Polynomial.coeff_coe, norm_mul, pow_add]
    calc
      ‖Pcp.coeff j_star‖ * ‖PowerSeries.coeff k_star U‖ * (r' ^ j_star * r' ^ k_star)
        = fP j_star * fU k_star := by unfold fP fU; ring
      _ = M_P * M_U := by rw [hj_eq, hk_eq]
  have hrest_lt : ‖rest‖ * r' ^ (j_star + k_star) < M_P * M_U := by
    have hterm_lt : ∀ x ∈ (Finset.HasAntidiagonal.antidiagonal (j_star + k_star)).erase (j_star, k_star),
        ‖PowerSeries.coeff x.1 (Pcp : PS ℂ_[p]) * PowerSeries.coeff x.2 U‖ *
          r' ^ (j_star + k_star) < M_P * M_U := by
      intro x hx
      have hne := (Finset.mem_erase.mp hx).1
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      rw [Polynomial.coeff_coe, norm_mul, ← hsum, pow_add]
      have hrew : ‖Pcp.coeff x.1‖ * ‖PowerSeries.coeff x.2 U‖ * (r' ^ x.1 * r' ^ x.2) =
          fP x.1 * fU x.2 := by unfold fP fU; ring
      rw [hrew]
      have hfP_nn : 0 ≤ fP x.1 := by unfold fP; positivity
      have hfU_nn : 0 ≤ fU x.2 := by unfold fU; positivity
      by_cases h1 : j_star < x.1
      · nlinarith [hj_gt x.1 h1, hMU_all x.2, hfP_nn, hfU_nn, hMU_ge1]
      · have h2 : k_star < x.2 := by
          by_contra hle2
          exact hne (Prod.ext (by omega) (by omega))
        nlinarith [hMP_all x.1, hk_gt x.2 h2, hfP_nn, hfU_nn, hMP_ge1]
    by_cases hempty : ((Finset.HasAntidiagonal.antidiagonal (j_star + k_star)).erase (j_star, k_star)).Nonempty
    · let S := (Finset.HasAntidiagonal.antidiagonal (j_star + k_star)).erase (j_star, k_star)
      let g : ℕ × ℕ → ℝ := fun x =>
        ‖PowerSeries.coeff x.1 (Pcp : PS ℂ_[p]) * PowerSeries.coeff x.2 U‖
      let B_s : ℝ := S.sup' hempty g
      have hB_nn : 0 ≤ B_s :=
        le_trans (norm_nonneg _) (Finset.le_sup' g hempty.choose_spec)
      have hrest_le : ‖rest‖ ≤ B_s :=
        IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB_nn fun x hx =>
          Finset.le_sup' g hx
      obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_sup' hempty g
      calc
        ‖rest‖ * r' ^ (j_star + k_star)
          ≤ B_s * r' ^ (j_star + k_star) := mul_le_mul_of_nonneg_right hrest_le (by positivity)
        _ = g x₀ * r' ^ (j_star + k_star) := by rw [← hx₀_eq]
        _ < M_P * M_U := hterm_lt x₀ hx₀
    · have : rest = 0 := by
        unfold rest; rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty]
      rw [this, norm_zero, zero_mul]
      nlinarith
  have hlt_norm : ‖rest‖ < ‖main‖ := by
    have hrpow_pos : 0 < r' ^ (j_star + k_star) := by positivity
    nlinarith
  have hnorm_eq : ‖main + rest‖ = ‖main‖ := by
    have h1 : ‖main + rest‖ ≤ max ‖main‖ ‖rest‖ := IsUltrametricDist.norm_add_le_max main rest
    have h2 : ‖main‖ ≤ max ‖main + rest‖ ‖rest‖ := by
      have := IsUltrametricDist.norm_add_le_max (main + rest) (-rest)
      simpa only [add_neg_cancel_right, norm_neg] using this
    rw [max_eq_left hlt_norm.le] at h1
    rcases le_total ‖main + rest‖ ‖rest‖ with hle | hge
    · rw [max_eq_right hle] at h2; linarith
    · rw [max_eq_left hge] at h2; exact le_antisymm h1 h2
  rw [hnorm_eq, hmain_norm]
  calc
    ‖(P.leadingCoeff : ℂ_[p])‖ * r' ^ P.natDegree
      ≤ M_P := hMP_lead
    _ = M_P * 1 := (mul_one M_P).symm
    _ ≤ M_P * M_U := mul_le_mul_of_nonneg_left hMU_ge1 (by linarith)

/-- The degree estimate also works for any normalized *factor* J of the
reduced numerator. The other factor goes into the auxiliary Gauss series,
where its norm only affects the finite index window, never the final cap. -/
theorem degree_pow_le_cap_factor {T a : ℕ → ℤ}
    (hZ : IsZeta (fun k => (T k : ℚ)) (PowerSeries.mk (fun k => (a k : ℚ))))
    {P Q : ℤ[X]} (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1)
    (hcop : IsCoprime (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ)))
    (hQF : ((Q.map (Int.castRingHom ℚ) : ℚ[X]) : PS ℚ) *
        PowerSeries.mk (fun k => (a k : ℚ)) = ((P.map (Int.castRingHom ℚ) : ℚ[X]) : PS ℚ))
    {A R_p B : ℝ} (hA : 1 ≤ A) (hAR : A < R_p) (hB : 1 ≤ B)
    {J : ℤ[X]} (hJ : J ∣ P) (hJ0 : J.coeff 0 = 1)
    (hJ_lead : |(J.leadingCoeff : ℝ)| ≤ A ^ J.natDegree)
    (hcap : capped (fun s => (T s : ℂ_[p])) R_p B) :
    (R_p / A) ^ J.natDegree ≤ B := by
  have hR_pos : 0 < R_p := by linarith
  have hA_pos : 0 < A := by linarith
  have hJ_ne : J ≠ 0 := fun h => by rw [h, Polynomial.coeff_zero] at hJ0; exact zero_ne_one hJ0
  have hlead_ne : J.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hJ_ne
  have hlead_padic : A ^ (-(J.natDegree : ℤ)) ≤ ‖(J.leadingCoeff : ℂ_[p])‖ := by
    have hprod := product_lower (p := p) hlead_ne
    rw [zpow_neg, zpow_natCast, inv_le_iff_one_le_mul₀ (by positivity)]
    have hnorm_nn : 0 ≤ ‖(J.leadingCoeff : ℂ_[p])‖ := norm_nonneg _
    calc
      (1 : ℝ) ≤ |(J.leadingCoeff : ℝ)| * ‖(J.leadingCoeff : ℂ_[p])‖ := hprod
      _ ≤ A ^ J.natDegree * ‖(J.leadingCoeff : ℂ_[p])‖ := mul_le_mul_of_nonneg_right hJ_lead hnorm_nn
      _ = ‖(J.leadingCoeff : ℂ_[p])‖ * A ^ J.natDegree := mul_comm _ _
  obtain ⟨U_tr, V_tr, hlim_tr, hGH⟩ := hcap
  choose G H hG hH hg hh using hGH
  choose Z_ps hZ_ps hZ_mul using fun N => (hG N).diff (hH N)
  let F_cp : PS ℂ_[p] := PowerSeries.mk (fun k => (a k : ℂ_[p]))
  have hZ_cp : IsZeta (fun s => (T s : ℂ_[p])) F_cp := by
    have hm := hZ.map (algebraMap ℚ ℂ_[p])
    have hx : PowerSeries.map (algebraMap ℚ ℂ_[p]) (PowerSeries.mk (fun k => (a k : ℚ))) = F_cp := by
      ext k; simp [F_cp]
    simpa only [hx, map_intCast] using hm
  have hZ_lim : ∀ k, Tendsto (fun N => PowerSeries.coeff k (Z_ps N)) atTop
      (𝓝 (PowerSeries.coeff k F_cp)) := zeta_limit hZ_ps hZ_cp hlim_tr
  let Pcp : ℂ_[p][X] := P.map (Int.castRingHom ℂ_[p])
  let Qcp : ℂ_[p][X] := Q.map (Int.castRingHom ℂ_[p])
  have hQF_cp : (Qcp : PS ℂ_[p]) * F_cp = (Pcp : PS ℂ_[p]) := by
    have hm := congrArg (PowerSeries.map (algebraMap ℚ ℂ_[p])) hQF
    rw [map_mul] at hm
    have hcoe (R : ℤ[X]) : PowerSeries.map (algebraMap ℚ ℂ_[p]) ((R.map (Int.castRingHom ℚ) : ℚ[X]) : PS ℚ) =
        ((R.map (Int.castRingHom ℂ_[p]) : ℂ_[p][X]) : PS ℂ_[p]) := by
      ext k
      rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe,
        Polynomial.coeff_map, Polynomial.coeff_map, Int.coe_castRingHom, Int.coe_castRingHom, map_intCast]
    have hx : PowerSeries.map (algebraMap ℚ ℂ_[p]) (PowerSeries.mk (fun k => (a k : ℚ))) = F_cp := by
      ext k; simp [F_cp]
    simpa only [hcoe, hx] using hm
  obtain ⟨u_rat, v_rat, huv_rat⟩ := hcop
  let ucp : ℂ_[p][X] := u_rat.map (algebraMap ℚ ℂ_[p])
  let vcp : ℂ_[p][X] := v_rat.map (algebraMap ℚ ℂ_[p])
  have huv_cp : ucp * Pcp + vcp * Qcp = 1 := by
    have hm := congrArg (Polynomial.map (algebraMap ℚ ℂ_[p])) huv_rat
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one,
      Polynomial.map_map, Polynomial.map_map] at hm
    have hcomp : (algebraMap ℚ ℂ_[p]).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ_[p] := by
      ext; simp
    simpa only [hcomp] using hm
  have huv0 : ucp.coeff 0 + vcp.coeff 0 = 1 := by
    have h := congrArg (fun f : ℂ_[p][X] => f.coeff 0) huv_cp
    simp [Polynomial.coeff_mul, Pcp, Qcp, hP0, hQ0] at h
    exact h
  let W : ℕ → PS ℂ_[p] := fun N => (Qcp : PS ℂ_[p]) * G N - (Pcp : PS ℂ_[p]) * H N
  let U_ps : ℕ → PS ℂ_[p] := fun N => (ucp : PS ℂ_[p]) * G N + (vcp : PS ℂ_[p]) * H N
  have hGN_split : ∀ N, G N = (Pcp : PS ℂ_[p]) * U_ps N + (vcp : PS ℂ_[p]) * W N := fun N => by
    unfold U_ps W
    have h1 : (Pcp : PS ℂ_[p]) * ((ucp : PS ℂ_[p]) * G N + (vcp : PS ℂ_[p]) * H N) +
        (vcp : PS ℂ_[p]) * ((Qcp : PS ℂ_[p]) * G N - (Pcp : PS ℂ_[p]) * H N) =
        ((ucp * Pcp + vcp * Qcp : ℂ_[p][X]) : PS ℂ_[p]) * G N := by
      simp only [Polynomial.coe_add, Polynomial.coe_mul]
      ring
    rw [h1, huv_cp, Polynomial.coe_one, one_mul]
  have hUN_0 : ∀ N, PowerSeries.constantCoeff (U_ps N) = 1 := fun N => by
    unfold U_ps
    rw [map_add, map_mul, map_mul, (hG N).1, (hH N).1, mul_one, mul_one,
      ← PowerSeries.coeff_zero_eq_constantCoeff,
      Polynomial.coeff_coe, Polynomial.coeff_coe]
    exact huv0
  have poly_cap : ∀ (S : ℂ_[p][X]), ∃ C_S : ℝ, 0 < C_S ∧ capSeries (S : PS ℂ_[p]) R_p C_S := by
    intro S
    let C_S : ℝ := (∑ j ∈ Finset.range (S.natDegree + 1), ‖S.coeff j‖ * R_p ^ j) + 1
    refine ⟨C_S, by positivity, fun i => ?_⟩
    dsimp only
    rw [Polynomial.coeff_coe]
    by_cases hi : i < S.natDegree + 1
    · have hle := Finset.single_le_sum (f := fun j => ‖S.coeff j‖ * R_p ^ j)
        (fun _ _ => by positivity) (Finset.mem_range.mpr hi)
      unfold C_S; linarith
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]; positivity
  obtain ⟨Cu, hCu_pos, hCu⟩ := poly_cap ucp
  obtain ⟨Cv, hCv_pos, hCv⟩ := poly_cap vcp
  let K_U : ℝ := (Cu + Cv) * B
  have hKU_pos : 0 < K_U := by positivity
  have hUN_cap : ∀ N k, ‖PowerSeries.coeff k (U_ps N)‖ * R_p ^ k ≤ K_U := fun N k => by
    unfold U_ps
    rw [map_add]
    have h1 := (hCu.mul hR_pos (hg N)) k
    have h2 := (hCv.mul hR_pos (hh N)) k
    have htri := norm_add_le (PowerSeries.coeff k ((ucp : PS ℂ_[p]) * G N))
      (PowerSeries.coeff k ((vcp : PS ℂ_[p]) * H N))
    calc
      ‖PowerSeries.coeff k ((ucp : PS ℂ_[p]) * G N) + PowerSeries.coeff k ((vcp : PS ℂ_[p]) * H N)‖ * R_p ^ k
        ≤ (‖PowerSeries.coeff k ((ucp : PS ℂ_[p]) * G N)‖ +
            ‖PowerSeries.coeff k ((vcp : PS ℂ_[p]) * H N)‖) * R_p ^ k :=
          mul_le_mul_of_nonneg_right htri (by positivity)
      _ = ‖PowerSeries.coeff k ((ucp : PS ℂ_[p]) * G N)‖ * R_p ^ k +
          ‖PowerSeries.coeff k ((vcp : PS ℂ_[p]) * H N)‖ * R_p ^ k := by ring
      _ ≤ Cu * B + Cv * B := add_le_add h1 h2
      _ = K_U := by unfold K_U; ring
  have hW_lim : ∀ k, Tendsto (fun N => PowerSeries.coeff k ((vcp : PS ℂ_[p]) * W N)) atTop (𝓝 0) := by
    have hWZ : ∀ N, (vcp : PS ℂ_[p]) * W N =
        ((vcp : PS ℂ_[p]) * H N) * ((Qcp : PS ℂ_[p]) * Z_ps N - (Pcp : PS ℂ_[p])) := fun N => by
      unfold W
      rw [← hZ_mul N]
      ring
    have hdiff_lim : ∀ j, Tendsto (fun N => PowerSeries.coeff j ((Qcp : PS ℂ_[p]) * Z_ps N - (Pcp : PS ℂ_[p])))
        atTop (𝓝 0) := by
      intro j
      have h0 : PowerSeries.coeff j ((Qcp : PS ℂ_[p]) * F_cp - (Pcp : PS ℂ_[p])) = 0 := by
        rw [hQF_cp, sub_self, map_zero]
      rw [← h0]
      simp only [map_sub, PowerSeries.coeff_mul]
      refine Tendsto.sub ?_ tendsto_const_nhds
      exact tendsto_finsetSum _ fun x _ => Tendsto.const_mul _ (hZ_lim x.2)
    intro k
    have hmul_eq : ∀ N, PowerSeries.coeff k ((vcp : PS ℂ_[p]) * W N) =
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
          PowerSeries.coeff x.1 ((vcp : PS ℂ_[p]) * H N) *
          PowerSeries.coeff x.2 ((Qcp : PS ℂ_[p]) * Z_ps N - (Pcp : PS ℂ_[p])) := fun N => by
      rw [hWZ, PowerSeries.coeff_mul]
    simp_rw [hmul_eq]
    rw [show (0 : ℂ_[p]) = ∑ _x ∈ Finset.HasAntidiagonal.antidiagonal k, (0 : ℂ_[p]) by simp]
    refine tendsto_finsetSum _ fun x _ => ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero
      (g := fun N => (Cv * B / R_p ^ x.1) *
        ‖PowerSeries.coeff x.2 ((Qcp : PS ℂ_[p]) * Z_ps N - (Pcp : PS ℂ_[p]))‖)
      (fun _ => norm_nonneg _) (fun N => ?_) ?_
    · rw [norm_mul]
      have hbd : ‖PowerSeries.coeff x.1 ((vcp : PS ℂ_[p]) * H N)‖ ≤ Cv * B / R_p ^ x.1 := by
        rw [le_div_iff₀ (by positivity)]
        exact (hCv.mul hR_pos (hh N)) x.1
      exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
    · simpa only [mul_zero] using Tendsto.const_mul (Cv * B / R_p ^ x.1)
        ((tendsto_zero_iff_norm_tendsto_zero.mp (hdiff_lim x.2)))
  obtain ⟨V, hPV⟩ := hJ
  have hV0 : V.coeff 0 = 1 := by
    have h := hP0
    rw [hPV] at h
    simpa [Polynomial.coeff_mul,hJ0] using h
  let Vcp := V.map (Int.castRingHom ℂ_[p])
  have hfac : Pcp = J.map (Int.castRingHom ℂ_[p]) * Vcp := by
    unfold Pcp Vcp
    rw [hPV,Polynomial.map_mul]
  obtain ⟨C_V,hCV_pos,hCV⟩ := poly_cap Vcp
  have haux0 (N : ℕ) : PowerSeries.constantCoeff ((Vcp : PS ℂ_[p]) * U_ps N) = 1 := by
    rw [map_mul,hUN_0,mul_one,← PowerSeries.coeff_zero_eq_constantCoeff,
      Polynomial.coeff_coe]
    simp [Vcp,hV0]
  have haux (N : ℕ) : capSeries ((Vcp : PS ℂ_[p]) * U_ps N) R_p (C_V * K_U) :=
    hCV.mul hR_pos (hUN_cap N)
  have hlt_all : ∀ r' : ℝ, A < r' → r' < R_p → (r' / A) ^ J.natDegree ≤ B := by
    intro r' hAr' hr'R
    have hr'_pos : 0 < r' := hA_pos.trans hAr'
    obtain ⟨K₀, hgauss⟩ := gauss_norm_poly_mul_ps (p := p) J hJ0 hr'_pos hr'R (mul_pos hCV_pos hKU_pos)
    have htarget_pos : 0 < ‖(J.leadingCoeff : ℂ_[p])‖ * r' ^ J.natDegree := by
      have hne_cp : (J.leadingCoeff : ℂ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hlead_ne
      exact mul_pos (norm_pos_iff.mpr hne_cp) (by positivity)
    have hev : ∀ n ∈ Finset.range (J.natDegree + K₀ + 1),
        ∀ᶠ N in atTop, ‖PowerSeries.coeff n ((vcp : PS ℂ_[p]) * W N)‖ * r' ^ n <
          ‖(J.leadingCoeff : ℂ_[p])‖ * r' ^ J.natDegree := by
      intro n _
      have hlim_n : Tendsto (fun N => ‖PowerSeries.coeff n ((vcp : PS ℂ_[p]) * W N)‖ * r' ^ n)
          atTop (𝓝 0) := by
        simpa only [zero_mul] using (tendsto_zero_iff_norm_tendsto_zero.mp (hW_lim n)).mul_const (r' ^ n)
      exact (tendsto_order.mp hlim_n).2 _ htarget_pos
    have hev_all : ∀ᶠ N in atTop, ∀ n ∈ Finset.range (J.natDegree + K₀ + 1),
        ‖PowerSeries.coeff n ((vcp : PS ℂ_[p]) * W N)‖ * r' ^ n <
          ‖(J.leadingCoeff : ℂ_[p])‖ * r' ^ J.natDegree :=
      (Finset.eventually_all _).mpr hev
    obtain ⟨N, hN⟩ := hev_all.exists
    obtain ⟨n, hn_le, hgn⟩ := hgauss _ (haux0 N) (haux N)
    rw [← mul_assoc,← Polynomial.coe_mul,← hfac] at hgn
    have hsmall := hN n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn_le))
    have hGN_n : PowerSeries.coeff n (G N) =
        PowerSeries.coeff n ((Pcp : PS ℂ_[p]) * U_ps N) +
        PowerSeries.coeff n ((vcp : PS ℂ_[p]) * W N) := by
      rw [← map_add, ← hGN_split N]
    have hlt_n : ‖PowerSeries.coeff n ((vcp : PS ℂ_[p]) * W N)‖ <
        ‖PowerSeries.coeff n ((Pcp : PS ℂ_[p]) * U_ps N)‖ := by
      have hpow_pos : 0 < r' ^ n := by positivity
      nlinarith
    have hnorm_G : ‖PowerSeries.coeff n (G N)‖ =
        ‖PowerSeries.coeff n ((Pcp : PS ℂ_[p]) * U_ps N)‖ := by
      rw [hGN_n]
      set a1 := PowerSeries.coeff n ((Pcp : PS ℂ_[p]) * U_ps N)
      set b1 := PowerSeries.coeff n ((vcp : PS ℂ_[p]) * W N)
      have h1 : ‖a1 + b1‖ ≤ max ‖a1‖ ‖b1‖ := IsUltrametricDist.norm_add_le_max a1 b1
      have h2 : ‖a1‖ ≤ max ‖a1 + b1‖ ‖b1‖ := by
        have := IsUltrametricDist.norm_add_le_max (a1 + b1) (-b1)
        simpa only [add_neg_cancel_right, norm_neg] using this
      rw [max_eq_left hlt_n.le] at h1
      rcases le_total ‖a1 + b1‖ ‖b1‖ with hle | hge
      · rw [max_eq_right hle] at h2; linarith
      · rw [max_eq_left hge] at h2; exact le_antisymm h1 h2
    have hcap_G : ‖PowerSeries.coeff n (G N)‖ * r' ^ n ≤ B := by
      calc
        ‖PowerSeries.coeff n (G N)‖ * r' ^ n
          ≤ ‖PowerSeries.coeff n (G N)‖ * R_p ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr'_pos.le hr'R.le n) (norm_nonneg _)
        _ ≤ B := hg N n
    calc
      (r' / A) ^ J.natDegree
        = A ^ (-(J.natDegree : ℤ)) * r' ^ J.natDegree := by
          rw [zpow_neg, zpow_natCast, div_pow, div_eq_inv_mul]
      _ ≤ ‖(J.leadingCoeff : ℂ_[p])‖ * r' ^ J.natDegree :=
          mul_le_mul_of_nonneg_right hlead_padic (by positivity)
      _ ≤ ‖PowerSeries.coeff n ((Pcp : PS ℂ_[p]) * U_ps N)‖ * r' ^ n := hgn
      _ = ‖PowerSeries.coeff n (G N)‖ * r' ^ n := by rw [hnorm_G]
      _ ≤ B := hcap_G
  by_contra hgt
  push Not at hgt
  have hcont : Continuous (fun x : ℝ => (x / A) ^ J.natDegree) := by fun_prop
  have hnhds : ∀ᶠ x in 𝓝 R_p, B < (x / A) ^ J.natDegree :=
    hcont.continuousAt.eventually (lt_mem_nhds hgt)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds
  let r' : ℝ := R_p - min (δ / 2) ((R_p - A) / 2)
  have hAr' : A < r' := by
    unfold r'
    have : min (δ / 2) ((R_p - A) / 2) ≤ (R_p - A) / 2 := min_le_right _ _
    linarith
  have hr'R : r' < R_p := by
    unfold r'
    have : 0 < min (δ / 2) ((R_p - A) / 2) := lt_min (by linarith) (by linarith)
    linarith
  have hdist : dist r' R_p < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    unfold r'
    have : min (δ / 2) ((R_p - A) / 2) ≤ δ / 2 := min_le_left _ _
    linarith
  exact not_lt_of_ge (hlt_all r' hAr' hr'R) (hδ hdist)

/-- Degree bound `(R_p / A)^deg P ≤ B` from `capped` + Fatou + Gauss norm. -/
theorem degree_pow_le_cap {T a : ℕ → ℤ}
    (hZ : IsZeta (fun k => (T k : ℚ)) (PowerSeries.mk (fun k => (a k : ℚ))))
    {P Q : ℤ[X]} (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1)
    (hcop : IsCoprime (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ)))
    (hQF : ((Q.map (Int.castRingHom ℚ) : ℚ[X]) : PS ℚ) *
        PowerSeries.mk (fun k => (a k : ℚ)) = ((P.map (Int.castRingHom ℚ) : ℚ[X]) : PS ℚ))
    {A R_p B : ℝ} (hA : 1 ≤ A) (hAR : A < R_p) (hB : 1 ≤ B)
    (hP_lead : |(P.leadingCoeff : ℝ)| ≤ A ^ P.natDegree)
    (hcap : capped (fun s => (T s : ℂ_[p])) R_p B) :
    (R_p / A) ^ P.natDegree ≤ B := by
  exact degree_pow_le_cap_factor hZ hP0 hQ0 hcop hQF hA hAR hB (dvd_refl P) hP0 hP_lead hcap

/-- Use the same reduced integral numerator and denominator for T and -T. -/
theorem reduced_zeta_pair {T : ℕ → ℤ}
    (hrat : ∃ (P₀ Q₀ : ℚ[X]), Q₀.coeff 0 = 1 ∧
      ∃ a : ℕ → ℤ, IsZeta (fun k => (T k : ℚ)) (PowerSeries.mk (fun k => (a k : ℚ))) ∧
        (Q₀ : PS ℚ) * PowerSeries.mk (fun k => (a k : ℚ)) = (P₀ : PS ℚ)) :
    ∃ (P Q : ℤ[X]) (a b : ℕ → ℤ), P.coeff 0 = 1 ∧ Q.coeff 0 = 1 ∧
      IsCoprime (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ)) ∧
      IsZeta (fun k => (T k : ℚ)) (PowerSeries.mk (fun k => (a k : ℚ))) ∧
      ((Q.map (Int.castRingHom ℚ)) : PS ℚ) * PowerSeries.mk (fun k => (a k : ℚ)) =
        ((P.map (Int.castRingHom ℚ)) : PS ℚ) ∧
      IsZeta (fun k => ((-T k : ℤ) : ℚ)) (PowerSeries.mk (fun k => (b k : ℚ))) ∧
      ((P.map (Int.castRingHom ℚ)) : PS ℚ) * PowerSeries.mk (fun k => (b k : ℚ)) =
        ((Q.map (Int.castRingHom ℚ)) : PS ℚ) := by
  obtain ⟨P₀, Q₀, hQ₀, a, hZ, hQF₀⟩ := hrat
  obtain ⟨U, V, huv, hV0, hVF⟩ := rat_reduce hQ₀ hQF₀
  let P_q : ℚ[X] := Polynomial.C (V.coeff 0)⁻¹ * U
  let Q_q : ℚ[X] := Polynomial.C (V.coeff 0)⁻¹ * V
  have hQ_q0 : Q_q.coeff 0 = 1 := by
    unfold Q_q; rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hV0]
  have hcop_q : IsCoprime P_q Q_q := by
    obtain ⟨u, v, huv'⟩ := huv
    refine ⟨Polynomial.C (V.coeff 0) * u, Polynomial.C (V.coeff 0) * v, ?_⟩
    unfold P_q Q_q
    have hmul : Polynomial.C (V.coeff 0) * Polynomial.C (V.coeff 0)⁻¹ = (1 : ℚ[X]) := by
      rw [← map_mul, mul_inv_cancel₀ hV0, map_one]
    calc
      Polynomial.C (V.coeff 0) * u * (Polynomial.C (V.coeff 0)⁻¹ * U) +
          Polynomial.C (V.coeff 0) * v * (Polynomial.C (V.coeff 0)⁻¹ * V)
        = (Polynomial.C (V.coeff 0) * Polynomial.C (V.coeff 0)⁻¹) * (u * U + v * V) := by ring
      _ = 1 := by rw [hmul, huv', mul_one]
  have hQF_q : (Q_q : PS ℚ) * PowerSeries.mk (fun k => (a k : ℚ)) = (P_q : PS ℚ) := by
    unfold P_q Q_q
    rw [Polynomial.coe_mul, Polynomial.coe_mul, mul_assoc, hVF]
  have ha0 : a 0 = 1 := by
    have h1 := hZ.1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk] at h1
    exact_mod_cast h1
  obtain ⟨P, Q, hP_map, hQ_map, hP0, hQ0⟩ := fatou_int_polys ha0 hcop_q hQ_q0 hQF_q
  rw [← hP_map, ← hQ_map] at hcop_q hQF_q
  have hF_unit : IsUnit (PowerSeries.mk a : PS ℤ) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, ha0]
      exact isUnit_one)
  obtain ⟨G_int, hFG_int⟩ := hF_unit.exists_right_inv
  let b : ℕ → ℤ := fun k => PowerSeries.coeff k G_int
  have hG_eq : PowerSeries.mk b = G_int := by ext k; simp [b]
  have hFG_rat : PowerSeries.mk (fun k => (a k : ℚ)) * PowerSeries.mk (fun k => (b k : ℚ)) = 1 := by
    have hm := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hFG_int
    rw [map_mul, map_one, ← hG_eq] at hm
    have hmap (f : ℕ → ℤ) : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk f) =
        PowerSeries.mk (fun k => (f k : ℚ)) := by ext k; simp
    simpa only [hmap] using hm
  have hZ_neg : IsZeta (fun k => ((-T k : ℤ) : ℚ)) (PowerSeries.mk (fun k => (b k : ℚ))) := by
    obtain ⟨G_rat, hG_rat, hFG_rat'⟩ := hZ.reverse
    have heq : G_rat = PowerSeries.mk (fun k => (b k : ℚ)) := by
      calc
        G_rat = 1 * G_rat := (one_mul _).symm
        _ = (PowerSeries.mk (fun k => (b k : ℚ)) * PowerSeries.mk (fun k => (a k : ℚ))) * G_rat := by
          rw [mul_comm (PowerSeries.mk (fun k => (b k : ℚ))), hFG_rat]
        _ = PowerSeries.mk (fun k => (b k : ℚ)) * (PowerSeries.mk (fun k => (a k : ℚ)) * G_rat) :=
          mul_assoc _ _ _
        _ = PowerSeries.mk (fun k => (b k : ℚ)) := by rw [hFG_rat', mul_one]
    rw [← heq]
    simpa only [Int.cast_neg] using hG_rat
  have hPF_q : ((P.map (Int.castRingHom ℚ) : ℚ[X]) : PS ℚ) *
      PowerSeries.mk (fun k => (b k : ℚ)) = ((Q.map (Int.castRingHom ℚ) : ℚ[X]) : PS ℚ) := by
    calc
      ((P.map (Int.castRingHom ℚ) : ℚ[X]) : PS ℚ) * PowerSeries.mk (fun k => (b k : ℚ))
        = (((Q.map (Int.castRingHom ℚ) : ℚ[X]) : PS ℚ) * PowerSeries.mk (fun k => (a k : ℚ))) *
            PowerSeries.mk (fun k => (b k : ℚ)) := by rw [← hQF_q]
      _ = ((Q.map (Int.castRingHom ℚ) : ℚ[X]) : PS ℚ) *
            (PowerSeries.mk (fun k => (a k : ℚ)) * PowerSeries.mk (fun k => (b k : ℚ))) := mul_assoc _ _ _
      _ = ((Q.map (Int.castRingHom ℚ) : ℚ[X]) : PS ℚ) := by rw [hFG_rat, mul_one]
  exact ⟨P,Q,a,b,hP0,hQ0,hcop_q,hZ,hQF_q,hZ_neg,hPF_q⟩

theorem degree_le_log {A R_p B : ℝ} (hA : 1 ≤ A) (hAR : A < R_p)
    {n : ℕ} (hn : (R_p / A) ^ n ≤ B) : (n : ℝ) ≤ Real.log B / Real.log (R_p / A) := by
  have hA_pos : 0 < A := by linarith
  have hratio_gt1 : 1 < R_p / A := (one_lt_div hA_pos).mpr hAR
  have hlog_pos : 0 < Real.log (R_p / A) := Real.log_pos hratio_gt1
  rw [le_div_iff₀ hlog_pos]
  have hpow_pos : 0 < (R_p / A) ^ n := by positivity
  have hl := Real.log_le_log hpow_pos hn
  rwa [Real.log_pow] at hl

private theorem sharp_pole_and_expansion {T : ℕ → ℤ}
    (hrat : ∃ (P₀ Q₀ : ℚ[X]), Q₀.coeff 0 = 1 ∧
      ∃ a : ℕ → ℤ, IsZeta (fun k => (T k : ℚ)) (PowerSeries.mk (fun k => (a k : ℚ))) ∧
        (Q₀ : PS ℚ) * PowerSeries.mk (fun k => (a k : ℚ)) = (P₀ : PS ℚ))
    {C_arch A R_p B : ℝ} (hC : 0 ≤ C_arch) (hA : 1 ≤ A) (hAR : A < R_p) (hB : 1 ≤ B)
    (harch : ∀ s : ℕ, 1 ≤ s → |(T s : ℝ)| ≤ C_arch * A ^ s)
    (hcap : capped (fun s => (T s : ℂ_[p])) R_p B) :
    |(T 1 : ℝ)| ≤ (2 * (Real.log B / Real.log (R_p / A))) * A ∧
    expansion (fun s => (T s : ℝ)) (2 * (Real.log B / Real.log (R_p / A))) := by
  obtain ⟨P,Q,a,b,hP0,hQ0,hcop_q,hZ,hQF_q,hZ_neg,hPF_q⟩ := reduced_zeta_pair hrat
  obtain ⟨hP_lead, hQ_lead, hT1, hexp⟩ :=
    leadingCoeff_bound_of_arch hZ hP0 hQ0 hcop_q hQF_q hC hA harch
  have hdegP_pow : (R_p / A) ^ P.natDegree ≤ B :=
    degree_pow_le_cap hZ hP0 hQ0 hcop_q hQF_q hA hAR hB hP_lead hcap
  have hcap_neg : capped (fun s => ((-T s : ℤ) : ℂ_[p])) R_p B := by
    simpa only [Int.cast_neg] using hcap.neg
  have hdegQ_pow : (R_p / A) ^ Q.natDegree ≤ B :=
    degree_pow_le_cap hZ_neg hQ0 hP0 hcop_q.symm hPF_q hA hAR hB hQ_lead hcap_neg
  have hP_le := degree_le_log hA hAR hdegP_pow
  have hQ_le := degree_le_log hA hAR hdegQ_pow
  have hmass : (P.natDegree : ℝ) + (Q.natDegree : ℝ) ≤
      2 * (Real.log B / Real.log (R_p / A)) := by linarith
  exact ⟨hT1.trans (mul_le_mul_of_nonneg_right hmass (by linarith)), hexp.mono hmass⟩

/-- **Master Sharp Pole Bound** (independent of `C_arch` and of the coarse rationality radius):
If `T : ℕ → ℤ` has an integer-coefficient rational zeta series, satisfies
`|T s| ≤ C_arch * A^s` for all `s ≥ 1` (`1 ≤ A`), and is `capped` at `R_p > A` with bound `B ≥ 1`,
then `|T 1| ≤ (2 * (Real.log B / Real.log (R_p / A))) * A`. -/
theorem sharp_pole_bound {T : ℕ → ℤ}
    (hrat : ∃ (P₀ Q₀ : ℚ[X]), Q₀.coeff 0 = 1 ∧
      ∃ a : ℕ → ℤ, IsZeta (fun k => (T k : ℚ)) (PowerSeries.mk (fun k => (a k : ℚ))) ∧
        (Q₀ : PS ℚ) * PowerSeries.mk (fun k => (a k : ℚ)) = (P₀ : PS ℚ))
    {C_arch A R_p B : ℝ} (hC : 0 ≤ C_arch) (hA : 1 ≤ A) (hAR : A < R_p) (hB : 1 ≤ B)
    (harch : ∀ s : ℕ, 1 ≤ s → |(T s : ℝ)| ≤ C_arch * A ^ s)
    (hcap : capped (fun s => (T s : ℂ_[p])) R_p B) :
    |(T 1 : ℝ)| ≤ (2 * (Real.log B / Real.log (R_p / A))) * A := by
  exact (sharp_pole_and_expansion hrat hC hA hAR hB harch hcap).1

/-- **Master Sharp Expansion Bound**: under the same hypotheses as `sharp_pole_bound`,
`T : ℕ → ℤ` admits a finite exponential-sum `expansion` with total coefficient weight at most
`2 * (Real.log B / Real.log (R_p / A))` (compatible with `OnTower.of_expansion`). -/
theorem sharp_expansion_of_cap {T : ℕ → ℤ}
    (hrat : ∃ (P₀ Q₀ : ℚ[X]), Q₀.coeff 0 = 1 ∧
      ∃ a : ℕ → ℤ, IsZeta (fun k => (T k : ℚ)) (PowerSeries.mk (fun k => (a k : ℚ))) ∧
        (Q₀ : PS ℚ) * PowerSeries.mk (fun k => (a k : ℚ)) = (P₀ : PS ℚ))
    {C_arch A R_p B : ℝ} (hC : 0 ≤ C_arch) (hA : 1 ≤ A) (hAR : A < R_p) (hB : 1 ≤ B)
    (harch : ∀ s : ℕ, 1 ≤ s → |(T s : ℝ)| ≤ C_arch * A ^ s)
    (hcap : capped (fun s => (T s : ℂ_[p])) R_p B) :
    expansion (fun s => (T s : ℝ)) (2 * (Real.log B / Real.log (R_p / A))) := by
  exact (sharp_pole_and_expansion hrat hC hA hAR hB harch hcap).2

/-- Extract rationality of the zeta series of `T : ℕ → ℤ` from `IntegralTrace T` plus
any coarse Borel–Dwork cap (`S > 4`, `|T s| ≤ (S^13)^s`, `capped T (S^14) ((S^14)^L)`). -/
theorem exists_rat_of_coarse_capped {T : ℕ → ℤ} (ht : IntegralTrace T)
    {S : ℝ} (hS : 4 < S) {L : ℕ}
    (ha : ∀ i, 1 ≤ i → |(T i : ℝ)| ≤ (S ^ 13) ^ i)
    (hp : capped (fun i => (T i : ℂ_[p])) (S ^ 14) ((S ^ 14) ^ L)) :
    ∃ (P₀ Q₀ : ℚ[X]), Q₀.coeff 0 = 1 ∧
      ∃ a : ℕ → ℤ, IsZeta (fun k => (T k : ℚ)) (PowerSeries.mk (fun k => (a k : ℚ))) ∧
        (Q₀ : PS ℚ) * PowerSeries.mk (fun k => (a k : ℚ)) = (P₀ : PS ℚ) := by
  obtain ⟨a, he⟩ := ht
  have h0 : (a 0 : ℚ) = 1 := by
    have h := he.1
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk] at h
  have hf : ∀ n, |(a n : ℝ)| ≤ (S ^ 13) ^ n := fun n => by
    simpa only [PowerSeries.coeff_mk, Rat.cast_intCast] using arch_zeta he ha n
  have hz : IsZeta (fun i => (T i : ℂ_[p])) (PowerSeries.mk (fun k => (a k : ℂ_[p]))) := by
    have h := he.map (algebraMap ℚ ℂ_[p])
    have hx : PowerSeries.map (algebraMap ℚ ℂ_[p]) (PowerSeries.mk (fun n => (a n : ℚ))) =
        PowerSeries.mk (fun n => (a n : ℂ_[p])) := by
      ext n; simp
    simpa only [hx, map_intCast] using h
  have hs : 0 < S := by linarith
  have hd (m : ℕ) (hm : 56 * L + 1 ≤ m) :
      (hankelMatrix (fun i => (a i : ℚ)) m).det = 0 := by
    apply hankel_zero (p := p) (by positivity) hf (by positivity) (margin_hankel hS hm)
    simpa only [PowerSeries.coeff_mk] using hp.hankel (by positivity) hz m
  obtain ⟨P, Q, hQ, _, _, hQF⟩ := rational_degree h0 hd
  exact ⟨P, Q, hQ, a, he, hQF⟩

end PadicGaussNorm

end LongDivisor
