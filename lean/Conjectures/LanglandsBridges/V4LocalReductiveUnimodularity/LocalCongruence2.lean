import Mathlib
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterPart4

/-!
Linear-term approximation and Lipschitz estimate for a root `vStar` of `fK (u, vStar u) = 0`
over a `WithZero (Multiplicative ℤ)`-valued field, independent of `newton_hensel`'s internals.
-/

namespace V4LRU.LocalCongruence2
noncomputable section

open MvPolynomial
open scoped BigOperators Classical

private lemma val_sum_le {R Γ α : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation R Γ) (S : Finset α) (f : α → R) (B : Γ)
    (hf : ∀ x ∈ S, v (f x) ≤ B) : v (∑ x ∈ S, f x) ≤ B := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.sum_insert hx]
    exact (v.map_add _ _).trans (max_le (hf x (Finset.mem_insert_self x S))
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy)))

private lemma hex_nat_val {K : Type*} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
    (x : K) : ∃ m : ℕ, Valued.v x ≤ WithZero.exp (m : ℤ) := by
  cases hv : Valued.v x with
  | zero => exact ⟨0, by simp⟩
  | coe g => exact ⟨(Multiplicative.toAdd g).toNat, by
      change WithZero.exp (Multiplicative.toAdd g) ≤ WithZero.exp ((Multiplicative.toAdd g).toNat : ℤ)
      exact WithZero.exp_le_exp.mpr (Int.self_le_toNat _)⟩

/-- Extract the linear approximation `vStar u a = v1 a u + O(exp (-(2*M - C_lin)))`
from any `vIter1` matching `vStar` to order `2` and solving `fK(X, vIter1) ∈ powIdeal 2`. -/
lemma linear_approx_of_powIdeal2 {K : Type*} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
    {r' s : ℕ}
    (fK : Fin s → MvPolynomial (Fin r' ⊕ Fin s) K)
    (hfK0 : ∀ b, eval 0 (fK b) = 0)
    (J0K : Matrix (Fin s) (Fin s) K)
    (hJ0K_def : ∀ b a, J0K b a = eval 0 (pderiv (Sum.inr a) (fK b)))
    (hJ0K : IsUnit J0K.det)
    (vIter1 : Fin s → MvPolynomial (Fin r') K)
    (hv1_mem : ∀ a, vIter1 a ∈ ICCDL.powIdeal K r' 1)
    (hres1 : ∀ b, bind₁ (Sum.elim X vIter1) (fK b) ∈ ICCDL.powIdeal K r' 2)
    (vStar : (Fin r' → K) → Fin s → K)
    (M0 C1 : ℕ)
    (happrox : ∀ u : Fin r' → K, ∀ M : ℕ, max M0 C1 ≤ M →
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
      ∀ a, Valued.v (vStar u a - eval u (vIter1 a)) ≤ WithZero.exp (-((M : ℤ) * 2 - C1))) :
    ∃ (M_lin C_lin : ℕ), ∀ u : Fin r' → K, ∀ M : ℕ, M_lin ≤ M →
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
      let v1 := fun a : Fin s => eval u (-∑ b : Fin s, C (J0K⁻¹ a b) * bind₁ (Sum.elim X 0) (fK b))
      ∀ a, Valued.v (vStar u a - v1 a) ≤ WithZero.exp (-((M : ℤ) * 2 - C_lin)) := by
  let vLin : Fin s → MvPolynomial (Fin r') K := fun a =>
    -∑ b : Fin s, C (J0K⁻¹ a b) * bind₁ (Sum.elim X 0) (fK b)
  -- Show vIter1 a - vLin a ∈ powIdeal 2 for every a
  have hdiff_mem : ∀ a : Fin s, vIter1 a - vLin a ∈ ICCDL.powIdeal K r' 2 := fun a => by
    have hf_lin : ∀ b : Fin s,
        bind₁ (Sum.elim X vIter1) (fK b) -
          (bind₁ (Sum.elim X 0) (fK b) + ∑ c : Fin s, C (J0K b c) * vIter1 c) ∈
          ICCDL.powIdeal K r' 2 := fun b => by
      have hsplit : ∀ (q : MvPolynomial (Fin r' ⊕ Fin s) K),
          bind₁ (Sum.elim X vIter1) q -
            (bind₁ (Sum.elim X 0) q + ∑ c : Fin s, C (eval 0 (pderiv (Sum.inr c) q)) * vIter1 c) ∈
            ICCDL.powIdeal K r' 2 := fun q => by
        rw [q.as_sum]
        have hlin : ∀ (S : Finset ((Fin r' ⊕ Fin s) →₀ ℕ)),
            bind₁ (Sum.elim X vIter1) (∑ α ∈ S, monomial α (q.coeff α)) -
              (bind₁ (Sum.elim X 0) (∑ α ∈ S, monomial α (q.coeff α)) +
                ∑ c : Fin s, C (eval 0 (pderiv (Sum.inr c) (∑ α ∈ S, monomial α (q.coeff α)))) * vIter1 c) =
            ∑ α ∈ S, (bind₁ (Sum.elim X vIter1) (monomial α (q.coeff α)) -
              (bind₁ (Sum.elim X 0) (monomial α (q.coeff α)) +
                ∑ c : Fin s, C (eval 0 (pderiv (Sum.inr c) (monomial α (q.coeff α)))) * vIter1 c)) := fun S => by
          simp only [map_sum, Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          rw [Finset.sum_comm]
        rw [hlin]
        refine Ideal.sum_mem _ fun α _ => ?_
        have hterm : bind₁ (Sum.elim X vIter1) (monomial α (q.coeff α)) =
            C (q.coeff α) * ∏ j : Fin r' ⊕ Fin s, Sum.elim X vIter1 j ^ α j := by
          rw [monomial_eq, map_mul, bind₁_C_right]
          congr 1
          rw [Finsupp.prod, map_prod]
          calc ∏ j ∈ α.support, bind₁ (Sum.elim X vIter1) (X j ^ α j)
              = ∏ j ∈ α.support, Sum.elim X vIter1 j ^ α j :=
                Finset.prod_congr rfl fun j _ => by simp [map_pow]
            _ = ∏ j : Fin r' ⊕ Fin s, Sum.elim X vIter1 j ^ α j :=
                Finset.prod_subset (Finset.subset_univ _) fun j _ hj => by
                  rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
        have hterm0 : bind₁ (Sum.elim X 0) (monomial α (q.coeff α)) =
            C (q.coeff α) * ∏ j : Fin r' ⊕ Fin s, Sum.elim X (0 : Fin s → MvPolynomial (Fin r') K) j ^ α j := by
          rw [monomial_eq, map_mul, bind₁_C_right]
          congr 1
          rw [Finsupp.prod, map_prod]
          calc ∏ j ∈ α.support, bind₁ (Sum.elim X (0 : Fin s → MvPolynomial (Fin r') K)) (X j ^ α j)
              = ∏ j ∈ α.support, Sum.elim X (0 : Fin s → MvPolynomial (Fin r') K) j ^ α j :=
                Finset.prod_congr rfl fun j _ => by simp [map_pow]
            _ = ∏ j : Fin r' ⊕ Fin s, Sum.elim X (0 : Fin s → MvPolynomial (Fin r') K) j ^ α j :=
                Finset.prod_subset (Finset.subset_univ _) fun j _ hj => by
                  rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
        by_cases h0 : α = 0
        · subst h0
          rw [hterm, hterm0]
          simp [pderiv_C]
        · by_cases h1 : α.sum (fun _ e => e) = 1
          · obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp h0
            simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
            have hsing : α = Finsupp.single j 1 := by
              ext k; by_cases hkj : k = j
              · subst hkj; simp
                have hle := Finset.single_le_sum (f := fun l => α l) (fun _ _ => Nat.zero_le _)
                  (Finsupp.mem_support_iff.mpr hj)
                have h1' : ∑ l ∈ α.support, α l = 1 := h1
                omega
              · simp only [Finsupp.single_eq_of_ne hkj]; by_contra hkn
                have hsub : ({j, k} : Finset (Fin r' ⊕ Fin s)) ⊆ α.support := fun l hl => by
                  rcases Finset.mem_insert.mp hl with rfl | hl
                  · exact Finsupp.mem_support_iff.mpr hj
                  · rw [Finset.mem_singleton.mp hl]; exact Finsupp.mem_support_iff.mpr hkn
                have hs := Finset.sum_le_sum_of_subset (f := fun l => α l) hsub
                rw [Finset.sum_pair (Ne.symm hkj)] at hs
                have h1' : ∑ l ∈ α.support, α l = 1 := h1
                omega
            subst hsing
            rw [hterm, hterm0]
            cases j with
            | inl i =>
              have hp : ∀ v : Fin s → MvPolynomial (Fin r') K,
                  ∏ k, Sum.elim X v k ^ Finsupp.single (Sum.inl i) 1 k = X i := fun v => by
                rw [Finset.prod_eq_single (Sum.inl i)]; · simp
                · intro k _ hk; simp [Finsupp.single_eq_of_ne hk]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hp vIter1, hp 0]
              have hd0 : ∀ c : Fin s, eval 0 (pderiv (Sum.inr c) (monomial (Finsupp.single (Sum.inl i) 1) (q.coeff (Finsupp.single (Sum.inl i) 1)))) = 0 := by
                intro c; rw [monomial_eq, Finsupp.prod_single_index (by simp), pow_one, pderiv_mul, pderiv_C, zero_mul, zero_add]
                simp [pderiv_X, Pi.single_apply]
              simp [hd0]
            | inr c0 =>
              have hp : ∀ v : Fin s → MvPolynomial (Fin r') K,
                  ∏ k, Sum.elim X v k ^ Finsupp.single (Sum.inr c0) 1 k = v c0 := fun v => by
                rw [Finset.prod_eq_single (Sum.inr c0)]; · simp
                · intro k _ hk; simp [Finsupp.single_eq_of_ne hk]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hp vIter1, hp 0]
              have hd : ∀ c : Fin s,
                  eval 0 (pderiv (Sum.inr c) (monomial (Finsupp.single (Sum.inr c0) 1 : (Fin r' ⊕ Fin s) →₀ ℕ) (q.coeff (Finsupp.single (Sum.inr c0) 1)))) =
                  if c = c0 then q.coeff (Finsupp.single (Sum.inr c0) 1) else 0 := by
                intro c; rw [monomial_eq, Finsupp.prod_single_index (by simp), pow_one, pderiv_mul, pderiv_C, zero_mul, zero_add]
                by_cases hc : c = c0 <;> simp [hc, pderiv_X, Pi.single_apply, Ne.symm]
              simp only [Pi.zero_apply, mul_zero, zero_add, hd, apply_ite C, map_zero, ite_mul, zero_mul]
              rw [Finset.sum_eq_single c0]
              · simp
              · intro c _ hc; simp [hc]
              · intro h; exact absurd (Finset.mem_univ c0) h
          · have h2 : 2 ≤ α.sum (fun _ e => e) := by
              obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp h0
              have hj1 : 1 ≤ α j := Nat.one_le_iff_ne_zero.mpr (by simpa using hj)
              have hle := Finset.single_le_sum (f := fun l => α l) (fun _ _ => Nat.zero_le _)
                (Finsupp.mem_support_iff.mpr hj)
              have hpos : 1 ≤ ∑ l ∈ α.support, α l := hj1.trans hle
              change 2 ≤ ∑ l ∈ α.support, α l; change ∑ l ∈ α.support, α l ≠ 1 at h1; omega
            have hprod_mem : ∀ (v : Fin s → MvPolynomial (Fin r') K),
                (∀ c, v c ∈ ICCDL.powIdeal K r' 1) →
                (∏ j : Fin r' ⊕ Fin s, Sum.elim X v j ^ α j) ∈ ICCDL.powIdeal K r' (α.sum fun _ e => e) := by
              intro v hv
              have helem : ∀ j : Fin r' ⊕ Fin s, Sum.elim X v j ∈ ICCDL.powIdeal K r' 1 := fun j => by
                cases j with
                | inl i =>
                  intro β hβ
                  have : β = Finsupp.single i 1 := by
                    by_contra hne; exact absurd (by simp [coeff_X', Ne.symm hne]) (mem_support_iff.mp hβ)
                  subst this; simp [Finsupp.sum_single_index]
                | inr c => exact hv c
              rw [← Finset.prod_subset (Finset.subset_univ α.support) fun j _ hj => by
                rw [Finsupp.notMem_support_iff.mp hj, pow_zero]]
              change _ ∈ ICCDL.powIdeal K r' (∑ j ∈ α.support, α j)
              clear h0 h1 h2 hterm hterm0
              induction α.support using Finset.induction_on with
              | empty =>
                simp; intro β hβ
                have hβ0 : β = 0 := by
                  by_contra hne
                  exact absurd (by simp [coeff_one, Ne.symm hne]) (mem_support_iff.mp hβ)
                subst hβ0; simp
              | insert j S hj ih =>
                rw [Finset.prod_insert hj, Finset.sum_insert hj]
                have hpow : ∀ m : ℕ, (Sum.elim X v j) ^ m ∈ ICCDL.powIdeal K r' m := fun m => by
                  induction m with
                  | zero => intro β hβ; simp
                  | succ m ihm =>
                    rw [pow_succ]
                    exact ICCDL.mul_mem_powIdeal ihm (helem j)
                exact ICCDL.mul_mem_powIdeal (hpow (α j)) ih
            have hm1 : bind₁ (Sum.elim X vIter1) (monomial α (q.coeff α)) ∈ ICCDL.powIdeal K r' 2 := by
              rw [hterm]
              have hC : C (q.coeff α) ∈ ICCDL.powIdeal K r' 0 := fun _ _ => Nat.zero_le _
              exact ICCDL.powIdeal_mono (by omega) (ICCDL.mul_mem_powIdeal hC (hprod_mem vIter1 hv1_mem))
            have hm0 : bind₁ (Sum.elim X 0) (monomial α (q.coeff α)) ∈ ICCDL.powIdeal K r' 2 := by
              rw [hterm0]
              have hC : C (q.coeff α) ∈ ICCDL.powIdeal K r' 0 := fun _ _ => Nat.zero_le _
              exact ICCDL.powIdeal_mono (by omega) (ICCDL.mul_mem_powIdeal hC (hprod_mem 0 fun _ => Ideal.zero_mem _))
            have hd0 : ∀ c : Fin s,
                eval 0 (pderiv (Sum.inr c) (monomial α (q.coeff α))) = 0 := fun c => by
              rw [eval_zero, constantCoeff_eq, coeff_pderiv, coeff_monomial]
              have hne : (0 : (Fin r' ⊕ Fin s) →₀ ℕ) + Finsupp.single (Sum.inr c) 1 ≠ α := by
                intro heq; rw [zero_add] at heq; subst heq
                simp [Finsupp.sum_single_index] at h2
              rw [if_neg hne.symm, zero_mul]
            simp only [hd0, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
            exact (ICCDL.powIdeal K r' 2).sub_mem hm1 hm0
      simpa [hJ0K_def] using hsplit (fK b)
    have hrec : vIter1 a - vLin a =
        ∑ b : Fin s, C (J0K⁻¹ a b) *
          (bind₁ (Sum.elim X 0) (fK b) + ∑ c : Fin s, C (J0K b c) * vIter1 c) := by
      have h1 : ∑ b : Fin s, C (J0K⁻¹ a b) * ∑ c : Fin s, C (J0K b c) * vIter1 c = vIter1 a := by
        calc _ = ∑ c : Fin s, C ((J0K⁻¹ * J0K) a c) * vIter1 c := by
              simp_rw [Finset.mul_sum, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = vIter1 a := by rw [Matrix.nonsing_inv_mul J0K hJ0K]; simp [Matrix.one_apply]
      dsimp [vLin]; simp_rw [mul_add, Finset.sum_add_distrib, h1]; abel
    rw [hrec]
    refine Ideal.sum_mem _ fun b _ => Ideal.mul_mem_left _ _ ?_
    have hsub : bind₁ (Sum.elim X 0) (fK b) + ∑ c : Fin s, C (J0K b c) * vIter1 c =
        bind₁ (Sum.elim X vIter1) (fK b) -
          (bind₁ (Sum.elim X vIter1) (fK b) -
            (bind₁ (Sum.elim X 0) (fK b) + ∑ c : Fin s, C (J0K b c) * vIter1 c)) := by ring
    rw [hsub]
    exact (ICCDL.powIdeal K r' 2).sub_mem (hres1 b) (hf_lin b)
  -- Bound coefficients of vIter1 a - vLin a
  choose fnD hfnD using fun p : Fin s × (Fin r' →₀ ℕ) => hex_nat_val ((vIter1 p.1 - vLin p.1).coeff p.2)
  let Ssup := (Finset.univ : Finset (Fin s)).biUnion fun a => (vIter1 a - vLin a).support.image fun β => (a, β)
  let CD : ℕ := Ssup.sup fnD
  have hCD : ∀ a β, β ∈ (vIter1 a - vLin a).support →
      Valued.v ((vIter1 a - vLin a).coeff β) ≤ WithZero.exp (CD : ℤ) := fun a β hβ =>
    (hfnD (a, β)).trans (WithZero.exp_le_exp.mpr (by
      exact_mod_cast Finset.le_sup (f := fnD)
        (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_image_of_mem _ hβ⟩)))
  refine ⟨max M0 C1, max C1 CD, fun u M hM hu a => ?_⟩
  have h1 := happrox u M hM hu a
  have h2 : Valued.v (eval u (vIter1 a) - eval u (vLin a)) ≤ WithZero.exp (-((M : ℤ) * 2 - CD)) := by
    rw [← map_sub, eval_eq']
    refine val_sum_le Valued.v _ _ _ fun β hβ => ?_
    rw [map_mul, map_prod]
    have hdeg : 2 ≤ β.sum (fun _ e => e) := hdiff_mem a β hβ
    have hmon : ∏ i : Fin r', Valued.v (u i) ^ β i ≤ WithZero.exp (-((M : ℤ) * 2)) := by
      have hp : ∏ i : Fin r', Valued.v (u i) ^ β i ≤
          ∏ i : Fin r', WithZero.exp (-((M : ℤ) * (β i : ℤ))) :=
        Finset.prod_le_prod' fun i _ => by
          have := pow_le_pow_left' (hu i) (β i)
          refine this.trans_eq ?_
          rw [← WithZero.exp_nsmul]; congr 1; ring
      refine hp.trans ?_
      have heq : ∏ i : Fin r', WithZero.exp (-((M : ℤ) * (β i : ℤ))) =
          WithZero.exp (-((M : ℤ) * (∑ i : Fin r', β i : ℕ))) := by
        have : ∀ (T : Finset (Fin r')),
            ∏ i ∈ T, WithZero.exp (-((M : ℤ) * (β i : ℤ))) =
            WithZero.exp (-((M : ℤ) * (∑ i ∈ T, β i : ℕ))) := fun T => by
          induction T using Finset.induction_on with
          | empty => simp
          | insert i T hi ih =>
            rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← WithZero.exp_add]
            congr 1; push_cast; ring
        exact this Finset.univ
      rw [heq]; refine WithZero.exp_le_exp.mpr ?_
      have hd' : (2 : ℤ) ≤ ((∑ i : Fin r', β i : ℕ) : ℤ) := by
        have h1 : 2 ≤ ∑ i : Fin r', β i := by
          have : ∑ i ∈ β.support, β i = ∑ i : Fin r', β i :=
            Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
          rw [← this]; exact hdeg
        exact_mod_cast h1
      nlinarith
    simp_rw [map_pow]
    calc Valued.v ((vIter1 a - vLin a).coeff β) * ∏ i : Fin r', Valued.v (u i) ^ β i
        ≤ WithZero.exp (CD : ℤ) * WithZero.exp (-((M : ℤ) * 2)) := mul_le_mul' (hCD a β hβ) hmon
      _ = WithZero.exp ((CD : ℤ) + -((M : ℤ) * 2)) := (WithZero.exp_add _ _).symm
      _ = WithZero.exp (-((M : ℤ) * 2 - CD)) := congrArg WithZero.exp (by ring)
  rw [show vStar u a - eval u (vLin a) = (vStar u a - eval u (vIter1 a)) + (eval u (vIter1 a) - eval u (vLin a)) by ring]
  exact (Valued.v.map_add _ _).trans (max_le
    (h1.trans (WithZero.exp_le_exp.mpr (by omega)))
    (h2.trans (WithZero.exp_le_exp.mpr (by omega))))

/-- Lipschitz estimate on `vStar`: if `u₁, u₂` are sufficiently small and `vStar u₁, vStar u₂`
are small roots of `fK`, then `Valued.v (vStar u₁ a - vStar u₂ a) ≤ exp C_lip * max_i Valued.v (u₁ i - u₂ i)`. -/
lemma lipschitz_root_small {K : Type*} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
    {r' s : ℕ}
    (fK : Fin s → MvPolynomial (Fin r' ⊕ Fin s) K)
    (J0K : Matrix (Fin s) (Fin s) K)
    (hJ0K_def : ∀ b a, J0K b a = eval 0 (pderiv (Sum.inr a) (fK b)))
    (hJ0K : IsUnit J0K.det) :
    ∃ (M_lip C_lip : ℕ), ∀ (u₁ u₂ : Fin r' → K) (v₁ v₂ : Fin s → K) (Δu : WithZero (Multiplicative ℤ)),
      (∀ i, Valued.v (u₁ i) ≤ WithZero.exp (-(M_lip : ℤ))) →
      (∀ i, Valued.v (u₂ i) ≤ WithZero.exp (-(M_lip : ℤ))) →
      (∀ a, Valued.v (v₁ a) ≤ WithZero.exp (-(M_lip : ℤ))) →
      (∀ a, Valued.v (v₂ a) ≤ WithZero.exp (-(M_lip : ℤ))) →
      (∀ i, Valued.v (u₁ i - u₂ i) ≤ Δu) →
      (∀ b, eval (Sum.elim u₁ v₁) (fK b) = 0) →
      (∀ b, eval (Sum.elim u₂ v₂) (fK b) = 0) →
      ∀ a, Valued.v (v₁ a - v₂ a) ≤ WithZero.exp (C_lip : ℤ) * Δu := by
  choose fnF hfnF using fun p : Fin s × ((Fin r' ⊕ Fin s) →₀ ℕ) => hex_nat_val ((fK p.1).coeff p.2)
  let Ssup := (Finset.univ : Finset (Fin s)).biUnion fun b => (fK b).support.image fun α => (b, α)
  let Cf : ℕ := Ssup.sup fnF
  have hCf : ∀ b α, α ∈ (fK b).support → Valued.v ((fK b).coeff α) ≤ WithZero.exp (Cf : ℤ) :=
    fun b α hα => (hfnF (b, α)).trans (WithZero.exp_le_exp.mpr (by
      exact_mod_cast Finset.le_sup (f := fnF)
        (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, Finset.mem_image_of_mem _ hα⟩)))
  choose fnJ hfnJ using fun p : Fin s × Fin s => hex_nat_val (J0K⁻¹ p.1 p.2)
  let CJ : ℕ := Finset.univ.sup fnJ
  have hCJ : ∀ a b, Valued.v (J0K⁻¹ a b) ≤ WithZero.exp (CJ : ℤ) := fun a b =>
    (hfnJ (a, b)).trans (WithZero.exp_le_exp.mpr (by
      exact_mod_cast Finset.le_sup (f := fnJ) (Finset.mem_univ (a, b))))
  refine ⟨Cf + CJ + 1, CJ + Cf, fun u₁ u₂ v₁ v₂ Δu hu₁ hu₂ hv₁ hv₂ hdu h1 h2 => ?_⟩
  let M : ℕ := Cf + CJ + 1
  by_cases hs : s = 0
  · intro a; exact absurd a.isLt (by omega)
  haveI : Nonempty (Fin s) := ⟨⟨0, Nat.pos_of_ne_zero hs⟩⟩
  obtain ⟨a₀, _, ha₀_max⟩ := Finset.exists_max_image Finset.univ (fun a => Valued.v (v₁ a - v₂ a))
    Finset.univ_nonempty
  set Δv := Valued.v (v₁ a₀ - v₂ a₀)
  suffices h : Δv ≤ WithZero.exp ((CJ + Cf : ℕ) : ℤ) * Δu from
    fun a => (ha₀_max a (Finset.mem_univ a)).trans h
  have hpt1 : ∀ j, Valued.v (Sum.elim u₁ v₁ j) ≤ WithZero.exp (-(M : ℤ)) := fun j => by
    cases j with | inl i => exact hu₁ i | inr a => exact hv₁ a
  have hpt2 : ∀ j, Valued.v (Sum.elim u₂ v₂ j) ≤ WithZero.exp (-(M : ℤ)) := fun j => by
    cases j with | inl i => exact hu₂ i | inr a => exact hv₂ a
  have hpt_d : ∀ j, Valued.v (Sum.elim u₁ v₁ j - Sum.elim u₂ v₂ j) ≤ max Δu Δv := fun j => by
    cases j with
    | inl i => exact (hdu i).trans (le_max_left _ _)
    | inr a => exact (ha₀_max a (Finset.mem_univ a)).trans (le_max_right _ _)
  have hlin_bd : ∀ b : Fin s,
      Valued.v (∑ a : Fin s, J0K b a * (v₁ a - v₂ a)) ≤
        max (WithZero.exp (Cf : ℤ) * Δu) (WithZero.exp ((Cf : ℤ) - M) * max Δu Δv) := by
    intro b
    have hdiff0 : eval (Sum.elim u₁ v₁) (fK b) - eval (Sum.elim u₂ v₂) (fK b) = 0 := by
      rw [h1 b, h2 b, sub_self]
    rw [eval_eq', eval_eq', ← Finset.sum_sub_distrib] at hdiff0
    have hsplit : (fK b).support =
        (fK b).support.filter (fun α => α.sum (fun _ e => e) < 2) ∪
        (fK b).support.filter (fun α => 2 ≤ α.sum (fun _ e => e)) := by
      ext α; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => if hd : α.sum (fun _ e => e) < 2 then Or.inl ⟨h, hd⟩ else Or.inr ⟨h, by omega⟩,
             fun h => h.elim And.left And.left⟩
    simp_rw [← mul_sub] at hdiff0
    rw [hsplit, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)] at hdiff0
    have hlin_eq : ∑ α ∈ (fK b).support.filter (fun α => α.sum (fun _ e => e) < 2),
        (fK b).coeff α * (∏ j, Sum.elim u₁ v₁ j ^ α j - ∏ j, Sum.elim u₂ v₂ j ^ α j) =
        (∑ i : Fin r', eval 0 (pderiv (Sum.inl i) (fK b)) * (u₁ i - u₂ i)) +
        (∑ a : Fin s, J0K b a * (v₁ a - v₂ a)) := by
      have hterm : ∀ α ∈ (fK b).support.filter (fun α => α.sum (fun _ e => e) < 2),
          (fK b).coeff α * (∏ j, Sum.elim u₁ v₁ j ^ α j - ∏ j, Sum.elim u₂ v₂ j ^ α j) =
          (∑ i : Fin r', if α = Finsupp.single (Sum.inl i) 1 then eval 0 (pderiv (Sum.inl i) (fK b)) * (u₁ i - u₂ i) else 0) +
          (∑ a : Fin s, if α = Finsupp.single (Sum.inr a) 1 then J0K b a * (v₁ a - v₂ a) else 0) := by
        intro α hα
        have hlt : ∑ l ∈ α.support, α l < 2 := (Finset.mem_filter.mp hα).2
        by_cases h0 : α = 0
        · subst h0; simp [Finsupp.single_ne_zero.mpr one_ne_zero |>.symm]
        · obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp h0
          simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
          have hsing : α = Finsupp.single j 1 := by
            ext k; by_cases hkj : k = j
            · subst hkj; simp
              have := Finset.single_le_sum (f := fun l => α l) (fun _ _ => Nat.zero_le _)
                (Finsupp.mem_support_iff.mpr hj)
              omega
            · simp only [Finsupp.single_eq_of_ne hkj]; by_contra hkn
              have hsub' : ({j, k} : Finset (Fin r' ⊕ Fin s)) ⊆ α.support := fun l hl => by
                rcases Finset.mem_insert.mp hl with rfl | hl
                · exact Finsupp.mem_support_iff.mpr hj
                · rw [Finset.mem_singleton.mp hl]; exact Finsupp.mem_support_iff.mpr hkn
              have := Finset.sum_le_sum_of_subset (f := fun l => α l) hsub'
              rw [Finset.sum_pair (Ne.symm hkj)] at this
              omega
          subst hsing
          cases j with
          | inl i0 =>
            have hp : ∀ v : Fin r' ⊕ Fin s → K, ∏ k, v k ^ Finsupp.single (Sum.inl i0) 1 k = v (Sum.inl i0) :=
              fun v => by
                rw [Finset.prod_eq_single (Sum.inl i0)]; · simp
                · intro k _ hk; simp [Finsupp.single_eq_of_ne hk]
                · intro h; exact absurd (Finset.mem_univ _) h
            rw [hp, hp, Finset.sum_eq_single i0]
            · rw [if_pos rfl, eval_zero, constantCoeff_eq, coeff_pderiv, zero_add]
              rw [Finset.sum_eq_zero fun a _ => if_neg fun (h : Finsupp.single (Sum.inl i0) 1 = Finsupp.single (Sum.inr a) 1) => by
                have := congrArg (fun f : (Fin r' ⊕ Fin s) →₀ ℕ => f (Sum.inl i0)) h
                simp at this]
              simp [Finsupp.single_apply]
            · intro i' _ hne'; exact if_neg fun h =>
                hne' (Sum.inl.inj ((Finsupp.single_left_inj one_ne_zero).mp h.symm))
            · intro h; exact absurd (Finset.mem_univ i0) h
          | inr a0 =>
            have hp : ∀ v : Fin r' ⊕ Fin s → K, ∏ k, v k ^ Finsupp.single (Sum.inr a0) 1 k = v (Sum.inr a0) :=
              fun v => by
                rw [Finset.prod_eq_single (Sum.inr a0)]; · simp
                · intro k _ hk; simp [Finsupp.single_eq_of_ne hk]
                · intro h; exact absurd (Finset.mem_univ _) h
            rw [hp, hp, Finset.sum_eq_single a0]
            · rw [if_pos rfl, hJ0K_def b a0, eval_zero, constantCoeff_eq, coeff_pderiv, zero_add]
              rw [Finset.sum_eq_zero fun i _ => if_neg fun (h : Finsupp.single (Sum.inr a0) 1 = Finsupp.single (Sum.inl i) 1) => by
                have := congrArg (fun f : (Fin r' ⊕ Fin s) →₀ ℕ => f (Sum.inr a0)) h
                simp at this]
              simp [Finsupp.single_apply]
            · intro a' _ hne'; exact if_neg fun h =>
                hne' (Sum.inr.inj ((Finsupp.single_left_inj one_ne_zero).mp h.symm))
            · intro h; exact absurd (Finset.mem_univ a0) h
      calc _ = ∑ α ∈ (fK b).support.filter (fun α => α.sum (fun _ e => e) < 2),
              ((∑ i : Fin r', if α = Finsupp.single (Sum.inl i) 1 then eval 0 (pderiv (Sum.inl i) (fK b)) * (u₁ i - u₂ i) else 0) +
               (∑ a : Fin s, if α = Finsupp.single (Sum.inr a) 1 then J0K b a * (v₁ a - v₂ a) else 0)) :=
            Finset.sum_congr rfl hterm
        _ = (∑ i : Fin r', ∑ α ∈ (fK b).support.filter (fun α => α.sum (fun _ e => e) < 2),
              if α = Finsupp.single (Sum.inl i) 1 then eval 0 (pderiv (Sum.inl i) (fK b)) * (u₁ i - u₂ i) else 0) +
            (∑ a : Fin s, ∑ α ∈ (fK b).support.filter (fun α => α.sum (fun _ e => e) < 2),
              if α = Finsupp.single (Sum.inr a) 1 then J0K b a * (v₁ a - v₂ a) else 0) := by
            rw [Finset.sum_add_distrib]
            congr 1 <;> exact Finset.sum_comm
        _ = _ := by
            congr 1
            · refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hm : Finsupp.single (Sum.inl i) 1 ∈ (fK b).support
              · rw [Finset.sum_eq_single (Finsupp.single (Sum.inl i) 1)]
                · simp
                · intro α _ hne'; simp [hne']
                · intro h; exact absurd (Finset.mem_filter.mpr ⟨hm, by simp [Finsupp.sum_single_index]⟩) h
              · have hc0 : eval 0 (pderiv (Sum.inl i) (fK b)) = 0 := by
                  rw [eval_zero, constantCoeff_eq, coeff_pderiv]; simp [notMem_support_iff.mp hm]
                rw [hc0, zero_mul]
                exact Finset.sum_eq_zero fun α hα => if_neg fun (h : α = Finsupp.single (Sum.inl i) 1) =>
                  hm (h ▸ (Finset.mem_filter.mp hα).1)
            · refine Finset.sum_congr rfl fun a _ => ?_
              by_cases hm : Finsupp.single (Sum.inr a) 1 ∈ (fK b).support
              · rw [Finset.sum_eq_single (Finsupp.single (Sum.inr a) 1)]
                · simp
                · intro α _ hne'; simp [hne']
                · intro h; exact absurd (Finset.mem_filter.mpr ⟨hm, by simp [Finsupp.sum_single_index]⟩) h
              · have hc0 : J0K b a = 0 := by
                  rw [hJ0K_def b a, eval_zero, constantCoeff_eq, coeff_pderiv]; simp [notMem_support_iff.mp hm]
                rw [hc0, zero_mul]
                exact Finset.sum_eq_zero fun α hα => if_neg fun (h : α = Finsupp.single (Sum.inr a) 1) =>
                  hm (h ▸ (Finset.mem_filter.mp hα).1)
    rw [hlin_eq] at hdiff0
    have hsol : ∑ a : Fin s, J0K b a * (v₁ a - v₂ a) =
        -(∑ i : Fin r', eval 0 (pderiv (Sum.inl i) (fK b)) * (u₁ i - u₂ i)) -
        (∑ α ∈ (fK b).support.filter (fun α => 2 ≤ α.sum (fun _ e => e)),
          (fK b).coeff α * (∏ j, Sum.elim u₁ v₁ j ^ α j - ∏ j, Sum.elim u₂ v₂ j ^ α j)) := by
      have := eq_neg_of_add_eq_zero_left hdiff0
      linear_combination this
    rw [hsol]
    refine (Valued.v.map_sub _ _).trans (max_le ?_ ?_)
    · rw [Valued.v.map_neg]
      refine (val_sum_le Valued.v _ _ _ fun i _ => ?_).trans (le_max_left _ _)
      rw [map_mul]
      have hc : Valued.v (eval 0 (pderiv (Sum.inl i) (fK b))) ≤ WithZero.exp (Cf : ℤ) := by
        rw [eval_zero, constantCoeff_eq, coeff_pderiv, zero_add]
        have h0 : (0 : (Fin r' ⊕ Fin s) →₀ ℕ) (Sum.inl i) = 0 := rfl
        rw [h0, Nat.cast_zero, zero_add, mul_one]
        by_cases hm : Finsupp.single (Sum.inl i) 1 ∈ (fK b).support
        · exact hCf b (Finsupp.single (Sum.inl i) 1) hm
        · simp [notMem_support_iff.mp hm]
      exact mul_le_mul' hc (hdu i)
    · refine (val_sum_le Valued.v _ _ _ fun α hα => ?_).trans (le_max_right _ _)
      obtain ⟨hαs, hα2⟩ := Finset.mem_filter.mp hα
      rw [map_mul]
      have hmon : ∀ (l : List (Fin r' ⊕ Fin s)), 1 ≤ l.length →
          Valued.v ((l.map (Sum.elim u₁ v₁)).prod - (l.map (Sum.elim u₂ v₂)).prod) ≤
            WithZero.exp (-(((l.length - 1 : ℕ) : ℤ) * M)) * max Δu Δv := fun l => by
        induction l with
        | nil => intro h; simp at h
        | cons j l ih =>
          intro _; cases l with
          | nil => simpa using hpt_d j
          | cons k l' =>
            have hlen : (j :: k :: l').length - 1 = (k :: l').length := rfl
            rw [hlen]
            set p1 := ((k :: l').map (Sum.elim u₁ v₁)).prod
            set p2 := ((k :: l').map (Sum.elim u₂ v₂)).prod
            have hm1 : ((j :: k :: l').map (Sum.elim u₁ v₁)).prod = Sum.elim u₁ v₁ j * p1 := rfl
            have hm2 : ((j :: k :: l').map (Sum.elim u₂ v₂)).prod = Sum.elim u₂ v₂ j * p2 := rfl
            rw [hm1, hm2, show Sum.elim u₁ v₁ j * p1 - Sum.elim u₂ v₂ j * p2 =
                (Sum.elim u₁ v₁ j - Sum.elim u₂ v₂ j) * p1 + Sum.elim u₂ v₂ j * (p1 - p2) by ring]
            have hpl : ∀ t : List (Fin r' ⊕ Fin s),
                Valued.v ((t.map (Sum.elim u₁ v₁)).prod) ≤ WithZero.exp (-((t.length : ℤ) * M)) := fun t => by
              induction t with
              | nil => simp
              | cons x t iht =>
                simp only [List.map_cons, List.prod_cons, List.length_cons, map_mul]
                exact (mul_le_mul' (hpt1 x) iht).trans_eq (by
                  rw [← WithZero.exp_add]; congr 1; push_cast; ring)
            refine (Valued.v.map_add _ _).trans (max_le ?_ ?_)
            · rw [map_mul, mul_comm]; exact mul_le_mul' (hpl (k :: l')) (hpt_d j)
            · rw [map_mul]
              exact (mul_le_mul' (hpt2 j) (ih (by simp))).trans_eq (by
                rw [← mul_assoc, ← WithZero.exp_add]; congr 1; congr 1
                simp only [List.length_cons, Nat.add_sub_cancel]; push_cast; ring)
      let l : List (Fin r' ⊕ Fin s) := α.support.toList.flatMap fun j => List.replicate (α j) j
      have hprod_eq : ∀ fn : Fin r' ⊕ Fin s → K, ∏ j, fn j ^ α j = (l.map fn).prod := fun fn => by
        rw [← Finset.prod_subset (Finset.subset_univ α.support) fun j _ hj => by
          rw [Finsupp.notMem_support_iff.mp hj, pow_zero]]
        have hfm : ∀ (t : List (Fin r' ⊕ Fin s)),
            ((t.flatMap fun j => List.replicate (α j) j).map fn).prod = (t.map fun j => fn j ^ α j).prod := fun t => by
          induction t with
          | nil => simp
          | cons x t iht => simp [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, iht]
        rw [hfm, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      have hlen : l.length = α.sum (fun _ e => e) := by
        dsimp [l]; rw [List.length_flatMap]; simp_rw [List.length_replicate]
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [hprod_eq (Sum.elim u₁ v₁), hprod_eq (Sum.elim u₂ v₂)]
      calc Valued.v ((fK b).coeff α) *
            Valued.v ((l.map (Sum.elim u₁ v₁)).prod - (l.map (Sum.elim u₂ v₂)).prod)
          ≤ WithZero.exp (Cf : ℤ) * (WithZero.exp (-(((l.length - 1 : ℕ) : ℤ) * M)) * max Δu Δv) :=
            mul_le_mul' (hCf b α hαs) (hmon l (by omega))
        _ = WithZero.exp ((Cf : ℤ) + -(((l.length - 1 : ℕ) : ℤ) * M)) * max Δu Δv := by
            rw [← mul_assoc, ← WithZero.exp_add]
        _ ≤ WithZero.exp ((Cf : ℤ) - M) * max Δu Δv := mul_le_mul' (WithZero.exp_le_exp.mpr (by
            have h1 : (1 : ℤ) ≤ ((l.length - 1 : ℕ) : ℤ) := by omega
            nlinarith)) le_rfl
  have hrec : v₁ a₀ - v₂ a₀ = ∑ b : Fin s, J0K⁻¹ a₀ b * ∑ a : Fin s, J0K b a * (v₁ a - v₂ a) := by
    calc v₁ a₀ - v₂ a₀ = (1 : Matrix (Fin s) (Fin s) K).mulVec (v₁ - v₂) a₀ := by simp
      _ = (J0K⁻¹ * J0K).mulVec (v₁ - v₂) a₀ := by rw [Matrix.nonsing_inv_mul J0K hJ0K]
      _ = J0K⁻¹.mulVec (J0K.mulVec (v₁ - v₂)) a₀ := by rw [Matrix.mulVec_mulVec]
      _ = ∑ b : Fin s, J0K⁻¹ a₀ b * ∑ a : Fin s, J0K b a * (v₁ a - v₂ a) := by
          simp [Matrix.mulVec, dotProduct]
  have hbd : Δv ≤ max (WithZero.exp ((CJ + Cf : ℕ) : ℤ) * Δu) (WithZero.exp (-1 : ℤ) * max Δu Δv) := by
    change Valued.v (v₁ a₀ - v₂ a₀) ≤ _; rw [hrec]
    refine val_sum_le Valued.v _ _ _ fun b _ => ?_
    rw [map_mul]
    calc Valued.v (J0K⁻¹ a₀ b) * Valued.v (∑ a, J0K b a * (v₁ a - v₂ a))
        ≤ WithZero.exp (CJ : ℤ) * max (WithZero.exp (Cf : ℤ) * Δu) (WithZero.exp ((Cf : ℤ) - M) * max Δu Δv) :=
          mul_le_mul' (hCJ a₀ b) (hlin_bd b)
      _ = max (WithZero.exp (CJ : ℤ) * (WithZero.exp (Cf : ℤ) * Δu))
              (WithZero.exp (CJ : ℤ) * (WithZero.exp ((Cf : ℤ) - M) * max Δu Δv)) := by
          by_cases hc : WithZero.exp (Cf : ℤ) * Δu ≤ WithZero.exp ((Cf : ℤ) - M) * max Δu Δv
          · rw [max_eq_right hc, max_eq_right (mul_le_mul' le_rfl hc)]
          · rw [max_eq_left (le_of_not_ge hc), max_eq_left (mul_le_mul' le_rfl (le_of_not_ge hc))]
      _ = max (WithZero.exp ((CJ + Cf : ℕ) : ℤ) * Δu) (WithZero.exp (-1 : ℤ) * max Δu Δv) := by
          congr 1
          · rw [← mul_assoc, ← WithZero.exp_add]; congr 2
          · rw [← mul_assoc, ← WithZero.exp_add]; congr 2; dsimp [M]; omega
  rcases le_max_iff.mp hbd with h1 | h2
  · exact h1
  · rcases le_total Δu Δv with hle | hle
    · rw [max_eq_right hle] at h2
      by_cases hΔv0 : Δv = 0
      · rw [hΔv0]; exact bot_le
      · have hlt : WithZero.exp (-1 : ℤ) * Δv < Δv := by
          calc WithZero.exp (-1 : ℤ) * Δv < 1 * Δv :=
                mul_lt_mul_of_pos_right (by
                  rw [show (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 from rfl, WithZero.exp_lt_exp]
                  omega) (zero_lt_iff.mpr hΔv0)
            _ = Δv := one_mul Δv
        exact absurd h2 hlt.not_ge
    · rw [max_eq_left hle] at h2
      exact h2.trans (mul_le_mul' (WithZero.exp_le_exp.mpr (by omega)) le_rfl)

end
end V4LRU.LocalCongruence2
