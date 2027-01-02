import Mathlib
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Roots
import Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity.Degree

-- From wgyhm, Goldbach 5ab07982a0, Apache-2.0. Relocated support module for this proof.
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from the verified Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterPart4.
   The root and tangent-space arguments here use the common SatakeData interface. -/

noncomputable section
namespace ICCDL
open MvPolynomial
open scoped Matrix

section PowIdeal

/-- Ultrametric sum bound for any valuation. -/
lemma val_sum_le {R Γ ι : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ]
    (val : Valuation R Γ) {s : Finset ι} {f : ι → R} {c : Γ}
    (hf : ∀ i ∈ s, val (f i) ≤ c) : val (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (val.map_add _ _).trans (max_le
      (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Strict ultrametric triangle inequality. -/
lemma val_add_eq_right {R Γ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ]
    (val : Valuation R Γ) {x y : R} (h : val x < val y) : val (x + y) = val y := by
  apply le_antisymm
  · exact (val.map_add x y).trans (max_le h.le le_rfl)
  · by_contra hlt; push_neg at hlt
    have hy : val y ≤ max (val (x + y)) (val (-x)) := by
      have heq : y = (x + y) + (-x) := by abel
      conv_lhs => rw [heq]
      exact val.map_add (x + y) (-x)
    rw [val.map_neg] at hy
    exact (max_lt hlt h).not_ge hy

/-- `eval 0 p = p.coeff 0` for multivariate polynomials. -/
lemma eval_zero_eq_coeff_zero {R σ : Type*} [CommRing R] (p : MvPolynomial σ R) :
    eval 0 p = p.coeff 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, ha, hb]
    exact (map_add (lcoeff R 0) a b).symm
  | monomial α c =>
    rw [eval_monomial, coeff_monomial]
    by_cases hα : α = 0
    · subst hα; simp
    · rw [if_neg hα]
      obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
        by_contra! hall; exact hα (Finsupp.ext hall)
      rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (by simp [hi]), mul_zero]

/-- Upper bound `ℕ` for exponents of a finite set of `WithZero (Multiplicative ℤ)` values. -/
def valExpNat (x : WithZero (Multiplicative ℤ)) : ℕ :=
  match x with
  | 0 => 0
  | WithZero.coe m => (Multiplicative.toAdd m).toNat

lemma le_exp_valExpNat (x : WithZero (Multiplicative ℤ)) :
    x ≤ WithZero.exp (valExpNat x : ℤ) := by
  cases x with
  | zero => simp
  | coe m =>
    change WithZero.exp (Multiplicative.toAdd m) ≤ WithZero.exp ((Multiplicative.toAdd m).toNat : ℤ)
    exact WithZero.exp_le_exp.mpr (by omega)

/-- Multivariate polynomials all of whose monomials have total degree at least `k`. -/
def powIdeal (R : Type*) [CommSemiring R] (r k : ℕ) : Ideal (MvPolynomial (Fin r) R) :=
  { carrier := {p | ∀ α ∈ p.support, k ≤ α.sum fun _ e => e}, add_mem' := fun ha hb α hα => by
      classical
      rcases Finset.mem_union.mp (support_add hα) with h | h
      · exact ha α h
      · exact hb α h
    zero_mem' := fun α hα => by simp at hα
    smul_mem' := fun c p hp α hα => by
      classical
      obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.mp (support_mul c p hα)
      have hsum : (β + γ).sum (fun _ e => e) =
          β.sum (fun _ e => e) + γ.sum (fun _ e => e) :=
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
      rw [hsum]
      have := hp γ hγ
      omega }

lemma powIdeal_mono {R : Type*} [CommSemiring R] {r j k : ℕ} (hjk : j ≤ k) :
    powIdeal R r k ≤ powIdeal R r j := fun _ hp α hα => hjk.trans (hp α hα)

lemma X_mem_powIdeal_one {R : Type*} [CommRing R] {r : ℕ} (i : Fin r) :
    (X i : MvPolynomial (Fin r) R) ∈ powIdeal R r 1 := fun α hα => by
  have h1 : α = Finsupp.single i 1 := by
    by_contra hne
    have hc : (X i : MvPolynomial (Fin r) R).coeff α = 0 := by
      rw [X, coeff_monomial, if_neg (Ne.symm hne)]
    exact notMem_support_iff.mpr hc hα
  rw [h1, Finsupp.sum_single_index rfl]

lemma mul_mem_powIdeal {R : Type*} [CommSemiring R] {r j k : ℕ}
    {p q : MvPolynomial (Fin r) R} (hp : p ∈ powIdeal R r j) (hq : q ∈ powIdeal R r k) :
    p * q ∈ powIdeal R r (j + k) := fun α hα => by
  classical
  obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.mp (support_mul p q hα)
  have hsum : (β + γ).sum (fun _ e => e) =
      β.sum (fun _ e => e) + γ.sum (fun _ e => e) :=
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  rw [hsum]
  exact Nat.add_le_add (hp β hβ) (hq γ hγ)

lemma powIdeal_le_span_pow {R : Type*} [CommRing R] {r k : ℕ} :
    powIdeal R r k ≤ (Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) R))) ^ k := by
  let m : Ideal (MvPolynomial (Fin r) R) := Ideal.span (Set.range X)
  have hmon : ∀ (α : Fin r →₀ ℕ) (c : R),
      monomial α c ∈ m ^ (α.sum fun _ e => e) := fun α c => by
    have he : monomial α c = C c * ∏ i ∈ α.support, (X i) ^ (α i) := by
      rw [monomial_eq, Finsupp.prod]
    rw [he]
    refine Ideal.mul_mem_left _ _ ?_
    have hsum : α.sum (fun _ e => e) = ∑ i ∈ α.support, α i := rfl
    rw [hsum]
    have hprod : ∀ s : Finset (Fin r),
        ∏ i ∈ s, (X i : MvPolynomial (Fin r) R) ^ (α i) ∈ m ^ (∑ i ∈ s, α i) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self a)) (α a)) ih
    exact hprod α.support
  intro p hp
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun α hα => ?_
  exact Ideal.pow_le_pow_right (hp α hα) (hmon α (p.coeff α))

/-- Polynomial vanishing of `P` modulo `Q + m^(k+1)` from `P(X, vIter) ∈ powIdeal r (k+1)`. -/
lemma mem_ideal_add_pow_of_iter {E : Type*} [Field E] {r s : ℕ}
    (f : Fin s → MvPolynomial (Fin r ⊕ Fin s) E)
    (hf0 : ∀ b, eval 0 (f b) = 0)
    (J0 : Matrix (Fin s) (Fin s) E)
    (hJ0_def : ∀ b a, J0 b a = eval 0 (pderiv (Sum.inr a) (f b)))
    (hJ0 : IsUnit J0.det)
    (v : Fin s → MvPolynomial (Fin r) E)
    (hv1 : ∀ a, v a ∈ powIdeal E r 1)
    (k : ℕ)
    (hfv : ∀ b, bind₁ (Sum.elim X v) (f b) ∈ powIdeal E r (k + 1))
    (P : MvPolynomial (Fin r ⊕ Fin s) E)
    (hPv : bind₁ (Sum.elim X v) P ∈ powIdeal E r (k + 1)) :
    P ∈ Ideal.span (Set.range f) +
      (Ideal.span (Set.range (X : Fin r ⊕ Fin s → MvPolynomial (Fin r ⊕ Fin s) E))) ^ (k + 1) := by
  classical
  let Q : Ideal (MvPolynomial (Fin r ⊕ Fin s) E) := Ideal.span (Set.range f)
  let m : Ideal (MvPolynomial (Fin r ⊕ Fin s) E) := Ideal.span (Set.range X)
  let δ : Fin s → MvPolynomial (Fin r ⊕ Fin s) E := fun a => X (Sum.inr a) - rename Sum.inl (v a)
  have hren_pow : ∀ {j : ℕ} {q : MvPolynomial (Fin r) E},
      q ∈ powIdeal E r j → rename Sum.inl q ∈ m ^ j := fun {j} {q} hq => by
    have h1 := Ideal.mem_map_of_mem (rename (Sum.inl : Fin r → Fin r ⊕ Fin s))
      (powIdeal_le_span_pow hq)
    rw [Ideal.map_pow] at h1
    have hle : Ideal.map (rename (Sum.inl : Fin r → Fin r ⊕ Fin s))
        (Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) E))) ≤ m := by
      rw [Ideal.map_span]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      simp only [rename_X]
      exact Ideal.subset_span ⟨Sum.inl i, rfl⟩
    have hle : Ideal.map (rename (Sum.inl : Fin r → Fin r ⊕ Fin s))
        (Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) E))) ≤ m := by
      rw [Ideal.map_span]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      simp only [rename_X]
      exact Ideal.subset_span ⟨Sum.inl i, rfl⟩
    have hpow : ∀ k : ℕ, (Ideal.map (rename (Sum.inl : Fin r → Fin r ⊕ Fin s))
        (Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) E)))) ^ k ≤ m ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hle
    exact hpow j h1
  have hδ_m : ∀ a, δ a ∈ m := fun a =>
    m.sub_mem (Ideal.subset_span ⟨Sum.inr a, rfl⟩)
      (by simpa using hren_pow (hv1 a))
  -- Taylor identity: q(u, v + δ) - q(u, v) - ∑_a (∂q/∂v_a)(0) * δ_a ∈ m * ⟨δ⟩ + ⟨δ⟩²
  have hTaylor : ∀ (q0 : MvPolynomial (Fin r ⊕ Fin s) E),
      q0 - rename Sum.inl (bind₁ (Sum.elim X v) q0) -
        ∑ a : Fin s, C (eval 0 (pderiv (Sum.inr a) q0)) * δ a ∈
      m * Ideal.span (Set.range δ) + (Ideal.span (Set.range δ)) ^ 2 := by
    intro q0
    let D := Ideal.span (Set.range δ)
    let I := m * D + D ^ 2
    have hlin : ∀ (q : MvPolynomial (Fin r ⊕ Fin s) E),
        q - rename Sum.inl (bind₁ (Sum.elim X v) q) ∈ D ∧
        (q - rename Sum.inl (bind₁ (Sum.elim X v) q) -
          ∑ a : Fin s, C (eval 0 (pderiv (Sum.inr a) q)) * δ a) ∈ I := fun q => by
      induction q using MvPolynomial.induction_on with
      | C c =>
        simp [I, D]
      | add p q hp hq =>
        constructor
        · have heq : (p + q) - rename Sum.inl (bind₁ (Sum.elim X v) (p + q)) =
              (p - rename Sum.inl (bind₁ (Sum.elim X v) p)) +
              (q - rename Sum.inl (bind₁ (Sum.elim X v) q)) := by
            simp only [map_add]; ring
          rw [heq]; exact D.add_mem hp.1 hq.1
        · have heq : (p + q) - rename Sum.inl (bind₁ (Sum.elim X v) (p + q)) -
              ∑ a, C (eval 0 (pderiv (Sum.inr a) (p + q))) * δ a =
              (p - rename Sum.inl (bind₁ (Sum.elim X v) p) -
                ∑ a, C (eval 0 (pderiv (Sum.inr a) p)) * δ a) +
              (q - rename Sum.inl (bind₁ (Sum.elim X v) q) -
                ∑ a, C (eval 0 (pderiv (Sum.inr a) q)) * δ a) := by
            simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
          rw [heq]; exact I.add_mem hp.2 hq.2
      | mul_X p z hp =>
        let p0 : MvPolynomial (Fin r ⊕ Fin s) E := rename Sum.inl (bind₁ (Sum.elim X v) p)
        let x0 : MvPolynomial (Fin r ⊕ Fin s) E := rename Sum.inl (bind₁ (Sum.elim X v) (X z))
        have hdx : X z - x0 ∈ D := by
          cases z with
          | inl i => simp [x0]
          | inr a =>
            have hmem : δ a ∈ D := Ideal.subset_span (Set.mem_range_self a)
            simpa [x0, δ] using hmem
        have hprod : p * X z - p0 * x0 = (p - p0) * (X z - x0) + (p - p0) * x0 + p0 * (X z - x0) := by
          ring
        have hmemD : p * X z - p0 * x0 ∈ D := by
          rw [hprod]
          exact D.add_mem (D.add_mem (D.mul_mem_right _ hp.1) (D.mul_mem_right _ hp.1))
            (D.mul_mem_left _ hdx)
        refine ⟨by simpa [p0, x0, map_mul] using hmemD, ?_⟩
        have hx0_m : x0 ∈ m := by
          cases z with
          | inl i => simp [x0]; exact Ideal.subset_span ⟨Sum.inl i, rfl⟩
          | inr a => simpa [x0] using hren_pow (hv1 a)
        have hp_c : p0 - C (eval 0 p) ∈ m := by
          have he0 : eval 0 p0 = eval 0 p := by
            have hv0 : ∀ a, eval 0 (v a) = 0 := fun a => by
              rw [eval_eq']
              refine Finset.sum_eq_zero fun α hα => ?_
              have hpos := hv1 a α hα
              have hne : ∃ i, α i ≠ 0 := by
                by_contra! hall
                have : α.sum (fun _ e => e) = 0 := by simp [Finsupp.sum, hall]
                omega
              obtain ⟨i, hi⟩ := hne
              rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
            have hcomp : (eval (0 : Fin r ⊕ Fin s → E)).comp
                (rename (Sum.inl : Fin r → Fin r ⊕ Fin s)).toRingHom =
                eval (0 : Fin r → E) := by
              apply MvPolynomial.ringHom_ext
              · intro c; simp
              · intro i; simp
            change ((eval (0 : Fin r ⊕ Fin s → E)).comp
              (rename (Sum.inl : Fin r → Fin r ⊕ Fin s)).toRingHom) (bind₁ (Sum.elim X v) p) = eval 0 p
            rw [hcomp]
            change aeval (0 : Fin r → E) (bind₁ (Sum.elim X v) p) = aeval 0 p
            rw [aeval_bind₁]
            refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun w => ?_) p
            cases w with
            | inl i => simp
            | inr a => simp only [aeval_X, Sum.elim_inr, aeval_eq_eval, hv0 a, map_zero]; rfl
          rw [← he0]
          have : ∀ q : MvPolynomial (Fin r ⊕ Fin s) E, q - C (eval 0 q) ∈ m := fun q => by
            induction q using MvPolynomial.induction_on with
            | C c => simp
            | add a b ha hb =>
              rw [map_add, map_add, show a + b - (C (eval 0 a) + C (eval 0 b)) =
                (a - C (eval 0 a)) + (b - C (eval 0 b)) by ring]
              exact m.add_mem ha hb
            | mul_X a w _ =>
              simp only [map_mul, eval_X, Pi.zero_apply, mul_zero, map_zero, sub_zero]
              exact m.mul_mem_left _ (Ideal.subset_span ⟨w, rfl⟩)
          exact this p0
        have hp_sq : (p - p0) * (X z - x0) ∈ I :=
          Submodule.mem_sup_right (pow_two D ▸ Ideal.mul_mem_mul hp.1 hdx)
        have hterm1 : (p - p0) * x0 ∈ I := by
          rw [mul_comm]
          exact Submodule.mem_sup_left (Ideal.mul_mem_mul hx0_m hp.1)
        have hterm2 : (p0 - C (eval 0 p)) * (X z - x0) ∈ I :=
          Submodule.mem_sup_left (Ideal.mul_mem_mul hp_c hdx)
        have hderiv : ∑ a : Fin s, C (eval 0 (pderiv (Sum.inr a) (p * X z))) * δ a =
            C (eval 0 p) * (X z - x0) := by
          cases z with
          | inl i => simp [x0, pderiv_mul, pderiv_X_of_ne]
          | inr b =>
            simp only [pderiv_mul, map_add, map_mul, eval_X, Pi.zero_apply, mul_zero, zero_add]
            rw [Finset.sum_eq_single b]
            · simp [pderiv_X_self, x0, δ]
            · intro a _ hab
              simp [pderiv_X_of_ne (show Sum.inr b ≠ Sum.inr a from fun e => hab (Sum.inr.inj e).symm)]
            · intro hc; exact absurd (Finset.mem_univ b) hc
        change p * X z - rename Sum.inl (bind₁ (Sum.elim X v) (p * X z)) -
          ∑ a, C (eval 0 (pderiv (Sum.inr a) (p * X z))) * δ a ∈ I
        rw [map_mul, map_mul, hderiv]
        change p * X z - p0 * x0 - C (eval 0 p) * (X z - x0) ∈ I
        have heq : p * X z - p0 * x0 - C (eval 0 p) * (X z - x0) =
            (p - p0) * (X z - x0) + (p - p0) * x0 + (p0 - C (eval 0 p)) * (X z - x0) := by ring
        rw [heq]
        exact I.add_mem (I.add_mem hp_sq hterm1) hterm2
    exact (hlin q0).2
  -- Inductively prove δ_a ∈ Q + m ^ j for all j ≤ k + 1.
  have hδ_le : ∀ j : ℕ, j ≤ k + 1 → ∀ a : Fin s, δ a ∈ Q + m ^ j := by
    intro j hj
    induction j with
    | zero => intro a; simp
    | succ j ih =>
      rcases eq_or_ne j 0 with rfl | hjne
      · intro a; simpa using Submodule.mem_sup_right (hδ_m a)
      · have hD_le : Ideal.span (Set.range δ) ≤ Q + m ^ j :=
          Ideal.span_le.mpr fun _ ⟨a, ha⟩ => ha ▸ ih (by omega) a
        have hmD_le : m * Ideal.span (Set.range δ) ≤ Q + m ^ (j + 1) := by
          refine Ideal.mul_le.mpr fun x hx y hy => ?_
          obtain ⟨q, hq, z, hz, rfl⟩ := Submodule.mem_sup.mp (hD_le hy)
          rw [mul_add]
          exact Submodule.add_mem_sup (Q.mul_mem_left x hq)
            (by rw [pow_succ']; exact Ideal.mul_mem_mul hx hz)
        have hD2_le : (Ideal.span (Set.range δ)) ^ 2 ≤ Q + m ^ (j + 1) := by
          rw [pow_two]
          refine Ideal.mul_le.mpr fun x hx y hy => ?_
          have hxm : x ∈ m := (Ideal.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hδ_m a)) hx
          exact hmD_le (Ideal.mul_mem_mul hxm hy)
        have hlin_mem : ∀ b : Fin s, ∑ a : Fin s, C (J0 b a) * δ a ∈ Q + m ^ (j + 1) := fun b => by
          have ht := hTaylor (f b)
          have ht' : f b - rename Sum.inl (bind₁ (Sum.elim X v) (f b)) -
              ∑ a, C (J0 b a) * δ a ∈ Q + m ^ (j + 1) := by
            have h1 := (sup_le hmD_le hD2_le) ht
            have heq : ∑ a, C (J0 b a) * δ a =
                ∑ a, C (eval 0 (pderiv (Sum.inr a) (f b))) * δ a :=
              Finset.sum_congr rfl fun a _ => by rw [hJ0_def]
            rwa [heq]
          have hfb : f b ∈ Q + m ^ (j + 1) := Submodule.mem_sup_left (Ideal.subset_span ⟨b, rfl⟩)
          have hfv' : rename Sum.inl (bind₁ (Sum.elim X v) (f b)) ∈ Q + m ^ (j + 1) :=
            Submodule.mem_sup_right (Ideal.pow_le_pow_right hj (hren_pow (hfv b)))
          have := (Q + m ^ (j + 1)).sub_mem ((Q + m ^ (j + 1)).sub_mem hfb hfv') ht'
          simpa using this
        intro a
        have hinv : J0⁻¹ * J0 = 1 := Matrix.nonsing_inv_mul J0 hJ0
        have heq : δ a = ∑ b : Fin s, C (J0⁻¹ a b) * (∑ c : Fin s, C (J0 b c) * δ c) := by
          simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
          rw [Finset.sum_comm]
          have hsum : ∀ c : Fin s,
              ∑ b : Fin s, C (J0⁻¹ a b * J0 b c) * δ c = (if a = c then 1 else 0) * δ c := fun c => by
            rw [← Finset.sum_mul, ← map_sum]
            have h1 := congrArg (fun M : Matrix (Fin s) (Fin s) E => M a c) hinv
            simp only [Matrix.mul_apply, Matrix.one_apply] at h1
            rw [h1]; split_ifs <;> simp
          rw [Finset.sum_congr rfl fun c _ => hsum c]
          simp_rw [ite_mul, one_mul, zero_mul]
          rw [Finset.sum_ite_eq Finset.univ a]
          simp
        rw [heq]
        exact (Q + m ^ (j + 1)).sum_mem fun b _ => (Q + m ^ (j + 1)).mul_mem_left _ (hlin_mem b)
  -- Finally, P - rename Sum.inl (bind₁ (Sum.elim X v) P) ∈ Ideal.span (range δ) ≤ Q + m^(k+1).
  have hdiff : P - rename Sum.inl (bind₁ (Sum.elim X v) P) ∈ Ideal.span (Set.range δ) := by
    clear hPv
    let D := Ideal.span (Set.range δ)
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb =>
      rw [map_add, map_add, show a + b - (rename Sum.inl (bind₁ (Sum.elim X v) a) +
        rename Sum.inl (bind₁ (Sum.elim X v) b)) =
        (a - rename Sum.inl (bind₁ (Sum.elim X v) a)) +
        (b - rename Sum.inl (bind₁ (Sum.elim X v) b)) by ring]
      exact D.add_mem ha hb
    | mul_X a z ha =>
      let a0 := rename (Sum.inl : Fin r → Fin r ⊕ Fin s) (bind₁ (Sum.elim X v) a)
      let x0 := rename (Sum.inl : Fin r → Fin r ⊕ Fin s) (bind₁ (Sum.elim X v) (X z))
      have hdx : X z - x0 ∈ D := by
        cases z with
        | inl i => simp [x0]
        | inr c => simpa [x0, δ] using Ideal.subset_span (Set.mem_range_self c)
      rw [map_mul, map_mul]
      change a * X z - a0 * x0 ∈ D
      rw [show a * X z - a0 * x0 = (a - a0) * X z + a0 * (X z - x0) by ring]
      exact D.add_mem (D.mul_mem_right _ ha) (D.mul_mem_left _ hdx)
  have hD_fin : Ideal.span (Set.range δ) ≤ Q + m ^ (k + 1) :=
    Ideal.span_le.mpr fun _ ⟨a, ha⟩ => ha ▸ hδ_le (k + 1) le_rfl a
  have hP0 : rename Sum.inl (bind₁ (Sum.elim X v) P) ∈ Q + m ^ (k + 1) :=
    Submodule.mem_sup_right (hren_pow hPv)
  have := (Q + m ^ (k + 1)).add_mem (hD_fin hdiff) hP0
  simpa using this

end PowIdeal

section NewtonHensel

/-- Taylor bound for multivariate polynomials over a valuation subring:
if `f` has coefficients in `O`, then `f(u, v') - f(u, v) - ∑ (∂f/∂v_a)(0) (v'_a - v_a)`
lies in `π^m · max |v'_a - v_a|` whenever `u, v, v' ∈ (π^m O)`. -/
lemma mvpoly_taylor_diff {K : Type*} [Field K] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (val : Valuation K Γ) {r s : ℕ}
    (q : MvPolynomial (Fin r ⊕ Fin s) K)
    (hq : ∀ α ∈ q.support, val (q.coeff α) ≤ 1)
    {u : Fin r → K} {v v' : Fin s → K} {γ δ : Γ}
    (hγ1 : γ ≤ 1)
    (hu : ∀ i, val (u i) ≤ γ)
    (hv : ∀ a, val (v a) ≤ γ)
    (hv' : ∀ a, val (v' a) ≤ γ)
    (hd : ∀ a, val (v' a - v a) ≤ δ) :
    val (eval (Sum.elim u v') q - eval (Sum.elim u v) q -
      ∑ a : Fin s, eval 0 (pderiv (Sum.inr a) q) * (v' a - v a)) ≤ γ * δ := by
  have hstep : ∀ (p : MvPolynomial (Fin r ⊕ Fin s) K),
      val (eval (Sum.elim u v') p - eval (Sum.elim u v) p) ≤ δ →
      True := fun _ _ => trivial
  have hmono : ∀ (α : (Fin r ⊕ Fin s) →₀ ℕ),
      val (eval (Sum.elim u v') (monomial α (1 : K)) - eval (Sum.elim u v) (monomial α (1 : K)) -
        ∑ a : Fin s, eval 0 (pderiv (Sum.inr a) (monomial α (1 : K))) * (v' a - v a)) ≤ γ * δ := by
    intro α
    have hdeg_pos : ∀ (β : (Fin r ⊕ Fin s) →₀ ℕ),
        1 ≤ β.sum (fun _ e => e) → val (eval (Sum.elim u v) (monomial β (1 : K))) ≤ γ := fun β hβ => by
      rw [eval_monomial, one_mul, Finsupp.prod]
      have hne : β.support.Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty] at he
        have : β.sum (fun _ e => e) = 0 := by simp [Finsupp.sum, he]
        omega
      obtain ⟨z0, hz0⟩ := hne
      have hz0_pos : 1 ≤ β z0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hz0)
      rw [← Finset.mul_prod_erase β.support _ hz0]
      have h1 : val (Sum.elim u v z0 ^ β z0) ≤ γ := by
        rw [map_pow]
        have hz : val (Sum.elim u v z0) ≤ γ := by cases z0 <;> simp [hu, hv]
        calc val (Sum.elim u v z0) ^ β z0 ≤ γ ^ β z0 := pow_le_pow_left' hz _
          _ ≤ γ ^ 1 := pow_le_pow_of_le_one zero_le' hγ1 hz0_pos
          _ = γ := pow_one γ
      have h2 : val (∏ z ∈ β.support.erase z0, Sum.elim u v z ^ β z) ≤ 1 := by
        rw [map_prod]
        refine Finset.prod_le_one' fun z _ => ?_
        rw [map_pow]
        have hz : val (Sum.elim u v z) ≤ 1 := (by cases z <;> simp [hu, hv] : val _ ≤ γ).trans hγ1
        exact pow_le_one' hz _
      simpa using mul_le_mul' h1 h2
    have hmono_diff : ∀ (β : (Fin r ⊕ Fin s) →₀ ℕ),
        val (eval (Sum.elim u v') (monomial β (1 : K)) - eval (Sum.elim u v) (monomial β (1 : K))) ≤ δ := by
      intro β
      have hind : ∀ (m : ℕ) (p : MvPolynomial (Fin r ⊕ Fin s) K),
          (∀ z, p = X z → True) → True := fun _ _ _ => trivial
      have hp : ∀ (p : MvPolynomial (Fin r ⊕ Fin s) K),
          (∀ β ∈ p.support, β = β) → True := fun _ _ => trivial
      induction β using Finsupp.induction with
      | zero => simp [monomial_zero']
      | single_add z k β hz hk ih =>
        have hm1 : monomial (Finsupp.single z k + β) (1 : K) =
            (X z) ^ k * monomial β (1 : K) := by
          rw [X_pow_eq_monomial, monomial_mul, one_mul]
        rw [hm1, map_mul, map_mul]
        have hpow_d : ∀ m : ℕ,
            val ((Sum.elim u v' z) ^ m - (Sum.elim u v z) ^ m) ≤ δ := fun m => by
          induction m with
          | zero => simp
          | succ m ihm =>
            have h1 : val (Sum.elim u v' z) ≤ 1 := (by cases z <;> simp [hu, hv'] : val _ ≤ γ).trans hγ1
            have h2 : val (Sum.elim u v z) ≤ 1 := (by cases z <;> simp [hu, hv] : val _ ≤ γ).trans hγ1
            have hdz : val (Sum.elim u v' z - Sum.elim u v z) ≤ δ := by
              cases z with
              | inl i => simp
              | inr a => exact hd a
            rw [pow_succ, pow_succ, show Sum.elim u v' z ^ m * Sum.elim u v' z -
              Sum.elim u v z ^ m * Sum.elim u v z =
              (Sum.elim u v' z ^ m - Sum.elim u v z ^ m) * Sum.elim u v' z +
              Sum.elim u v z ^ m * (Sum.elim u v' z - Sum.elim u v z) by ring]
            refine (val.map_add _ _).trans (max_le ?_ ?_)
            · rw [map_mul]; simpa using mul_le_mul' ihm h1
            · rw [map_mul, map_pow]; simpa using mul_le_mul' (pow_le_one' h2 m) hdz
        have hb1 : val (eval (Sum.elim u v) (monomial β (1 : K))) ≤ 1 := by
          rw [eval_monomial, one_mul, Finsupp.prod, map_prod]
          refine Finset.prod_le_one' fun w _ => ?_
          rw [map_pow]; exact pow_le_one' ((by cases w <;> simp [hu, hv] : val _ ≤ γ).trans hγ1) _
        have hx1 : val (eval (Sum.elim u v') (X z ^ k)) ≤ 1 := by
          rw [map_pow, eval_X, map_pow]
          exact pow_le_one' ((by cases z <;> simp [hu, hv'] : val _ ≤ γ).trans hγ1) _
        rw [show eval (Sum.elim u v') (X z ^ k) * eval (Sum.elim u v') (monomial β 1) -
          eval (Sum.elim u v) (X z ^ k) * eval (Sum.elim u v) (monomial β 1) =
          eval (Sum.elim u v') (X z ^ k) *
            (eval (Sum.elim u v') (monomial β 1) - eval (Sum.elim u v) (monomial β 1)) +
          (eval (Sum.elim u v') (X z ^ k) - eval (Sum.elim u v) (X z ^ k)) *
            eval (Sum.elim u v) (monomial β 1) by ring]
        refine (val.map_add _ _).trans (max_le ?_ ?_)
        · rw [map_mul]; simpa using mul_le_mul' hx1 ih
        · rw [map_mul]
          simp only [map_pow, eval_X]
          simpa using mul_le_mul' (hpow_d k) hb1
    have hsum_deg := Nat.lt_or_ge (α.sum fun _ e => e) 2
    rcases hsum_deg with hlt | hge
    · interval_cases hα : α.sum (fun _ e => e)
      · have h0 : α = 0 := by
          ext z
          by_contra hne
          have h1 : α z ≤ α.sum (fun _ e => e) := by
            have := Finset.single_le_sum (s := α.support) (f := fun w => α w)
              (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hne)
            exact this
          have h0_eq : α.sum (fun _ e => e) = 0 := hα
          have hpos : 0 < α z := Nat.pos_of_ne_zero hne
          omega
        subst h0; simp [monomial_zero']
      · obtain ⟨z0, hz0⟩ : ∃ z0, α = Finsupp.single z0 1 := by
          have hne : α.support.Nonempty := by
            by_contra he
            rw [Finset.not_nonempty_iff_eq_empty] at he
            have : α.sum (fun _ e => e) = 0 := by simp [Finsupp.sum, he]
            omega
          obtain ⟨z0, hz0⟩ := hne
          have hle1 : α z0 ≤ 1 := by
            have := Finset.single_le_sum (f := fun w => α w) (fun _ _ => Nat.zero_le _) hz0
            change α z0 ≤ α.sum (fun _ e => e) at this
            omega
          have hge1 : 1 ≤ α z0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hz0)
          have h1 : α z0 = 1 := le_antisymm hle1 hge1
          refine ⟨z0, Finsupp.ext fun z => ?_⟩
          by_cases hzz : z = z0
          · subst hzz; rw [Finsupp.single_eq_same, h1]
          · rw [Finsupp.single_eq_of_ne hzz]
            by_contra hnz
            have hsum2 : α z0 + α z ≤ α.sum (fun _ e => e) := by
              calc α z0 + α z = ∑ w ∈ ({z0, z} : Finset _), α w := by
                    rw [Finset.sum_pair (Ne.symm hzz)]
                _ ≤ ∑ w ∈ α.support, α w :=
                    Finset.sum_le_sum_of_subset (by
                      intro w hw
                      rcases Finset.mem_insert.mp hw with rfl | hw
                      · exact hz0
                      · rw [Finset.mem_singleton.mp hw]; exact Finsupp.mem_support_iff.mpr hnz)
            have := Nat.pos_of_ne_zero hnz
            omega
        subst hz0
        cases z0 with
        | inl i =>
          have he : monomial (Finsupp.single (Sum.inl i : Fin r ⊕ Fin s) 1) (1 : K) =
              (X (Sum.inl i) : MvPolynomial (Fin r ⊕ Fin s) K) := rfl
          simp [he, pderiv_X_of_ne]
        | inr a =>
          have he : monomial (Finsupp.single (Sum.inr a : Fin r ⊕ Fin s) 1) (1 : K) =
              (X (Sum.inr a) : MvPolynomial (Fin r ⊕ Fin s) K) := rfl
          rw [he, Finset.sum_eq_single a]
          · simp [pderiv_X_self]
          · intro b _ hba
            simp [pderiv_X_of_ne (show Sum.inr a ≠ Sum.inr b from fun e => hba (Sum.inr.inj e).symm)]
          · intro hc; exact absurd (Finset.mem_univ a) hc
    · -- Total degree ≥ 2: derivative at 0 vanishes, and difference is in γ * δ.
      have hd0 : ∀ a : Fin s, eval 0 (pderiv (Sum.inr a) (monomial α (1 : K))) = 0 := fun a => by
        rw [pderiv_monomial, eval_monomial]
        by_cases ha : α (Sum.inr a) = 0
        · simp [ha]
        · have hne : (α - Finsupp.single (Sum.inr a) 1).support.Nonempty := by
            by_contra he
            rw [Finset.not_nonempty_iff_eq_empty] at he
            have h0 : α - Finsupp.single (Sum.inr a) 1 = 0 := Finsupp.support_eq_empty.mp he
            have hle1 : α (Sum.inr a) ≤ 1 := by
              have hval := congrArg (fun f => f (Sum.inr a)) h0
              have hsub : α (Sum.inr a) - (Finsupp.single (Sum.inr a) 1 : (Fin r ⊕ Fin s) →₀ ℕ) (Sum.inr a) = 0 := hval
              rw [Finsupp.single_eq_same] at hsub; omega
            have hsum_le : α.sum (fun _ e => e) ≤ 1 := by
              have hsub : α.support ⊆ {Sum.inr a} := fun w hw => by
                rw [Finset.mem_singleton]
                by_contra hwa
                have hval := congrArg (fun f => f w) h0
                have hsubw : α w - (Finsupp.single (Sum.inr a) 1 : (Fin r ⊕ Fin s) →₀ ℕ) w = 0 := hval
                rw [Finsupp.single_eq_of_ne hwa] at hsubw
                exact Finsupp.mem_support_iff.mp hw (by omega)
              calc α.sum (fun _ e => e) ≤ ∑ w ∈ ({Sum.inr a} : Finset _), α w :=
                    Finset.sum_le_sum_of_subset hsub
                _ = α (Sum.inr a) := by simp
                _ ≤ 1 := hle1
            omega
          obtain ⟨z, hz⟩ := hne
          have hpos : (α - Finsupp.single (Sum.inr a) 1 : (Fin r ⊕ Fin s) →₀ ℕ) z ≠ 0 :=
            Finsupp.mem_support_iff.mp hz
          rw [Finsupp.prod]
          have hpow0 : (0 : K) ^ (α - Finsupp.single (Sum.inr a) 1 : (Fin r ⊕ Fin s) →₀ ℕ) z = 0 :=
            zero_pow hpos
          exact mul_eq_zero_of_right _
            (Finset.prod_eq_zero (f := fun w => (0 : K) ^ (α - Finsupp.single (Sum.inr a) 1 : (Fin r ⊕ Fin s) →₀ ℕ) w) hz hpow0)
      simp only [hd0, zero_mul, Finset.sum_const_zero, sub_zero]
      -- Peel off one variable z0 from α (leaving β with degree ≥ 1), so monomial α = X z0 * monomial β.
      have hne : α.support.Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty] at he
        have : α.sum (fun _ e => e) = 0 := by simp [Finsupp.sum, he]
        omega
      obtain ⟨z0, hz0⟩ := hne
      let β := α - Finsupp.single z0 1
      have hα_eq : α = Finsupp.single z0 1 + β := by
        refine Finsupp.ext fun w => ?_
        by_cases hw : w = z0
        · subst hw
          have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hz0)
          change α w = (Finsupp.single w 1 : (Fin r ⊕ Fin s) →₀ ℕ) w +
            (α w - (Finsupp.single w 1 : (Fin r ⊕ Fin s) →₀ ℕ) w)
          rw [Finsupp.single_eq_same]; omega
        · change α w = (Finsupp.single z0 1 : (Fin r ⊕ Fin s) →₀ ℕ) w +
            (α w - (Finsupp.single z0 1 : (Fin r ⊕ Fin s) →₀ ℕ) w)
          rw [Finsupp.single_eq_of_ne hw]; omega
      have hβ_deg : 1 ≤ β.sum (fun _ e => e) := by
        have hsum : α.sum (fun _ e => e) = 1 + β.sum (fun _ e => e) := by
          rw [hα_eq, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl]
        omega
      have hm_eq : monomial α (1 : K) = X z0 * monomial β (1 : K) := by
        rw [hα_eq, X, monomial_mul, one_mul]
      rw [hm_eq, map_mul, map_mul]
      rw [show eval (Sum.elim u v') (X z0) * eval (Sum.elim u v') (monomial β 1) -
        eval (Sum.elim u v) (X z0) * eval (Sum.elim u v) (monomial β 1) =
        eval (Sum.elim u v') (X z0) *
          (eval (Sum.elim u v') (monomial β 1) - eval (Sum.elim u v) (monomial β 1)) +
        (eval (Sum.elim u v') (X z0) - eval (Sum.elim u v) (X z0)) *
          eval (Sum.elim u v) (monomial β 1) by ring]
      refine (val.map_add _ _).trans (max_le ?_ ?_)
      · rw [map_mul, eval_X]
        exact mul_le_mul' (by cases z0 <;> simp [hu, hv']) (hmono_diff β)
      · rw [map_mul, eval_X, eval_X, mul_comm γ δ]
        have hdz : val (Sum.elim u v' z0 - Sum.elim u v z0) ≤ δ := by
          cases z0 <;> simp [hd]
        exact mul_le_mul' hdz (hdeg_pos β hβ_deg)
  -- Sum over q.support.
  have hsum : eval (Sum.elim u v') q - eval (Sum.elim u v) q -
      ∑ a : Fin s, eval 0 (pderiv (Sum.inr a) q) * (v' a - v a) =
      ∑ α ∈ q.support, q.coeff α *
        (eval (Sum.elim u v') (monomial α (1 : K)) - eval (Sum.elim u v) (monomial α (1 : K)) -
          ∑ a : Fin s, eval 0 (pderiv (Sum.inr a) (monomial α (1 : K))) * (v' a - v a)) := by
    conv_lhs => rw [q.as_sum]
    simp_rw [map_sum, show ∀ α, monomial α (q.coeff α) = C (q.coeff α) * monomial α (1 : K) from
      fun α => by rw [C_mul_monomial, mul_one]]
    simp_rw [map_mul, eval_C, pderiv_C_mul]
    have hmul : ∀ α ∈ q.support,
        q.coeff α * (eval (Sum.elim u v') (monomial α (1 : K)) -
          eval (Sum.elim u v) (monomial α (1 : K)) -
          ∑ a : Fin s, eval 0 (pderiv (Sum.inr a) (monomial α (1 : K))) * (v' a - v a)) =
        q.coeff α * eval (Sum.elim u v') (monomial α (1 : K)) -
        q.coeff α * eval (Sum.elim u v) (monomial α (1 : K)) -
        ∑ a : Fin s, eval 0 (C (q.coeff α) * pderiv (Sum.inr a) (monomial α (1 : K))) * (v' a - v a) := by
      intro α _
      rw [mul_sub, mul_sub, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun a _ => by rw [map_mul, eval_C, mul_assoc]
    rw [Finset.sum_congr rfl hmul, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_comm (s := q.support) (t := Finset.univ)]
    congr 1; exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]
  rw [hsum]
  refine val_sum_le val fun α hα => ?_
  rw [map_mul]
  simpa using mul_le_mul' (hq α hα) (hmono α)

private lemma taylor_powIdeal {K : Type*} [Field K] {r s : ℕ}
    (j : ℕ) (v Δ : Fin s → MvPolynomial (Fin r) K)
    (q : MvPolynomial (Fin r ⊕ Fin s) K)
    (hv : ∀ a, v a ∈ powIdeal K r 1)
    (hΔ : ∀ a, Δ a ∈ powIdeal K r (j + 1)) :
    bind₁ (Sum.elim X (fun a => v a + Δ a)) q - bind₁ (Sum.elim X v) q -
      ∑ a : Fin s, C (eval 0 (pderiv (Sum.inr a) q)) * Δ a ∈ powIdeal K r (j + 2) := by
  let F0 : MvPolynomial (Fin r ⊕ Fin s) K →ₐ[K] MvPolynomial (Fin r) K :=
    bind₁ (Sum.elim (X : Fin r → MvPolynomial (Fin r) K) v)
  let F1 : MvPolynomial (Fin r ⊕ Fin s) K →ₐ[K] MvPolynomial (Fin r) K :=
    bind₁ (Sum.elim (X : Fin r → MvPolynomial (Fin r) K) (fun a => v a + Δ a))
  change F1 q - F0 q - ∑ a : Fin s, C (eval 0 (pderiv (Sum.inr a) q)) * Δ a ∈ powIdeal K r (j + 2)
  have hdiff_mem : ∀ p, F1 p - F0 p ∈ powIdeal K r (j + 1) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp [F1, F0]
    | add p1 p2 h1_ih h2_ih =>
      rw [map_add F1, map_add F0, show F1 p1 + F1 p2 - (F0 p1 + F0 p2) =
        (F1 p1 - F0 p1) + (F1 p2 - F0 p2) by ring]
      exact (powIdeal K r (j + 1)).add_mem h1_ih h2_ih
    | mul_X p1 z h1_ih =>
      rw [map_mul F1, map_mul F0, show F1 p1 * F1 (X z) - F0 p1 * F0 (X z) =
        (F1 p1 - F0 p1) * F1 (X z) + F0 p1 * (F1 (X z) - F0 (X z)) by ring]
      refine (powIdeal K r (j + 1)).add_mem ((powIdeal K r (j + 1)).mul_mem_right _ h1_ih) ?_
      cases z with
      | inl i => simp [F1, F0]
      | inr a =>
        simpa [F1, F0, add_sub_cancel_left] using (powIdeal K r (j + 1)).mul_mem_left _ (hΔ a)
  have heval0 : ∀ p, eval 0 (F0 p) = eval 0 p := fun p => by
    change aeval 0 (bind₁ (Sum.elim X v) p) = aeval 0 p
    rw [aeval_bind₁]
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun w => ?_) p
    cases w with
    | inl i => simp
    | inr a =>
      have h1 : (eval 0 (v a) : K) = 0 := by
        rw [eval_eq']
        refine Finset.sum_eq_zero fun α hα => ?_
        have hp : 1 ≤ α.sum (fun _ e => e) := hv a α hα
        have hne : ∃ i, α i ≠ 0 := by
          by_contra! hall
          have hz : α.sum (fun _ e => e) = 0 := by simp [Finsupp.sum, hall]
          omega
        obtain ⟨i, hi⟩ := hne
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
      simp only [aeval_X, Sum.elim_inr, aeval_eq_eval, h1]; rfl
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add q1 q2 h1 h2 =>
    have heq : F1 (q1 + q2) - F0 (q1 + q2) -
        ∑ a, C (eval 0 (pderiv (Sum.inr a) (q1 + q2))) * Δ a =
        (F1 q1 - F0 q1 - ∑ a, C (eval 0 (pderiv (Sum.inr a) q1)) * Δ a) +
        (F1 q2 - F0 q2 - ∑ a, C (eval 0 (pderiv (Sum.inr a) q2)) * Δ a) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [heq]; exact (powIdeal K r (j + 2)).add_mem h1 h2
  | mul_X q1 z _ =>
    let p0 := F0 q1
    let p1 := F1 q1
    let x0 := F0 (X z)
    let x1 := F1 (X z)
    have hp_d : p1 - p0 ∈ powIdeal K r (j + 1) := hdiff_mem q1
    have hx_d : x1 - x0 ∈ powIdeal K r (j + 1) := by
      cases z with
      | inl i => simp [x1, x0, F1, F0]
      | inr a => simpa [x1, x0, F1, F0] using hΔ a
    have hx0_1 : x0 ∈ powIdeal K r 1 := by
      cases z with
      | inl i => simpa [x0, F0] using X_mem_powIdeal_one (R := K) (r := r) i
      | inr a => simpa [x0, F0] using hv a
    have hp0_c : p0 - C (eval 0 q1) ∈ powIdeal K r 1 := by
      rw [← heval0 q1]
      intro α hα
      by_contra hlt
      have hα0 : α = 0 := by
        ext i; by_contra hne
        have := Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hne)
        change α i ≤ α.sum (fun _ e => e) at this
        have hpos : 0 < α i := Nat.pos_of_ne_zero hne
        have hlt' : α.sum (fun _ e => e) < 1 := Nat.lt_of_not_ge hlt
        omega
      subst hα0
      exact notMem_support_iff.mpr (by
        have : (p0 - C (eval 0 p0)).coeff 0 = eval 0 (p0 - C (eval 0 p0)) :=
          (eval_zero_eq_coeff_zero _).symm
        rw [this, map_sub, eval_C, sub_self]) hα
    have hderiv : ∑ a : Fin s, C (eval 0 (pderiv (Sum.inr a) (q1 * X z))) * Δ a =
        C (eval 0 q1) * (x1 - x0) := by
      cases z with
      | inl i => simp [x1, x0, F1, F0, pderiv_mul, pderiv_X_of_ne]
      | inr a0 =>
        simp only [pderiv_mul, map_add, map_mul, eval_X, Pi.zero_apply, mul_zero, zero_add]
        rw [Finset.sum_eq_single a0]
        · simp [pderiv_X_self, x1, x0, F1, F0]
        · intro a _ hab
          simp [pderiv_X_of_ne (show Sum.inr a0 ≠ Sum.inr a from fun e => hab (Sum.inr.inj e).symm)]
        · intro hc; exact absurd (Finset.mem_univ a0) hc
    rw [map_mul F1, map_mul F0]
    change p1 * x1 - p0 * x0 - ∑ a, C (eval 0 (pderiv (Sum.inr a) (q1 * X z))) * Δ a ∈
      powIdeal K r (j + 2)
    rw [hderiv, show p1 * x1 - p0 * x0 - C (eval 0 q1) * (x1 - x0) =
      (p1 - p0) * (x1 - x0) + (p1 - p0) * x0 + (p0 - C (eval 0 q1)) * (x1 - x0) by ring]
    exact (powIdeal K r (j + 2)).add_mem
      ((powIdeal K r (j + 2)).add_mem
        (powIdeal_mono (by omega : j + 2 ≤ (j + 1) + (j + 1)) (mul_mem_powIdeal hp_d hx_d))
        (powIdeal_mono (by omega : j + 2 ≤ (j + 1) + 1) (mul_mem_powIdeal hp_d hx0_1)))
      (powIdeal_mono (by omega : j + 2 ≤ 1 + (j + 1)) (mul_mem_powIdeal hp0_c hx_d))

/-- Multivariate Newton iteration over a complete discretely valued field, returning both
the exact root `vStar` near `0` and the polynomial Newton iterates `vIter k` matching `vStar`
to order `k + 1`. -/
lemma newton_hensel {K : Type*} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
    [CompleteSpace K] {r s : ℕ}
    (π : Kˣ) (hπ : Valued.v π.val = WithZero.exp (-1 : ℤ))
    (f : Fin s → MvPolynomial (Fin r ⊕ Fin s) K)
    (hf0 : ∀ b, eval 0 (f b) = 0)
    (J0 : Matrix (Fin s) (Fin s) K)
    (hJ0_def : ∀ b a, J0 b a = eval 0 (pderiv (Sum.inr a) (f b)))
    (hJ0 : IsUnit J0.det) :
    ∃ (vIter : ℕ → Fin s → MvPolynomial (Fin r) K) (N0 : ℕ)
      (vStar : (Fin r → K) → Fin s → K),
      (∀ j a, vIter j a ∈ powIdeal K r 1) ∧
      (∀ j b, bind₁ (Sum.elim X (vIter j)) (f b) ∈ powIdeal K r (j + 1)) ∧
      (∀ u : Fin r → K, (∀ i, Valued.v (u i) ≤ WithZero.exp (-(N0 : ℤ))) →
        (∀ b, eval (Sum.elim u (vStar u)) (f b) = 0) ∧
        (∀ a, Valued.v (vStar u a) ≤ WithZero.exp (-1 : ℤ)) ∧
        (∀ k : ℕ, ∃ Ck : ℕ, ∀ u' : Fin r → K, ∀ M : ℕ, Ck ≤ M →
          (∀ i, Valued.v (u' i) ≤ WithZero.exp (-(M : ℤ))) →
          ∀ a, Valued.v (vStar u' a - eval u' (vIter k a)) ≤
            WithZero.exp (-((M : ℤ) * (k + 1) - Ck)))) := by
  classical
  -- Step 1: rescale f by a power of π so all coefficients lie in O.
  have hbound : ∃ c1 : ℕ, ∀ b α, α ∈ (f b).support →
      Valued.v ((f b).coeff α) ≤ WithZero.exp (c1 : ℤ) := by
    let c1 : ℕ := Finset.univ.sup fun b => (f b).support.sup fun α => valExpNat (Valued.v ((f b).coeff α))
    refine ⟨c1, fun b α hα => (le_exp_valExpNat _).trans (WithZero.exp_le_exp.mpr ?_)⟩
    exact_mod_cast (Finset.le_sup (f := fun α => valExpNat (Valued.v ((f b).coeff α))) hα).trans
      (Finset.le_sup (f := fun b => (f b).support.sup fun α => valExpNat (Valued.v ((f b).coeff α))) (Finset.mem_univ b))
  obtain ⟨c1, hc1⟩ := hbound
  have hJbound : ∃ c2 : ℕ, ∀ a b, Valued.v (J0⁻¹ a b) ≤ WithZero.exp (c2 : ℤ) := by
    let c2 : ℕ := Finset.univ.sup fun a => Finset.univ.sup fun b => valExpNat (Valued.v (J0⁻¹ a b))
    refine ⟨c2, fun a b => (le_exp_valExpNat _).trans (WithZero.exp_le_exp.mpr ?_)⟩
    exact_mod_cast (Finset.le_sup (f := fun b => valExpNat (Valued.v (J0⁻¹ a b))) (Finset.mem_univ b)).trans
      (Finset.le_sup (f := fun a => Finset.univ.sup fun b => valExpNat (Valued.v (J0⁻¹ a b))) (Finset.mem_univ a))
  obtain ⟨c2, hc2⟩ := hJbound
  let c : ℕ := c1 + c2
  let N0 : ℕ := 2 * c + 1
  -- Step 2: define polynomial Newton iterates vIter.
  let vIter : ℕ → Fin s → MvPolynomial (Fin r) K := Nat.rec
    (fun _ => 0)
    (fun _ prev a => prev a - ∑ b : Fin s, C (J0⁻¹ a b) * bind₁ (Sum.elim X prev) (f b))
  have hv1 : ∀ j a, vIter j a ∈ powIdeal K r 1 := by
    intro j
    induction j with
    | zero => intro a; exact Ideal.zero_mem _
    | succ j ih =>
      intro a
      refine (powIdeal K r 1).sub_mem (ih a) ((powIdeal K r 1).sum_mem fun b _ => ?_)
      refine (powIdeal K r 1).mul_mem_left _ ?_
      -- bind₁ (Sum.elim X prev) (f b) vanishes at 0 since hf0 b = 0 and prev ∈ powIdeal 1
      have hval0 : eval 0 (bind₁ (Sum.elim X (vIter j)) (f b)) = 0 := by
        change aeval 0 (bind₁ (Sum.elim X (vIter j)) (f b)) = 0
        rw [aeval_bind₁]
        have : (fun w => aeval (0 : Fin r → K) (Sum.elim X (vIter j) w)) = 0 := funext fun w => by
          cases w with
          | inl i => simp
          | inr a' =>
            simp only [Sum.elim_inr, aeval_eq_eval, eval_eq', Pi.zero_apply]
            refine Finset.sum_eq_zero fun α hα => ?_
            have hp := ih a' α hα
            have hne : ∃ i, α i ≠ 0 := by
              by_contra! hall
              have hz : α.sum (fun _ e => e) = 0 := by simp [Finsupp.sum, hall]
              omega
            obtain ⟨i, hi⟩ := hne
            rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
        rw [this]; exact hf0 b
      intro α hα
      by_contra hlt
      have hα0 : α = 0 := by
        ext i; by_contra hne
        have := Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hne)
        change α i ≤ α.sum (fun _ e => e) at this
        have hpos : 0 < α i := Nat.pos_of_ne_zero hne
        have hlt' : α.sum (fun _ e => e) < 1 := Nat.lt_of_not_ge hlt
        omega
      subst hα0
      exact notMem_support_iff.mpr (by rw [← eval_zero_eq_coeff_zero]; exact hval0) hα
  -- Taylor bound in powIdeal for f(X, v + Δ) - f(X, v) - J0 * Δ
  have hTaylor_pow : ∀ (j : ℕ) (v Δ : Fin s → MvPolynomial (Fin r) K) (b : Fin s),
      (∀ a, v a ∈ powIdeal K r 1) →
      (∀ a, Δ a ∈ powIdeal K r (j + 1)) →
      bind₁ (Sum.elim X (fun a => v a + Δ a)) (f b) -
        bind₁ (Sum.elim X v) (f b) -
        ∑ a : Fin s, C (J0 b a) * Δ a ∈ powIdeal K r (j + 2) := by
    intro j v Δ b hv hΔ
    have h := taylor_powIdeal j v Δ (f b) hv hΔ
    have heq : ∑ a, C (J0 b a) * Δ a = ∑ a, C (eval 0 (pderiv (Sum.inr a) (f b))) * Δ a :=
      Finset.sum_congr rfl fun a _ => by rw [hJ0_def]
    rwa [heq]
  have hfv : ∀ j b, bind₁ (Sum.elim X (vIter j)) (f b) ∈ powIdeal K r (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro b α hα
      have h0 : eval 0 (bind₁ (Sum.elim X (vIter 0)) (f b)) = 0 := by
        change aeval 0 (bind₁ (Sum.elim X (fun _ => 0)) (f b)) = 0
        rw [aeval_bind₁]
        have : (fun w => aeval (0 : Fin r → K) (Sum.elim X (fun _ : Fin s => (0 : MvPolynomial (Fin r) K)) w)) = 0 :=
          funext fun w => by cases w <;> simp
        rw [this]; exact hf0 b
      by_contra hlt
      have hα0 : α = 0 := by
        ext i; by_contra hne
        have := Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hne)
        change α i ≤ α.sum (fun _ e => e) at this
        have hpos : 0 < α i := Nat.pos_of_ne_zero hne
        have hlt' : α.sum (fun _ e => e) < 1 := Nat.lt_of_not_ge hlt
        omega
      subst hα0
      exact notMem_support_iff.mpr (by rw [← eval_zero_eq_coeff_zero]; exact h0) hα
    | succ j ih =>
      intro b
      let Δ : Fin s → MvPolynomial (Fin r) K :=
        fun a => -∑ d : Fin s, C (J0⁻¹ a d) * bind₁ (Sum.elim X (vIter j)) (f d)
      have hΔ : ∀ a, Δ a ∈ powIdeal K r (j + 1) := fun a =>
        (powIdeal K r (j + 1)).neg_mem ((powIdeal K r (j + 1)).sum_mem fun d _ =>
          (powIdeal K r (j + 1)).mul_mem_left _ (ih d))
      have hstep : vIter (j + 1) = fun a => vIter j a + Δ a := funext fun a => by
        simp [vIter, Δ, sub_eq_add_neg]
      have hcancel : bind₁ (Sum.elim X (vIter j)) (f b) + ∑ a : Fin s, C (J0 b a) * Δ a = 0 := by
        have hmul : J0 * J0⁻¹ = 1 := Matrix.mul_nonsing_inv J0 hJ0
        simp only [Δ, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, ← mul_assoc, ← map_mul]
        rw [Finset.sum_comm]
        have hs : ∀ d : Fin s,
            ∑ a : Fin s, C (J0 b a * J0⁻¹ a d) * bind₁ (Sum.elim X (vIter j)) (f d) =
            (if b = d then 1 else 0) * bind₁ (Sum.elim X (vIter j)) (f d) := fun d => by
          rw [← Finset.sum_mul, ← map_sum]
          have h1 := congrArg (fun M : Matrix (Fin s) (Fin s) K => M b d) hmul
          simp only [Matrix.mul_apply, Matrix.one_apply] at h1
          rw [h1]; split_ifs <;> simp
        rw [Finset.sum_congr rfl fun d _ => hs d]
        simp [ite_mul, Finset.sum_ite_eq]
      have ht := hTaylor_pow j (vIter j) Δ b (hv1 j) hΔ
      rw [← hstep] at ht
      have hsub_eq : bind₁ (Sum.elim X (vIter (j + 1))) (f b) =
          (bind₁ (Sum.elim X (vIter (j + 1))) (f b) - bind₁ (Sum.elim X (vIter j)) (f b) -
            ∑ a : Fin s, C (J0 b a) * Δ a) := by
        linear_combination hcancel
      rwa [hsub_eq]
  -- Step 3: contraction map T_u on the closed ball B_1 = {v | ∀ a, |v a| ≤ |π|^{c+1}}.
  let T : (Fin r → K) → (Fin s → K) → (Fin s → K) := fun u v a =>
    v a - ∑ b : Fin s, J0⁻¹ a b * eval (Sum.elim u v) (f b)
  let Bm : Set (Fin s → K) := {v | ∀ a, Valued.v (v a) ≤ WithZero.exp (-((c2 + 1 : ℕ) : ℤ))}
  -- Use rescaled g b = π^{c1} * f b so coefficients lie in O!
  have hT_contr : ∀ (u : Fin r → K) (γ : WithZero (Multiplicative ℤ)),
      (∀ i, Valued.v (u i) ≤ γ) →
      γ ≤ WithZero.exp (-((c + 1 : ℕ) : ℤ)) →
      ∀ (v v' : Fin s → K) (δ : WithZero (Multiplicative ℤ)),
      (∀ a, Valued.v (v a) ≤ γ) → (∀ a, Valued.v (v' a) ≤ γ) →
      (∀ a, Valued.v (v' a - v a) ≤ δ) →
      ∀ a, Valued.v (T u v' a - T u v a) ≤ WithZero.exp (-1 : ℤ) * δ := by
    intro u γ hu hγ v v' δ hv hv' hd a
    have hdiff : T u v' a - T u v a =
        -∑ b : Fin s, J0⁻¹ a b * (eval (Sum.elim u v') (f b) - eval (Sum.elim u v) (f b) -
          ∑ d : Fin s, J0 b d * (v' d - v d)) := by
      have hmul : J0⁻¹ * J0 = 1 := Matrix.nonsing_inv_mul J0 hJ0
      have hcan : ∑ b : Fin s, J0⁻¹ a b * ∑ d : Fin s, J0 b d * (v' d - v d) = v' a - v a := by
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        have hs : ∀ d : Fin s,
            ∑ b : Fin s, J0⁻¹ a b * J0 b d * (v' d - v d) =
            (if a = d then 1 else 0) * (v' d - v d) := fun d => by
          rw [← Finset.sum_mul]
          have h1 := congrArg (fun M : Matrix (Fin s) (Fin s) K => M a d) hmul
          simp only [Matrix.mul_apply, Matrix.one_apply] at h1
          rw [h1]
        rw [Finset.sum_congr rfl fun d _ => hs d]
        simp [ite_mul, Finset.sum_ite_eq]
      simp only [T]
      rw [show (∑ b : Fin s, J0⁻¹ a b * (eval (Sum.elim u v') (f b) - eval (Sum.elim u v) (f b) -
          ∑ d : Fin s, J0 b d * (v' d - v d))) =
        ∑ b : Fin s, (J0⁻¹ a b * eval (Sum.elim u v') (f b) - J0⁻¹ a b * eval (Sum.elim u v) (f b) -
          J0⁻¹ a b * ∑ d : Fin s, J0 b d * (v' d - v d)) from
        Finset.sum_congr rfl fun b _ => by ring,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, hcan]
      ring
    rw [hdiff, Valued.v.map_neg]
    refine val_sum_le Valued.v fun b _ => ?_
    let g : MvPolynomial (Fin r ⊕ Fin s) K := C (π.val ^ c1) * f b
    have hg : ∀ α ∈ g.support, Valued.v (g.coeff α) ≤ 1 := fun α hα => by
      have hα_c : (C (π.val ^ c1) * f b).coeff α ≠ 0 := Finsupp.mem_support_iff.mp hα
      dsimp only [g]
      rw [coeff_C_mul] at hα_c ⊢
      have hαf : α ∈ (f b).support := Finsupp.mem_support_iff.mpr fun h => hα_c (by simp [h])
      rw [map_mul, map_pow, hπ, ← WithZero.exp_nsmul]
      calc WithZero.exp (c1 • (-1 : ℤ)) * Valued.v ((f b).coeff α)
          ≤ WithZero.exp (-(c1 : ℤ)) * WithZero.exp (c1 : ℤ) :=
            mul_le_mul' (by simp [zsmul_eq_mul]) (hc1 b α hαf)
        _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
    have hγ1 : γ ≤ 1 := hγ.trans (WithZero.exp_le_exp.mpr (by omega))
    have ht := mvpoly_taylor_diff Valued.v g hg hγ1 hu hv hv' hd
    have hscale : eval (Sum.elim u v') g - eval (Sum.elim u v) g -
        ∑ d : Fin s, eval 0 (pderiv (Sum.inr d) g) * (v' d - v d) =
        π.val ^ c1 * (eval (Sum.elim u v') (f b) - eval (Sum.elim u v) (f b) -
          ∑ d : Fin s, J0 b d * (v' d - v d)) := by
      simp only [g, map_mul, eval_C, pderiv_C_mul, hJ0_def, Finset.mul_sum, mul_sub, mul_assoc]
    rw [hscale, map_mul, map_pow, hπ, ← WithZero.exp_nsmul] at ht
    have hfb : Valued.v (eval (Sum.elim u v') (f b) - eval (Sum.elim u v) (f b) -
        ∑ d : Fin s, J0 b d * (v' d - v d)) ≤ WithZero.exp (c1 : ℤ) * (γ * δ) := by
      have hm := mul_le_mul' (le_refl (WithZero.exp (c1 : ℤ))) ht
      simpa [← mul_assoc, ← WithZero.exp_add, zsmul_eq_mul] using hm
    rw [map_mul]
    calc Valued.v (J0⁻¹ a b) * Valued.v _
        ≤ WithZero.exp (c2 : ℤ) * (WithZero.exp (c1 : ℤ) * (γ * δ)) := mul_le_mul' (hc2 a b) hfb
      _ = (WithZero.exp (c : ℤ) * γ) * δ := by
          simp only [c, ← mul_assoc, ← WithZero.exp_add, Nat.cast_add]; congr 2; ring
      _ ≤ WithZero.exp (-1 : ℤ) * δ := by
          refine mul_le_mul' ?_ le_rfl
          calc WithZero.exp (c : ℤ) * γ
              ≤ WithZero.exp (c : ℤ) * WithZero.exp (-((c + 1 : ℕ) : ℤ)) :=
                mul_le_mul' le_rfl hγ
            _ = WithZero.exp (-1 : ℤ) := by rw [← WithZero.exp_add]; congr 1; push_cast; omega
  have hT_zero : ∀ (u : Fin r → K) (γ : WithZero (Multiplicative ℤ)),
      (∀ i, Valued.v (u i) ≤ γ) →
      γ ≤ WithZero.exp (-((c + 1 : ℕ) : ℤ)) →
      ∀ a, Valued.v (T u 0 a) ≤ WithZero.exp (c : ℤ) * γ := by
    intro u γ hu hγ a
    simp only [T, Pi.zero_apply, zero_sub, Valued.v.map_neg]
    refine val_sum_le Valued.v fun b _ => ?_
    rw [map_mul]
    have hfb : Valued.v (eval (Sum.elim u 0) (f b)) ≤ WithZero.exp (c1 : ℤ) * γ := by
      rw [eval_eq']
      refine val_sum_le Valued.v fun α hα => ?_
      rw [map_mul]
      have hα_pos : 1 ≤ α.sum (fun _ e => e) := by
        by_contra h0
        have hα0 : α = 0 := by
          ext w; by_contra hne
          have := Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hne)
          change α w ≤ α.sum (fun _ e => e) at this
          have hpos : 0 < α w := Nat.pos_of_ne_zero hne
          omega
        subst hα0
        exact notMem_support_iff.mpr (by rw [← eval_zero_eq_coeff_zero]; exact hf0 b) hα
      have hprod : Valued.v (∏ z ∈ α.support, Sum.elim u 0 z ^ α z) ≤ γ := by
        obtain ⟨z0, hz0⟩ : α.support.Nonempty := by
          by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
          have : α.sum (fun _ e => e) = 0 := by simp [Finsupp.sum, he]
          omega
        rw [← Finset.mul_prod_erase α.support _ hz0, map_mul]
        have hγ1 : γ ≤ 1 := hγ.trans (WithZero.exp_le_exp.mpr (by omega))
        have h1 : Valued.v (Sum.elim u 0 z0 ^ α z0) ≤ γ := by
          rw [map_pow]
          have hpos : 1 ≤ α z0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hz0)
          calc Valued.v (Sum.elim u 0 z0) ^ α z0
              ≤ γ ^ α z0 := pow_le_pow_left' (by cases z0 <;> simp [hu]) _
            _ ≤ γ ^ 1 := pow_le_pow_of_le_one zero_le hγ1 hpos
            _ = γ := pow_one γ
        have h2 : Valued.v (∏ z ∈ α.support.erase z0, Sum.elim u 0 z ^ α z) ≤ 1 := by
          rw [map_prod]
          induction (α.support.erase z0) using Finset.induction_on with
          | empty => simp
          | @insert z t hz ih =>
            rw [Finset.prod_insert hz, map_pow]
            exact (mul_le_mul' (pow_le_one' ((by cases z <;> simp [hu] : Valued.v _ ≤ γ).trans hγ1) _) ih).trans (by simp)
        simpa using mul_le_mul' h1 h2
      have hprod' : Valued.v (∏ z ∈ Finset.univ, Sum.elim u 0 z ^ α z) ≤ γ := by
        have heq : (∏ z : Fin r ⊕ Fin s, Sum.elim u 0 z ^ α z) =
            ∏ z ∈ α.support, Sum.elim u 0 z ^ α z :=
          (Finset.prod_subset (Finset.subset_univ _) fun z _ hz => by
            rw [Finsupp.notMem_support_iff.mp hz, pow_zero]).symm
        rwa [heq]
      exact mul_le_mul' (hc1 b α hα) hprod'
    calc Valued.v (J0⁻¹ a b) * Valued.v (eval (Sum.elim u 0) (f b))
        ≤ WithZero.exp (c2 : ℤ) * (WithZero.exp (c1 : ℤ) * γ) := mul_le_mul' (hc2 a b) hfb
      _ = WithZero.exp (c : ℤ) * γ := by simp only [c, ← mul_assoc, ← WithZero.exp_add, Nat.cast_add]; congr 2; omega
  have hconv : ∀ (u : Fin r → K), (∀ i, Valued.v (u i) ≤ WithZero.exp (-(N0 : ℤ))) →
      ∃ v : Fin s → K, (∀ b, eval (Sum.elim u v) (f b) = 0) ∧
        (∀ a, Valued.v (v a) ≤ WithZero.exp (-((c + 1 : ℕ) : ℤ))) ∧
        (∀ (k : ℕ) (w : Fin s → K),
          (∀ a, Valued.v (w a) ≤ WithZero.exp (-((c + 1 : ℕ) : ℤ))) →
          ∀ (δ : WithZero (Multiplicative ℤ)),
          (∀ a, Valued.v (T u w a - w a) ≤ δ) →
          ∀ a, Valued.v (v a - w a) ≤ δ) := by
    intro u hu
    let γ0 := WithZero.exp (-((c + 1 : ℕ) : ℤ))
    have hu_γ0 : ∀ i, Valued.v (u i) ≤ γ0 := fun i =>
      (hu i).trans (WithZero.exp_le_exp.mpr (by dsimp [N0]; omega))
    have hT0_le : ∀ a, Valued.v (T u 0 a) ≤ γ0 := fun a => by
      have h1 := hT_zero u (WithZero.exp (-(N0 : ℤ))) hu
        (WithZero.exp_le_exp.mpr (by dsimp [N0]; omega)) a
      exact h1.trans (by rw [← WithZero.exp_add]; exact WithZero.exp_le_exp.mpr (by dsimp [N0]; omega))
    have hmaps : ∀ w : Fin s → K, (∀ a, Valued.v (w a) ≤ γ0) →
        ∀ a, Valued.v (T u w a) ≤ γ0 := fun w hw a => by
      have hd := hT_contr u γ0 hu_γ0 le_rfl 0 w γ0 (fun _ => by simp) hw (fun a' => by simpa using hw a') a
      have h1 : Valued.v (T u w a - T u 0 a) ≤ γ0 :=
        hd.trans (by simpa using mul_le_mul' (WithZero.exp_le_exp.mpr (by omega : (-1 : ℤ) ≤ 0)) le_rfl)
      rw [show T u w a = (T u w a - T u 0 a) + T u 0 a by ring]
      exact (Valued.v.map_add _ _).trans (max_le h1 (hT0_le a))
    let seq : ℕ → Fin s → K := Nat.rec 0 (fun _ w => T u w)
    have hseq_bd : ∀ t a, Valued.v (seq t a) ≤ γ0 := by
      intro t; induction t with
      | zero => intro a; change Valued.v (0 : K) ≤ γ0; simp
      | succ t ih => exact hmaps (seq t) ih
    have hseq_step : ∀ t a, Valued.v (seq (t + 1) a - seq t a) ≤ WithZero.exp (-(t : ℤ)) * γ0 := by
      intro t
      induction t with
      | zero => intro a; simpa [seq] using hT0_le a
      | succ t ih =>
        intro a
        have hd := hT_contr u γ0 hu_γ0 le_rfl (seq t) (seq (t + 1)) (WithZero.exp (-(t : ℤ)) * γ0)
          (hseq_bd t) (hseq_bd (t + 1)) ih a
        exact hd.trans (by
          rw [← mul_assoc, ← WithZero.exp_add]
          exact mul_le_mul' (WithZero.exp_le_exp.mpr (by omega)) le_rfl)
    have hlim : ∀ a : Fin s, ∃ va : K, Filter.Tendsto (fun t => seq t a) Filter.atTop (nhds va) := by
      intro a
      refine CompleteSpace.complete (Valued.cauchy_iff.mpr ⟨Filter.map_neBot, fun ε => ?_⟩)
      have hε_pos : 0 < MonoidWithZeroHom.ValueGroup₀.embedding ε.val := by
        have h0 : (0 : _) < ε.val := zero_lt_iff.mpr ε.ne_zero
        simpa using MonoidWithZeroHom.ValueGroup₀.embedding_strictMono h0
      obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp (ne_of_gt hε_pos)
      let t0 := (Multiplicative.toAdd m).natAbs + 1
      refine ⟨(fun t => seq t a) '' Set.Ici t0, Filter.mem_map.mpr (Filter.mem_atTop_sets.mpr
        ⟨t0, fun t ht => ⟨t, ht, rfl⟩⟩), ?_⟩
      rintro _ ⟨t1, ht1, rfl⟩ _ ⟨t2, ht2, rfl⟩
      rw [Valuation.restrict_lt_iff_lt_embedding]
      have hbd : ∀ x y : ℕ, t0 ≤ x → x ≤ y →
          Valued.v (seq y a - seq x a) < MonoidWithZeroHom.ValueGroup₀.embedding ε.val := by
        intro x y hx hxy
        induction y, hxy using Nat.le_induction with
        | base => simp [hε_pos]
        | succ y hxy ih =>
          rw [show seq (y + 1) a - seq x a = (seq (y + 1) a - seq y a) + (seq y a - seq x a) by ring]
          refine (Valued.v.map_add _ _).trans_lt (max_lt ?_ ih)
          have h1 := hseq_step y a
          refine h1.trans_lt ?_
          rw [← hm]
          dsimp [γ0]; rw [← WithZero.exp_add]
          exact WithZero.exp_lt_exp.mpr (by
            have h1 : (Multiplicative.toAdd m).natAbs + 1 ≤ y := hx.trans hxy
            have h1z : ((Multiplicative.toAdd m).natAbs : ℤ) + 1 ≤ (y : ℤ) := by exact_mod_cast h1
            have h2 : -((Multiplicative.toAdd m).natAbs : ℤ) ≤ Multiplicative.toAdd m := by
              have hna := neg_abs_le (Multiplicative.toAdd m)
              rwa [Int.abs_eq_natAbs] at hna
            have h3 : -(y : ℤ) + -((c + 1 : ℕ) : ℤ) < Multiplicative.toAdd m := by linarith
            exact h3)
      rcases le_total t1 t2 with hle | hle
      · exact hbd t1 t2 ht1 hle
      · rw [Valued.v.map_sub_swap]; exact hbd t2 t1 ht2 hle
    choose v hv_lim using hlim
    have hv_bd : ∀ a, Valued.v (v a) ≤ γ0 := fun a => by
      by_contra hgt
      push Not at hgt
      have hva_pos : 0 < Valued.v (v a) := zero_le.trans_lt hgt
      let γu := Units.mk0 (Valued.v.restrict (v a)) (ne_of_gt ((Valued.v.restrict_pos_iff _).mpr hva_pos))
      obtain ⟨t, ht⟩ := (Filter.tendsto_iff_forall_eventually_mem.mp (hv_lim a)
        {x | Valued.v.restrict (x - v a) < γu.val}
        (Valued.mem_nhds.mpr ⟨γu, fun _ hx => hx⟩)).exists
      have hsub : Valued.v (seq t a - v a) < Valued.v (v a) :=
        Valued.v.restrict_lt_iff.mp ht
      have heq : Valued.v (seq t a) = Valued.v (v a) := by
        rw [show seq t a = (seq t a - v a) + v a by ring]
        exact val_add_eq_right Valued.v hsub
      exact hgt.not_ge (heq ▸ hseq_bd t a)
    have hv_fix : ∀ a, T u v a = v a := fun a => by
      have hlim_T : Filter.Tendsto (fun t => T u (seq t) a) Filter.atTop (nhds (T u v a)) := by
        have hcont : Continuous (fun w : Fin s → K => T u w a) := by
          have heval_cont : ∀ q : MvPolynomial (Fin r ⊕ Fin s) K,
              Continuous (fun w : Fin s → K => eval (Sum.elim u w) q) := fun q => by
            induction q using MvPolynomial.induction_on with
            | C a => simpa [eval_C] using (continuous_const : Continuous fun _ : Fin s → K => a)
            | add p1 p2 h1 h2 =>
              have hadd : (fun w : Fin s → K => eval (Sum.elim u w) (p1 + p2)) =
                  fun w => eval (Sum.elim u w) p1 + eval (Sum.elim u w) p2 := funext fun w => map_add _ p1 p2
              rw [hadd]; exact h1.add h2
            | mul_X p1 z h1 =>
              have hmul : (fun w : Fin s → K => eval (Sum.elim u w) (p1 * X z)) =
                  fun w => eval (Sum.elim u w) p1 * Sum.elim u w z := funext fun w => by
                rw [map_mul, eval_X]
              rw [hmul]
              exact h1.mul (by cases z with
                | inl _ => exact continuous_const
                | inr d => exact continuous_apply d)
          change Continuous fun w : Fin s → K => w a - ∑ b : Fin s, J0⁻¹ a b * eval (Sum.elim u w) (f b)
          exact (continuous_apply a).sub (by
            induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
            | empty => simpa using (continuous_const : Continuous fun _ : Fin s → K => (0 : K))
            | @insert b t hb ih =>
              simp_rw [Finset.sum_insert hb]
              exact (continuous_const.mul (heval_cont (f b))).add ih)
        exact (hcont.tendsto v).comp (tendsto_pi_nhds.mpr hv_lim)
      have hlim_s : Filter.Tendsto (fun t => T u (seq t) a) Filter.atTop (nhds (v a)) :=
        (Filter.tendsto_add_atTop_iff_nat 1).mpr (hv_lim a)
      exact tendsto_nhds_unique hlim_T hlim_s
    have hv_root : ∀ b, eval (Sum.elim u v) (f b) = 0 := fun b => by
      have h0 : ∀ a, ∑ d : Fin s, J0⁻¹ a d * eval (Sum.elim u v) (f d) = 0 := fun a => by
        have := hv_fix a; dsimp [T] at this; linear_combination -this
      have hmul : J0 * J0⁻¹ = 1 := Matrix.mul_nonsing_inv J0 hJ0
      have hsum : eval (Sum.elim u v) (f b) =
          ∑ a : Fin s, J0 b a * ∑ d : Fin s, J0⁻¹ a d * eval (Sum.elim u v) (f d) := by
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        have hs : ∀ d : Fin s,
            ∑ a : Fin s, J0 b a * J0⁻¹ a d * eval (Sum.elim u v) (f d) =
            (if b = d then 1 else 0) * eval (Sum.elim u v) (f d) := fun d => by
          rw [← Finset.sum_mul]
          have h1 := congrArg (fun M : Matrix (Fin s) (Fin s) K => M b d) hmul
          simp only [Matrix.mul_apply, Matrix.one_apply] at h1
          rw [h1]
        rw [Finset.sum_congr rfl fun d _ => hs d]
        simp [ite_mul, Finset.sum_ite_eq]
      rw [hsum]; simp [h0]
    refine ⟨v, hv_root, hv_bd, fun _ w hw δ hδ a => ?_⟩
    -- Uniqueness/contraction bound: max_a |v a - w a| ≤ δ
    let vals : Finset (WithZero (Multiplicative ℤ)) :=
      Finset.univ.image fun a' => Valued.v (v a' - w a')
    let D : WithZero (Multiplicative ℤ) := vals.max' ⟨_, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
    obtain ⟨a0, _, ha0⟩ := Finset.mem_image.mp (Finset.max'_mem vals _)
    have hD_ge : ∀ a', Valued.v (v a' - w a') ≤ D := fun a' =>
      Finset.le_max' vals _ (Finset.mem_image.mpr ⟨a', Finset.mem_univ a', rfl⟩)
    have hT_vw : Valued.v (T u v a0 - T u w a0) ≤ WithZero.exp (-1 : ℤ) * D := by
      rw [Valued.v.map_sub_swap]
      exact hT_contr u γ0 hu_γ0 le_rfl v w D hv_bd hw (fun a' => by
        rw [Valued.v.map_sub_swap]; exact hD_ge a') a0
    have hD_le : D ≤ δ := by
      by_contra hgt
      push Not at hgt
      have hD_pos : 0 < D := zero_le.trans_lt hgt
      have h1 : D = Valued.v (v a0 - w a0) := ha0.symm
      have h2 : v a0 - w a0 = (T u v a0 - T u w a0) + (T u w a0 - w a0) := by
        rw [hv_fix a0]; ring
      rw [h2] at h1
      have hle : D ≤ max (WithZero.exp (-1 : ℤ) * D) δ := by
        have hstep : Valued.v (v a0 - w a0) ≤ max (WithZero.exp (-1 : ℤ) * D) δ := by
          have hadd := Valued.v.map_add (T u v a0 - T u w a0) (T u w a0 - w a0)
          rw [← h2] at hadd
          exact hadd.trans (max_le_max hT_vw (hδ a0))
        rw [h2] at hstep
        exact h1.trans_le hstep
      rcases le_max_iff.mp hle with h | h
      · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp (ne_of_gt hD_pos)
        rw [← hm, show (m : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd m) from rfl,
          ← WithZero.exp_add] at h
        have := WithZero.exp_le_exp.mp h
        omega
      · exact hgt.not_ge h
    exact (hD_ge a).trans hD_le
  -- Step 4: define vStar and prove iterate approximation!
  let vStar : (Fin r → K) → Fin s → K := fun u =>
    if h : ∀ i, Valued.v (u i) ≤ WithZero.exp (-(N0 : ℤ)) then (hconv u h).choose else 0
  refine ⟨vIter, N0, vStar, hv1, hfv, fun u hu => ?_⟩
  have hspec := (hconv u hu).choose_spec
  have hvs : vStar u = (hconv u hu).choose := dif_pos hu
  rw [hvs]
  refine ⟨hspec.1, fun a => (hspec.2.1 a).trans (WithZero.exp_le_exp.mpr (by omega)), fun k => ?_⟩
  -- Coefficient bound Ck for vIter k and f b (X, vIter k)
  let cbound := fun (p : MvPolynomial (Fin r) K) =>
    p.support.sup fun α => valExpNat (Valued.v (p.coeff α))
  have hcbound_spec : ∀ (p : MvPolynomial (Fin r) K) (α : Fin r →₀ ℕ),
      α ∈ p.support → Valued.v (p.coeff α) ≤ WithZero.exp (cbound p : ℤ) := fun p α hα =>
    (le_exp_valExpNat _).trans (WithZero.exp_le_exp.mpr (by
      exact_mod_cast Finset.le_sup (f := fun α => valExpNat (Valued.v (p.coeff α))) hα))
  let Cv : ℕ := Finset.univ.sup fun a => cbound (vIter k a)
  let Cf : ℕ := Finset.univ.sup fun b => cbound (bind₁ (Sum.elim X (vIter k)) (f b))
  let Ck : ℕ := N0 + c2 + Cv + Cf + 1
  refine ⟨Ck, fun u' M hM hu' a => ?_⟩
  have hu'_N0 : ∀ i, Valued.v (u' i) ≤ WithZero.exp (-(N0 : ℤ)) := fun i =>
    (hu' i).trans (WithZero.exp_le_exp.mpr (by dsimp [Ck] at hM; omega))
  have hsp' := (hconv u' hu'_N0).choose_spec
  have hvs' : vStar u' = (hconv u' hu'_N0).choose := dif_pos hu'_N0
  rw [hvs']
  have hev_pow : ∀ (p : MvPolynomial (Fin r) K) (j : ℕ), p ∈ powIdeal K r j →
      Valued.v (eval u' p) ≤ WithZero.exp ((cbound p : ℤ) - (M : ℤ) * j) := fun p j hp => by
    rw [eval_eq']
    refine val_sum_le Valued.v fun α hα => ?_
    rw [map_mul]
    have hprod : Valued.v (∏ i : Fin r, u' i ^ α i) ≤ WithZero.exp (-((M : ℤ) * j)) := by
      rw [map_prod]
      calc ∏ i : Fin r, Valued.v (u' i ^ α i)
          ≤ ∏ i : Fin r, WithZero.exp (-(M : ℤ)) ^ α i :=
            Finset.prod_le_prod' fun i _ => by rw [map_pow]; exact pow_le_pow_left' (hu' i) _
        _ = WithZero.exp (∑ i : Fin r, (α i : ℤ) * (-(M : ℤ))) := by
            have hexp_pow : ∀ (x : ℤ) (n : ℕ), WithZero.exp x ^ n = WithZero.exp ((n : ℤ) * x) :=
              fun x n => by
                induction n with
                | zero => simp [WithZero.exp_zero]
                | succ n ih => rw [pow_succ, ih, ← WithZero.exp_add]; congr 1; push_cast; ring
            have hexp_prod : ∀ (t : Finset (Fin r)) (g : Fin r → ℤ),
                ∏ i ∈ t, WithZero.exp (g i) = WithZero.exp (∑ i ∈ t, g i) := fun t g => by
              induction t using Finset.induction_on with
              | empty => simp [WithZero.exp_zero]
              | @insert i t hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← WithZero.exp_add]
            simp_rw [hexp_pow]
            exact hexp_prod Finset.univ _
        _ ≤ WithZero.exp (-((M : ℤ) * j)) := by
            apply WithZero.exp_le_exp.mpr
            rw [← Finset.sum_mul]
            have hdeg : (j : ℤ) ≤ ∑ i : Fin r, (α i : ℤ) := by
              have h1 := hp α hα
              have h2 : α.sum (fun _ e => e) = ∑ i : Fin r, α i :=
                Finsupp.sum_fintype α (fun _ e => e) (fun _ => rfl)
              exact_mod_cast (h2 ▸ h1)
            nlinarith
    calc Valued.v (p.coeff α) * Valued.v _
        ≤ WithZero.exp (cbound p : ℤ) * WithZero.exp (-((M : ℤ) * j)) :=
          mul_le_mul' (hcbound_spec p α hα) hprod
      _ = WithZero.exp ((cbound p : ℤ) - (M : ℤ) * j) := by
          rw [← WithZero.exp_add, sub_eq_add_neg]
  have hw_bd : ∀ a', Valued.v (eval u' (vIter k a')) ≤ WithZero.exp (-((c + 1 : ℕ) : ℤ)) := fun a' => by
    have h1 := hev_pow (vIter k a') 1 (hv1 k a')
    have hcb : cbound (vIter k a') ≤ Cv := Finset.le_sup (f := fun a => cbound (vIter k a)) (Finset.mem_univ a')
    exact h1.trans (WithZero.exp_le_exp.mpr (by dsimp [Ck, N0] at hM; omega))
  have hTw : ∀ a', Valued.v (T u' (fun d => eval u' (vIter k d)) a' - eval u' (vIter k a')) ≤
      WithZero.exp (-((M : ℤ) * (k + 1) - Ck)) := fun a' => by
    simp only [T, sub_sub_cancel_left, Valued.v.map_neg]
    refine val_sum_le Valued.v fun b _ => ?_
    have heq : eval (Sum.elim u' (fun d => eval u' (vIter k d))) (f b) =
        eval u' (bind₁ (Sum.elim X (vIter k)) (f b)) := by
      change aeval _ (f b) = aeval u' (bind₁ (Sum.elim X (vIter k)) (f b))
      rw [aeval_bind₁]
      refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun w => ?_) (f b)
      cases w <;> simp
    rw [map_mul, heq]
    have h1 := hev_pow _ (k + 1) (hfv k b)
    have hcb : cbound (bind₁ (Sum.elim X (vIter k)) (f b)) ≤ Cf :=
      Finset.le_sup (f := fun b => cbound (bind₁ (Sum.elim X (vIter k)) (f b))) (Finset.mem_univ b)
    calc Valued.v (J0⁻¹ a' b) * Valued.v _
        ≤ WithZero.exp (c2 : ℤ) * WithZero.exp ((Cf : ℤ) - (M : ℤ) * (k + 1)) :=
          mul_le_mul' (hc2 a' b) (h1.trans (WithZero.exp_le_exp.mpr (by
            have : (cbound (bind₁ (Sum.elim X (vIter k)) (f b)) : ℤ) ≤ (Cf : ℤ) := by exact_mod_cast hcb
            push_cast; linarith)))
      _ ≤ WithZero.exp (-((M : ℤ) * (k + 1) - Ck)) := by
          rw [← WithZero.exp_add]; apply WithZero.exp_le_exp.mpr; dsimp [Ck]; push_cast; nlinarith
  exact hsp'.2.2 k (fun d => eval u' (vIter k d)) hw_bd _ hTw a

end NewtonHensel

section SmallEval

/-- A nonzero multivariate polynomial over a domain does not vanish on `S^r` for any infinite `S`. -/
lemma mvpoly_exists_eval_ne_zero {E : Type*} [CommRing E] [IsDomain E]
    {S : Set E} (hS : S.Infinite) {r : ℕ}
    {P : MvPolynomial (Fin r) E} (hP : P ≠ 0) :
    ∃ w : Fin r → E, (∀ i, w i ∈ S) ∧ eval w P ≠ 0 := by
  induction r with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    have hc : P = C (P.coeff 0) := by
      ext α; have hα : α = 0 := Finsupp.ext fun i => Fin.elim0 i
      subst hα; simp
    rw [hc, eval_C]
    intro h0; exact hP (by rw [hc, h0, map_zero])
  | succ r ih =>
    let e := MvPolynomial.finSuccEquiv E r
    have hQ : e P ≠ 0 := fun h => hP (e.injective (by simpa using h))
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (e P).coeff d ≠ 0 := by
      by_contra! hall; exact hQ (Polynomial.ext hall)
    obtain ⟨w, hwS, hw⟩ := ih hd
    let q : Polynomial E := Polynomial.map (eval w) (e P)
    have hq : q ≠ 0 := fun h => hw (by
      have := congrArg (fun p => p.coeff d) h
      simpa [q, Polynomial.coeff_map] using this)
    have hfin : {x : E | q.eval x = 0}.Finite := by
      classical
      exact q.roots.toFinset.finite_toSet.subset fun x hx => by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq]
        exact hx
    obtain ⟨x, hxS, hxq⟩ := (hS.sdiff hfin).nonempty
    refine ⟨Fin.cons x w, fun i => Fin.cases hxS hwS i, ?_⟩
    have hev : eval (Fin.cons x w) P = q.eval x := MvPolynomial.eval_eq_eval_mv_eval' w x P
    rw [hev]; exact hxq

end SmallEval

section CentralTorusComm

/-- Any torus element `T w t₀` (over any char-`p` field `E`) killing all roots in `D`
commutes with every `g ∈ (Matrix (Fin n) (Fin n) E)ˣ` satisfying the integer equations `S`. -/
lemma central_torus_comm_of_eqs (p n r : ℕ) [Fact p.Prime]
    {S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ)}
    {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}
    {B : Type} [Field B] [CharP B p] [IsAlgClosed B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S, eval₂ (Int.castRingHom B) (cdMat g.val g.inv) q = 0)
    (hmd : RPar.Roots.Shape G w D)
    {E : Type} [Field E] [CharP E p]
    {g : (Matrix (Fin n) (Fin n) E)ˣ}
    (hg : ∀ q ∈ S, eval₂ (Int.castRingHom E) (cdMat g.val g.inv) q = 0)
    {t0 : Fin r → Eˣ} (ht0 : ∀ d ∈ D, TcV.ev t0 d.1 = 1) :
    Commute g.val (TcV.T w t0) := by
  classical
  let Q : AddSubgroup (TcV.X r) := AddSubgroup.closure ((Prod.fst : TcV.X r × TcV.X r → TcV.X r) '' (D : Set _))
  ext i j
  rw [TcV.T, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hp : ∃ a : ℕ, (p ^ a) • (w i - w j) ∈ Q
  · obtain ⟨a, ha⟩ := hp
    have hev_Q : ∀ x ∈ Q, TcV.ev t0 x = 1 := fun x hx => by
      refine AddSubgroup.closure_induction ?_ (by simp [TcV.ev])
        (fun x y _ _ hx hy => by
          have : TcV.ev t0 (x + y) = TcV.ev t0 x * TcV.ev t0 y := by
            simp [TcV.ev, zpow_add, Finset.prod_mul_distrib]
          rw [this, hx, hy, mul_one])
        (fun x _ hx => by
          have : TcV.ev t0 (-x) = (TcV.ev t0 x)⁻¹ := by
            simp [TcV.ev, zpow_neg, Finset.prod_inv_distrib]
          rw [this, hx, inv_one]) hx
      rintro _ ⟨d, hd, rfl⟩
      exact ht0 d hd
    have hpow1 : (TcV.ev t0 (w i - w j)) ^ (p ^ a) = 1 := by
      have h1 := hev_Q _ ha
      have h2 : TcV.ev t0 ((p ^ a) • (w i - w j)) = (TcV.ev t0 (w i - w j)) ^ (p ^ a) := by
        unfold TcV.ev
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun k _ => ?_
        change t0 k ^ ((p ^ a) • (w i - w j) k) = (t0 k ^ (w i - w j) k) ^ (p ^ a)
        rw [nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]
      exact h2.symm.trans h1
    have hval1 : ((TcV.ev t0 (w i - w j)).val - 1) ^ (p ^ a) = 0 := by
      rw [sub_pow_char_pow]
      have := congrArg Units.val hpow1
      simpa using sub_eq_zero.mpr this
    have hev1 : TcV.ev t0 (w i - w j) = 1 :=
      Units.ext (sub_eq_zero.mp ((pow_eq_zero_iff (pow_ne_zero a (Fact.out : p.Prime).ne_zero)).mp hval1))
    have heq : TcV.ev t0 (w i) = TcV.ev t0 (w j) := by
      have hsub : TcV.ev t0 (w i) / TcV.ev t0 (w j) = 1 := by
        have hdiv : TcV.ev t0 (w i - w j) = TcV.ev t0 (w i) / TcV.ev t0 (w j) := by
          unfold TcV.ev
          simp_rw [Pi.sub_apply, zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
        exact hdiv.symm.trans hev1
      exact div_eq_one.mp hsub
    rw [heq, mul_comm]
  · -- Not p-power torsion mod Q: build a character φ : X/Q →* Bˣ separating w i - w j from 0!
    let A := TcV.X r ⧸ Q
    let x : A := QuotientAddGroup.mk (w i - w j)
    let divAux : Additive Bˣ → ℕ → Additive Bˣ := fun u m =>
      if hm : m = 0 then 0
      else
        let hpos : 0 < m := Nat.pos_of_ne_zero hm
        let q : Polynomial B := Polynomial.X ^ m - Polynomial.C (Additive.toMul u).val
        let hdeg : q.degree ≠ 0 := by
          rw [Polynomial.degree_X_pow_sub_C hpos]; exact_mod_cast hpos.ne'
        let α := (IsAlgClosed.exists_root q hdeg).choose
        let hαm : α ^ m = (Additive.toMul u).val := by
          simpa [α, q, sub_eq_zero] using (IsAlgClosed.exists_root q hdeg).choose_spec
        let hα_ne : α ≠ 0 := fun h0 => by
          rw [h0, zero_pow hm] at hαm; exact (Additive.toMul u).ne_zero hαm.symm
        Additive.ofMul (Units.mk0 α hα_ne)
    have hdiv : DivisibleBy (Additive Bˣ) ℕ :=
      { div := divAux
        div_zero := fun u => by simp [divAux]
        div_cancel := fun {m} u hm => by
          have hpos : 0 < m := Nat.pos_of_ne_zero hm
          let q : Polynomial B := Polynomial.X ^ m - Polynomial.C (Additive.toMul u).val
          have hdeg : q.degree ≠ 0 := by
            rw [Polynomial.degree_X_pow_sub_C hpos]; exact_mod_cast hpos.ne'
          have hαm : (IsAlgClosed.exists_root q hdeg).choose ^ m = (Additive.toMul u).val := by
            simpa [q, sub_eq_zero] using (IsAlgClosed.exists_root q hdeg).choose_spec
          apply Additive.toMul.injective; apply Units.ext
          change ((Additive.toMul (divAux u m)).val) ^ m = (Additive.toMul u).val
          simp only [divAux, hm, ↓reduceDIte, toMul_ofMul, Units.val_mk0]
          exact hαm }
    -- Split by whether x has finite order or infinite order!
    have hex_char : ∃ ψ : A →+ Additive Bˣ, ψ x ≠ 0 := by
      have hsub_char : ∃ ψ0 : AddSubgroup.zmultiples x →+ Additive Bˣ, ψ0 ⟨x, AddSubgroup.mem_zmultiples x⟩ ≠ 0 := by
        by_cases hord : addOrderOf x = 0
        · -- Infinite order: pick any c ≠ 1 in Bˣ!
          have hB_inf : (Set.univ : Set B).Infinite := Set.infinite_univ
          obtain ⟨c, hc0, hc1⟩ : ∃ c : B, c ≠ 0 ∧ c ≠ 1 := by
            have := (hB_inf.sdiff (Set.finite_singleton (0 : B))).sdiff (Set.finite_singleton (1 : B))
            obtain ⟨c, ⟨_, h0⟩, h1⟩ := this.nonempty
            exact ⟨c, h0, h1⟩
          let u : Additive Bˣ := Additive.ofMul (Units.mk0 c hc0)
          have hbij : Function.Bijective (fun k : ℤ => (⟨k • x, ⟨k, rfl⟩⟩ : AddSubgroup.zmultiples x)) := by
            refine ⟨fun k1 k2 he => ?_, fun ⟨_, k, hk⟩ => ⟨k, Subtype.ext hk⟩⟩
            have h0 : (k1 - k2) • x = 0 := by
              rw [sub_zsmul]
              exact sub_eq_zero.mpr (congrArg Subtype.val he)
            have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr h0
            rw [hord, Int.natCast_zero, zero_dvd_iff] at hd; omega
          let e := AddEquiv.ofBijective
            ({ toFun := fun k : ℤ => (⟨k • x, ⟨k, rfl⟩⟩ : AddSubgroup.zmultiples x)
               map_zero' := Subtype.ext (zero_zsmul x)
               map_add' := fun a b => Subtype.ext (add_zsmul x a b) } : ℤ →+ AddSubgroup.zmultiples x) hbij
          let f : ℤ →+ Additive Bˣ := zmultiplesHom (Additive Bˣ) u
          refine ⟨f.comp e.symm.toAddMonoidHom, ?_⟩
          have he1 : e.symm ⟨x, AddSubgroup.mem_zmultiples x⟩ = 1 :=
            e.injective (by simp [e])
          change f (e.symm ⟨x, _⟩) ≠ 0
          rw [he1]
          intro h0
          apply hc1
          have := congrArg (fun v => (Additive.toMul v).val) h0
          simpa [f, u] using this
        · -- Finite order m: not a power of p, so pick prime q ∣ m with q ≠ p!
          let m := addOrderOf x
          have hm_pos : 0 < m := Nat.pos_of_ne_zero hord
          have hex_q : ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ p := by
            by_contra! hall
            have hpow : ∀ t : ℕ, 0 < t → (∀ q : ℕ, q.Prime → q ∣ t → q = p) → ∃ a : ℕ, t = p ^ a := by
              intro t
              induction t using Nat.strong_induction_on with
              | _ t ih =>
                intro ht htall
                by_cases h1 : t = 1
                · exact ⟨0, by simp [h1]⟩
                · obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd h1
                  have heq : q = p := htall q hqp hqd
                  subst heq
                  obtain ⟨t', rfl⟩ := hqd
                  have ht'_pos : 0 < t' := Nat.pos_of_mul_pos_left ht
                  have ht'_lt : t' < q * t' := lt_mul_of_one_lt_left ht'_pos (Fact.out : q.Prime).one_lt
                  obtain ⟨a, ha⟩ := ih t' ht'_lt ht'_pos fun r hr hd =>
                    htall r hr (dvd_mul_of_dvd_right hd q)
                  exact ⟨a + 1, by rw [ha, pow_succ']⟩
            obtain ⟨a, ha⟩ := hpow m hm_pos hall
            exact hp ⟨a, by
              have h0 : (p ^ a) • x = 0 := ha ▸ addOrderOf_nsmul_eq_zero x
              have hmk : (QuotientAddGroup.mk ((p ^ a) • (w i - w j)) : A) = 0 := by
                change (p ^ a) • (QuotientAddGroup.mk (w i - w j) : A) = 0
                exact h0
              exact (QuotientAddGroup.eq_zero_iff _).mp hmk⟩
          obtain ⟨q, hq_prime, hq_dvd, hqp⟩ := hex_q
          -- Find a primitive q-th root of unity ζ ≠ 1 in B (exists since char B = p ≠ q).
          have hq_ne0 : (q : B) ≠ 0 := by
            intro h0
            have hd := (CharP.cast_eq_zero_iff B p q).mp h0
            rcases hq_prime.eq_one_or_self_of_dvd p hd with h1 | he
            · exact (Fact.out : p.Prime).ne_one h1
            · exact hqp he.symm
          -- Pick a root ζ of Φ_q = 1 + X + ... + X^(q-1)!
          let cyc : Polynomial B := ∑ l ∈ Finset.range q, Polynomial.X ^ l
          have hcyc_deg : cyc.degree ≠ 0 := by
            have hdeg_eq : cyc.degree = ((q - 1 : ℕ) : WithBot ℕ) := by
              have hq2 := hq_prime.two_le
              change (∑ l ∈ Finset.range q, (Polynomial.X : Polynomial B) ^ l).degree = _
              conv_lhs => rw [show q = (q - 1) + 1 by omega]
              rw [Finset.sum_range_succ,
                Polynomial.degree_add_eq_right_of_degree_lt (by
                  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
                  rw [Polynomial.degree_X_pow]
                  exact (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun l hl => by
                    rw [Polynomial.degree_X_pow]
                    exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hl)),
                Polynomial.degree_X_pow]
            rw [hdeg_eq]
            have := hq_prime.two_le
            intro h0
            have : q - 1 = 0 := by exact_mod_cast h0
            omega
          obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root cyc hcyc_deg
          have hζ_pow : ζ ^ q = 1 := by
            have h1 : (ζ - 1) * cyc.eval ζ = ζ ^ q - 1 := by
              dsimp [cyc]
              change (ζ - 1) * Polynomial.evalRingHom ζ (∑ l ∈ Finset.range q, Polynomial.X ^ l) = _
              rw [map_sum]
              simp only [map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X]
              exact mul_geom_sum ζ q
            rw [show cyc.eval ζ = 0 from hζ, mul_zero] at h1
            exact sub_eq_zero.mp h1.symm
          have hζ_ne1 : ζ ≠ 1 := fun h1 => by
            subst h1
            have : cyc.eval 1 = (q : B) := by
              dsimp [cyc]
              change Polynomial.evalRingHom 1 (∑ l ∈ Finset.range q, Polynomial.X ^ l) = _
              rw [map_sum]
              simp
            rw [show cyc.eval 1 = 0 from hζ] at this
            exact hq_ne0 this.symm
          have hζ_ne0 : ζ ≠ 0 := fun h0 => by
            rw [h0, zero_pow hq_prime.ne_zero] at hζ_pow; exact zero_ne_one hζ_pow
          let u : Additive Bˣ := Additive.ofMul (Units.mk0 ζ hζ_ne0)
          obtain ⟨m', hm'⟩ := hq_dvd
          have hu_m : m • u = 0 := by
            apply Additive.toMul.injective; apply Units.ext
            simp [u, hm', pow_mul, hζ_pow]
          have hψ_def : ∀ y : AddSubgroup.zmultiples x, ∃ k : ℤ, k • x = y.val := fun ⟨_, k, hk⟩ => ⟨k, hk⟩
          let ψ0 : AddSubgroup.zmultiples x →+ Additive Bˣ :=
            { toFun := fun y => (hψ_def y).choose • u
              map_zero' := by
                have hk : (hψ_def 0).choose • x = 0 := (hψ_def 0).choose_spec
                obtain ⟨c, hc⟩ := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hk
                show (hψ_def 0).choose • u = 0
                rw [hc, mul_comm (addOrderOf x : ℤ) c, mul_zsmul, natCast_zsmul]
                exact (show c • (m • u) = 0 by rw [hu_m, zsmul_zero])
              map_add' := fun y1 y2 => by
                have hdiff : ((hψ_def (y1 + y2)).choose - ((hψ_def y1).choose + (hψ_def y2).choose)) • x = 0 := by
                  rw [sub_zsmul, add_zsmul, (hψ_def (y1 + y2)).choose_spec, (hψ_def y1).choose_spec,
                    (hψ_def y2).choose_spec, ← sub_eq_add_neg]
                  exact sub_self (y1 + y2).val
                obtain ⟨c, hc⟩ := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hdiff
                show (hψ_def (y1 + y2)).choose • u = (hψ_def y1).choose • u + (hψ_def y2).choose • u
                rw [← add_zsmul]
                refine @eq_of_sub_eq_zero (Additive Bˣ) _ _ _ ?_
                rw [show (hψ_def (y1 + y2)).choose • u - ((hψ_def y1).choose + (hψ_def y2).choose) • u =
                    ((hψ_def (y1 + y2)).choose - ((hψ_def y1).choose + (hψ_def y2).choose)) • u from
                    (sub_zsmul u _ _).symm,
                  hc, mul_comm (addOrderOf x : ℤ) c, mul_zsmul, natCast_zsmul]
                exact (show c • (m • u) = 0 by rw [hu_m, zsmul_zero]) }
          refine ⟨ψ0, ?_⟩
          have hdiff : ((hψ_def ⟨x, AddSubgroup.mem_zmultiples x⟩).choose - 1) • x = 0 := by
            rw [sub_zsmul, one_zsmul, (hψ_def _).choose_spec]
            exact sub_self x
          obtain ⟨c, hc⟩ := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hdiff
          have heq : ψ0 ⟨x, AddSubgroup.mem_zmultiples x⟩ = u := by
            refine eq_of_sub_eq_zero ?_
            change (hψ_def ⟨x, AddSubgroup.mem_zmultiples x⟩).choose • u - u = 0
            rw [show (hψ_def ⟨x, AddSubgroup.mem_zmultiples x⟩).choose • u - u =
                ((hψ_def ⟨x, AddSubgroup.mem_zmultiples x⟩).choose - 1) • u by
                  rw [sub_zsmul, one_zsmul, sub_eq_add_neg],
              hc, mul_comm (addOrderOf x : ℤ) c, mul_zsmul, natCast_zsmul]
            exact (show c • (m • u) = 0 by rw [hu_m, zsmul_zero])
          rw [heq]; intro h0
          apply hζ_ne1
          have := congrArg (fun v => (Additive.toMul v).val) h0
          simpa [u] using this
      obtain ⟨ψ0, hψ0⟩ := hsub_char
      -- Extend ψ0 : zmultiples x →+ Additive Bˣ to A →+ Additive Bˣ using Baer injectivity of divisible groups!
      have hcancel : ∀ {k : ℕ} (u : Additive Bˣ), k ≠ 0 → k • divAux u k = u := fun {k} u hk => by
        have hpos : 0 < k := Nat.pos_of_ne_zero hk
        let q : Polynomial B := Polynomial.X ^ k - Polynomial.C (Additive.toMul u).val
        have hdeg : q.degree ≠ 0 := by
          rw [Polynomial.degree_X_pow_sub_C hpos]; exact_mod_cast hpos.ne'
        have hαm : (IsAlgClosed.exists_root q hdeg).choose ^ k = (Additive.toMul u).val := by
          simpa [q, sub_eq_zero] using (IsAlgClosed.exists_root q hdeg).choose_spec
        apply Additive.toMul.injective; apply Units.ext
        change ((Additive.toMul (divAux u k)).val) ^ k = (Additive.toMul u).val
        simp only [divAux, hk, ↓reduceDIte, toMul_ofMul, Units.val_mk0]
        exact hαm
      letI : DivisibleBy (Additive Bˣ) ℤ :=
        { div := fun u n => if n = 0 then 0 else if 0 < n then divAux u n.natAbs else -(divAux u n.natAbs)
          div_zero := fun u => by simp
          div_cancel := fun {n} u hn => by
            by_cases hpos : 0 < n
            · simp only [hn, ↓reduceIte, hpos]
              have h1 : n = (n.natAbs : ℤ) := (Int.natAbs_of_nonneg hpos.le).symm
              change n • divAux u n.natAbs = u
              rw [h1, natCast_zsmul]
              exact hcancel u (Int.natAbs_ne_zero.mpr hn)
            · simp only [hn, ↓reduceIte, hpos]
              have hneg : n = -(n.natAbs : ℤ) := by omega
              change n • (-(divAux u n.natAbs)) = u
              rw [hneg, Int.natAbs_neg, Int.natAbs_natCast, neg_zsmul, zsmul_neg, neg_neg, natCast_zsmul]
              exact hcancel u (Int.natAbs_ne_zero.mpr hn) }
      have hbaer : Module.Baer ℤ (Additive Bˣ) := Module.Baer.of_divisible (Additive Bˣ)
      obtain ⟨ψ, hψ⟩ := hbaer.extension_property_addMonoidHom
        (AddSubgroup.zmultiples x).subtype Subtype.val_injective ψ0
      refine ⟨ψ, ?_⟩
      have h1 := DFunLike.congr_fun hψ ⟨x, AddSubgroup.mem_zmultiples x⟩
      change ψ x = ψ0 ⟨x, _⟩ at h1
      rw [h1]; exact hψ0
    obtain ⟨ψ, hψ⟩ := hex_char
    let tB : Fin r → Bˣ := fun k => Additive.toMul (ψ (QuotientAddGroup.mk (Pi.single k 1)))
    have hev_tB : ∀ y : TcV.X r, TcV.ev tB y = Additive.toMul (ψ (QuotientAddGroup.mk y)) := fun y => by
      have hy : y = ∑ k : Fin r, y k • Pi.single k (1 : ℤ) := by
        funext l; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hy]
      rw [show (QuotientAddGroup.mk (∑ k : Fin r, y k • Pi.single k (1 : ℤ)) : A) =
          ∑ k : Fin r, y k • (QuotientAddGroup.mk (Pi.single k (1 : ℤ)) : A) by
        change QuotientAddGroup.mk' Q _ = _
        rw [map_sum]; exact Finset.sum_congr rfl fun k _ => map_zsmul (QuotientAddGroup.mk' Q) _ _]
      rw [map_sum]
      change ∏ k : Fin r, Additive.toMul (ψ (QuotientAddGroup.mk (Pi.single k 1))) ^ y k =
        Additive.toMul (∑ k : Fin r, ψ (y k • (QuotientAddGroup.mk (Pi.single k (1 : ℤ)) : A)))
      rw [toMul_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [map_zsmul]
      rfl
    have htB_root : ∀ d ∈ D, TcV.ev tB d.1 = 1 := fun d hd => by
      rw [hev_tB]
      have h0 : (QuotientAddGroup.mk d.1 : A) = 0 :=
        (QuotientAddGroup.eq_zero_iff d.1).mpr (AddSubgroup.subset_closure ⟨d, hd, rfl⟩)
      rw [h0, map_zero]; rfl
    have hne_ij : TcV.ev tB (w i) ≠ TcV.ev tB (w j) := fun he => by
      apply hψ
      have h1 : TcV.ev tB (w i - w j) = 1 := by
        have hdiv : TcV.ev tB (w i - w j) = TcV.ev tB (w i) / TcV.ev tB (w j) := by
          unfold TcV.ev
          simp_rw [Pi.sub_apply, zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
        rw [hdiv, he, div_self']
      rw [hev_tB] at h1
      exact Additive.toMul.injective h1
    obtain ⟨gT, hgT, hT_eq⟩ := hmd.2.2.2.2.1 tB
    have hcent : ⟨gT, hgT⟩ ∈ Subgroup.center G := (center_iff_torus hmd ⟨gT, hgT⟩).mpr ⟨tB, hT_eq, htB_root⟩
    have hvan : ∀ y ∈ G, eval₂ (ZMod.castHom (dvd_refl p) B) (cdMat y.val y.inv)
        (X (true, i, j) : MvPolynomial (Bool × Fin n × Fin n) (ZMod p)) = 0 := fun y hy => by
      have hc := congrArg (fun u : G => u.val.val) (Subgroup.mem_center_iff.mp hcent ⟨y, hy⟩)
      have hent := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) hc
      change (y.val * gT.val) i j = (gT.val * y.val) i j at hent
      rw [hT_eq, TcV.T, Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
      have hy0 : y.val i j = 0 := by
        have h1 : ((TcV.ev tB (w j)).val - (TcV.ev tB (w i)).val) * y.val i j = 0 := by
          linear_combination hent
        exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr (fun e => hne_ij (Units.ext e.symm)))
      simpa [cdMat] using hy0
    have hg0 : g.val i j = 0 := by
      have := int_eqs_van p n hS hvan hg
      simpa [cdMat] using this
    rw [hg0, zero_mul, mul_zero]

end CentralTorusComm

end ICCDL
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from the verified Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.EqsGroup.
   The root and tangent-space arguments here use the common SatakeData interface. -/

noncomputable section
namespace ICCDL
open MvPolynomial
open scoped Matrix

section EqsSubgroup

/-- Two-variable integer equation transfer: if `f ∈ (ZMod p)[Z ⊕ Z]` vanishes on `G(B) × G(B)`,
then it vanishes on any pair `(x, y)` of invertible matrices over any char-`p` field `E`
satisfying the defining integer equations `S`. -/
lemma int_eqs_van2 (p n : ℕ) [Fact p.Prime]
    {S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ)}
    {B : Type*} [Field B] [CharP B p] [IsAlgClosed B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S, eval₂ (Int.castRingHom B) (cdMat g.val g.inv) q = 0)
    {E : Type*} [Field E] [CharP E p]
    {f : MvPolynomial ((Bool × Fin n × Fin n) ⊕ (Bool × Fin n × Fin n)) (ZMod p)}
    (hf : ∀ x ∈ G, ∀ y ∈ G,
      eval₂ (ZMod.castHom (dvd_refl p) B) (Sum.elim (cdMat x.val x.inv) (cdMat y.val y.inv)) f = 0)
    {x y : (Matrix (Fin n) (Fin n) E)ˣ}
    (hx : ∀ q ∈ S, eval₂ (Int.castRingHom E) (cdMat x.val x.inv) q = 0)
    (hy : ∀ q ∈ S, eval₂ (Int.castRingHom E) (cdMat y.val y.inv) q = 0) :
    eval₂ (ZMod.castHom (dvd_refl p) E) (Sum.elim (cdMat x.val x.inv) (cdMat y.val y.inv)) f = 0 := by
  letI : Algebra (ZMod p) B := ZMod.algebra B p
  letI : Algebra (ZMod p) E := ZMod.algebra E p
  let σ := (Bool × Fin n × Fin n) ⊕ (Bool × Fin n × Fin n)
  let S0 : Set (MvPolynomial σ (ZMod p)) :=
    (rename Sum.inl '' ((MvPolynomial.map (Int.castRingHom (ZMod p)) '' S) ∪ matrixUnitEqs (ZMod p) n)) ∪
    (rename Sum.inr '' ((MvPolynomial.map (Int.castRingHom (ZMod p)) '' S) ∪ matrixUnitEqs (ZMod p) n))
  let I0 : Ideal (MvPolynomial σ (ZMod p)) := Ideal.span S0
  let JB : Ideal (MvPolynomial σ B) := I0.map (MvPolynomial.map (algebraMap (ZMod p) B))
  have hvan : MvPolynomial.map (algebraMap (ZMod p) B) f ∈
      MvPolynomial.vanishingIdeal B (MvPolynomial.zeroLocus B JB) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro a ha
    have hunit : ∀ (emb : (Bool × Fin n × Fin n) → σ),
        (∀ q ∈ matrixUnitEqs (ZMod p) n, rename emb q ∈ S0) →
        ∃ g : (Matrix (Fin n) (Fin n) B)ˣ, cdMat g.val g.inv = a ∘ emb := fun emb hemb => by
      apply mem_zeroLocus_matrixUnitEqs
      rintro _ ⟨i, j, rfl | rfl⟩
      · have h0 := ha (MvPolynomial.map (algebraMap (ZMod p) B) (rename emb
          ((∑ k : Fin n, X (true, i, k) * X (false, k, j)) - (if i = j then 1 else 0))))
          (Ideal.mem_map_of_mem _ (Ideal.subset_span (hemb _ ⟨i, j, Or.inl rfl⟩)))
        by_cases hij : i = j <;>
          simpa [aeval_eq_eval, eval_map, eval₂_rename, map_sub, map_sum, map_mul, hij] using h0
      · have h0 := ha (MvPolynomial.map (algebraMap (ZMod p) B) (rename emb
          ((∑ k : Fin n, X (false, i, k) * X (true, k, j)) - (if i = j then 1 else 0))))
          (Ideal.mem_map_of_mem _ (Ideal.subset_span (hemb _ ⟨i, j, Or.inr rfl⟩)))
        by_cases hij : i = j <;>
          simpa [aeval_eq_eval, eval_map, eval₂_rename, map_sub, map_sum, map_mul, hij] using h0
    obtain ⟨gx, hgx⟩ := hunit Sum.inl fun q hq => Or.inl ⟨q, Or.inr hq, rfl⟩
    obtain ⟨gy, hgy⟩ := hunit Sum.inr fun q hq => Or.inr ⟨q, Or.inr hq, rfl⟩
    have hmemG : ∀ (g : (Matrix (Fin n) (Fin n) B)ˣ) (emb : (Bool × Fin n × Fin n) → σ),
        cdMat g.val g.inv = a ∘ emb →
        (∀ q ∈ S, rename emb (MvPolynomial.map (Int.castRingHom (ZMod p)) q) ∈ S0) →
        g ∈ G := fun g emb hge hemb => (hS g).mpr fun q hq => by
      have h0 := ha (MvPolynomial.map (algebraMap (ZMod p) B)
        (rename emb (MvPolynomial.map (Int.castRingHom (ZMod p)) q)))
        (Ideal.mem_map_of_mem _ (Ideal.subset_span (hemb q hq)))
      rw [aeval_eq_eval, eval_map, eval₂_rename, hge.symm, eval₂_map,
        RingHom.ext_int ((algebraMap (ZMod p) B).comp (Int.castRingHom (ZMod p))) (Int.castRingHom B)] at h0
      exact h0
    have hgxG : gx ∈ G := hmemG gx Sum.inl hgx fun q hq => Or.inl ⟨_, Or.inl ⟨q, hq, rfl⟩, rfl⟩
    have hgyG : gy ∈ G := hmemG gy Sum.inr hgy fun q hq => Or.inr ⟨_, Or.inl ⟨q, hq, rfl⟩, rfl⟩
    have ha_eq : a = Sum.elim (cdMat gx.val gx.inv) (cdMat gy.val gy.inv) := by
      funext w; cases w with
      | inl z => exact (congrFun hgx z).symm
      | inr z => exact (congrFun hgy z).symm
    rw [aeval_eq_eval, eval_map, ha_eq]
    exact hf gx hgxG gy hgyG
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hvan
  obtain ⟨m, hm⟩ := hvan
  have hfm : f ^ m ∈ I0 := retract_ideal_map (L := ZMod p) (B := B) (by rwa [map_pow])
  let φ := eval₂Hom (algebraMap (ZMod p) E) (Sum.elim (cdMat x.val x.inv) (cdMat y.val y.inv))
  have hev0 : ∀ q ∈ I0, φ q = 0 := fun q hq => by
    refine Submodule.span_induction ?_ φ.map_zero
      (fun a b _ _ ha hb => by rw [φ.map_add, ha, hb, add_zero])
      (fun c a _ ha => by change φ (c * a) = 0; rw [φ.map_mul, ha, mul_zero]) hq
    have hside : ∀ (g : (Matrix (Fin n) (Fin n) E)ˣ)
        (hg : ∀ s ∈ S, eval₂ (Int.castRingHom E) (cdMat g.val g.inv) s = 0)
        (emb : (Bool × Fin n × Fin n) → σ),
        (Sum.elim (cdMat x.val x.inv) (cdMat y.val y.inv)) ∘ emb = cdMat g.val g.inv →
        ∀ r ∈ (MvPolynomial.map (Int.castRingHom (ZMod p)) '' S) ∪ matrixUnitEqs (ZMod p) n,
        φ (rename emb r) = 0 := fun g hg emb hemb r hr => by
      change eval₂ (algebraMap (ZMod p) E) _ (rename emb r) = 0
      rw [eval₂_rename, hemb]
      rcases hr with ⟨s, hs, rfl⟩ | hu
      · rw [eval₂_map, RingHom.ext_int ((algebraMap (ZMod p) E).comp (Int.castRingHom (ZMod p)))
          (Int.castRingHom E)]
        exact hg s hs
      · rcases hu with ⟨i, j, rfl | rfl⟩
        · have h := congrArg (fun M : Matrix (Fin n) (Fin n) E => M i j) g.val_inv
          simp only [Matrix.mul_apply, Matrix.one_apply] at h
          by_cases hij : i = j <;>
            simpa [cdMat, map_sub, map_sum, map_mul, eval₂_X, hij] using sub_eq_zero.mpr h
        · have h := congrArg (fun M : Matrix (Fin n) (Fin n) E => M i j) g.inv_val
          simp only [Matrix.mul_apply, Matrix.one_apply] at h
          by_cases hij : i = j <;>
            simpa [cdMat, map_sub, map_sum, map_mul, eval₂_X, hij] using sub_eq_zero.mpr h
    rintro _ (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact hside x hx Sum.inl rfl r hr
    · exact hside y hy Sum.inr rfl r hr
  have hp0 : (φ f) ^ m = 0 := by rw [← map_pow]; exact hev0 (f ^ m) hfm
  rcases eq_or_ne m 0 with rfl | hm0
  · simp at hp0
  · exact (pow_eq_zero_iff hm0).mp hp0

/-- The matrices over any char-`p` field `E` satisfying the defining integer equations `S` of `G`
form a subgroup of `GL_n(E)`. -/
def eqsSubgroup (p n : ℕ) [Fact p.Prime]
    {S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ)}
    {B : Type*} [Field B] [CharP B p] [IsAlgClosed B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S, eval₂ (Int.castRingHom B) (cdMat g.val g.inv) q = 0)
    (E : Type*) [Field E] [CharP E p] : Subgroup (Matrix (Fin n) (Fin n) E)ˣ where
  carrier := {g | ∀ q ∈ S, eval₂ (Int.castRingHom E) (cdMat g.val g.inv) q = 0}
  one_mem' := fun q hq => by
    have h1B : eval₂ (Int.castRingHom B) (cdMat (1 : Matrix (Fin n) (Fin n) B) 1) q = 0 :=
      (hS 1).mp G.one_mem q hq
    have hc0 : eval₂ (Int.castRingHom (ZMod p))
        (cdMat (1 : Matrix (Fin n) (Fin n) (ZMod p)) 1) q = 0 := by
      have hB : eval₂ (Int.castRingHom B) (cdMat (1 : Matrix (Fin n) (Fin n) B) 1) q =
          ZMod.castHom (dvd_refl p) B
            (eval₂ (Int.castRingHom (ZMod p)) (cdMat (1 : Matrix (Fin n) (Fin n) (ZMod p)) 1) q) := by
        rw [hom_eval₂, RingHom.ext_int ((ZMod.castHom (dvd_refl p) B).comp (Int.castRingHom (ZMod p))) (Int.castRingHom B)]
        congr 1; funext ⟨bl, i, j⟩; cases bl <;> by_cases hij : i = j <;> simp [cdMat, Matrix.one_apply, hij]
      exact (ZMod.castHom (dvd_refl p) B).injective (by rw [map_zero, ← hB, h1B])
    have hE : eval₂ (Int.castRingHom E) (cdMat (1 : Matrix (Fin n) (Fin n) E) 1) q =
        ZMod.castHom (dvd_refl p) E
          (eval₂ (Int.castRingHom (ZMod p)) (cdMat (1 : Matrix (Fin n) (Fin n) (ZMod p)) 1) q) := by
      rw [hom_eval₂, RingHom.ext_int ((ZMod.castHom (dvd_refl p) E).comp (Int.castRingHom (ZMod p))) (Int.castRingHom E)]
      congr 1; funext ⟨bl, i, j⟩; cases bl <;> by_cases hij : i = j <;> simp [cdMat, Matrix.one_apply, hij]
    change eval₂ (Int.castRingHom E) (cdMat (1 : Matrix (Fin n) (Fin n) E) 1) q = 0
    rw [hE, hc0, map_zero]
  inv_mem' := fun {x} hx q hq => by
    let swap : (Bool × Fin n × Fin n) → MvPolynomial (Bool × Fin n × Fin n) (ZMod p) :=
      fun ⟨bl, i, j⟩ => X (!bl, i, j)
    let f : MvPolynomial (Bool × Fin n × Fin n) (ZMod p) :=
      bind₁ swap (MvPolynomial.map (Int.castRingHom (ZMod p)) q)
    have hvan : ∀ g ∈ G, eval₂ (ZMod.castHom (dvd_refl p) B) (cdMat g.val g.inv) f = 0 := fun g hg => by
      have hev : eval₂ (ZMod.castHom (dvd_refl p) B) (cdMat g.val g.inv) f =
          eval₂ (Int.castRingHom B) (cdMat g⁻¹.val g⁻¹.inv) q := by
        letI : Algebra (ZMod p) B := ZMod.algebra B p
        change aeval (cdMat g.val g.inv) (bind₁ swap (MvPolynomial.map (Int.castRingHom (ZMod p)) q)) = _
        rw [aeval_bind₁, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_map,
          RingHom.ext_int ((algebraMap (ZMod p) B).comp (Int.castRingHom (ZMod p))) (Int.castRingHom B)]
        congr 1; funext ⟨bl, i, j⟩; cases bl <;> simp [swap, cdMat]
      rw [hev]; exact (hS g⁻¹).mp (G.inv_mem hg) q hq
    have hevE : eval₂ (ZMod.castHom (dvd_refl p) E) (cdMat x.val x.inv) f =
        eval₂ (Int.castRingHom E) (cdMat x⁻¹.val x⁻¹.inv) q := by
      letI : Algebra (ZMod p) E := ZMod.algebra E p
      change aeval (cdMat x.val x.inv) (bind₁ swap (MvPolynomial.map (Int.castRingHom (ZMod p)) q)) = _
      rw [aeval_bind₁, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_map,
        RingHom.ext_int ((algebraMap (ZMod p) E).comp (Int.castRingHom (ZMod p))) (Int.castRingHom E)]
      congr 1; funext ⟨bl, i, j⟩; cases bl <;> simp [swap, cdMat]
    rw [← hevE]
    exact int_eqs_van p n hS hvan hx
  mul_mem' := fun {x y} hx hy q hq => by
    let σ := (Bool × Fin n × Fin n) ⊕ (Bool × Fin n × Fin n)
    let mulSub : (Bool × Fin n × Fin n) → MvPolynomial σ (ZMod p) := fun ⟨bl, i, j⟩ =>
      if bl then ∑ k : Fin n, X (Sum.inl (true, i, k)) * X (Sum.inr (true, k, j))
      else ∑ k : Fin n, X (Sum.inr (false, i, k)) * X (Sum.inl (false, k, j))
    let f : MvPolynomial σ (ZMod p) :=
      bind₁ mulSub (MvPolynomial.map (Int.castRingHom (ZMod p)) q)
    have hvan : ∀ g ∈ G, ∀ h ∈ G,
        eval₂ (ZMod.castHom (dvd_refl p) B) (Sum.elim (cdMat g.val g.inv) (cdMat h.val h.inv)) f = 0 :=
      fun g hg h hh => by
        have hev : eval₂ (ZMod.castHom (dvd_refl p) B) (Sum.elim (cdMat g.val g.inv) (cdMat h.val h.inv)) f =
            eval₂ (Int.castRingHom B) (cdMat (g * h).val (g * h).inv) q := by
          letI : Algebra (ZMod p) B := ZMod.algebra B p
          change aeval _ (bind₁ mulSub (MvPolynomial.map (Int.castRingHom (ZMod p)) q)) = _
          rw [aeval_bind₁, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_map,
            RingHom.ext_int ((algebraMap (ZMod p) B).comp (Int.castRingHom (ZMod p))) (Int.castRingHom B)]
          congr 1; funext ⟨bl, i, j⟩
          cases bl
          · have hi : (g * h).inv = h.inv * g.inv := congrArg Units.val (mul_inv_rev g h)
            simp [mulSub, cdMat, hi, Matrix.mul_apply, map_sum, map_mul]
          · simp [mulSub, cdMat, Matrix.mul_apply, map_sum, map_mul]
        rw [hev]; exact (hS (g * h)).mp (G.mul_mem hg hh) q hq
    have hevE : eval₂ (ZMod.castHom (dvd_refl p) E) (Sum.elim (cdMat x.val x.inv) (cdMat y.val y.inv)) f =
        eval₂ (Int.castRingHom E) (cdMat (x * y).val (x * y).inv) q := by
      letI : Algebra (ZMod p) E := ZMod.algebra E p
      change aeval _ (bind₁ mulSub (MvPolynomial.map (Int.castRingHom (ZMod p)) q)) = _
      rw [aeval_bind₁, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_map,
        RingHom.ext_int ((algebraMap (ZMod p) E).comp (Int.castRingHom (ZMod p))) (Int.castRingHom E)]
      congr 1; funext ⟨bl, i, j⟩
      cases bl
      · have hi : (x * y).inv = y.inv * x.inv := congrArg Units.val (mul_inv_rev x y)
        simp [mulSub, cdMat, hi, Matrix.mul_apply, map_sum, map_mul]
      · simp [mulSub, cdMat, Matrix.mul_apply, map_sum, map_mul]
    rw [← hevE]
    exact int_eqs_van2 p n hS hvan hx hy

end EqsSubgroup

section ValuationBridge

/-- Convert a rank-1 discrete valuation into a `WithZero (Multiplicative ℤ)`-valued valuation. -/
def ordValuation {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) [v.IsRankOneDiscrete] : Valuation K (WithZero (Multiplicative ℤ)) where
  toFun x := open Classical in
    if hx : x = 0 then 0 else WithZero.exp (-Liuxiv.DiscreteValuationOrder.ord v (Units.mk0 x hx))
  map_zero' := dif_pos rfl
  map_one' := by
    rw [dif_neg one_ne_zero]
    have : Units.mk0 (1 : K) one_ne_zero = 1 := Units.ext rfl
    rw [this, Liuxiv.DiscreteValuationOrder.ord_one, neg_zero, WithZero.exp_zero]
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hy : y = 0
      · simp [hy]
      · rw [dif_neg (mul_ne_zero hx hy), dif_neg hx, dif_neg hy, ← WithZero.exp_add]
        have hm : Units.mk0 (x * y) (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy := Units.ext rfl
        rw [hm, Liuxiv.DiscreteValuationOrder.ord_mul, neg_add]
  map_add_le_max' x y := by
    by_cases hxy : x + y = 0
    · simp [hxy]
    · rw [dif_neg hxy]
      by_cases hx : x = 0
      · rw [dif_pos hx]; simp only [hx, zero_add] at hxy ⊢
        rw [dif_neg hxy]; exact le_max_right _ _
      · by_cases hy : y = 0
        · rw [dif_pos hy]; simp only [hy, add_zero] at hxy ⊢
          rw [dif_neg hxy]; exact le_max_left _ _
        · rw [dif_neg hx, dif_neg hy]
          have h := v.map_add x y
          change v (Units.mk0 (x + y) hxy).val ≤ max (v (Units.mk0 x hx).val) (v (Units.mk0 y hy).val) at h
          rw [← Liuxiv.DiscreteValuationOrder.pow_ord v (Units.mk0 (x + y) hxy),
            ← Liuxiv.DiscreteValuationOrder.pow_ord v (Units.mk0 x hx),
            ← Liuxiv.DiscreteValuationOrder.pow_ord v (Units.mk0 y hy)] at h
          rcases le_max_iff.mp h with h1 | h2
          · refine le_max_of_le_left (WithZero.exp_le_exp.mpr (neg_le_neg ?_))
            exact (Liuxiv.DiscreteValuationOrder.pow_strictAnti v).le_iff_ge.mp h1
          · refine le_max_of_le_right (WithZero.exp_le_exp.mpr (neg_le_neg ?_))
            exact (Liuxiv.DiscreteValuationOrder.pow_strictAnti v).le_iff_ge.mp h2

lemma ordValuation_le_iff {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) [v.IsRankOneDiscrete] (x : K) (n : ℤ) :
    ordValuation v x ≤ WithZero.exp n ↔
      v x ≤ (Valuation.IsRankOneDiscrete.generator v : Γ) ^ (-n) := by
  by_cases hx : x = 0
  · simp [ordValuation, hx]
  · rw [show ordValuation v x = WithZero.exp (-Liuxiv.DiscreteValuationOrder.ord v (Units.mk0 x hx)) from
      dif_neg hx, WithZero.exp_le_exp]
    rw [show v x = v (Units.mk0 x hx).val from rfl,
      ← Liuxiv.DiscreteValuationOrder.pow_ord v (Units.mk0 x hx),
      (Liuxiv.DiscreteValuationOrder.pow_strictAnti v).le_iff_ge]
    exact neg_le (a := Liuxiv.DiscreteValuationOrder.ord v (Units.mk0 x hx)) (b := n)

/-- Strict ultrametric sum bound. -/
lemma val_sum_lt {R Γ ι : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ]
    (val : Valuation R Γ) (s : Finset ι) (f : ι → R) {mv : Γ} (hmv : 0 < mv)
    (hf : ∀ i ∈ s, val (f i) < mv) : val (∑ i ∈ s, f i) < mv := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hmv
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (val.map_add _ _).trans_lt (max_lt
      (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Archimedean bound on the completion of a valuation of an algebraic closure extending a
rank-1 discrete valuation. -/
lemma archimedean_completion_alg {F : Type*} [Field F]
    (v : ValuationSubring F) [v.valuation.IsRankOneDiscrete]
    (V : ValuationSubring (AlgebraicClosure F))
    (hcomap : V.comap (algebraMap F (AlgebraicClosure F)) = v)
    (πF : Fˣ) (hπF : Liuxiv.DiscreteValuationOrder.ord v.valuation πF = 1)
    (x : V.valuation.Completion) (hx : x ≠ 0) :
    let γ := Valued.v (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) πF.val)) :
      V.valuation.Completion)
    ∃ m : ℕ, γ ^ m < Valued.v x ∧ Valued.v x < γ ^ (-(m : ℤ)) := by
  intro γ
  let B := AlgebraicClosure F
  let E := V.valuation.Completion
  let inc : B →+* E :=
    UniformSpace.Completion.coeRingHom.comp (WithVal.equiv V.valuation).symm.toRingHom
  have hinc_v : ∀ b : B, Valued.v (inc b) = V.valuation b := fun b =>
    Valued.valuedCompletion_apply (WithVal.toVal V.valuation b)
  have hγ_eq : γ = V.valuation (algebraMap F B πF.val) := hinc_v _
  have hγ_pos : 0 < γ := by
    rw [hγ_eq, zero_lt_iff, ne_eq, Valuation.zero_iff]
    exact (map_ne_zero (algebraMap F B)).mpr πF.ne_zero
  have hπF_lt : v.valuation πF.val < 1 :=
    (Liuxiv.DiscreteValuationOrder.ord_pos_iff v.valuation πF).mp (by omega)
  have hγ_lt1 : γ < 1 := by
    rw [hγ_eq]
    have hB_le : V.valuation (algebraMap F B πF.val) ≤ 1 :=
      (V.valuation_le_one_iff _).mpr (by
        change πF.val ∈ V.comap (algebraMap F B); rw [hcomap]
        exact (v.valuation_le_one_iff _).mp hπF_lt.le)
    have hB_ne : V.valuation (algebraMap F B πF.val) ≠ 1 := fun he => by
      have hinv : v.valuation πF.val⁻¹ ≤ 1 := (v.valuation_le_one_iff _).mpr (by
        rw [← hcomap]; change algebraMap F B πF.val⁻¹ ∈ V
        rw [← V.valuation_le_one_iff, map_inv₀, map_inv₀, he, inv_one])
      rw [map_inv₀] at hinv
      exact hπF_lt.not_ge ((inv_le_one_iff₀.mp hinv).resolve_left (by simp [Valuation.zero_iff, πF.ne_zero]))
    exact lt_of_le_of_ne hB_le hB_ne
  have hpow_eq : ∀ y : Fˣ,
      V.valuation (algebraMap F B y.val) = γ ^ Liuxiv.DiscreteValuationOrder.ord v.valuation y := fun y => by
    let n : ℤ := Liuxiv.DiscreteValuationOrder.ord v.valuation y
    have hunit_ord : Liuxiv.DiscreteValuationOrder.ord v.valuation (y * πF⁻¹ ^ n) = 0 := by
      rw [Liuxiv.DiscreteValuationOrder.ord_mul, Liuxiv.DiscreteValuationOrder.ord_zpow,
        Liuxiv.DiscreteValuationOrder.ord_inv, hπF]
      dsimp [n]; ring
    have hle1 : v.valuation (y * πF⁻¹ ^ n).val ≤ 1 :=
      (Liuxiv.DiscreteValuationOrder.ord_nonneg_iff v.valuation _).mp (by omega)
    have hle2 : v.valuation ((y * πF⁻¹ ^ n)⁻¹).val ≤ 1 :=
      (Liuxiv.DiscreteValuationOrder.ord_nonneg_iff v.valuation _).mp (by
        rw [Liuxiv.DiscreteValuationOrder.ord_inv, hunit_ord]; norm_num)
    have hBle1 : V.valuation (algebraMap F B (y * πF⁻¹ ^ n).val) ≤ 1 :=
      (V.valuation_le_one_iff _).mpr (by
        change _ ∈ V.comap (algebraMap F B); rw [hcomap]
        exact (v.valuation_le_one_iff _).mp hle1)
    have hBle2 : V.valuation (algebraMap F B ((y * πF⁻¹ ^ n)⁻¹).val) ≤ 1 :=
      (V.valuation_le_one_iff _).mpr (by
        change _ ∈ V.comap (algebraMap F B); rw [hcomap]
        exact (v.valuation_le_one_iff _).mp hle2)
    have hBeq1 : V.valuation (algebraMap F B (y * πF⁻¹ ^ n).val) = 1 := by
      apply le_antisymm hBle1
      rw [Units.val_inv_eq_inv_val, map_inv₀, map_inv₀] at hBle2
      have hne : V.valuation (algebraMap F B (y * πF⁻¹ ^ n).val) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap F B)).mpr (y * πF⁻¹ ^ n).ne_zero)
      exact (inv_le_one₀ (zero_lt_iff.mpr hne)).mp hBle2
    have hsplit : algebraMap F B (y * πF⁻¹ ^ n).val =
        algebraMap F B y.val * (algebraMap F B πF.val)⁻¹ ^ n := by
      simp [Units.val_mul, map_mul, map_zpow₀, map_inv₀]
    rw [hsplit, map_mul, map_zpow₀, map_inv₀, ← hγ_eq] at hBeq1
    have := congrArg (· * γ ^ n) hBeq1
    have hgn : γ ^ n ≠ 0 := zpow_ne_zero n hγ_pos.ne'
    simpa [mul_assoc, inv_zpow, inv_mul_cancel₀ hgn] using this
  -- Approximate x by b ∈ B with same valuation.
  have hvx_ne : Valued.v x ≠ 0 := by simpa [Valuation.zero_iff] using hx
  have hnhd : {z : E | Valued.v (z - x) < Valued.v x} ∈ nhds x :=
    Valued.mem_nhds.mpr ⟨Units.mk0 (Valued.v.restrict x)
      (ne_of_gt ((Valued.v.restrict_pos_iff x).mpr (zero_lt_iff.mpr hvx_ne))),
      fun _ h => Valued.v.restrict_lt_iff.mp h⟩
  obtain ⟨y, hy⟩ := UniformSpace.Completion.denseRange_coe.exists_mem_open
    isOpen_interior ⟨x, mem_interior_iff_mem_nhds.mpr hnhd⟩
  have hsub : Valued.v ((y : E) - x) < Valued.v x := interior_subset hy
  let b : B := (WithVal.equiv V.valuation) y
  have hb_eq : V.valuation b = Valued.v x := by
    have h1 : (y : E) = inc b := rfl
    have heq : Valued.v (y : E) = Valued.v x := by
      rw [show (y : E) = ((y : E) - x) + x by ring]
      rw [val_add_eq_right Valued.v hsub]
    rwa [h1, hinc_v] at heq
  have hb_ne : b ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hb_eq; exact hvx_ne hb_eq.symm
  -- Minimal polynomial of b over F: ∑ a_j b^j = 0 implies two distinct terms have equal max valuation.
  let P : Polynomial F := minpoly F b
  have hP0 : P ≠ 0 := minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic b).isIntegral
  have hP_ev : ∑ j ∈ P.support, algebraMap F B (P.coeff j) * b ^ j = 0 := by
    have h0 := minpoly.aeval F b
    rw [Polynomial.aeval_eq_sum_range] at h0
    rw [← h0]
    calc ∑ j ∈ P.support, algebraMap F B (P.coeff j) * b ^ j
        = ∑ j ∈ P.support, P.coeff j • b ^ j :=
          Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).symm
      _ = ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • b ^ j :=
          Finset.sum_subset (fun j hj => Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp j hj)))
            fun j _ hj => by rw [Polynomial.notMem_support_iff.mp hj, zero_smul]
  have hex_pair : ∃ j k : ℕ, j ∈ P.support ∧ k ∈ P.support ∧ j < k ∧
      V.valuation (algebraMap F B (P.coeff j) * b ^ j) =
      V.valuation (algebraMap F B (P.coeff k) * b ^ k) := by
    have hne : P.support.Nonempty := Polynomial.support_nonempty.mpr hP0
    let Mval := P.support.image fun j => V.valuation (algebraMap F B (P.coeff j) * b ^ j)
    let mv := Mval.max' (hne.image _)
    obtain ⟨j0, hj0, hmv⟩ := Finset.mem_image.mp (Finset.max'_mem Mval (hne.image _))
    have hmv_pos : 0 < mv := by
      change 0 < Mval.max' (hne.image _)
      rw [← hmv, zero_lt_iff, ne_eq, Valuation.zero_iff]
      exact mul_ne_zero ((map_ne_zero _).mpr (Polynomial.mem_support_iff.mp hj0)) (pow_ne_zero _ hb_ne)
    by_contra! huniq
    have hrest : V.valuation (∑ j ∈ P.support.erase j0, algebraMap F B (P.coeff j) * b ^ j) < mv :=
      val_sum_lt V.valuation (P.support.erase j0) _ hmv_pos fun j hj => by
        have hj' := (Finset.mem_erase.mp hj).2
        exact lt_of_le_of_ne (Finset.le_max' Mval _ (Finset.mem_image.mpr ⟨j, hj', rfl⟩))
          fun he => by
            rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hlt | hgt
            · exact huniq j j0 hj' hj0 hlt (he.trans hmv.symm)
            · exact huniq j0 j hj0 hj' hgt (hmv.trans he.symm)
    have hsum_eq : algebraMap F B (P.coeff j0) * b ^ j0 +
        ∑ j ∈ P.support.erase j0, algebraMap F B (P.coeff j) * b ^ j = 0 :=
      (Finset.add_sum_erase P.support (fun j => algebraMap F B (P.coeff j) * b ^ j) hj0).trans hP_ev
    have hbad : V.valuation (algebraMap F B (P.coeff j0) * b ^ j0) =
        V.valuation (∑ j ∈ P.support.erase j0, algebraMap F B (P.coeff j) * b ^ j) := by
      rw [eq_neg_of_add_eq_zero_left hsum_eq, V.valuation.map_neg]
    rw [hmv] at hbad
    exact hrest.ne hbad.symm
  obtain ⟨j, k, hj, hk, hjk, heq⟩ := hex_pair
  simp only [map_mul, map_pow] at heq
  have hbk_pos : 0 < k - j := by omega
  have hck : P.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
  have hcj : P.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  have hbpow : V.valuation b ^ (k - j) =
      V.valuation (algebraMap F B (P.coeff j * (P.coeff k)⁻¹)) := by
    have hvck : V.valuation (algebraMap F B (P.coeff k)) ≠ 0 := by
      simpa [Valuation.zero_iff] using (map_ne_zero (algebraMap F B)).mpr hck
    have hvb : V.valuation b ≠ 0 := by simpa [Valuation.zero_iff] using hb_ne
    rw [map_mul, map_inv₀, map_mul, map_inv₀, eq_comm]
    have hkj_eq : V.valuation b ^ k = V.valuation b ^ j * V.valuation b ^ (k - j) := by
      rw [← pow_add, show j + (k - j) = k by omega]
    rw [hkj_eq] at heq
    have heq' : V.valuation (algebraMap F B (P.coeff j)) * V.valuation b ^ j =
        (V.valuation (algebraMap F B (P.coeff k)) * V.valuation b ^ (k - j)) * V.valuation b ^ j := by
      rw [heq]; ac_rfl
    have h1 : V.valuation (algebraMap F B (P.coeff j)) =
        V.valuation (algebraMap F B (P.coeff k)) * V.valuation b ^ (k - j) :=
      mul_right_cancel₀ (pow_ne_zero j hvb) heq'
    rw [h1, mul_comm _ (V.valuation b ^ (k - j)), mul_assoc, mul_inv_cancel₀ hvck, mul_one]
  let qF : Fˣ := Units.mk0 (P.coeff j * (P.coeff k)⁻¹) (mul_ne_zero hcj (inv_ne_zero hck))
  let t : ℤ := Liuxiv.DiscreteValuationOrder.ord v.valuation qF
  have hbpow_g : V.valuation b ^ (k - j) = γ ^ t := hbpow.trans (hpow_eq qF)
  let m : ℕ := t.natAbs + 1
  refine ⟨m, ?_, ?_⟩
  · rw [← hb_eq]
    by_contra hge; push Not at hge
    have hp : V.valuation b ^ (k - j) ≤ (γ ^ m) ^ (k - j) := pow_le_pow_left' hge _
    rw [hbpow_g, ← pow_mul, ← zpow_natCast] at hp
    have hle_t := (zpow_right_strictAnti₀ hγ_pos hγ_lt1).le_iff_ge.mp hp
    have hkj1 : (1 : ℤ) ≤ ((k - j : ℕ) : ℤ) := by exact_mod_cast hbk_pos
    have ht_le : t ≤ (t.natAbs : ℤ) := by
      have := le_abs_self t; rwa [Int.abs_eq_natAbs] at this
    have hle_z : ((m * (k - j) : ℕ) : ℤ) ≤ t := by exact_mod_cast hle_t
    dsimp [m] at hle_z; push_cast at hle_z
    rw [Int.abs_eq_natAbs] at hle_z
    have hprod_ge : ((t.natAbs : ℤ) + 1) ≤ ((t.natAbs : ℤ) + 1) * ((k - j : ℕ) : ℤ) :=
      le_mul_of_one_le_right (by positivity) hkj1
    linarith
  · rw [← hb_eq]
    by_contra hle; push Not at hle
    have hp : (γ ^ (-(m : ℤ))) ^ (k - j) ≤ V.valuation b ^ (k - j) := pow_le_pow_left' hle _
    rw [hbpow_g, ← zpow_natCast, ← zpow_mul] at hp
    have hle_t := (zpow_right_strictAnti₀ hγ_pos hγ_lt1).le_iff_ge.mp hp
    have hkj1 : (1 : ℤ) ≤ ((k - j : ℕ) : ℤ) := by exact_mod_cast hbk_pos
    have ht_ge : -(t.natAbs : ℤ) ≤ t := by
      have := neg_abs_le t; rwa [Int.abs_eq_natAbs] at this
    have hle_z : t ≤ -(m : ℤ) * ((k - j : ℕ) : ℤ) := hle_t
    dsimp [m] at hle_z; push_cast at hle_z
    rw [Int.abs_eq_natAbs] at hle_z
    have hprod_ge : ((t.natAbs : ℤ) + 1) ≤ ((t.natAbs : ℤ) + 1) * ((k - j : ℕ) : ℤ) :=
      le_mul_of_one_le_right (by positivity) hkj1
    linarith

end ValuationBridge

end ICCDL
end
end
