import Mathlib
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.AdDet
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.Center
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterPart4

/-!
1. `k = 1` vanishing lemma: any polynomial `P ∈ Ev[Fin r' ⊕ Fin s]` vanishing on `(u, vStar u)`
   for all sufficiently small `u : Fin r' → K` lies in `Ideal.span fE + (Ideal.span X)^2`.
2. `ad_det_eq_one_local`: for any `B`-basis `v` of `lieG G` and dual functionals `ℓ`,
   the polynomial `det(ℓ_i(g.val * v_j * g.inv)) - 1 ∈ B[Z]` vanishes on `G`, hence lies in
   the radical of `Ideal.span (S ∪ matrixUnitEqs)`, hence vanishes on every `g ∈ H v`.
-/

namespace V4LRU.LocalVanish
noncomputable section

open MvPolynomial
open scoped BigOperators Classical

/-- Any polynomial `P ∈ Ev[Fin r' ⊕ Fin s]` vanishing on `(ι ∘ u, ι ∘ vStar u)` for all
sufficiently small `u : Fin r' → K` lies in `Ideal.span (Set.range fE) + (Ideal.span X)^2`. -/
lemma vanishing_nhd_mem_span_f_add_sq
    {K Ev Γv : Type} [Field K] [Field Ev]
    [Valued K (WithZero (Multiplicative ℤ))]
    [LinearOrderedCommGroupWithZero Γv] [Valued Ev Γv]
    (ι : K →+* Ev) {γ : Γv} (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1)
    (hι_bd : ∀ x : K, ∀ n : ℤ, Valued.v x ≤ WithZero.exp n → Valued.v (ι x) ≤ γ ^ (-n))
    (harch : ∀ y : Ev, y ≠ 0 → ∃ m : ℕ, γ ^ m < Valued.v y ∧ Valued.v y < γ ^ (-(m : ℤ)))
    (π : Kˣ) (hπ_v : Valued.v π.val = WithZero.exp (-1 : ℤ))
    (hπ_ι : Valued.v (ι π.val) = γ)
    {r' s : ℕ}
    (fK : Fin s → MvPolynomial (Fin r' ⊕ Fin s) K)
    (fE : Fin s → MvPolynomial (Fin r' ⊕ Fin s) Ev)
    (hfK_map : ∀ k, MvPolynomial.map ι (fK k) = fE k)
    (hfK0 : ∀ k, eval 0 (fK k) = 0)
    (J0K : Matrix (Fin s) (Fin s) K)
    (hJ0K_def : ∀ b a, J0K b a = eval 0 (pderiv (Sum.inr a) (fK b)))
    (hJ0K : IsUnit J0K.det)
    (vStar : (Fin r' → K) → Fin s → K)
    (M0 C1 : ℕ)
    (hvStar_approx : ∀ u : Fin r' → K, ∀ M : ℕ, max M0 C1 ≤ M →
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
      let v1 := fun a : Fin s => eval u (-∑ b : Fin s, C (J0K⁻¹ a b) * bind₁ (Sum.elim X 0) (fK b))
      ∀ a, Valued.v (vStar u a - v1 a) ≤ WithZero.exp (-((M : ℤ) * 2 - C1)))
    (P : MvPolynomial (Fin r' ⊕ Fin s) Ev)
    (hP_zero : ∀ u : Fin r' → K, ∀ M : ℕ, max M0 C1 ≤ M →
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
      eval (Sum.elim (fun t => ι (u t)) (fun a => ι (vStar u a))) P = 0) :
    P ∈ Ideal.span (Set.range fE) +
      (Ideal.span (Set.range (X : Fin r' ⊕ Fin s → MvPolynomial (Fin r' ⊕ Fin s) Ev))) ^ 2 := by
  let Ilin : Ideal (MvPolynomial (Fin r' ⊕ Fin s) Ev) := Ideal.span (Set.range X)
  let I2 : Ideal (MvPolynomial (Fin r' ⊕ Fin s) Ev) := Ilin ^ 2
  let Ilin_r : Ideal (MvPolynomial (Fin r') Ev) := Ideal.span (Set.range X)
  let I2_r : Ideal (MvPolynomial (Fin r') Ev) := Ilin_r ^ 2
  let Itot : Ideal (MvPolynomial (Fin r' ⊕ Fin s) Ev) := Ideal.span (Set.range fE) + I2
  have hmem_I2_of_deg : ∀ {σ : Type} (q : MvPolynomial σ Ev),
      (∀ α ∈ q.support, 2 ≤ α.sum (fun _ e => e)) →
      q ∈ (Ideal.span (Set.range (X : σ → MvPolynomial σ Ev))) ^ 2 := fun {σ} q hq => by
    rw [q.as_sum]
    refine Ideal.sum_mem _ fun α hα => ?_
    have h2 : 2 ≤ α.sum (fun _ e => e) := hq α hα
    rw [monomial_eq]
    refine Ideal.mul_mem_left _ (C (q.coeff α)) ?_
    have hex : ∃ (i j : σ) (r : σ →₀ ℕ), α = Finsupp.single i 1 + Finsupp.single j 1 + r := by
      have hne : α.support.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        have : α.sum (fun _ e => e) = 0 := by simp [Finsupp.sum, he]
        omega
      obtain ⟨i, hi⟩ := hne
      have hi1 : 1 ≤ α i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      let α' := α - Finsupp.single i 1
      have hsum' : α'.sum (fun _ e => e) = α.sum (fun _ e => e) - 1 := by
        have hadd : α' + Finsupp.single i 1 = α := by
          ext k; by_cases hk : k = i
          · subst hk; simp [α']; omega
          · simp [α', hk]
        have := Finsupp.sum_add_index' (f := α') (g := Finsupp.single i 1)
          (h := fun _ e => e) (fun _ => rfl) (fun _ _ _ => rfl)
        rw [hadd, Finsupp.sum_single_index rfl] at this; omega
      have hne' : α'.support.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        have : α'.sum (fun _ e => e) = 0 := by simp [Finsupp.sum, he]
        omega
      obtain ⟨j, hj⟩ := hne'
      have hj1 : 1 ≤ α' j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      refine ⟨i, j, α' - Finsupp.single j 1, ?_⟩
      ext k
      by_cases h1 : k = i
      · subst h1; by_cases h2 : k = j
        · subst h2; simp only [α', Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.coe_add, Pi.add_apply] at hj1 ⊢; omega
        · simp only [α', Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne h2, Finsupp.coe_add, Pi.add_apply]; omega
      · by_cases h2 : k = j
        · subst h2; simp only [α', Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne h1, Finsupp.coe_add, Pi.add_apply] at hj1 ⊢; omega
        · simp only [α', Finsupp.tsub_apply, Finsupp.single_eq_of_ne h1,
            Finsupp.single_eq_of_ne h2, Finsupp.coe_add, Pi.add_apply]; omega
    obtain ⟨i, j, r, rfl⟩ := hex
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (pow_zero (X i)),
        Finsupp.prod_single_index (pow_zero (X j)),
        pow_one, pow_one, sq]
    exact Ideal.mul_mem_right _ _
      (Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (Ideal.subset_span ⟨j, rfl⟩))
  -- Linear Taylor congruence mod I2
  have htaylor : ∀ (q : MvPolynomial (Fin r' ⊕ Fin s) Ev),
      q - (C (eval 0 q) + ∑ j : Fin r' ⊕ Fin s, C (eval 0 (pderiv j q)) * X j) ∈ I2 := fun q => by
    refine hmem_I2_of_deg _ fun α hα => ?_
    by_contra hlt; push Not at hlt
    have hcoeff : (q - (C (eval 0 q) + ∑ j : Fin r' ⊕ Fin s, C (eval 0 (pderiv j q)) * X j)).coeff α = 0 := by
      have h0 : α = 0 ∨ ∃ j : Fin r' ⊕ Fin s, α = Finsupp.single j 1 := by
        by_cases hz : α = 0
        · exact Or.inl hz
        · right
          obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hz
          simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
          have hle : α j ≤ α.sum (fun _ e => e) :=
            Finset.single_le_sum (f := fun k => α k) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj)
          refine ⟨j, ?_⟩
          ext k
          by_cases hkj : k = j
          · subst hkj; simp; omega
          · simp only [Finsupp.single_eq_of_ne hkj]
            by_contra hne
            have h1 := Finset.single_le_sum (f := fun l => α l) (fun _ _ => Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hne)
            have hpair : α j + α k ≤ α.sum (fun _ e => e) := by
              have hsub : ({j, k} : Finset (Fin r' ⊕ Fin s)) ⊆ α.support := by
                intro l hl; rcases Finset.mem_insert.mp hl with rfl | hl
                · exact Finsupp.mem_support_iff.mpr hj
                · rw [Finset.mem_singleton.mp hl]; exact Finsupp.mem_support_iff.mpr hne
              have := Finset.sum_le_sum_of_subset (f := fun l => α l) hsub
              rw [Finset.sum_pair (Ne.symm hkj)] at this; exact this
            omega
      rcases h0 with rfl | ⟨j, rfl⟩
      · simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_add, MvPolynomial.coeff_C,
          if_pos rfl, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X',
          if_neg (Finsupp.single_ne_zero.mpr one_ne_zero), mul_zero, Finset.sum_const_zero, add_zero]
        have hq0 : q.coeff 0 = eval 0 q := by rw [eval_zero]; rfl
        rw [ite_true, hq0, sub_self]
      · simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_add, MvPolynomial.coeff_C,
          if_neg (Finsupp.single_ne_zero.mpr one_ne_zero).symm, zero_add,
          MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
        rw [Finset.sum_eq_single j]
        · rw [if_pos rfl, mul_one]
          have : eval 0 (pderiv j q) = q.coeff (Finsupp.single j 1) := by
            rw [eval_zero, constantCoeff_eq, coeff_pderiv]; simp
          rw [this, sub_self]
        · intro k _ hkj
          rw [if_neg (fun h => hkj ((Finsupp.single_left_inj one_ne_zero).mp h)), mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
    exact (mem_support_iff.mp hα) hcoeff
  -- Define v1K, v1E and show X (inr a) - rename inl (v1E a) ∈ Itot
  let v1K : Fin s → MvPolynomial (Fin r') K := fun a =>
    -∑ b : Fin s, C (J0K⁻¹ a b) * bind₁ (Sum.elim X 0) (fK b)
  let v1E : Fin s → MvPolynomial (Fin r') Ev := fun a => MvPolynomial.map ι (v1K a)
  let J0E : Matrix (Fin s) (Fin s) Ev := J0K.map ι
  have hfE0 : ∀ b, eval 0 (fE b) = 0 := fun b => by
    rw [← hfK_map b, eval_map, ← map_zero ι, ← hfK0 b, eval_eq', eval₂_eq', map_sum]
    refine Finset.sum_congr rfl fun α _ => by simp [map_mul, map_prod, map_pow]
  have hJ0E_def : ∀ b a, J0E b a = eval 0 (pderiv (Sum.inr a) (fE b)) := fun b a => by
    rw [← hfK_map b, pderiv_map, eval_map]
    change ι (J0K b a) = _
    rw [hJ0K_def b a, eval_eq', eval₂_eq', map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp [map_mul, map_prod, map_pow]
  have hJ0E_inv : J0K⁻¹.map ι * J0E = 1 := by
    have := congrArg (RingHom.mapMatrix ι) (Matrix.nonsing_inv_mul J0K hJ0K)
    simpa [J0E, Matrix.map_mul, map_one] using this
  have hlin_f : ∀ b : Fin s,
      fE b - (∑ i : Fin r', C (eval 0 (pderiv (Sum.inl i) (fE b))) * X (Sum.inl i) +
              ∑ a : Fin s, C (J0E b a) * X (Sum.inr a)) ∈ I2 := fun b => by
    have h := htaylor (fE b)
    rw [hfE0 b, map_zero, zero_add, Fintype.sum_sum_type] at h
    convert h using 3
    exact Finset.sum_congr rfl fun a _ => by rw [hJ0E_def b a]
  have hlin_v1 : ∀ a : Fin s,
      rename Sum.inl (v1E a) - (-∑ b : Fin s, C (ι (J0K⁻¹ a b)) *
        ∑ i : Fin r', C (eval 0 (pderiv (Sum.inl i) (fE b))) * X (Sum.inl i)) ∈ I2 := fun a => by
    have hsub : ∀ b : Fin s,
        rename Sum.inl (bind₁ (Sum.elim X 0) (fE b)) -
        ∑ i : Fin r', C (eval 0 (pderiv (Sum.inl i) (fE b))) * X (Sum.inl i) ∈ I2 := fun b => by
      let φ0 : MvPolynomial (Fin r' ⊕ Fin s) Ev →+* MvPolynomial (Fin r' ⊕ Fin s) Ev :=
        ((rename Sum.inl).comp (bind₁ (Sum.elim X 0))).toRingHom
      have h1 := hlin_f b
      have hmap_I2 : ∀ q ∈ I2, φ0 q ∈ I2 := fun q hq => by
        have hI : Ilin.map φ0 ≤ Ilin := Ideal.map_le_iff_le_comap.mpr
          (Ideal.span_le.mpr fun _ ⟨j, hj⟩ => by
            subst hj; cases j with
            | inl i => exact Ideal.subset_span ⟨Sum.inl i, by simp [φ0]⟩
            | inr a => exact show φ0 (X (Sum.inr a)) ∈ Ilin by simp [φ0])
        have : I2.map φ0 ≤ I2 := by
          dsimp [I2]; rw [Ideal.map_pow]; exact Ideal.pow_right_mono hI 2
        exact this (Ideal.mem_map_of_mem φ0 hq)
      have h2 := hmap_I2 _ h1
      have heq_φ : φ0 (∑ i : Fin r', C (eval 0 (pderiv (Sum.inl i) (fE b))) * X (Sum.inl i) +
            ∑ a : Fin s, C (J0E b a) * X (Sum.inr a)) =
          ∑ i : Fin r', C (eval 0 (pderiv (Sum.inl i) (fE b))) * X (Sum.inl i) := by
        simp [φ0, map_add, map_sum, map_mul, rename_C, rename_X]
      rw [map_sub, heq_φ] at h2; exact h2
    have hv1_eq : (rename (Sum.inl : Fin r' → Fin r' ⊕ Fin s)) (v1E a) =
        -∑ b : Fin s, C (ι (J0K⁻¹ a b)) *
          (rename (Sum.inl : Fin r' → Fin r' ⊕ Fin s)) (bind₁ (Sum.elim X 0) (fE b)) := by
      dsimp [v1E, v1K]
      rw [map_neg, map_neg, map_sum, map_sum]
      congr 1; refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, map_mul, map_C, rename_C]
      congr 1; congr 1
      have hcomm : ∀ q : MvPolynomial (Fin r' ⊕ Fin s) K,
          MvPolynomial.map ι (bind₁ (Sum.elim X 0) q) =
          bind₁ (Sum.elim X 0) (MvPolynomial.map ι q) := fun q => by
        induction q using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p j hp => cases j <;> simp [map_mul, hp]
      have hren : ∀ q : MvPolynomial (Fin r') K,
          (rename (Sum.inl : Fin r' → Fin r' ⊕ Fin s)) (MvPolynomial.map ι q) =
          MvPolynomial.map ι ((rename (Sum.inl : Fin r' → Fin r' ⊕ Fin s)) q) := fun q => by
        induction q using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p j hp => simp [map_mul, hp]
      rw [← hfK_map b, ← hcomm (fK b)]
    rw [hv1_eq]
    have : (-∑ b : Fin s, C (ι (J0K⁻¹ a b)) *
            (rename (Sum.inl : Fin r' → Fin r' ⊕ Fin s)) (bind₁ (Sum.elim X 0) (fE b))) -
        (-∑ b : Fin s, C (ι (J0K⁻¹ a b)) *
            ∑ i : Fin r', C (eval 0 (pderiv (Sum.inl i) (fE b))) * X (Sum.inl i)) =
        -∑ b : Fin s, C (ι (J0K⁻¹ a b)) *
            ((rename (Sum.inl : Fin r' → Fin r' ⊕ Fin s)) (bind₁ (Sum.elim X 0) (fE b)) -
              ∑ i : Fin r', C (eval 0 (pderiv (Sum.inl i) (fE b))) * X (Sum.inl i)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, sub_neg_eq_add, neg_sub]
      abel
    rw [this]
    exact I2.neg_mem (I2.sum_mem fun b _ => I2.mul_mem_left _ (hsub b))
  have hY_sub_v1 : ∀ a : Fin s, X (Sum.inr a) - rename Sum.inl (v1E a) ∈ Itot := fun a => by
    have hsum : ∑ b : Fin s, C (ι (J0K⁻¹ a b)) *
        (fE b - (∑ i : Fin r', C (eval 0 (pderiv (Sum.inl i) (fE b))) * X (Sum.inl i) +
          ∑ a' : Fin s, C (J0E b a') * X (Sum.inr a'))) ∈ I2 :=
      I2.sum_mem fun b _ => I2.mul_mem_left _ (hlin_f b)
    have hsum_f : ∑ b : Fin s, C (ι (J0K⁻¹ a b)) * fE b ∈ Ideal.span (Set.range fE) :=
      Ideal.sum_mem _ fun b _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨b, rfl⟩)
    have hY_id : ∑ b : Fin s, (C (ι (J0K⁻¹ a b)) : MvPolynomial (Fin r' ⊕ Fin s) Ev) *
          ∑ a' : Fin s, C (J0E b a') * X (Sum.inr a') =
        (X (Sum.inr a) : MvPolynomial (Fin r' ⊕ Fin s) Ev) := by
      simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
      rw [Finset.sum_comm]
      calc ∑ a' : Fin s, ∑ b : Fin s, C (ι (J0K⁻¹ a b) * J0E b a') * X (Sum.inr a')
          = ∑ a' : Fin s, C ((J0K⁻¹.map ι * J0E) a a') * X (Sum.inr a') :=
            Finset.sum_congr rfl fun a' _ => by simp [Matrix.mul_apply, map_sum, Finset.sum_mul]
        _ = X (Sum.inr a) := by
            rw [hJ0E_inv]
            rw [Finset.sum_eq_single a]
            · simp
            · intro a' _ hne; simp [Matrix.one_apply_ne hne.symm]
            · intro h; exact absurd (Finset.mem_univ a) h
    have hcomb : X (Sum.inr a) - rename Sum.inl (v1E a) =
        (∑ b : Fin s, C (ι (J0K⁻¹ a b)) * fE b) -
        (∑ b : Fin s, C (ι (J0K⁻¹ a b)) *
          (fE b - (∑ i : Fin r', C (eval 0 (pderiv (Sum.inl i) (fE b))) * X (Sum.inl i) +
            ∑ a' : Fin s, C (J0E b a') * X (Sum.inr a')))) -
        (rename Sum.inl (v1E a) - (-∑ b : Fin s, C (ι (J0K⁻¹ a b)) *
          ∑ i : Fin r', C (eval 0 (pderiv (Sum.inl i) (fE b))) * X (Sum.inl i))) := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hY_id]; ring
    rw [hcomb]
    exact Itot.sub_mem (Itot.sub_mem (Ideal.mem_sup_left hsum_f) (Ideal.mem_sup_right hsum))
      (Ideal.mem_sup_right (hlin_v1 a))
  -- Reduce P to Q := bind₁ (Sum.elim X v1E) P ∈ Ev[Fin r']
  let Q : MvPolynomial (Fin r') Ev := bind₁ (Sum.elim X v1E) P
  have hP_sub_Q : P - rename Sum.inl Q ∈ Itot := by
    let ψ : MvPolynomial (Fin r' ⊕ Fin s) Ev →+* MvPolynomial (Fin r' ⊕ Fin s) Ev :=
      ((rename Sum.inl).comp (bind₁ (Sum.elim X v1E))).toRingHom
    have hdiff : ∀ q : MvPolynomial (Fin r' ⊕ Fin s) Ev, q - ψ q ∈ Itot := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp [ψ]
      | add p q hp hq =>
        rw [map_add, show p + q - (ψ p + ψ q) = (p - ψ p) + (q - ψ q) by ring]
        exact Itot.add_mem hp hq
      | mul_X p j hp =>
        rw [map_mul, show p * X j - ψ p * ψ (X j) = (p - ψ p) * X j + ψ p * (X j - ψ (X j)) by ring]
        refine Itot.add_mem (Itot.mul_mem_right _ hp) (Itot.mul_mem_left _ ?_)
        cases j with
        | inl i => simp [ψ]
        | inr a => simpa [ψ] using hY_sub_v1 a
    exact hdiff P
  -- Helper: valuation bound for Q.coeff α at 0 and single i 1
  have hval_sum_le : ∀ {α : Type} (T : Finset α) (fn : α → Ev) (B : Γv),
      (∀ x ∈ T, Valued.v (fn x) ≤ B) → Valued.v (∑ x ∈ T, fn x) ≤ B := fun T fn B hfn => by
    induction T using Finset.induction_on with
    | empty => simp
    | insert x T hx ih =>
      rw [Finset.sum_insert hx]
      exact (Valued.v.map_add _ _).trans (max_le (hfn x (Finset.mem_insert_self x T))
        (ih fun y hy => hfn y (Finset.mem_insert_of_mem hy)))
  have hex_coeff_bd : ∀ {σ : Type} (q : MvPolynomial σ Ev),
      ∃ Cq : ℕ, ∀ α ∈ q.support, Valued.v (q.coeff α) ≤ γ ^ (-(Cq : ℤ)) := fun {σ} q => by
    have h1 : ∀ α : q.support, ∃ m : ℕ, Valued.v (q.coeff α.val) ≤ γ ^ (-(m : ℤ)) := fun α => by
      by_cases hz : q.coeff α.val = 0
      · exact ⟨0, by simp [hz]⟩
      · obtain ⟨m, _, hm⟩ := harch _ hz; exact ⟨m, hm.le⟩
    choose fn hfn using h1
    refine ⟨Finset.univ.sup fn, fun α hα => (hfn ⟨α, hα⟩).trans ?_⟩
    exact zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by
      have := Finset.le_sup (f := fn) (Finset.mem_univ (⟨α, hα⟩ : q.support)); omega)
  have hCv1 : ∃ Cv : ℕ, ∀ a : Fin s, ∀ u : Fin r' → K, ∀ M : ℕ,
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
      Valued.v (eval u (v1K a)) ≤ WithZero.exp (-((M : ℤ) - Cv)) := by
    have h0 : ∀ a : Fin s, eval 0 (v1K a) = 0 := fun a => by
      dsimp [v1K]
      rw [eval_neg, eval_sum, Finset.sum_eq_zero, neg_zero]
      intro b _
      rw [eval_mul, eval_C]
      have : eval 0 (bind₁ (Sum.elim X 0) (fK b)) = 0 := by
        change aeval 0 (bind₁ (Sum.elim X 0) (fK b)) = 0
        rw [aeval_bind₁]
        have : (fun w : Fin r' ⊕ Fin s =>
            aeval (0 : Fin r' → K) ((Sum.elim X 0 : Fin r' ⊕ Fin s → MvPolynomial (Fin r') K) w)) = 0 :=
          funext fun w => by cases w <;> simp
        rw [this]; exact hfK0 b
      rw [this, mul_zero]
    have hbd : ∃ Cv : ℕ, ∀ (a : Fin s) (α : Fin r' →₀ ℕ), α ∈ (v1K a).support →
        Valued.v ((v1K a).coeff α) ≤ WithZero.exp (Cv : ℤ) := by
      have hex : ∀ x : K, ∃ m : ℕ, Valued.v x ≤ WithZero.exp (m : ℤ) := fun x => by
        cases hv : Valued.v x with
        | zero => exact ⟨0, by simp⟩
        | coe g =>
          refine ⟨(Multiplicative.toAdd g).toNat, ?_⟩
          change WithZero.exp (Multiplicative.toAdd g) ≤ WithZero.exp ((Multiplicative.toAdd g).toNat : ℤ)
          exact WithZero.exp_le_exp.mpr (Int.self_le_toNat _)
      choose fn hfn using fun p : Fin s × (Fin r' →₀ ℕ) => hex ((v1K p.1).coeff p.2)
      let Ssup := (Finset.univ : Finset (Fin s)).biUnion fun a => (v1K a).support.image fun α => (a, α)
      refine ⟨Ssup.sup fn, fun a α hα => (hfn (a, α)).trans (WithZero.exp_le_exp.mpr ?_)⟩
      have hm : (a, α) ∈ Ssup := Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_image_of_mem _ hα⟩
      exact_mod_cast Finset.le_sup (f := fn) hm
    obtain ⟨Cv, hCv⟩ := hbd
    refine ⟨Cv, fun a u M hu => ?_⟩
    rw [eval_eq']
    have hsum_k : ∀ (T : Finset (Fin r' →₀ ℕ)) (fn : (Fin r' →₀ ℕ) → K) (B : WithZero (Multiplicative ℤ)),
        (∀ x ∈ T, Valued.v (fn x) ≤ B) → Valued.v (∑ x ∈ T, fn x) ≤ B := fun T fn B hfn => by
      induction T using Finset.induction_on with
      | empty => simp
      | insert x T hx ih =>
        rw [Finset.sum_insert hx]
        exact (Valued.v.map_add _ _).trans (max_le (hfn x (Finset.mem_insert_self x T))
          (ih fun y hy => hfn y (Finset.mem_insert_of_mem hy)))
    refine hsum_k _ _ _ fun α hα => ?_
    have hne : α ≠ 0 := fun hz => by
      subst hz; have := h0 a; rw [eval_zero, constantCoeff_eq] at this
      exact (mem_support_iff.mp hα) this
    obtain ⟨i0, hi0⟩ := Finsupp.ne_iff.mp hne
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hi0
    have hdeg : 1 ≤ ∑ i : Fin r', α i := by
      have := Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
      omega
    rw [map_mul, map_prod]
    have hprod : ∏ i : Fin r', Valued.v (u i ^ α i) ≤ WithZero.exp (-(M : ℤ)) := by
      have hterm : ∀ i : Fin r', Valued.v (u i ^ α i) ≤ WithZero.exp (-((M : ℤ) * (α i : ℤ))) := fun i => by
        rw [map_pow]
        calc Valued.v (u i) ^ α i
            ≤ (WithZero.exp (-(M : ℤ))) ^ α i := pow_le_pow_left' (hu i) _
          _ = WithZero.exp (-((M : ℤ) * (α i : ℤ))) := by
              rw [← WithZero.exp_nsmul, nsmul_eq_mul]; congr 1; ring
      have hprod_exp : ∀ (T : Finset (Fin r')),
          ∏ i ∈ T, WithZero.exp (-((M : ℤ) * (α i : ℤ))) = WithZero.exp (-((M : ℤ) * (∑ i ∈ T, α i : ℕ))) := fun T => by
        induction T using Finset.induction_on with
        | empty => simp
        | insert i T hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← WithZero.exp_add]
          congr 1; push_cast; ring
      calc ∏ i : Fin r', Valued.v (u i ^ α i)
          ≤ ∏ i : Fin r', WithZero.exp (-((M : ℤ) * (α i : ℤ))) :=
            Finset.prod_le_prod' fun i _ => hterm i
        _ = WithZero.exp (-((M : ℤ) * (∑ i : Fin r', α i : ℕ))) := hprod_exp Finset.univ
        _ ≤ WithZero.exp (-(M : ℤ)) := WithZero.exp_le_exp.mpr (by
            have h1 : (1 : ℤ) ≤ (∑ i : Fin r', α i : ℕ) := by exact_mod_cast hdeg
            nlinarith)
    calc Valued.v ((v1K a).coeff α) * ∏ i : Fin r', Valued.v (u i ^ α i)
        ≤ WithZero.exp (Cv : ℤ) * WithZero.exp (-(M : ℤ)) := mul_le_mul' (hCv a α hα) hprod
      _ = WithZero.exp (-((M : ℤ) - Cv)) := by rw [← WithZero.exp_add]; congr 1; ring
  obtain ⟨Cv, hCv⟩ := hCv1
  obtain ⟨CP, hCP⟩ := hex_coeff_bd P
  let Ctot : ℕ := C1 + Cv + CP + 1
  -- Bound |eval (ι ∘ u) Q| ≤ γ^(2M - Ctot) for M ≥ max M0 Ctot
  have hQ_small : ∀ (u : Fin r' → K) (M : ℕ), max M0 Ctot ≤ M →
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
      Valued.v (eval (fun i => ι (u i)) Q) ≤ γ ^ ((2 * M - Ctot : ℕ) : ℤ) := by
    intro u M hM hu
    have hM1 : max M0 C1 ≤ M := by omega
    have hP0 := hP_zero u M hM1 hu
    let x1 : Fin r' ⊕ Fin s → Ev := Sum.elim (fun i => ι (u i)) (fun a => ι (eval u (v1K a)))
    let x2 : Fin r' ⊕ Fin s → Ev := Sum.elim (fun i => ι (u i)) (fun a => ι (vStar u a))
    have hQ_ev : eval (fun i => ι (u i)) Q = eval x1 P := by
      change aeval (fun i => ι (u i)) (bind₁ (Sum.elim X v1E) P) = _
      rw [aeval_bind₁]
      refine congrArg (fun φ => eval φ P) (funext fun w => ?_)
      cases w with
      | inl i => simp [x1]
      | inr a =>
        simp only [Sum.elim_inr, x1, aeval_eq_eval]
        rw [show v1E a = MvPolynomial.map ι (v1K a) from rfl, eval_map]
        exact (hom_eval₂ (v1K a) (RingHom.id K) ι u).symm.trans (by simp)
    rw [hQ_ev, show eval x1 P = eval x1 P - eval x2 P by rw [hP0, sub_zero]]
    have hdiff_pt : ∀ j : Fin r' ⊕ Fin s, Valued.v (x1 j - x2 j) ≤ γ ^ ((2 * M - C1 : ℕ) : ℤ) := fun j => by
      cases j with
      | inl i => simp [x1, x2]
      | inr a =>
        simp only [x1, x2, Sum.elim_inr, ← map_sub]
        have := hvStar_approx u M hM1 hu a
        have hneg : Valued.v (eval u (v1K a) - vStar u a) ≤ WithZero.exp (-((2 * M - C1 : ℕ) : ℤ)) := by
          rw [show eval u (v1K a) - vStar u a = -(vStar u a - eval u (v1K a)) by ring, Valued.v.map_neg]
          exact this.trans_eq (congrArg WithZero.exp (by omega))
        simpa using hι_bd _ _ hneg
    have hpt_bd : ∀ j : Fin r' ⊕ Fin s,
        Valued.v (x1 j) ≤ γ ^ ((M - Cv : ℕ) : ℤ) ∧ Valued.v (x2 j) ≤ γ ^ ((M - Cv : ℕ) : ℤ) := fun j => by
      cases j with
      | inl i =>
        have h1 : Valued.v (ι (u i)) ≤ γ ^ (M : ℤ) := by simpa using hι_bd (u i) (-(M : ℤ)) (hu i)
        have h2 : γ ^ (M : ℤ) ≤ γ ^ ((M - Cv : ℕ) : ℤ) :=
          zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by omega)
        exact ⟨h1.trans h2, h1.trans h2⟩
      | inr a =>
        have h1 : Valued.v (ι (eval u (v1K a))) ≤ γ ^ ((M - Cv : ℕ) : ℤ) := by
          have := hι_bd (eval u (v1K a)) (-((M - Cv : ℕ) : ℤ))
            ((hCv a u M hu).trans_eq (congrArg WithZero.exp (by omega)))
          simpa using this
        have hd : Valued.v (x1 (Sum.inr a) - x2 (Sum.inr a)) ≤ γ ^ ((2 * M - C1 : ℕ) : ℤ) :=
          hdiff_pt (Sum.inr a)
        have h2 : Valued.v (ι (vStar u a)) ≤ γ ^ ((M - Cv : ℕ) : ℤ) := by
          have heq : x2 (Sum.inr a) = x1 (Sum.inr a) - (x1 (Sum.inr a) - x2 (Sum.inr a)) := by ring
          change Valued.v (x2 (Sum.inr a)) ≤ _
          rw [heq]
          refine (Valued.v.map_sub _ _).trans (max_le h1 (hd.trans ?_))
          exact zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by omega)
        exact ⟨h1, h2⟩
    -- Difference of monomials bounded by γ^(2M - C1)
    have hmon_diff : ∀ (l : List (Fin r' ⊕ Fin s)),
        Valued.v ((l.map x1).prod - (l.map x2).prod) ≤ γ ^ ((2 * M - C1 : ℕ) : ℤ) := fun l => by
      induction l with
      | nil => simp
      | cons j l ih =>
        simp only [List.map_cons, List.prod_cons]
        rw [show x1 j * (l.map x1).prod - x2 j * (l.map x2).prod =
          (x1 j - x2 j) * (l.map x1).prod + x2 j * ((l.map x1).prod - (l.map x2).prod) by ring]
        have hpl : Valued.v ((l.map x1).prod) ≤ 1 := by
          clear ih; induction l with
          | nil => simp
          | cons k l ih' =>
            simp only [List.map_cons, List.prod_cons, map_mul]
            exact (mul_le_mul' ((hpt_bd k).1.trans (by
              have h0 : (1 : Γv) = γ ^ (0 : ℤ) := (zpow_zero γ).symm
              rw [h0]; exact zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (Int.natCast_nonneg _)))
              ih').trans_eq (one_mul 1)
        refine (Valued.v.map_add _ _).trans (max_le ?_ ?_)
        · rw [map_mul]; exact (mul_le_mul' (hdiff_pt j) hpl).trans_eq (mul_one _)
        · rw [map_mul]
          have h2 : Valued.v (x2 j) ≤ 1 :=
            (hpt_bd j).2.trans (by
              have : (1 : Γv) = γ ^ (0 : ℤ) := (zpow_zero γ).symm
              rw [this]; exact zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by omega))
          exact (mul_le_mul' h2 ih).trans_eq (one_mul _)
    rw [eval_eq', eval_eq', ← Finset.sum_sub_distrib]
    refine hval_sum_le _ _ _ fun α hα => ?_
    rw [← mul_sub, map_mul]
    let l : List (Fin r' ⊕ Fin s) := α.support.toList.flatMap fun j => List.replicate (α j) j
    have hprod_eq : ∀ f : Fin r' ⊕ Fin s → Ev,
        ∏ j ∈ α.support, f j ^ α j = (l.map f).prod := fun f => by
      have hflat : ∀ (L0 : List (Fin r' ⊕ Fin s)),
          ((L0.flatMap fun j => List.replicate (α j) j).map f).prod = (L0.map fun j => f j ^ α j).prod := fun L0 => by
        induction L0 with
        | nil => simp
        | cons j L0 ih =>
          simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
            List.prod_replicate, List.map_cons, List.prod_cons, ih]
      dsimp [l]; rw [hflat, ← Finset.prod_map_toList]
    have hdiff_α : Valued.v (∏ j ∈ α.support, x1 j ^ α j - ∏ j ∈ α.support, x2 j ^ α j) ≤
        γ ^ ((2 * M - C1 : ℕ) : ℤ) := by
      rw [hprod_eq x1, hprod_eq x2]
      exact hmon_diff l
    have hdiff_α' : Valued.v (∏ i, x1 i ^ α i - ∏ i, x2 i ^ α i) ≤ γ ^ ((2 * M - C1 : ℕ) : ℤ) := by
      have e1 : ∏ i, x1 i ^ α i = ∏ j ∈ α.support, x1 j ^ α j :=
        (Finset.prod_subset (Finset.subset_univ _) fun j _ hj => by
          rw [Finsupp.notMem_support_iff.mp hj, pow_zero]).symm
      have e2 : ∏ i, x2 i ^ α i = ∏ j ∈ α.support, x2 j ^ α j :=
        (Finset.prod_subset (Finset.subset_univ _) fun j _ hj => by
          rw [Finsupp.notMem_support_iff.mp hj, pow_zero]).symm
      rw [e1, e2]; exact hdiff_α
    calc Valued.v (P.coeff α) * Valued.v (∏ i, x1 i ^ α i - ∏ i, x2 i ^ α i)
        ≤ γ ^ (-(CP : ℤ)) * γ ^ ((2 * M - C1 : ℕ) : ℤ) :=
          mul_le_mul' (hCP α hα) hdiff_α'
      _ = γ ^ (-(CP : ℤ) + ((2 * M - C1 : ℕ) : ℤ)) := (zpow_add₀ hγ_pos.ne' _ _).symm
      _ ≤ γ ^ ((2 * M - Ctot : ℕ) : ℤ) := zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by omega)
  -- Show Q.coeff α = 0 for all |α| < 2!
  have hQ_coeff0 : Q.coeff 0 = 0 := by
    by_contra hne
    obtain ⟨m, hm, _⟩ := harch _ hne
    let M : ℕ := max M0 Ctot + m + 1
    have hsm := hQ_small 0 M (by omega) (fun _ => by simp)
    rw [show (fun i => ι ((0 : Fin r' → K) i)) = 0 from funext fun _ => map_zero ι,
        show eval 0 Q = Q.coeff 0 by rw [eval_zero]; rfl] at hsm
    have hlt : γ ^ ((2 * M - Ctot : ℕ) : ℤ) < Valued.v (Q.coeff 0) :=
      (zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by omega : (m : ℤ) ≤ (2 * M - Ctot : ℕ))).trans_lt
        (by simpa using hm)
    exact hlt.not_ge hsm
  have hQ_coeff1 : ∀ i : Fin r', Q.coeff (Finsupp.single i 1) = 0 := by
    intro i; by_contra hne
    obtain ⟨m, hm, _⟩ := harch _ hne
    obtain ⟨CQ, hCQ⟩ := hex_coeff_bd Q
    let M : ℕ := max M0 Ctot + CQ + m + 1
    let u : Fin r' → K := Pi.single i (π.val ^ M)
    have hu : ∀ j, Valued.v (u j) ≤ WithZero.exp (-(M : ℤ)) := fun j => by
      by_cases hj : j = i
      · subst hj; simp [u, map_pow, hπ_v, ← WithZero.exp_nsmul]
      · simp [u, Pi.single_eq_of_ne hj]
    have hsm := hQ_small u M (by omega) hu
    have hev_eq : eval (fun j => ι (u j)) Q =
        Q.coeff (Finsupp.single i 1) * ι (π.val ^ M) +
        ∑ α ∈ Q.support.filter (fun α => 2 ≤ α.sum (fun _ e => e)),
          Q.coeff α * ∏ j, ι (u j) ^ α j := by
      rw [eval_eq']
      have hterm_single : ∀ α ∈ Q.support, α.sum (fun _ e => e) < 2 →
          Q.coeff α * ∏ j ∈ α.support, ι (u j) ^ α j =
          if α = Finsupp.single i 1 then Q.coeff (Finsupp.single i 1) * ι (π.val ^ M) else 0 := fun α hα hlt => by
        rw [Finset.prod_subset (Finset.subset_univ α.support) fun j _ hj => by
          rw [Finsupp.notMem_support_iff.mp hj, pow_zero]]
        by_cases h0 : α = 0
        · subst h0; exact absurd hQ_coeff0 (mem_support_iff.mp hα)
        · obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp h0
          simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
          have hsum_eq : α.sum (fun _ e => e) = ∑ l : Fin r', α l :=
            Finsupp.sum_fintype α (fun _ e => e) (fun _ => rfl)
          have hsingle : α = Finsupp.single j 1 := by
            ext k
            by_cases hkj : k = j
            · subst hkj; simp
              have hle := Finset.single_le_sum (f := fun l => α l) (fun _ _ => Nat.zero_le _)
                (Finset.mem_univ k)
              omega
            · simp only [Finsupp.single_eq_of_ne hkj]
              by_contra hkn
              have hpair := Finset.sum_le_sum_of_subset (f := fun l => α l) (Finset.subset_univ ({j, k} : Finset (Fin r')))
              rw [Finset.sum_pair (Ne.symm hkj)] at hpair
              omega
          subst hsingle
          by_cases hji : j = i
          · subst hji; rw [if_pos rfl]; congr 1
            rw [Finset.prod_eq_single j]
            · simp [u]
            · intro k _ hk; simp [Finsupp.single_eq_of_ne hk]
            · intro h; exact absurd (Finset.mem_univ j) h
          · rw [if_neg (fun h => hji ((Finsupp.single_left_inj one_ne_zero).mp h))]
            rw [Finset.prod_eq_zero (Finset.mem_univ j)]
            · simp
            · simp [u, Pi.single_eq_of_ne hji]
      have hsplit : Q.support =
          Q.support.filter (fun α => α.sum (fun _ e => e) < 2) ∪
          Q.support.filter (fun α => 2 ≤ α.sum (fun _ e => e)) := by
        ext α; simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => by
          by_cases hd : α.sum (fun _ e => e) < 2
          · exact Or.inl ⟨h, hd⟩
          · exact Or.inr ⟨h, Nat.le_of_not_lt hd⟩,
               fun h => h.elim And.left And.left⟩
      conv_lhs =>
        rw [hsplit, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun α _ => ?_)
      · calc ∑ α ∈ Q.support.filter (fun α => α.sum (fun _ e => e) < 2), Q.coeff α * ∏ j, ι (u j) ^ α j
            = ∑ α ∈ Q.support.filter (fun α => α.sum (fun _ e => e) < 2), Q.coeff α * ∏ j ∈ α.support, ι (u j) ^ α j :=
              Finset.sum_congr rfl fun α _ => by
                congr 1; exact (Finset.prod_subset (Finset.subset_univ _) fun j _ hj => by
                  rw [Finsupp.notMem_support_iff.mp hj, pow_zero]).symm
          _ = ∑ α ∈ Q.support.filter (fun α => α.sum (fun _ e => e) < 2),
                if α = Finsupp.single i 1 then Q.coeff (Finsupp.single i 1) * ι (π.val ^ M) else 0 :=
              Finset.sum_congr rfl fun α hα =>
                hterm_single α (Finset.mem_filter.mp hα).1 (Finset.mem_filter.mp hα).2
          _ = Q.coeff (Finsupp.single i 1) * ι (π.val ^ M) := by
              by_cases hm' : Finsupp.single i 1 ∈ Q.support
              · rw [Finset.sum_eq_single (Finsupp.single i 1)]
                · simp
                · intro α _ hne'; simp [hne']
                · intro h; exact absurd (Finset.mem_filter.mpr ⟨hm', by simp [Finsupp.sum_single_index]⟩) h
              · exfalso; exact hne (by simpa [notMem_support_iff] using hm')
      · rfl
    have hhi_bd : Valued.v (∑ α ∈ Q.support.filter (fun α => 2 ≤ α.sum (fun _ e => e)),
        Q.coeff α * ∏ j, ι (u j) ^ α j) ≤ γ ^ ((2 * M - CQ : ℕ) : ℤ) := by
      refine hval_sum_le _ _ _ fun α hα => ?_
      obtain ⟨hαs, hα2⟩ := Finset.mem_filter.mp hα
      rw [map_mul, map_prod]
      have hprod : ∏ j : Fin r', Valued.v (ι (u j) ^ α j) ≤ γ ^ ((2 * M : ℕ) : ℤ) := by
        have hterm : ∀ j, Valued.v (ι (u j) ^ α j) ≤ γ ^ ((M : ℤ) * (α j : ℤ)) := fun j => by
          rw [map_pow]
          calc Valued.v (ι (u j)) ^ α j
              ≤ (γ ^ (M : ℤ)) ^ α j := pow_le_pow_left' (by simpa using hι_bd (u j) (-(M : ℤ)) (hu j)) _
            _ = γ ^ ((M : ℤ) * (α j : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
        have hpe : ∀ T : Finset (Fin r'), ∏ j ∈ T, γ ^ ((M : ℤ) * (α j : ℤ)) =
            γ ^ ((M : ℤ) * (∑ j ∈ T, α j : ℕ)) := fun T => by
          induction T using Finset.induction_on with
          | empty => simp
          | insert j T hj ih =>
            rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, ← zpow_add₀ hγ_pos.ne']
            congr 1; push_cast; ring
        calc ∏ j, Valued.v (ι (u j) ^ α j)
            ≤ ∏ j, γ ^ ((M : ℤ) * (α j : ℤ)) := Finset.prod_le_prod' fun j _ => hterm j
          _ = γ ^ ((M : ℤ) * (∑ j : Fin r', α j : ℕ)) := hpe Finset.univ
          _ ≤ γ ^ ((2 * M : ℕ) : ℤ) := zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by
              have hsum_eq : ∑ j : Fin r', α j = α.sum (fun _ e => e) :=
                (Finsupp.sum_fintype α (fun _ e => e) (fun _ => rfl)).symm
              rw [hsum_eq]; push_cast; nlinarith)
      calc Valued.v (Q.coeff α) * ∏ j, Valued.v (ι (u j) ^ α j)
          ≤ γ ^ (-(CQ : ℤ)) * γ ^ ((2 * M : ℕ) : ℤ) := mul_le_mul' (hCQ α hαs) hprod
        _ = γ ^ (-(CQ : ℤ) + ((2 * M : ℕ) : ℤ)) := (zpow_add₀ hγ_pos.ne' _ _).symm
        _ ≤ γ ^ ((2 * M - CQ : ℕ) : ℤ) := zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by omega)
    have hlin_bd : Valued.v (Q.coeff (Finsupp.single i 1) * ι (π.val ^ M)) ≤
        max (γ ^ ((2 * M - Ctot : ℕ) : ℤ)) (γ ^ ((2 * M - CQ : ℕ) : ℤ)) := by
      rw [hev_eq] at hsm
      have : Q.coeff (Finsupp.single i 1) * ι (π.val ^ M) =
          (Q.coeff (Finsupp.single i 1) * ι (π.val ^ M) +
            ∑ α ∈ Q.support.filter (fun α => 2 ≤ α.sum (fun _ e => e)), Q.coeff α * ∏ j, ι (u j) ^ α j) -
          ∑ α ∈ Q.support.filter (fun α => 2 ≤ α.sum (fun _ e => e)), Q.coeff α * ∏ j, ι (u j) ^ α j := by ring
      rw [this]
      exact (Valued.v.map_sub _ _).trans (max_le_max hsm hhi_bd)
    rw [map_mul, map_pow, map_pow, hπ_ι] at hlin_bd
    have hlin_gt : max (γ ^ ((2 * M - Ctot : ℕ) : ℤ)) (γ ^ ((2 * M - CQ : ℕ) : ℤ)) <
        Valued.v (Q.coeff (Finsupp.single i 1)) * γ ^ M := by
      have h1 : γ ^ ((m + M : ℕ) : ℤ) < Valued.v (Q.coeff (Finsupp.single i 1)) * γ ^ M := by
        rw [zpow_natCast, pow_add]
        exact mul_lt_mul_of_pos_right hm (pow_pos hγ_pos M)
      refine max_lt ?_ ?_
      · exact (zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by omega)).trans_lt h1
      · exact (zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by omega)).trans_lt h1
    exact hlin_gt.not_ge hlin_bd
  have hQ_mem : Q ∈ I2_r := hmem_I2_of_deg Q fun α hα => by
    by_contra hlt; push Not at hlt
    by_cases h0 : α = 0
    · subst h0; exact (mem_support_iff.mp hα) hQ_coeff0
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp h0
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
      have hsum_eq : α.sum (fun _ e => e) = ∑ l : Fin r', α l :=
        Finsupp.sum_fintype α (fun _ e => e) (fun _ => rfl)
      have hsingle : α = Finsupp.single i 1 := by
        ext k
        by_cases hki : k = i
        · subst hki; simp
          have := Finset.single_le_sum (f := fun l => α l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
          omega
        · simp only [Finsupp.single_eq_of_ne hki]
          by_contra hkn
          have hpair := Finset.sum_le_sum_of_subset (f := fun l => α l) (Finset.subset_univ ({i, k} : Finset (Fin r')))
          rw [Finset.sum_pair (Ne.symm hki)] at hpair
          omega
      subst hsingle; exact (mem_support_iff.mp hα) (hQ_coeff1 i)
  have hren_mem : rename Sum.inl Q ∈ I2 := by
    have hI : Ilin_r.map (rename Sum.inl).toRingHom ≤ Ilin :=
      Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr fun _ ⟨i, hi⟩ => by
        subst hi; exact Ideal.subset_span ⟨Sum.inl i, by simp⟩)
    have : I2_r.map (rename Sum.inl).toRingHom ≤ I2 := by
      dsimp [I2, I2_r]; rw [Ideal.map_pow]; exact Ideal.pow_right_mono hI 2
    exact this (Ideal.mem_map_of_mem _ hQ_mem)
  have : P = (P - rename Sum.inl Q) + rename Sum.inl Q := by ring
  rw [this]
  exact Itot.add_mem hP_sub_Q (Ideal.mem_sup_right hren_mem)

/-- By Hilbert's Nullstellensatz over algebraically closed `B`, the polynomial
`det(ℓ_i(g.val * v_j * g.inv)) - 1 ∈ B[Z]` lies in the radical of `Ideal.span (S ∪ matrixUnitEqs)`,
hence vanishes at every `g ∈ GL_n(Ev)` satisfying `S` (for any field `Ev` receiving `B`). -/
theorem ad_det_eq_one_local {n r dG : ℕ} {B Ev : Type} [Field B] [IsAlgClosed B] [Field Ev]
    (w : Fin n → Fin r → ℤ) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S, eval₂ (Int.castRingHom B) (ICCDL.cdMat g.val g.inv) q = 0)
    (hmd : V4LRU.RootData.Model B G w D)
    (inc : B →+* Ev)
    (v : Fin dG → Matrix (Fin n) (Fin n) B)
    (hv_mem : ∀ j, v j ∈ V4LRU.AdDet.lieG G)
    (hv_li : LinearIndependent B v)
    (hv_span : ∀ A ∈ V4LRU.AdDet.lieG G, A ∈ Submodule.span B (Set.range v))
    (ℓ : Fin dG → Matrix (Fin n) (Fin n) B →ₗ[B] B)
    (hdual : ∀ i j, ℓ i (v j) = if j = i then 1 else 0)
    (g : (Matrix (Fin n) (Fin n) Ev)ˣ)
    (hg : ∀ q ∈ S, eval₂ (Int.castRingHom Ev) (ICCDL.cdMat g.val g.inv) q = 0) :
    (Matrix.of fun i j : Fin dG =>
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        inc (ℓ i (Matrix.single a b 1) * v j c d) * g.val a c * g.inv d b).det = 1 := by
  let Z := Bool × Fin n × Fin n
  let matP : Matrix (Fin dG) (Fin dG) (MvPolynomial Z B) := Matrix.of fun i j =>
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      C (ℓ i (Matrix.single a b 1) * v j c d) * X (true, a, c) * X (false, d, b)
  let P : MvPolynomial Z B := matP.det - 1
  -- 1. P vanishes on G by AdDet.ad_det_eq_one
  have hP_van : ∀ x ∈ G, eval (ICCDL.cdMat x.val x.inv) P = 0 := by
    intro x hx
    let bG : Module.Basis (Fin dG) B ↥(V4LRU.AdDet.lieG G) :=
      Module.Basis.mk (v := fun j => ⟨v j, hv_mem j⟩)
        (by rw [Fintype.linearIndependent_iff]; intro c hc j
            exact Fintype.linearIndependent_iff.mp hv_li c (by
              simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hc) j)
        (fun A _ => by
          have h := hv_span A.val A.property
          have hmem : ∀ x ∈ Submodule.span B (Set.range v), x ∈ V4LRU.AdDet.lieG G :=
            fun x hx => Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hv_mem j) hx
          have hstep : ∀ x (hx : x ∈ Submodule.span B (Set.range v)),
              (⟨x, hmem x hx⟩ : ↥(V4LRU.AdDet.lieG G)) ∈
                Submodule.span B (Set.range fun j => (⟨v j, hv_mem j⟩ : ↥(V4LRU.AdDet.lieG G))) :=
            fun x hx => Submodule.span_induction
              (by rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j, rfl⟩)
              (Submodule.zero_mem _)
              (fun _ _ h1 h2 ih1 ih2 => Submodule.add_mem _ ih1 ih2)
              (fun r _ h1 ih1 => Submodule.smul_mem _ r ih1) hx
          exact hstep A.val h)
    have hmat_eq : matP.map (eval (ICCDL.cdMat x.val x.inv)) =
        LinearMap.toMatrix bG bG (V4LRU.AdDet.adEquiv G ⟨x, hx⟩).toLinearMap := by
      ext i j
      have hcoord : ∀ (A : Matrix (Fin n) (Fin n) B) (hA : A ∈ V4LRU.AdDet.lieG G),
          bG.repr ⟨A, hA⟩ i = ℓ i A := fun A hA => by
        have hdecomp : (⟨A, hA⟩ : ↥(V4LRU.AdDet.lieG G)) =
            ∑ k : Fin dG, bG.repr ⟨A, hA⟩ k • bG k := by
          simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using (bG.linearCombination_repr ⟨A, hA⟩).symm
        have hval : A = ∑ k : Fin dG, bG.repr ⟨A, hA⟩ k • v k := by
          simpa [bG, Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hdecomp
        conv_rhs => rw [hval, map_sum]
        simp_rw [map_smul, smul_eq_mul, hdual i]
        simp
      simp only [Matrix.map_apply, matP, Matrix.of_apply, LinearMap.toMatrix_apply,
        map_sum, map_mul, eval_C, eval_X, ICCDL.cdMat, ite_true, Bool.false_eq_true, ite_false]
      have hsub_eq : (⟨((V4LRU.AdDet.adEquiv G ⟨x, hx⟩) (bG j)).val,
          ((V4LRU.AdDet.adEquiv G ⟨x, hx⟩) (bG j)).property⟩ : ↥(V4LRU.AdDet.lieG G)) =
          (V4LRU.AdDet.adEquiv G ⟨x, hx⟩) (bG j) := rfl
      rw [show (bG.repr (((V4LRU.AdDet.adEquiv G ⟨x, hx⟩).toLinearMap) (bG j))) i =
          bG.repr ⟨((V4LRU.AdDet.adEquiv G ⟨x, hx⟩) (bG j)).val,
            ((V4LRU.AdDet.adEquiv G ⟨x, hx⟩) (bG j)).property⟩ i from rfl,
          hcoord _ ((V4LRU.AdDet.adEquiv G ⟨x, hx⟩) (bG j)).property]
      have hM : (V4LRU.AdDet.adEquiv G ⟨x, hx⟩ (bG j)).val =
          ∑ a : Fin n, ∑ b : Fin n, ((x.val * v j * x.inv) a b) • Matrix.single a b (1 : B) := by
        ext a b
        rw [Matrix.sum_apply, Finset.sum_eq_single a]
        · rw [Matrix.sum_apply, Finset.sum_eq_single b]
          · simp [V4LRU.AdDet.adEquiv, bG]
          · intro c _ hc; simp [hc]
          · intro h; exact absurd (Finset.mem_univ b) h
        · intro c _ hc
          rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun d _ => by simp [hc]
        · intro h; exact absurd (Finset.mem_univ a) h
      conv_rhs => rw [hM, map_sum]
      simp_rw [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    change eval (ICCDL.cdMat x.val x.inv) (matP.det - 1) = 0
    rw [map_sub, map_one, RingHom.map_det (eval (ICCDL.cdMat x.val x.inv))]
    change (matP.map (eval (ICCDL.cdMat x.val x.inv))).det - 1 = 0
    rw [hmat_eq, LinearMap.det_toMatrix bG, V4LRU.AdDet.ad_det_eq_one w D G hmd hx, sub_self]
  -- 2. By Hilbert's Nullstellensatz over B, P ∈ radical (Ideal.span (S_B ∪ matrixUnitEqs B n))
  let I : Ideal (MvPolynomial Z B) :=
    Ideal.span (MvPolynomial.map (Int.castRingHom B) '' S ∪ ICCDL.matrixUnitEqs B n)
  have hP_rad : P ∈ I.radical := by
    have hmem_v : P ∈ MvPolynomial.vanishingIdeal B (MvPolynomial.zeroLocus B I) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      let a : Matrix (Fin n) (Fin n) B := fun i j => x (true, i, j)
      let b : Matrix (Fin n) (Fin n) B := fun i j => x (false, i, j)
      have hab : a * b = 1 ∧ b * a = 1 := by
        constructor <;> ext i j
        · have h0 := hx _ (Ideal.subset_span (Or.inr ⟨i, j, Or.inl rfl⟩))
          rw [Matrix.mul_apply, Matrix.one_apply]
          simpa [a, b, aeval_eq_eval, sub_eq_zero] using h0
        · have h0 := hx _ (Ideal.subset_span (Or.inr ⟨i, j, Or.inr rfl⟩))
          rw [Matrix.mul_apply, Matrix.one_apply]
          simpa [a, b, aeval_eq_eval, sub_eq_zero] using h0
      let u : (Matrix (Fin n) (Fin n) B)ˣ := ⟨a, b, hab.1, hab.2⟩
      have huG : u ∈ G := (hS u).mpr fun q hq => by
        have h0 := hx _ (Ideal.subset_span (Or.inl ⟨q, hq, rfl⟩))
        rw [aeval_eq_eval, eval_map] at h0
        have : x = ICCDL.cdMat u.val u.inv := funext fun ⟨bl, i, j⟩ => by cases bl <;> rfl
        rwa [this] at h0
      have hx_eq : x = ICCDL.cdMat u.val u.inv := funext fun ⟨bl, i, j⟩ => by cases bl <;> rfl
      rw [aeval_eq_eval, hx_eq]; exact hP_van u huG
    rwa [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hmem_v
  -- 3. Evaluate P^m ∈ I at g ∈ H v (since Ev is a field, P(g) = 0!)
  obtain ⟨m, hm⟩ := hP_rad
  have hI_le : I.map (MvPolynomial.map inc) ≤ RingHom.ker (eval (ICCDL.cdMat g.val g.inv)) := by
    rw [Ideal.map_span]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨q, hq, rfl⟩
    change eval (ICCDL.cdMat g.val g.inv) (MvPolynomial.map inc q) = 0
    rcases hq with ⟨q0, hq0, rfl⟩ | hmat
    · rw [MvPolynomial.map_map,
          show inc.comp (Int.castRingHom B) = Int.castRingHom Ev from RingHom.ext fun _ => by simp,
          eval_map]
      exact hg q0 hq0
    · rcases hmat with ⟨i0, j0, rfl | rfl⟩
      · have hij := congrFun (congrFun g.val_inv i0) j0
        simpa [ICCDL.cdMat, map_sub, map_sum, map_mul, Matrix.mul_apply, Matrix.one_apply] using
          sub_eq_zero.mpr hij
      · have hij := congrFun (congrFun g.inv_val i0) j0
        simpa [ICCDL.cdMat, map_sub, map_sum, map_mul, Matrix.mul_apply, Matrix.one_apply] using
          sub_eq_zero.mpr hij
  have hpow0 : (eval (ICCDL.cdMat g.val g.inv) (MvPolynomial.map inc P)) ^ m = 0 := by
    rw [← map_pow, ← map_pow]
    exact hI_le (Ideal.mem_map_of_mem _ hm)
  have hP0 : eval (ICCDL.cdMat g.val g.inv) (MvPolynomial.map inc P) = 0 :=
    eq_zero_of_pow_eq_zero hpow0
  have hev_det : eval (ICCDL.cdMat g.val g.inv) (MvPolynomial.map inc P) =
      (Matrix.of fun i j : Fin dG =>
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          inc (ℓ i (Matrix.single a b 1) * v j c d) * g.val a c * g.inv d b).det - 1 := by
    rw [show P = matP.det - 1 from rfl, map_sub, map_one, map_sub, map_one,
        RingHom.map_det (MvPolynomial.map inc), RingHom.map_det (eval (ICCDL.cdMat g.val g.inv))]
    congr 1; congr 1; ext i j
    simp [matP, ICCDL.cdMat, map_sum, map_mul]
  exact sub_eq_zero.mp (hev_det.symm.trans hP0)

end
end V4LRU.LocalVanish
