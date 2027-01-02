import Mathlib
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Roots
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Equations

-- From wgyhm, Goldbach 5ab07982a0, Apache-2.0. Relocated support module for this proof.
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from the verified Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterOfHv.
   The root and tangent-space arguments here use the common SatakeData interface. -/

noncomputable section
namespace ICCDL
open MvPolynomial
open scoped Matrix

section LocalHelpers

/-- Krull intersection on `E[u, v] ⧸ Q`: if `P ∈ Q + m ^ (k + 1)` for all `k`, then there exists
`δ` with `eval 0 δ ≠ 0` such that `δ * P ∈ Q`. -/
lemma exists_unit_mul_mem_of_mem_add_pow {E : Type*} [Field E] {σ : Type*} [Fintype σ]
    (Q : Ideal (MvPolynomial σ E)) (hQ : ∀ q ∈ Q, eval 0 q = 0)
    (P : MvPolynomial σ E)
    (hmem : ∀ k : ℕ, P ∈ Q + (Ideal.span (Set.range (X : σ → MvPolynomial σ E))) ^ (k + 1)) :
    ∃ δ : MvPolynomial σ E, eval 0 δ ≠ 0 ∧ δ * P ∈ Q := by
  let R := MvPolynomial σ E ⧸ Q
  let m0 : Ideal R := Ideal.span (Set.range fun i : σ => Ideal.Quotient.mk Q (X i))
  let ev0 : R →ₐ[E] E := Ideal.Quotient.liftₐ Q (aeval 0) fun q hq => by
    change aeval 0 q = 0; rw [aeval_eq_eval]; exact hQ q hq
  have hm0_ker : m0 = RingHom.ker ev0.toRingHom := by
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      change aeval (0 : σ → E) (X i) = 0
      simp
    · intro x hx
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hp0 : eval 0 p = 0 := by
        change aeval (0 : σ → E) p = 0 at hx; rwa [aeval_eq_eval] at hx
      have hsub : ∀ r : MvPolynomial σ E, r - C (eval 0 r) ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ E)) := fun r => by
        induction r using MvPolynomial.induction_on with
        | C c => simp
        | add a b ha hb =>
          simp only [map_add]
          rw [show a + b - (C (eval 0 a) + C (eval 0 b)) =
            (a - C (eval 0 a)) + (b - C (eval 0 b)) by ring]
          exact Ideal.add_mem _ ha hb
        | mul_X a i _ =>
          simp only [map_mul, eval_X, Pi.zero_apply, mul_zero, map_zero, sub_zero]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      have hsubp := hsub p
      rw [hp0, map_zero, sub_zero] at hsubp
      have := Ideal.mem_map_of_mem (Ideal.Quotient.mk Q) hsubp
      rw [Ideal.map_span] at this
      have hsp : (Ideal.Quotient.mk Q '' Set.range (X : σ → MvPolynomial σ E)) =
          Set.range (fun i : σ => Ideal.Quotient.mk Q (X i)) := by
        ext y; simp
      rwa [hsp] at this
  have hm0_max : m0.IsMaximal := by
    rw [hm0_ker]
    have hsurj : Function.Surjective ev0.toRingHom := fun c => ⟨algebraMap E R c, ev0.commutes c⟩
    exact RingHom.ker_isMaximal_of_surjective _ hsurj
  haveI : m0.IsPrime := hm0_max.isPrime
  let S := Localization.AtPrime m0
  let mS : Ideal S := IsLocalRing.maximalIdeal S
  haveI : IsNoetherianRing R := isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.mk_surjective)
  haveI : IsNoetherianRing S := IsLocalization.isNoetherianRing m0.primeCompl S inferInstance
  have hP_in_S : algebraMap R S (Ideal.Quotient.mk Q P) ∈ ⨅ k : ℕ, mS ^ k := by
    refine Ideal.mem_iInf.mpr fun k => ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · obtain ⟨q, hq, r, hr, hqr⟩ := Submodule.mem_sup.mp (hmem (k - 1))
      have heq : Ideal.Quotient.mk Q P = Ideal.Quotient.mk Q r := by
        rw [← hqr, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hq, zero_add]
      rw [heq]
      have hrm : Ideal.Quotient.mk Q r ∈ m0 ^ k := by
        have h1 := Ideal.mem_map_of_mem (Ideal.Quotient.mk Q)
          (show r ∈ (Ideal.span (Set.range (X : σ → MvPolynomial σ E))) ^ k by
            rwa [show k - 1 + 1 = k by omega] at hr)
        rw [Ideal.map_pow, Ideal.map_span] at h1
        have hsp : (Ideal.Quotient.mk Q '' Set.range (X : σ → MvPolynomial σ E)) =
            Set.range (fun i : σ => Ideal.Quotient.mk Q (X i)) := by ext y; simp
        rwa [hsp] at h1
      have hmap : algebraMap R S (Ideal.Quotient.mk Q r) ∈ (m0.map (algebraMap R S)) ^ k := by
        rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hrm
      have hm_eq : m0.map (algebraMap R S) = mS :=
        (Localization.AtPrime.map_eq_maximalIdeal (I := m0)).symm ▸ rfl
      rwa [hm_eq] at hmap
  have hbot : ⨅ k : ℕ, mS ^ k = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing (R := S) mS (IsLocalRing.maximalIdeal.isMaximal S).ne_top
  rw [hbot, Ideal.mem_bot] at hP_in_S
  rw [IsLocalization.map_eq_zero_iff m0.primeCompl S] at hP_in_S
  obtain ⟨⟨s, hs⟩, hsP⟩ := hP_in_S
  obtain ⟨δ, rfl⟩ := Ideal.Quotient.mk_surjective s
  refine ⟨δ, fun h0 => hs ?_, ?_⟩
  · rw [hm0_ker]; change aeval (0 : σ → E) δ = 0; rwa [aeval_eq_eval]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact hsP

/-- General-value-group version of `mem_powIdeal_of_small_eval` using an Archimedean bound. -/
lemma mem_powIdeal_of_small_eval_gen {K E Γ : Type*} [Field K] [Field E]
    [LinearOrderedCommGroupWithZero Γ]
    (vK : Valuation K (WithZero (Multiplicative ℤ)))
    (vE : Valuation E Γ)
    (ι : K →+* E) {γ : Γ} (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1)
    (hι_le : ∀ x : K, ∀ n : ℤ, vK x ≤ WithZero.exp n → vE (ι x) ≤ γ ^ (-n))
    (harch : ∀ x : E, x ≠ 0 → ∃ m : ℕ, γ ^ m < vE x ∧ vE x < γ ^ (-(m : ℤ)))
    (π : Kˣ) (hπ : vK π.val = WithZero.exp (-1 : ℤ))
    (hπ_eq : vE (ι π.val) = γ)
    {r k C M0 : ℕ} (Q : MvPolynomial (Fin r) E)
    (hsmall : ∀ M : ℕ, M0 ≤ M → ∀ w : Fin r → K, (∀ i, vK (w i) ≤ 1) →
      vE (eval (fun i => ι (π.val ^ M * w i)) Q) ≤ γ ^ ((M : ℤ) * (k + 1) - C)) :
    Q ∈ powIdeal E r (k + 1) := by
  classical
  by_contra hnot
  have hbad : ∃ α ∈ Q.support, α.sum (fun _ e => e) ≤ k := by
    by_contra! hall; exact hnot fun α hα => hall α hα
  let S_deg : Finset ℕ := Q.support.image fun α => α.sum fun _ e => e
  have hS_ne : S_deg.Nonempty := by
    obtain ⟨α, hα, _⟩ := hbad; exact ⟨_, Finset.mem_image.mpr ⟨α, hα, rfl⟩⟩
  let d : ℕ := S_deg.min' hS_ne
  have hd_le : d ≤ k := by
    obtain ⟨α, hα, hαk⟩ := hbad
    exact (Finset.min'_le S_deg _ (Finset.mem_image.mpr ⟨α, hα, rfl⟩)).trans hαk
  let H : MvPolynomial (Fin r) E :=
    ∑ α ∈ Q.support.filter (fun α => α.sum (fun _ e => e) = d), monomial α (Q.coeff α)
  let R : MvPolynomial (Fin r) E :=
    ∑ α ∈ Q.support.filter (fun α => d < α.sum (fun _ e => e)), monomial α (Q.coeff α)
  have hQ_split : Q = H + R := by
    conv_lhs => rw [Q.as_sum]
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext α; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hα
      have hge := Finset.min'_le S_deg _ (Finset.mem_image.mpr ⟨α, hα, rfl⟩)
      rcases hge.eq_or_lt with h | h
      · exact Or.inl ⟨hα, h.symm⟩
      · exact Or.inr ⟨hα, h⟩
    · rintro (⟨hα, _⟩ | ⟨hα, _⟩) <;> exact hα
  have hH_ne : H ≠ 0 := by
    obtain ⟨α0, hα0, hα0_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S_deg hS_ne)
    intro h0
    have hc : H.coeff α0 = 0 := by rw [h0]; simp
    have hcoeff : H.coeff α0 = Q.coeff α0 := by
      dsimp [H]; rw [coeff_sum]
      rw [Finset.sum_eq_single α0]
      · simp [coeff_monomial]
      · intro β _ hβ; simp [coeff_monomial, hβ]
      · intro hn; exact absurd (Finset.mem_filter.mpr ⟨hα0, hα0_eq⟩) hn
    exact Finsupp.mem_support_iff.mp hα0 (hcoeff.symm.trans hc)
  have hO_inf : (Set.range fun x : {x : K // vK x ≤ 1} => ι x.val).Infinite := by
    have hinj : Function.Injective (fun m : ℕ => ι (π.val ^ m)) := fun m1 m2 he => by
      have hv := congrArg vE he
      simp only [map_pow, hπ_eq] at hv
      have := (zpow_right_strictAnti₀ hγ_pos hγ_lt1).injective
        (by simpa only [zpow_natCast] using hv : γ ^ (m1 : ℤ) = γ ^ (m2 : ℤ))
      exact_mod_cast this
    exact (Set.infinite_range_of_injective hinj).mono (by
      rintro _ ⟨m, rfl⟩
      exact ⟨⟨π.val ^ m, by rw [map_pow, hπ]; exact pow_le_one' (WithZero.exp_le_exp.mpr (by omega)) m⟩, rfl⟩)
  obtain ⟨wE, hwE, hHw_ne⟩ := mvpoly_exists_eval_ne_zero hO_inf hH_ne
  choose w0 hw0_eq using fun i : Fin r => hwE i
  let w : Fin r → K := fun i => (w0 i).val
  have hw_bd : ∀ i, vK (w i) ≤ 1 := fun i => (w0 i).property
  obtain ⟨mH, hH_lo, _⟩ := harch (eval wE H) hHw_ne
  have hH_ev : ∀ M : ℕ, γ ^ ((M : ℤ) * d + mH) < vE (eval (fun i => ι (π.val ^ M * w i)) H) := by
    intro M
    have hhom : eval (fun i => ι (π.val ^ M * w i)) H = ι (π.val ^ M) ^ d * eval wE H := by
      dsimp [H]; simp_rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      have hdα : α.sum (fun _ e => e) = d := (Finset.mem_filter.mp hα).2
      rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
      have hsplit : ∏ i ∈ α.support, ι (π.val ^ M * w i) ^ α i =
          ι (π.val ^ M) ^ d * ∏ i ∈ α.support, wE i ^ α i := by
        simp_rw [map_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        have hsum_eq : ∑ i ∈ α.support, α i = d := hdα
        rw [hsum_eq]; congr 1
        refine Finset.prod_congr rfl fun i _ => congrArg (· ^ α i) (hw0_eq i)
      rw [hsplit]; ring
    rw [hhom, map_mul, map_pow, map_pow, map_pow, hπ_eq, ← pow_mul, ← zpow_natCast, zpow_add₀ hγ_pos.ne']
    have hpos : 0 < γ ^ ((M * d : ℕ) : ℤ) := zpow_pos hγ_pos _
    simpa [Nat.cast_mul, zpow_natCast] using mul_lt_mul_of_pos_left hH_lo hpos
  have hR_bound : ∃ mR : ℕ, ∀ α ∈ R.support, vE (R.coeff α) ≤ γ ^ (-(mR : ℤ)) := by
    choose mr hmr using fun α : {α // α ∈ R.support} =>
      harch (R.coeff α.val) (Finsupp.mem_support_iff.mp α.property)
    let mR := Finset.univ.sup mr
    refine ⟨mR, fun α hα => (hmr ⟨α, hα⟩).2.le.trans ?_⟩
    exact (zpow_right_strictAnti₀ hγ_pos hγ_lt1).le_iff_ge.mpr
      (by have := Finset.le_sup (f := mr) (Finset.mem_univ ⟨α, hα⟩); omega)
  obtain ⟨mR, hmR⟩ := hR_bound
  have hR_ev : ∀ M : ℕ,
      vE (eval (fun i => ι (π.val ^ M * w i)) R) ≤ γ ^ ((M : ℤ) * (d + 1) - mR) := fun M => by
    rw [eval_eq']
    refine val_sum_le vE fun α hα => ?_
    rw [map_mul]
    have hdeg : d + 1 ≤ α.sum (fun _ e => e) := by
      have hα' : α ∈ Q.support.filter (fun α => d < α.sum (fun _ e => e)) := by
        by_contra hn
        have hc : R.coeff α = 0 := by
          dsimp [R]; rw [coeff_sum]
          exact Finset.sum_eq_zero fun β hβ => by
            simp [coeff_monomial, show β ≠ α from fun e => hn (e ▸ hβ)]
        exact Finsupp.mem_support_iff.mp hα hc
      exact (Finset.mem_filter.mp hα').2
    have hprod : vE (∏ i : Fin r, ι (π.val ^ M * w i) ^ α i) ≤ γ ^ ((M : ℤ) * (d + 1)) := by
      rw [map_prod]
      calc ∏ i : Fin r, vE (ι (π.val ^ M * w i) ^ α i)
          ≤ ∏ i : Fin r, (γ ^ (M : ℤ)) ^ α i :=
            Finset.prod_le_prod' fun i _ => by
              rw [map_pow]
              have h1 : vK (π.val ^ M * w i) ≤ WithZero.exp (-(M : ℤ)) := by
                rw [map_mul, map_pow, hπ, ← WithZero.exp_nsmul]
                simpa [zsmul_eq_mul, nsmul_eq_mul] using
                  mul_le_mul' (le_refl (WithZero.exp (-(M : ℤ)))) (hw_bd i)
              exact pow_le_pow_left' (by simpa using hι_le _ (-(M : ℤ)) h1) _
        _ = γ ^ (∑ i : Fin r, (M : ℤ) * (α i : ℤ)) := by
            have hzprod : ∀ (t : Finset (Fin r)) (g : Fin r → ℤ),
                ∏ i ∈ t, γ ^ g i = γ ^ (∑ i ∈ t, g i) := fun t g => by
              induction t using Finset.induction_on with
              | empty => simp
              | @insert i t hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← zpow_add₀ hγ_pos.ne']
            rw [← hzprod Finset.univ]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← zpow_natCast, ← zpow_mul]
        _ ≤ γ ^ ((M : ℤ) * (d + 1)) := by
            refine (zpow_right_strictAnti₀ hγ_pos hγ_lt1).le_iff_ge.mpr ?_
            rw [← Finset.mul_sum]
            have hdeg' : ((d + 1 : ℕ) : ℤ) ≤ ∑ i : Fin r, (α i : ℤ) := by
              have h2 : α.sum (fun _ e => e) = ∑ i : Fin r, α i :=
                Finsupp.sum_fintype α (fun _ e => e) (fun _ => rfl)
              exact_mod_cast (h2 ▸ hdeg)
            push_cast at hdeg' ⊢; nlinarith
    calc vE (R.coeff α) * vE _
        ≤ γ ^ (-(mR : ℤ)) * γ ^ ((M : ℤ) * (d + 1)) := mul_le_mul' (hmR α hα) hprod
      _ = γ ^ ((M : ℤ) * (d + 1) - mR) := by
          rw [← zpow_add₀ hγ_pos.ne']; congr 1; ring
  let M : ℕ := M0 + mR + mH + C + 1
  have hR_lt_H : vE (eval (fun i => ι (π.val ^ M * w i)) R) <
      vE (eval (fun i => ι (π.val ^ M * w i)) H) :=
    (hR_ev M).trans_lt ((zpow_right_strictAnti₀ hγ_pos hγ_lt1).lt_iff_gt.mpr (by
      have hM : M = M0 + mR + mH + C + 1 := rfl
      push_cast; linarith)
      |>.trans (hH_ev M))
  have hQ_eq : vE (eval (fun i => ι (π.val ^ M * w i)) Q) =
      vE (eval (fun i => ι (π.val ^ M * w i)) H) := by
    rw [hQ_split, add_comm, map_add, val_add_eq_right vE hR_lt_H]
  have hsm := hsmall M (by dsimp [M]; omega) w hw_bd
  rw [hQ_eq] at hsm
  have hlt := (hH_ev M).trans_le hsm
  have := (zpow_right_strictAnti₀ hγ_pos hγ_lt1).lt_iff_gt.mp hlt
  have hdk : (d : ℤ) ≤ (k : ℤ) := by exact_mod_cast hd_le
  dsimp [M] at this; nlinarith

end LocalHelpers

section ZModSpan

private lemma finiteField_normal (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K]
    [Algebra (ZMod p) K] : Normal (ZMod p) K := by
  let q : ℕ := Fintype.card K
  have h1lt : 1 < q := Fintype.one_lt_card
  have hne0 : (Polynomial.X ^ q - Polynomial.X : Polynomial (ZMod p)) ≠ 0 := by
    intro h0; have := congrArg (fun f => f.coeff q) h0
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X_of_ne_one (show q ≠ 1 by omega),
      show q ≠ 1 by omega] at this
  have hsp : ((Polynomial.X ^ q - Polynomial.X : Polynomial (ZMod p)).map (algebraMap (ZMod p) K)).Splits := by
    rw [Polynomial.splits_iff_card_roots]
    have hsub : (Finset.univ : Finset K).val ≤
        ((Polynomial.X ^ q - Polynomial.X : Polynomial (ZMod p)).map (algebraMap (ZMod p) K)).roots := by
      refine (Multiset.le_iff_subset (Finset.nodup _)).mpr fun y _ => ?_
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero hne0), Polynomial.IsRoot.def,
        Polynomial.eval_map, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X]
      exact sub_eq_zero.mpr (FiniteField.pow_card y)
    have hdeg : ((Polynomial.X ^ q - Polynomial.X : Polynomial (ZMod p)).map (algebraMap (ZMod p) K)).natDegree = q := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod p) K).injective,
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · simp; exact h1lt
    exact le_antisymm (Polynomial.card_roots' _) (by rw [hdeg]; exact Multiset.card_le_card hsub)
  have hsf : Polynomial.IsSplittingField (ZMod p) K (Polynomial.X ^ q - Polynomial.X) :=
    ⟨hsp, eq_top_iff.mpr fun y _ => Algebra.subset_adjoin (by
      rw [Polynomial.mem_rootSet]
      exact ⟨hne0, by
        rw [map_sub, map_pow, Polynomial.aeval_X, FiniteField.pow_card, sub_self]⟩)⟩
  exact Normal.of_isSplittingField (Polynomial.X ^ q - Polynomial.X)

private lemma span_mem_of_zmod_basis (p n m : ℕ) [Fact p.Prime]
    {b : Fin m → Matrix (Fin n) (Fin n) (ZMod p)}
    (hb_li : LinearIndependent (ZMod p) b)
    (E : Type*) [Field E] [CharP E p] (g : (Matrix (Fin n) (Fin n) E)ˣ)
    (hvan_b : ∀ ℓ : Matrix (Fin n) (Fin n) (ZMod p) →ₗ[ZMod p] ZMod p,
      (∀ k, ℓ (b k) = 0) →
      ∑ i : Fin n, ∑ j : Fin n,
        (ZMod.castHom (dvd_refl p) E (ℓ (Matrix.single i j (1 : ZMod p)))) * g.val i j = 0) :
    g.val ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E)) := by
  classical
  let W0 : Submodule (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p)) := Submodule.span (ZMod p) (Set.range b)
  let bE : Fin m → Matrix (Fin n) (Fin n) E := fun k => (b k).map (ZMod.castHom (dvd_refl p) E)
  by_contra hnot
  obtain ⟨W1, hcompl⟩ := Submodule.exists_isCompl W0
  let b1 := Module.Basis.ofVectorSpace (ZMod p) W1
  have hgen : ∀ M : Matrix (Fin n) (Fin n) E,
      ∃ (c : Fin m → E) (d : Module.Basis.ofVectorSpaceIndex (ZMod p) W1 →₀ E),
        M = (∑ k : Fin m, c k • bE k) +
          d.sum (fun i a => a • (b1 i).val.map (ZMod.castHom (dvd_refl p) E)) := by
    intro M
    have hstd : ∀ i j : Fin n, Matrix.single i j (1 : ZMod p) ∈ W0 ⊔ W1 := fun i j => by
      rw [hcompl.sup_eq_top]; trivial
    have hM : M = ∑ i : Fin n, ∑ j : Fin n, (M i j) •
        ((Matrix.single i j (1 : ZMod p)).map (ZMod.castHom (dvd_refl p) E)) := by
      ext a c
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ c) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => by simp [hi]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hM]
    have heach : ∀ i j : Fin n,
        ∃ (c : Fin m → E) (d : Module.Basis.ofVectorSpaceIndex (ZMod p) W1 →₀ E),
          (Matrix.single i j (1 : ZMod p)).map (ZMod.castHom (dvd_refl p) E) =
          (∑ k : Fin m, c k • bE k) +
            d.sum (fun idx a => a • (b1 idx).val.map (ZMod.castHom (dvd_refl p) E)) := fun i j => by
      obtain ⟨x0, hx0, x1, hx1, hxsum⟩ := Submodule.mem_sup.mp (hstd i j)
      let r0 := (Module.Basis.span hb_li).repr ⟨x0, hx0⟩
      let r1 := b1.repr ⟨x1, hx1⟩
      refine ⟨fun k => ZMod.castHom (dvd_refl p) E (r0 k),
        r1.mapRange (ZMod.castHom (dvd_refl p) E) (map_zero _), ?_⟩
      have hx0_eq : x0 = ∑ k : Fin m, (r0 k) • b k := by
        have hlin := (Module.Basis.span hb_li).sum_repr ⟨x0, hx0⟩
        have hval := congrArg W0.subtype hlin
        rw [map_sum] at hval
        simpa [Module.Basis.span_apply] using hval.symm
      have hx1_eq : x1 = r1.sum fun idx a => a • (b1 idx).val := by
        have := b1.linearCombination_repr ⟨x1, hx1⟩
        have hval := congrArg Subtype.val this
        rw [Finsupp.linearCombination_apply] at hval
        simpa [Finsupp.sum] using hval.symm
      rw [← hxsum, hx0_eq, hx1_eq]
      ext a c
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Finsupp.sum, bE, map_sum, map_mul, map_add]
      congr 1
      symm
      refine Finset.sum_subset Finsupp.support_mapRange fun idx _ hni => ?_
      have hz : ZMod.castHom (dvd_refl p) E (r1 idx) = 0 := by
        by_contra hne
        exact hni (Finsupp.mem_support_iff.mpr (by simpa [Finsupp.mapRange_apply] using hne))
      rw [Finsupp.mapRange_apply, hz, zero_mul]
    choose cij dij hijd using heach
    refine ⟨fun k => ∑ i, ∑ j, M i j * cij i j k,
      ∑ i, ∑ j, (M i j) • dij i j, ?_⟩
    have hsum_d : ∀ (i j : Fin n),
        (M i j) • (dij i j).sum (fun idx a => a • (b1 idx).val.map (ZMod.castHom (dvd_refl p) E)) =
        ((M i j) • dij i j).sum (fun idx a => a • (b1 idx).val.map (ZMod.castHom (dvd_refl p) E)) := by
      intro i j
      ext a c
      simp only [Matrix.smul_apply, smul_eq_mul, Finsupp.sum, Matrix.sum_apply, Finset.mul_sum]
      refine (Finset.sum_subset (show ((M i j) • dij i j).support ⊆ (dij i j).support from
        fun idx h => Finsupp.mem_support_iff.mpr fun hz =>
          Finsupp.mem_support_iff.mp h (by simp [Finsupp.smul_apply, hz])) fun idx _ hni => ?_).symm.trans ?_
      · have hz : M i j * (dij i j) idx = 0 := by
          have := Finsupp.notMem_support_iff.mp hni
          rwa [Finsupp.smul_apply, smul_eq_mul] at this
        rw [← mul_assoc, hz, zero_mul]
      · exact Finset.sum_congr rfl fun idx _ => by rw [Finsupp.smul_apply, smul_eq_mul, mul_assoc]
    have hadd : ∀ (d1 d2 : Module.Basis.ofVectorSpaceIndex (ZMod p) W1 →₀ E),
        (d1 + d2).sum (fun idx a => a • (b1 idx).val.map (ZMod.castHom (dvd_refl p) E)) =
        d1.sum (fun idx a => a • (b1 idx).val.map (ZMod.castHom (dvd_refl p) E)) +
        d2.sum (fun idx a => a • (b1 idx).val.map (ZMod.castHom (dvd_refl p) E)) := fun d1 d2 =>
      Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
    have hsum_fin : ∀ (t : Finset (Fin n)) (g : Fin n → Module.Basis.ofVectorSpaceIndex (ZMod p) W1 →₀ E),
        (∑ x ∈ t, g x).sum (fun idx a => a • (b1 idx).val.map (ZMod.castHom (dvd_refl p) E)) =
        ∑ x ∈ t, (g x).sum (fun idx a => a • (b1 idx).val.map (ZMod.castHom (dvd_refl p) E)) := fun t g => by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hadd, ih]
    have hlhs : M =
        (∑ i : Fin n, ∑ j : Fin n, (M i j) • ∑ k : Fin m, cij i j k • bE k) +
        (∑ i : Fin n, ∑ j : Fin n, (M i j) •
          (dij i j).sum (fun idx a => a • (b1 idx).val.map (ZMod.castHom (dvd_refl p) E))) := by
      conv_lhs => rw [hM]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hijd i j, smul_add]
    have hpart1 : (∑ i : Fin n, ∑ j : Fin n, (M i j) • ∑ k : Fin m, cij i j k • bE k) =
        ∑ k : Fin m, (∑ i : Fin n, ∑ j : Fin n, M i j * cij i j k) • bE k := by
      ext a c
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      calc ∑ i : Fin n, ∑ j : Fin n, M i j * ∑ k : Fin m, cij i j k * bE k a c
          = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin m, M i j * (cij i j k * bE k a c) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
        _ = ∑ i : Fin n, ∑ k : Fin m, ∑ j : Fin n, M i j * (cij i j k * bE k a c) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n, M i j * (cij i j k * bE k a c) :=
            Finset.sum_comm
        _ = ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n, M i j * cij i j k * bE k a c :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ k : Fin m, (∑ i : Fin n, ∑ j : Fin n, M i j * cij i j k) * bE k a c :=
            Finset.sum_congr rfl fun k _ => by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    have hpart2 : (∑ i : Fin n, ∑ j : Fin n, (M i j) •
          (dij i j).sum (fun idx a => a • (b1 idx).val.map (ZMod.castHom (dvd_refl p) E))) =
        (∑ i : Fin n, ∑ j : Fin n, (M i j) • dij i j).sum
          (fun idx a => a • (b1 idx).val.map (ZMod.castHom (dvd_refl p) E)) := by
      rw [hsum_fin]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsum_fin]
      exact Finset.sum_congr rfl fun j _ => hsum_d i j
    exact hM.symm.trans (hlhs.trans (congrArg₂ (· + ·) hpart1 hpart2))
  obtain ⟨c, d, hdecomp⟩ := hgen g.val
  have hd_ne : d ≠ 0 := fun h0 => hnot (by
    rw [hdecomp, h0, Finsupp.sum_zero_index, add_zero]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  obtain ⟨idx, hidx⟩ := Finsupp.ne_iff.mp hd_ne
  let p1 : Matrix (Fin n) (Fin n) (ZMod p) →ₗ[ZMod p] W1 :=
    Submodule.linearProjOfIsCompl W1 W0 hcompl.symm
  let ℓ : Matrix (Fin n) (Fin n) (ZMod p) →ₗ[ZMod p] ZMod p := (b1.coord idx).comp p1
  have hℓ_b : ∀ k, ℓ (b k) = 0 := fun k => by
    change (b1.coord idx) (p1 (b k)) = 0
    have hmem : b k ∈ W0 := Submodule.subset_span (Set.mem_range_self k)
    have h0 : p1 (b k) = 0 := Submodule.linearProjOfIsCompl_apply_right hcompl.symm ⟨b k, hmem⟩
    rw [h0, map_zero]
  have hℓ_b1 : ∀ j, ℓ (b1 j).val = if j = idx then 1 else 0 := fun j => by
    change (b1.coord idx) (p1 (b1 j).val) = _
    have h1 : p1 (b1 j).val = b1 j := Submodule.linearProjOfIsCompl_apply_left hcompl.symm (b1 j)
    rw [h1, Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases hji : j = idx <;> simp [hji]
  have h0 := hvan_b ℓ hℓ_b
  have hev_eq : ∀ M : Matrix (Fin n) (Fin n) (ZMod p),
      ∑ i : Fin n, ∑ j : Fin n, (ZMod.castHom (dvd_refl p) E (ℓ (Matrix.single i j (1 : ZMod p)))) *
        ZMod.castHom (dvd_refl p) E (M i j) = ZMod.castHom (dvd_refl p) E (ℓ M) := fun M => by
    have hM : M = ∑ i : Fin n, ∑ j : Fin n, (M i j) • Matrix.single i j (1 : ZMod p) := by
      ext a c
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ c) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => by simp [hi]
      · intro h; exact absurd (Finset.mem_univ a) h
    conv_rhs => rw [hM, map_sum]
    simp only [map_sum, map_smul, smul_eq_mul, map_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hdecomp] at h0
  simp_rw [Matrix.add_apply, mul_add, Finset.sum_add_distrib] at h0
  have h0_part1 : ∑ i : Fin n, ∑ j : Fin n,
      ZMod.castHom (dvd_refl p) E (ℓ (Matrix.single i j (1 : ZMod p))) *
        (∑ k : Fin m, c k • bE k) i j = 0 := by
    have hstep : ∀ i j : Fin n,
        ZMod.castHom (dvd_refl p) E (ℓ (Matrix.single i j (1 : ZMod p))) *
          (∑ k : Fin m, c k • bE k) i j =
        ∑ k : Fin m, c k * (ZMod.castHom (dvd_refl p) E (ℓ (Matrix.single i j (1 : ZMod p))) *
          ZMod.castHom (dvd_refl p) E (b k i j)) := fun i j => by
      rw [Matrix.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by simp only [Matrix.smul_apply, smul_eq_mul, bE, Matrix.map_apply]; ring
    simp_rw [hstep]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp_rw [← Finset.mul_sum]
    rw [hev_eq (b k), hℓ_b k, map_zero, mul_zero]
  rw [h0_part1, zero_add] at h0
  have h0_part2 : ∑ i : Fin n, ∑ j : Fin n,
      ZMod.castHom (dvd_refl p) E (ℓ (Matrix.single i j (1 : ZMod p))) *
        (d.sum fun j0 a => a • (b1 j0).val.map (ZMod.castHom (dvd_refl p) E)) i j = d idx := by
    have hstep : ∀ i j : Fin n,
        ZMod.castHom (dvd_refl p) E (ℓ (Matrix.single i j (1 : ZMod p))) *
          (d.sum fun j0 a => a • (b1 j0).val.map (ZMod.castHom (dvd_refl p) E)) i j =
        ∑ j0 ∈ d.support, d j0 * (ZMod.castHom (dvd_refl p) E (ℓ (Matrix.single i j (1 : ZMod p))) *
          ZMod.castHom (dvd_refl p) E ((b1 j0).val i j)) := fun i j => by
      rw [Finsupp.sum, Matrix.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j0 _ => by simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]; ring
    simp_rw [hstep]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    have hterm : ∀ j0 ∈ d.support,
        ∑ i : Fin n, ∑ j : Fin n, d j0 *
          (ZMod.castHom (dvd_refl p) E (ℓ (Matrix.single i j (1 : ZMod p))) *
            ZMod.castHom (dvd_refl p) E ((b1 j0).val i j)) =
        if j0 = idx then d j0 else 0 := fun j0 _ => by
      simp_rw [← Finset.mul_sum]
      rw [hev_eq (b1 j0).val, hℓ_b1 j0]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [Finsupp.mem_support_iff.mpr hidx]
  exact hidx (h0_part2.symm.trans h0)

private lemma van_of_zmod_basis (p n m : ℕ) [Fact p.Prime]
    {S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ)}
    (K1F : IntermediateField (ZMod p) (AlgebraicClosure (ZMod p)))
    (G0 : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure (ZMod p)))ˣ)
    (hG0 : ∀ x, x ∈ G0 ↔ ∀ q ∈ S, eval₂ (Int.castRingHom (AlgebraicClosure (ZMod p))) (cdMat x.val x.inv) q = 0)
    (b : Fin m → Matrix (Fin n) (Fin n) (ZMod p))
    (hb_gen : ∀ (ℓ : Matrix (Fin n) (Fin n) (ZMod p) →ₗ[ZMod p] ZMod p),
      (∀ k, ℓ (b k) = 0) →
      ∀ x ∈ G0, ∑ i : Fin n, ∑ j : Fin n,
        (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p)) (ℓ (Matrix.single i j (1 : ZMod p)))) *
          x.val i j = 0)
    (ℓ : Matrix (Fin n) (Fin n) (ZMod p) →ₗ[ZMod p] ZMod p)
    (hℓ : ∀ k, ℓ (b k) = 0)
    (E : Type*) [Field E] [CharP E p] (g : (Matrix (Fin n) (Fin n) E)ˣ)
    (hg : ∀ q ∈ S, eval₂ (Int.castRingHom E) (cdMat g.val g.inv) q = 0) :
    ∑ i : Fin n, ∑ j : Fin n,
      (ZMod.castHom (dvd_refl p) E (ℓ (Matrix.single i j (1 : ZMod p)))) * g.val i j = 0 := by
  let f : MvPolynomial (Bool × Fin n × Fin n) (ZMod p) :=
    ∑ i : Fin n, ∑ j : Fin n, C (ℓ (Matrix.single i j (1 : ZMod p))) * X (true, i, j)
  have hf_G0 : ∀ x ∈ G0, eval₂ (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))) (cdMat x.val x.inv) f = 0 := by
    intro x hx
    have h1 : eval₂ (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))) (cdMat x.val x.inv) f =
        ∑ i : Fin n, ∑ j : Fin n,
          (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p)) (ℓ (Matrix.single i j (1 : ZMod p)))) * x.val i j := by
      simp [f, cdMat, map_sum, map_mul]
    rw [h1]; exact hb_gen ℓ hℓ x hx
  have h1 : eval₂ (ZMod.castHom (dvd_refl p) E) (cdMat g.val g.inv) f =
      ∑ i : Fin n, ∑ j : Fin n,
        (ZMod.castHom (dvd_refl p) E (ℓ (Matrix.single i j (1 : ZMod p)))) * g.val i j := by
    simp [f, cdMat, map_sum, map_mul]
  rw [← h1]
  exact int_eqs_van p n hG0 hf_G0 hg

private lemma finite_field_span_descent (p n : ℕ) [Fact p.Prime]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (K1 : Type) [Field K1] [Fintype K1] [Algebra (ZMod p) K1]
    [Algebra.IsSeparable (ZMod p) K1] [Normal (ZMod p) K1] :
    ∃ (m : ℕ) (b : Fin m → Matrix (Fin n) (Fin n) (ZMod p)),
      LinearIndependent (ZMod p) b ∧
      (∀ k, (b k).map (algebraMap (ZMod p) K1) ∈
        Submodule.span K1 {M : Matrix (Fin n) (Fin n) K1 |
          ∃ g : (Matrix (Fin n) (Fin n) K1)ˣ,
            (∀ q ∈ S, eval₂ (Int.castRingHom K1) (cdMat g.val g.inv) q = 0) ∧ g.val = M}) ∧
      (∀ M ∈ Submodule.span K1 {M : Matrix (Fin n) (Fin n) K1 |
          ∃ g : (Matrix (Fin n) (Fin n) K1)ˣ,
            (∀ q ∈ S, eval₂ (Int.castRingHom K1) (cdMat g.val g.inv) q = 0) ∧ g.val = M},
        M ∈ Submodule.span K1 (Set.range fun k => (b k).map (algebraMap (ZMod p) K1))) := by
  classical
  haveI : IsGalois (ZMod p) K1 := IsGalois.mk
  let G1 : Set (Matrix (Fin n) (Fin n) K1)ˣ :=
    {g | ∀ q ∈ S, eval₂ (Int.castRingHom K1) (cdMat g.val g.inv) q = 0}
  let M1 : Submodule K1 (Matrix (Fin n) (Fin n) K1) :=
    Submodule.span K1 {M | ∃ g ∈ G1, g.val = M}
  have hmap_M1 : ∀ (γ : K1 ≃ₐ[ZMod p] K1) (x : Matrix (Fin n) (Fin n) K1),
      x ∈ M1 → x.map γ.toRingHom ∈ M1 := fun γ x hx => by
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by
        rw [show (a + b).map γ.toRingHom = a.map γ.toRingHom + b.map γ.toRingHom by ext i j; simp]
        exact M1.add_mem ha hb)
      (fun c a _ ha => by
        rw [show (c • a).map γ.toRingHom = γ c • a.map γ.toRingHom by ext i j; simp]
        exact M1.smul_mem _ ha) hx
    rintro _ ⟨g, hg, rfl⟩
    let g' : (Matrix (Fin n) (Fin n) K1)ˣ :=
      ⟨g.val.map γ.toRingHom, g.inv.map γ.toRingHom,
        Matrix.ext fun i j => by
          have h : (g.val * g.inv) i j = (1 : Matrix (Fin n) (Fin n) K1) i j :=
            congrArg (fun M => M i j) g.val_inv
          have h2 := congrArg γ.toRingHom h
          rw [Matrix.mul_apply, map_sum] at h2
          simp only [map_mul, Matrix.mul_apply, Matrix.map_apply] at h2 ⊢
          by_cases hij : i = j
          · subst hij; simpa [Matrix.one_apply_eq] using h2
          · simpa [Matrix.one_apply_ne hij] using h2,
        Matrix.ext fun i j => by
          have h : (g.inv * g.val) i j = (1 : Matrix (Fin n) (Fin n) K1) i j :=
            congrArg (fun M => M i j) g.inv_val
          have h2 := congrArg γ.toRingHom h
          rw [Matrix.mul_apply, map_sum] at h2
          simp only [map_mul, Matrix.mul_apply, Matrix.map_apply] at h2 ⊢
          by_cases hij : i = j
          · subst hij; simpa [Matrix.one_apply_eq] using h2
          · simpa [Matrix.one_apply_ne hij] using h2⟩
    have hg' : g' ∈ G1 := fun q hq => by
      have h0 : γ.toRingHom (eval₂ (Int.castRingHom K1) (cdMat g.val g.inv) q) = 0 := by
        change γ _ = 0; rw [hg q hq, map_zero]
      rw [hom_eval₂] at h0
      have hcomp : γ.toRingHom.comp (Int.castRingHom K1) = Int.castRingHom K1 := RingHom.ext_int _ _
      have hcd : (fun i => γ.toRingHom (cdMat g.val g.inv i)) = cdMat g'.val g'.inv :=
        funext fun ⟨bl, i, j⟩ => by cases bl <;> rfl
      rw [hcomp, hcd] at h0; exact h0
    exact Submodule.subset_span ⟨g', hg', rfl⟩
  let ρ : (K1 ≃ₐ[ZMod p] K1) →* (M1 ≃ₗ[ZMod p] M1) :=
    { toFun := fun γ =>
        { toFun := fun M => ⟨M.val.map γ.toRingHom, hmap_M1 γ M.val M.property⟩
          map_add' := fun a b => Subtype.ext (Matrix.ext fun i j => map_add γ.toRingHom _ _)
          map_smul' := fun c a => Subtype.ext (Matrix.ext fun i j => by
            change γ (c • a.val i j) = c • γ (a.val i j)
            rw [Algebra.smul_def, Algebra.smul_def, map_mul, γ.commutes])
          invFun := fun M => ⟨M.val.map γ.symm.toRingHom, hmap_M1 γ.symm M.val M.property⟩
          left_inv := fun a => Subtype.ext (Matrix.ext fun i j => γ.symm_apply_apply (a.val i j))
          right_inv := fun a => Subtype.ext (Matrix.ext fun i j => γ.apply_symm_apply (a.val i j)) }
      map_one' := LinearEquiv.ext fun a => Subtype.ext (Matrix.ext fun i j => rfl)
      map_mul' := fun g h => LinearEquiv.ext fun a => Subtype.ext (Matrix.ext fun i j => rfl) }
  have hsemi : ∀ γ c (v : M1), ρ γ (c • v) = (γ c) • ρ γ v := fun γ c v =>
    Subtype.ext (Matrix.ext fun i j => map_mul γ.toRingHom c (v.val i j))
  obtain ⟨m, eK, he_fix, he_li, he_span, _⟩ := galois_descent_basis ρ hsemi
  have hmem_base : ∀ k i j, ∃ c : ZMod p, algebraMap (ZMod p) K1 c = (eK k).val i j := fun k i j => by
    have hm : (eK k).val i j ∈ IntermediateField.fixedField (⊤ : Subgroup (K1 ≃ₐ[ZMod p] K1)) :=
      fun ⟨γ, _⟩ => congrArg (fun M : M1 => M.val i j) (he_fix k γ)
    rw [IsGalois.fixedField_top] at hm
    exact hm
  choose bEntry hbEntry using hmem_base
  let b : Fin m → Matrix (Fin n) (Fin n) (ZMod p) := fun k => Matrix.of fun i j => bEntry k i j
  have hb_map : ∀ k, (b k).map (algebraMap (ZMod p) K1) = (eK k).val := fun k => by
    ext i j; exact hbEntry k i j
  have hb_li : LinearIndependent (ZMod p) b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hcK : ∑ l : Fin m, (algebraMap (ZMod p) K1 (c l)) • eK l = 0 := by
      apply Subtype.ext; ext i j
      have := congrArg (fun M : Matrix (Fin n) (Fin n) (ZMod p) => M i j) hc
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
      have h1 := congrArg (algebraMap (ZMod p) K1) this
      simp only [map_sum, map_mul, map_zero] at h1
      rw [Submodule.coe_sum]
      simp only [Matrix.sum_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      calc ∑ l : Fin m, algebraMap (ZMod p) K1 (c l) * (eK l).val i j
          = ∑ l : Fin m, algebraMap (ZMod p) K1 (c l) * algebraMap (ZMod p) K1 (bEntry l i j) :=
            Finset.sum_congr rfl fun l _ => by rw [hbEntry l i j]
        _ = 0 := h1
    have h0 := Fintype.linearIndependent_iff.mp he_li _ hcK k
    exact (algebraMap (ZMod p) K1).injective (by simpa using h0)
  refine ⟨m, b, hb_li, fun k => by rw [hb_map k]; exact (eK k).property, fun M hM => ?_⟩
  have hmem : (⟨M, hM⟩ : M1) ∈ Submodule.span K1 (Set.range eK) := by rw [he_span]; trivial
  have hpull : ∀ x : M1, x ∈ Submodule.span K1 (Set.range eK) →
      x.val ∈ Submodule.span K1 (Set.range fun k => (b k).map (algebraMap (ZMod p) K1)) := fun x hx => by
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun a c _ _ ha hb => Submodule.add_mem _ ha hb)
      (fun c a _ ha => Submodule.smul_mem _ c ha) hx
    rintro _ ⟨k, rfl⟩
    rw [← hb_map k]
    exact Submodule.subset_span ⟨k, rfl⟩
  exact hpull ⟨M, hM⟩ hmem

/-- Construct a `ZMod p`-basis `b : Fin m → Matrix (Fin n) (Fin n) (ZMod p)` spanning the
linear span of `G(K₀)` (hence containing `G(B)` and `G(E)` for every char-`p` field `E`),
together with a finite field `K₁ ⊆ AlgebraicClosure (ZMod p)` over which `G(K₁)` spans `b`. -/
lemma zmod_span_basis (p n : ℕ) [Fact p.Prime]
    {S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ)}
    {B : Type} [Field B] [CharP B p] [IsAlgClosed B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S, eval₂ (Int.castRingHom B) (cdMat g.val g.inv) q = 0) :
    letI : Algebra (ZMod p) B := ZMod.algebra B p
    ∃ (m : ℕ) (b : Fin m → Matrix (Fin n) (Fin n) (ZMod p))
      (K₁ : Type) (_ : Field K₁) (_ : Fintype K₁) (_ : Algebra (ZMod p) K₁)
      (_ : Algebra.IsSeparable (ZMod p) K₁) (_ : Normal (ZMod p) K₁),
      LinearIndependent (ZMod p) b ∧
      (∀ k, b k ∈ Submodule.span (ZMod p)
        (Set.range fun _ : Unit => (0 : Matrix (Fin n) (Fin n) (ZMod p))) ∨ True) ∧
      (∀ g : (Matrix (Fin n) (Fin n) K₁)ˣ, True) ∧
      (∀ (E : Type*) [Field E] [CharP E p] (g : (Matrix (Fin n) (Fin n) E)ˣ),
        (∀ q ∈ S, eval₂ (Int.castRingHom E) (cdMat g.val g.inv) q = 0) →
        g.val ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E)) ∧
        g.inv ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E))) ∧
      (∀ k, (b k).map (algebraMap (ZMod p) K₁) ∈
        Submodule.span K₁ {M : Matrix (Fin n) (Fin n) K₁ |
          ∃ g : (Matrix (Fin n) (Fin n) K₁)ˣ,
            (∀ q ∈ S, eval₂ (Int.castRingHom K₁) (cdMat g.val g.inv) q = 0) ∧ g.val = M}) := by
  classical
  let K0 := AlgebraicClosure (ZMod p)
  let G0 : Subgroup (Matrix (Fin n) (Fin n) K0)ˣ :=
    { carrier := {g | ∀ q ∈ S, eval₂ (Int.castRingHom K0) (cdMat g.val g.inv) q = 0}
      one_mem' := fun q hq => by
        letI : Algebra (ZMod p) B := ZMod.algebra B p
        have := (eqsSubgroup p n hS K0).one_mem
        exact this q hq
      mul_mem' := fun {x y} hx hy => (eqsSubgroup p n hS K0).mul_mem hx hy
      inv_mem' := fun {x} hx => (eqsSubgroup p n hS K0).inv_mem hx }
  let M0 : Submodule K0 (Matrix (Fin n) (Fin n) K0) :=
    Submodule.span K0 {M | ∃ g ∈ G0, g.val = M}
  -- Pick a finite subset of G0 spanning M0.
  have hfin_span : ∃ (k : ℕ) (u : Fin k → (Matrix (Fin n) (Fin n) K0)ˣ),
      (∀ i, u i ∈ G0) ∧ Submodule.span K0 (Set.range fun i => (u i).val) = M0 := by
    have hfg : M0.FG := IsNoetherian.noetherian M0
    obtain ⟨T, hT⟩ := hfg
    -- Express each t ∈ T as a finite linear combination of elements of G0.
    have hex : ∀ t ∈ T, ∃ s : Finset (Matrix (Fin n) (Fin n) K0),
        (∀ x ∈ s, ∃ g ∈ G0, g.val = x) ∧ t ∈ Submodule.span K0 (s : Set _) := fun t ht => by
      have hm : t ∈ M0 := hT ▸ Submodule.subset_span ht
      refine Submodule.span_induction ?_ ⟨∅, by simp, Submodule.zero_mem _⟩
        (fun a b _ _ ha hb => by
          obtain ⟨sa, hsa, hta⟩ := ha
          obtain ⟨sb, hsb, htb⟩ := hb
          exact ⟨sa ∪ sb, fun x hx => (Finset.mem_union.mp hx).elim (hsa x) (hsb x),
            Submodule.add_mem _ (Submodule.span_mono (by simp) hta) (Submodule.span_mono (by simp) htb)⟩)
        (fun c a _ ha => by
          obtain ⟨sa, hsa, hta⟩ := ha
          exact ⟨sa, hsa, Submodule.smul_mem _ c hta⟩) hm
      rintro _ ⟨g, hg, rfl⟩
      exact ⟨{g.val}, by simp; exact ⟨g, hg, rfl⟩, Submodule.subset_span (by simp)⟩
    choose fs hfs hts using fun t : T => hex t.val t.property
    let Sfin : Finset (Matrix (Fin n) (Fin n) K0) := Finset.univ.biUnion fs
    let e := Sfin.equivFin
    have hmem : ∀ i : Fin Sfin.card, ∃ g ∈ G0, g.val = (e.symm i).val := fun i => by
      obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp (e.symm i).property
      exact hfs t _ ht
    choose u huG huval using hmem
    refine ⟨Sfin.card, u, huG, le_antisymm ?_ ?_⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨u i, huG i, rfl⟩
    · rw [← hT]; refine Submodule.span_le.mpr fun t ht => ?_
      refine Submodule.span_mono ?_ (hts ⟨t, ht⟩)
      intro x hx
      have hxS : x ∈ Sfin := Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, hx⟩
      exact ⟨e ⟨x, hxS⟩, by simpa using huval (e ⟨x, hxS⟩)⟩
  obtain ⟨k, u, huG, huSpan⟩ := hfin_span
  -- Finite intermediate field K₁ ⊆ K₀ containing all entries of u i and (u i)⁻¹.
  let gens : Finset K0 := Finset.univ.biUnion fun i =>
    Finset.univ.biUnion fun a => Finset.univ.image fun b => (u i).val a b
  let gens' : Finset K0 := Finset.univ.biUnion fun i =>
    Finset.univ.biUnion fun a => Finset.univ.image fun b => (u i).inv a b
  let K1F : IntermediateField (ZMod p) K0 := IntermediateField.adjoin (ZMod p) ((gens ∪ gens' : Finset K0) : Set K0)
  haveI : FiniteDimensional (ZMod p) K1F :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  haveI : Finite K1F := Module.finite_of_finite (ZMod p)
  letI : Fintype K1F := Fintype.ofFinite K1F
  haveI : Algebra.IsSeparable (ZMod p) K1F := inferInstance
  haveI : Normal (ZMod p) K1F := finiteField_normal p K1F
  obtain ⟨m, b, hb_li, hb_K1, hb_span_K1⟩ := finite_field_span_descent p n S K1F
  -- Show every functional vanishing on b vanishes on G0, hence on G(E) for every char-p field E!
  have hb_gen : ∀ (ℓ : Matrix (Fin n) (Fin n) (ZMod p) →ₗ[ZMod p] ZMod p),
      (∀ k, ℓ (b k) = 0) →
      ∀ x ∈ G0, ∑ i : Fin n, ∑ j : Fin n,
        (ZMod.castHom (dvd_refl p) K0 (ℓ (Matrix.single i j (1 : ZMod p)))) * x.val i j = 0 := by
    intro ℓ hℓ x hx
    have hx_in : x.val ∈ Submodule.span K0 (Set.range fun i => (u i).val) := by
      rw [huSpan]; exact Submodule.subset_span ⟨x, hx, rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun a c _ _ ha hc => by
        simp_rw [Matrix.add_apply, mul_add, Finset.sum_add_distrib, ha, hc, add_zero])
      (fun c a _ ha => by
        have hpull : ∑ i : Fin n, ∑ j : Fin n,
            ZMod.castHom (dvd_refl p) K0 (ℓ (Matrix.single i j (1 : ZMod p))) * (c * a i j) =
            c * ∑ i : Fin n, ∑ j : Fin n,
              ZMod.castHom (dvd_refl p) K0 (ℓ (Matrix.single i j (1 : ZMod p))) * a i j := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        change ∑ i : Fin n, ∑ j : Fin n, _ * (c * a i j) = 0
        rw [hpull, ha, mul_zero]) hx_in
    rintro _ ⟨i0, rfl⟩
    have hu_in_K1 : ∀ a b, (u i0).val a b ∈ K1F ∧ (u i0).inv a b ∈ K1F := fun a b =>
      ⟨IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩⟩))),
       IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩⟩)))⟩
    let u1 : (Matrix (Fin n) (Fin n) K1F)ˣ :=
      ⟨Matrix.of fun a b => ⟨(u i0).val a b, (hu_in_K1 a b).1⟩,
       Matrix.of fun a b => ⟨(u i0).inv a b, (hu_in_K1 a b).2⟩,
       Matrix.ext fun a b => Subtype.ext (by
         have h := congrArg (fun M : Matrix (Fin n) (Fin n) K0 => M a b) (u i0).val_inv
         by_cases hab : a = b
         · subst hab; simpa [Matrix.mul_apply, Matrix.one_apply_eq] using h
         · simpa [Matrix.mul_apply, Matrix.one_apply_ne hab] using h),
       Matrix.ext fun a b => Subtype.ext (by
         have h := congrArg (fun M : Matrix (Fin n) (Fin n) K0 => M a b) (u i0).inv_val
         by_cases hab : a = b
         · subst hab; simpa [Matrix.mul_apply, Matrix.one_apply_eq] using h
         · simpa [Matrix.mul_apply, Matrix.one_apply_ne hab] using h)⟩
    have hu1_G1 : ∀ q ∈ S, eval₂ (Int.castRingHom K1F) (cdMat u1.val u1.inv) q = 0 := fun q hq => by
      have h0 := huG i0 q hq
      have hK1 : K1F.val.toRingHom (eval₂ (Int.castRingHom K1F) (cdMat u1.val u1.inv) q) = 0 := by
        rw [hom_eval₂]
        convert h0 using 2
        · exact RingHom.ext_int _ _
        · funext ⟨bl, a, b⟩; cases bl <;> rfl
      exact K1F.val.injective (by simpa using hK1)
    have hu1_b : u1.val ∈ Submodule.span K1F (Set.range fun k => (b k).map (algebraMap (ZMod p) K1F)) :=
      hb_span_K1 u1.val (Submodule.subset_span ⟨u1, hu1_G1, rfl⟩)
    have hvan_K1 : ∀ z ∈ Submodule.span K1F (Set.range fun k => (b k).map (algebraMap (ZMod p) K1F)),
        ∑ i : Fin n, ∑ j : Fin n,
          (ZMod.castHom (dvd_refl p) K1F (ℓ (Matrix.single i j (1 : ZMod p)))) * z i j = 0 := by
      intro z hz
      refine Submodule.span_induction ?_ (by simp)
        (fun a c _ _ ha hc => by
          simp_rw [Matrix.add_apply, mul_add, Finset.sum_add_distrib, ha, hc, add_zero])
        (fun c a _ ha => by
          have hpull : ∑ i : Fin n, ∑ j : Fin n,
              ZMod.castHom (dvd_refl p) K1F (ℓ (Matrix.single i j (1 : ZMod p))) * (c * a i j) =
              c * ∑ i : Fin n, ∑ j : Fin n,
                ZMod.castHom (dvd_refl p) K1F (ℓ (Matrix.single i j (1 : ZMod p))) * a i j := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          change ∑ i : Fin n, ∑ j : Fin n, _ * (c * a i j) = 0
          rw [hpull, ha, mul_zero]) hz
      rintro _ ⟨l, rfl⟩
      have h0 : ℓ (b l) = 0 := hℓ l
      have hb_exp : b l = ∑ i : Fin n, ∑ j : Fin n, (b l i j) • Matrix.single i j (1 : ZMod p) := by
        ext a c
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single c]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ c) h
        · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hb_exp, map_sum] at h0
      simp only [map_sum, map_smul, smul_eq_mul] at h0
      have h1 := congrArg (ZMod.castHom (dvd_refl p) K1F) h0
      simp only [map_sum, map_mul, map_zero] at h1
      have hcast : ∀ c : ZMod p, ZMod.castHom (dvd_refl p) K1F c = algebraMap (ZMod p) K1F c :=
        congrFun (congrArg DFunLike.coe (RingHom.ext_zmod _ _))
      calc ∑ i : Fin n, ∑ j : Fin n,
              ZMod.castHom (dvd_refl p) K1F (ℓ (Matrix.single i j (1 : ZMod p))) *
                ((b l).map (algebraMap (ZMod p) K1F)) i j
          = ∑ i : Fin n, ∑ j : Fin n,
              ZMod.castHom (dvd_refl p) K1F (b l i j) *
                ZMod.castHom (dvd_refl p) K1F (ℓ (Matrix.single i j (1 : ZMod p))) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [Matrix.map_apply, ← hcast, mul_comm]
        _ = 0 := h1
    have hval := congrArg K1F.val (hvan_K1 _ hu1_b)
    simp only [map_sum, map_mul, map_zero] at hval
    convert hval using 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (· * (u i0).val i j)
      (congrFun (congrArg DFunLike.coe (RingHom.ext_zmod
        (ZMod.castHom (dvd_refl p) K0)
        (K1F.val.toRingHom.comp (ZMod.castHom (dvd_refl p) K1F)))) _)
  refine ⟨m, b, K1F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hb_li, fun _ => Or.inr trivial, fun _ => trivial, ?_, hb_K1⟩
  intro E _ _ g hg
  exact ⟨span_mem_of_zmod_basis p n m hb_li E g
      (fun ℓ hℓ => van_of_zmod_basis p n m K1F G0 (fun _ => Iff.rfl) b hb_gen ℓ hℓ E g hg),
    span_mem_of_zmod_basis p n m hb_li E g⁻¹
      (fun ℓ hℓ => van_of_zmod_basis p n m K1F G0 (fun _ => Iff.rfl) b hb_gen ℓ hℓ E g⁻¹
        ((eqsSubgroup p n hS E).inv_mem hg))⟩

end ZModSpan

end ICCDL
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from the verified Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterOfHv2.
   The root and tangent-space arguments here use the common SatakeData interface. -/

noncomputable section
namespace ICCDL
open MvPolynomial
open scoped Matrix

section PivotAndSplitting

/-- Any `s × N` matrix over a field with linearly independent rows has an invertible `s × s`
column submatrix. -/
lemma exists_pivot_cols {F : Type*} [Field F] {s N : ℕ}
    (J : Matrix (Fin s) (Fin N) F)
    (hli : LinearIndependent F (fun i : Fin s => fun j : Fin N => J i j)) :
    ∃ (r : ℕ) (e : (Fin r ⊕ Fin s) ≃ Fin N),
      IsUnit (Matrix.of fun i j : Fin s => J i (e (Sum.inr j))).det := by
  classical
  let cols : Set (Fin s → F) := Set.range fun j : Fin N => fun i : Fin s => J i j
  have hspan : Submodule.span F cols = ⊤ := by
    apply eq_top_iff.mpr
    by_contra hne
    let W := Submodule.span F cols
    let bW := Module.Basis.ofVectorSpace F (W →ₗ[F] F)
    obtain ⟨v0, _, hv0⟩ := SetLike.exists_of_lt
      (lt_of_le_of_ne (le_top : W ≤ ⊤) (fun h => hne h.ge))
    let q := W.mkQ
    let bQ := Module.Basis.ofVectorSpace F ((Fin s → F) ⧸ W)
    have hex : ∃ idx, bQ.repr (q v0) idx ≠ 0 := by
      by_contra! hall
      have h0 : q v0 = 0 := by
        rw [← bQ.linearCombination_repr (q v0), show bQ.repr (q v0) = 0 from Finsupp.ext hall, map_zero]
      exact hv0 ((Submodule.Quotient.mk_eq_zero W).mp h0)
    obtain ⟨idx, hidx⟩ := hex
    let φ : (Fin s → F) →ₗ[F] F := (bQ.coord idx).comp q
    let c : Fin s → F := fun i => φ (Pi.single i 1)
    have hφ_eq : ∀ v : Fin s → F, φ v = ∑ i : Fin s, c i * v i := fun v => by
      have hv : v = ∑ i : Fin s, (v i) • Pi.single i (1 : F) := by
        funext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hrel : ∑ i : Fin s, c i • (fun j : Fin N => J i j) = 0 := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hφ_eq]
      change (bQ.coord idx) (q (fun i => J i j)) = 0
      rw [show q (fun i => J i j) = 0 from
        (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨j, rfl⟩), map_zero]
    have hc0 : ∀ i, c i = 0 := Fintype.linearIndependent_iff.mp hli c hrel
    apply hidx
    change φ v0 = 0
    rw [hφ_eq]; simp [hc0]
  obtain ⟨B, hB_sub, hspanB, hliB⟩ := exists_linearIndependent F cols
  have hB_span : Submodule.span F B = ⊤ := hspanB.symm ▸ hspan
  let bB : Module.Basis B F (Fin s → F) := Module.Basis.mk hliB (by
    rw [show Set.range (Subtype.val : B → Fin s → F) = B from Subtype.range_coe, hB_span])
  haveI : Finite B := Set.finite_coe_iff.mpr ((Set.finite_range _).subset hB_sub)
  haveI : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B = s := by
    have := Module.finrank_eq_card_basis bB
    rw [Module.finrank_pi] at this
    simpa using this.symm
  let eB : Fin s ≃ B := Fintype.equivFinOfCardEq hcard |>.symm
  have hcol_of : ∀ a : Fin s, ∃ j : Fin N, (fun i => J i j) = (eB a).val :=
    fun a => hB_sub (eB a).property
  choose piv hpiv using hcol_of
  have hpiv_inj : Function.Injective piv := fun a1 a2 he => by
    have h1 : (eB a1).val = (eB a2).val := by rw [← hpiv a1, ← hpiv a2, he]
    exact eB.injective (Subtype.ext h1)
  let S_piv : Finset (Fin N) := Finset.univ.image piv
  let S_comp : Finset (Fin N) := S_pivᶜ
  have hcomp_card : S_comp.card = N - s := by
    have h1 : S_piv.card = s := by
      rw [Finset.card_image_of_injective _ hpiv_inj, Finset.card_fin]
    have h2 : S_comp.card = Fintype.card (Fin N) - S_piv.card := Finset.card_compl S_piv
    rw [Fintype.card_fin, h1] at h2; exact h2
  let eComp : Fin (N - s) ≃ S_comp :=
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hcomp_card)).symm
  let e : (Fin (N - s) ⊕ Fin s) ≃ Fin N :=
    { toFun := Sum.elim (fun i => (eComp i).val) piv
      invFun := fun j =>
        if h : j ∈ S_piv then Sum.inr (Classical.choose (Finset.mem_image.mp h))
        else Sum.inl (eComp.symm ⟨j, Finset.mem_compl.mpr h⟩)
      left_inv := fun x => by
        cases x with
        | inl i =>
          have hnm : (eComp i).val ∉ S_piv := Finset.mem_compl.mp (eComp i).property
          simp [hnm]
        | inr a =>
          have hm : piv a ∈ S_piv := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
          change (if h : piv a ∈ S_piv then Sum.inr (Classical.choose (Finset.mem_image.mp h))
            else Sum.inl (eComp.symm ⟨piv a, Finset.mem_compl.mpr h⟩)) = Sum.inr a
          rw [dif_pos hm]
          exact congrArg (Sum.inr : Fin s → Fin (N - s) ⊕ Fin s)
            (hpiv_inj (Classical.choose_spec (Finset.mem_image.mp hm)).2)
      right_inv := fun j => by
        by_cases h : j ∈ S_piv
        · simp only [dif_pos h, Sum.elim_inr]
          exact (Classical.choose_spec (Finset.mem_image.mp h)).2
        · simp [h] }
  refine ⟨N - s, e, ?_⟩
  let M : Matrix (Fin s) (Fin s) F := Matrix.of fun i j => J i (piv j)
  change IsUnit M.det
  rw [← Matrix.isUnit_iff_isUnit_det]
  have hcol_li : LinearIndependent F (fun j : Fin s => fun i : Fin s => M i j) := by
    have : (fun j : Fin s => fun i : Fin s => M i j) = (fun j : Fin s => (eB j).val) :=
      funext fun j => hpiv j
    rw [this]
    exact hliB.comp (fun j => eB j) eB.injective
  let fM : (Fin s → F) →ₗ[F] (Fin s → F) := Matrix.mulVecLin M
  have hker : LinearMap.ker fM = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hsum : ∑ j : Fin s, (v j) • (fun i : Fin s => M i j) = 0 := by
      funext i
      have := congrFun hv i
      simpa [fM, Matrix.mulVec, dotProduct, mul_comm] using this
    exact funext fun j => Fintype.linearIndependent_iff.mp hcol_li v hsum j
  have hsurj : Function.Surjective fM :=
    LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)
  let eqv := LinearEquiv.ofBijective fM ⟨LinearMap.ker_eq_bot.mp hker, hsurj⟩
  let Minv : Matrix (Fin s) (Fin s) F := LinearMap.toMatrix' eqv.symm.toLinearMap
  have hMinv : Matrix.toLin' Minv = eqv.symm.toLinearMap := Matrix.toLin'_toMatrix' _
  have hmul1 : M * Minv = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, hMinv]
    exact LinearMap.ext fun v => eqv.apply_symm_apply v
  have hmul2 : Minv * M = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, hMinv]
    exact LinearMap.ext fun v => eqv.symm_apply_apply v
  exact ⟨⟨M, Minv, hmul1, hmul2⟩, rfl⟩

private lemma mem_L_of_fixingSubgroup (p : ℕ) [Fact p.Prime]
    {F : Type} [Field F] [CharP F p]
    {L : IntermediateField F (AlgebraicClosure F)}
    [FiniteDimensional F L] [IsGalois F L]
    (hL_leS : L ≤ separableClosure F (AlgebraicClosure F))
    {x : AlgebraicClosure F} (hx : IsSeparable F x)
    (hfix : ∀ h ∈ L.fixingSubgroup, h x = x) : x ∈ L := by
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  let Lx : IntermediateField F B := IntermediateField.adjoin F {x}
  haveI : FiniteDimensional F Lx :=
    IntermediateField.finiteDimensional_adjoin fun y hy => by
      rw [Set.mem_singleton_iff.mp hy]; exact (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let LxN : IntermediateField F B := IntermediateField.normalClosure F Lx B
  haveI : FiniteDimensional F LxN := inferInstance
  haveI : Normal F LxN := inferInstance
  have hLx_sep : Algebra.IsSeparable F Lx := by
    have hLx_le : Lx ≤ separableClosure F B :=
      IntermediateField.adjoin_le_iff.mpr fun y hy => by
        rw [Set.mem_singleton_iff.mp hy]; exact mem_separableClosure_iff.mpr hx
    exact ⟨fun y => by
      have := mem_separableClosure_iff.mp (hLx_le y.property)
      change (minpoly F y).Separable
      rwa [← minpoly.algHom_eq Lx.val Lx.val.injective y]⟩
  have hLxN_leS : LxN ≤ separableClosure F B := by
    dsimp only [LxN, IntermediateField.normalClosure]
    refine iSup_le fun f => ?_
    rintro _ ⟨y, rfl⟩
    have hy_sep : IsSeparable F y.val := by
      have := Algebra.IsSeparable.isSeparable F y
      change (minpoly F y).Separable at this
      rwa [← minpoly.algHom_eq Lx.val Lx.val.injective y] at this
    have hmp : minpoly F (f y) = minpoly F y.val :=
      (minpoly.algHom_eq f f.injective y).trans (minpoly.algHom_eq Lx.val Lx.val.injective y).symm
    exact mem_separableClosure_iff.mpr (by change (minpoly F (f y)).Separable; rwa [hmp])
  let L' : IntermediateField F B := L ⊔ LxN
  haveI : FiniteDimensional F L' := inferInstance
  haveI : Normal F L' := inferInstance
  have hL'_leS : L' ≤ separableClosure F B := sup_le hL_leS hLxN_leS
  haveI : Algebra.IsSeparable F L' := ⟨fun y => by
    have := mem_separableClosure_iff.mp (hL'_leS y.property)
    change (minpoly F y).Separable
    rwa [← minpoly.algHom_eq L'.val L'.val.injective y]⟩
  haveI : IsGalois F L' := IsGalois.mk
  let L_in_L' : IntermediateField F L' :=
    { carrier := {y | y.val ∈ L}
      mul_mem' := fun ha hb => L.mul_mem ha hb
      one_mem' := L.one_mem, add_mem' := fun ha hb => L.add_mem ha hb
      zero_mem' := L.zero_mem
      inv_mem' := fun _ ha => L.inv_mem ha
      algebraMap_mem' := fun c => L.algebraMap_mem c }
  have hx_L' : x ∈ L' := (le_sup_right : LxN ≤ L')
    ((IntermediateField.le_normalClosure Lx) (IntermediateField.subset_adjoin F {x} (Set.mem_singleton x)))
  have hmem_fix : (⟨x, hx_L'⟩ : L') ∈ IntermediateField.fixedField L_in_L'.fixingSubgroup := by
    intro ⟨h, hh⟩
    let h' : Γ := AlgEquiv.liftNormal h B
    have hL_m : h' ∈ L.fixingSubgroup := fun ⟨y, hy⟩ => by
      have hyL' : y ∈ L' := (le_sup_left : L ≤ L') hy
      have h1 : h ⟨y, hyL'⟩ = ⟨y, hyL'⟩ := hh ⟨⟨y, hyL'⟩, hy⟩
      have h2 : h' y = (h ⟨y, hyL'⟩).val := AlgEquiv.liftNormal_commutes h B ⟨y, hyL'⟩
      exact h2.trans (congrArg Subtype.val h1)
    have h3 := hfix h' hL_m
    have h4 : h' x = (h ⟨x, hx_L'⟩).val := AlgEquiv.liftNormal_commutes h B ⟨x, hx_L'⟩
    exact Subtype.ext (h4.symm.trans h3)
  rw [IsGalois.fixedField_fixingSubgroup L_in_L'] at hmem_fix
  exact hmem_fix

private lemma normal_finite_image (p : ℕ) [Fact p.Prime]
    {F : Type} [Field F] [CharP F p] [CharP (AlgebraicClosure F) p]
    {K₁ : Type} [Field K₁] [Fintype K₁] [Algebra (ZMod p) K₁]
    (ιK1 : letI : Algebra (ZMod p) (AlgebraicClosure F) := ZMod.algebra (AlgebraicClosure F) p
      K₁ →ₐ[ZMod p] AlgebraicClosure F) :
    let B := AlgebraicClosure F
    let K1B : IntermediateField F B := IntermediateField.adjoin F (Set.range ιK1)
    FiniteDimensional F K1B ∧ Normal F K1B ∧ K1B ≤ separableClosure F B := by
  classical
  let B := AlgebraicClosure F
  letI : Algebra (ZMod p) B := ZMod.algebra B p
  let K1B : IntermediateField F B := IntermediateField.adjoin F (Set.range ιK1)
  haveI : FiniteDimensional F K1B :=
    IntermediateField.finiteDimensional_adjoin fun _ _ => (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
  let q : ℕ := Fintype.card K₁
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hf_ne : (Polynomial.X ^ q - Polynomial.X : Polynomial F) ≠ 0 := fun h0 => by
    have := congrArg (fun r => r.coeff q) h0
    simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_X_of_ne_one (show q ≠ 1 by omega)] at this
  have hgen_sep : ∀ a : K₁, Polynomial.aeval (ιK1 a) (Polynomial.X ^ q - Polynomial.X : Polynomial F) = 0 := by
    intro a
    have ha : a ^ q = a := FiniteField.pow_card a
    have h := congrArg ιK1 ha; rw [map_pow] at h
    rw [map_sub, map_pow, Polynomial.aeval_X, h, sub_self]
  have hK1B_norm : Normal F K1B := by
    refine normal_iff.mpr fun x => ⟨(Algebra.IsAlgebraic.isAlgebraic x).isIntegral, ?_⟩
    have hK1B_split : ((Polynomial.X ^ q - Polynomial.X : Polynomial F).map (algebraMap F K1B)).Splits := by
      rw [Polynomial.splits_iff_card_roots]
      have hfK_ne : (Polynomial.X ^ q - Polynomial.X : Polynomial F).map (algebraMap F K1B) ≠ 0 :=
        (Polynomial.map_ne_zero_iff (algebraMap F K1B).injective).mpr hf_ne
      let rset : Finset K1B := Finset.univ.image fun a : K₁ =>
        (⟨ιK1 a, IntermediateField.subset_adjoin F _ ⟨a, rfl⟩⟩ : K1B)
      have hsub : rset.val ≤
          ((Polynomial.X ^ q - Polynomial.X : Polynomial F).map (algebraMap F K1B)).roots := by
        refine (Multiset.le_iff_subset (Finset.nodup rset)).mpr ?_
        intro y hy; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
        rw [Polynomial.mem_roots hfK_ne, Polynomial.IsRoot.def, Polynomial.eval_map,
          Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X]
        apply Subtype.ext
        simpa [map_sub, map_pow, Polynomial.aeval_X] using hgen_sep a
      have hcard1 : rset.card = q := by
        rw [Finset.card_image_of_injective _ fun a1 a2 h =>
          ιK1.injective (congrArg Subtype.val h), Finset.card_univ]
      have hdeg : ((Polynomial.X ^ q - Polynomial.X : Polynomial F).map (algebraMap F K1B)).natDegree = q := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F K1B).injective,
          Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · simp
        · simp; exact hq_gt
      have hle1 : ((Polynomial.X ^ q - Polynomial.X : Polynomial F).map (algebraMap F K1B)).roots.card ≤ q :=
        (Polynomial.card_roots' _).trans hdeg.le
      have hle2 : q ≤ ((Polynomial.X ^ q - Polynomial.X : Polynomial F).map (algebraMap F K1B)).roots.card := by
        calc q = rset.card := hcard1.symm
          _ = rset.val.card := rfl
          _ ≤ _ := Multiset.card_le_card hsub
      rw [hdeg]; exact le_antisymm hle1 hle2
    have hsf : Polynomial.IsSplittingField F K1B (Polynomial.X ^ q - Polynomial.X) := by
      refine ⟨hK1B_split, ?_⟩
      let Ssub : Subalgebra F K1B := Algebra.adjoin F ((Polynomial.X ^ q - Polynomial.X : Polynomial F).rootSet K1B)
      have hgen_mem : ∀ a : K₁,
          (⟨ιK1 a, IntermediateField.subset_adjoin F _ ⟨a, rfl⟩⟩ : K1B) ∈ Ssub := fun a => by
        refine Algebra.subset_adjoin ?_; rw [Polynomial.mem_rootSet]
        refine ⟨hf_ne, Subtype.ext ?_⟩
        simpa [Polynomial.aeval_def, map_sub, map_pow, Polynomial.eval₂_sub,
          Polynomial.eval₂_X_pow, Polynomial.eval₂_X] using hgen_sep a
      have hS_inv : ∀ y : K1B, y ∈ Ssub → y⁻¹ ∈ Ssub := fun y hy => by
        by_cases hy0 : y = 0
        · simp [hy0, Ssub.zero_mem]
        · have hint : IsIntegral F y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
          let mp := minpoly F y
          have hmp0 : mp.coeff 0 ≠ 0 := by
            intro h0; have := minpoly.irreducible hint
            obtain ⟨q0, hq0_eq⟩ := Polynomial.X_dvd_iff.mpr h0
            rcases this.isUnit_or_isUnit hq0_eq with hu | hu
            · exact Polynomial.not_isUnit_X hu
            · have hq0_ne : q0 ≠ 0 := fun hc => by
                rw [hc, mul_zero] at hq0_eq; exact minpoly.ne_zero hint hq0_eq
              have hd : mp.natDegree = 1 := by
                rw [hq0_eq, Polynomial.natDegree_mul Polynomial.X_ne_zero hq0_ne,
                  Polynomial.natDegree_X, Polynomial.natDegree_eq_zero_of_isUnit hu, add_zero]
              have hy_eq : Polynomial.aeval y mp = 0 := minpoly.aeval F y
              have hlin : mp = Polynomial.X * Polynomial.C (mp.coeff 1) := by
                ext k; rcases k with _ | _ | k
                · simp [h0]
                · simp
                · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
              rw [hlin, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hy_eq
              have hc1 : mp.coeff 1 ≠ 0 := fun h1 =>
                minpoly.ne_zero hint (by change mp = 0; rw [hlin, h1, map_zero, mul_zero])
              exact hy0 ((mul_eq_zero.mp hy_eq).resolve_right ((map_ne_zero _).mpr hc1))
          have hy_sum : ∑ k ∈ Finset.range (mp.natDegree + 1), algebraMap F K1B (mp.coeff k) * y ^ k = 0 := by
            have := minpoly.aeval F y; rw [Polynomial.aeval_eq_sum_range] at this
            simpa [Algebra.smul_def] using this
          have hsplit : algebraMap F K1B (mp.coeff 0) +
              y * ∑ k ∈ Finset.range mp.natDegree, algebraMap F K1B (mp.coeff (k + 1)) * y ^ k = 0 := by
            rw [Finset.sum_range_succ'] at hy_sum
            simp only [pow_zero, mul_one, pow_succ', Finset.mul_sum] at hy_sum ⊢
            rw [add_comm]; convert hy_sum using 2
            exact Finset.sum_congr rfl fun k _ => by ring
          have hmul : y * (algebraMap F K1B (-(mp.coeff 0)⁻¹) *
              ∑ k ∈ Finset.range mp.natDegree, algebraMap F K1B (mp.coeff (k + 1)) * y ^ k) = 1 := by
            have hc_ne : algebraMap F K1B (mp.coeff 0) ≠ 0 := (map_ne_zero _).mpr hmp0
            have h2 := eq_neg_of_add_eq_zero_right hsplit
            calc y * (algebraMap F K1B (-(mp.coeff 0)⁻¹) *
                  ∑ k ∈ Finset.range mp.natDegree, algebraMap F K1B (mp.coeff (k + 1)) * y ^ k)
                = algebraMap F K1B (-(mp.coeff 0)⁻¹) *
                  (y * ∑ k ∈ Finset.range mp.natDegree, algebraMap F K1B (mp.coeff (k + 1)) * y ^ k) := by ring
              _ = algebraMap F K1B (-(mp.coeff 0)⁻¹) * (-algebraMap F K1B (mp.coeff 0)) := by rw [h2]
              _ = (algebraMap F K1B (mp.coeff 0))⁻¹ * algebraMap F K1B (mp.coeff 0) := by
                  rw [map_neg, map_inv₀, neg_mul_neg]
              _ = 1 := inv_mul_cancel₀ hc_ne
          rw [(eq_inv_of_mul_eq_one_right hmul).symm]
          exact Ssub.mul_mem (Ssub.algebraMap_mem _)
            (Ssub.sum_mem fun k _ => Ssub.mul_mem (Ssub.algebraMap_mem _) (Ssub.pow_mem hy k))
      let Sif : IntermediateField F B :=
        { carrier := {x | ∃ hx : x ∈ K1B, (⟨x, hx⟩ : K1B) ∈ Ssub}
          mul_mem' := fun ⟨hx, hxS⟩ ⟨hy, hyS⟩ => ⟨K1B.mul_mem hx hy, Ssub.mul_mem hxS hyS⟩
          one_mem' := ⟨K1B.one_mem, Ssub.one_mem⟩, add_mem' := fun ⟨hx, hxS⟩ ⟨hy, hyS⟩ => ⟨K1B.add_mem hx hy, Ssub.add_mem hxS hyS⟩
          zero_mem' := ⟨K1B.zero_mem, Ssub.zero_mem⟩
          inv_mem' := fun _ ⟨hx, hxS⟩ => ⟨K1B.inv_mem hx, hS_inv ⟨_, hx⟩ hxS⟩
          algebraMap_mem' := fun c => ⟨K1B.algebraMap_mem c, Ssub.algebraMap_mem c⟩ }
      have hle : K1B ≤ Sif := IntermediateField.adjoin_le_iff.mpr fun _ ⟨a, ha⟩ => by
        subst ha; exact ⟨IntermediateField.subset_adjoin F _ ⟨a, rfl⟩, hgen_mem a⟩
      exact eq_top_iff.mpr fun y _ => (hle y.property).2
    exact (Normal.of_isSplittingField (Polynomial.X ^ q - Polynomial.X)).splits x
  have hK1B_le : K1B ≤ separableClosure F B := by
    have hsep_poly : (Polynomial.X ^ q - Polynomial.X : Polynomial F).Separable := by
      have hq_char : (q : F) = 0 := by
        have h1 : (q : ℕ) = p ^ Module.finrank (ZMod p) K₁ := by
          simpa [q] using Module.card_eq_pow_finrank (K := ZMod p) (V := K₁)
        rw [h1, Nat.cast_pow, CharP.cast_eq_zero F p]
        exact zero_pow (Module.finrank_pos (R := ZMod p) (M := K₁)).ne'
      have hderiv : Polynomial.derivative (Polynomial.X ^ q - Polynomial.X : Polynomial F) = -1 := by
        simp [Polynomial.derivative_X_pow, hq_char]
      exact ⟨0, -1, by rw [hderiv]; ring⟩
    exact IntermediateField.adjoin_le_iff.mpr fun _ ⟨a, ha⟩ =>
      ha ▸ mem_separableClosure_iff.mpr (hsep_poly.of_dvd (minpoly.dvd F (ιK1 a) (hgen_sep a)))
  exact ⟨inferInstance, hK1B_norm, hK1B_le⟩

private lemma basis_change_mul {L V : Type*} [Field L] [AddCommGroup V] [Module L V] {m : ℕ}
    (b₁ b₂ : Module.Basis (Fin m) L V) :
    (Matrix.of fun k l => b₁.repr (b₂ k) l) * (Matrix.of fun k l => b₂.repr (b₁ k) l) = 1 := by
  ext i j
  have h1 : b₂ i = ∑ k : Fin m, b₁.repr (b₂ i) k • b₁ k := (b₁.sum_repr (b₂ i)).symm
  have h2 := congrArg (b₂.coord j) h1
  rw [map_sum] at h2
  simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self] at h2
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simpa [Finsupp.single_apply] using h2.symm
  · simpa [hij, Finsupp.single_apply] using h2.symm

private lemma mat_mul_smul_mul {R : Type*} [CommRing R] {n : ℕ}
    (A M C : Matrix (Fin n) (Fin n) R) (c : R) :
    A * (c • M) * C = c • (A * M * C) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private lemma exists_splitting_galois_field (p n : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
    [CharP F p] [CharP (AlgebraicClosure F) p]
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hσ_open : IsOpen (σ.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)))
    (hd_loc : IsLocallyConstant d)
    (hcoc : ∀ g h, ∀ x ∈ G,
      (d (g * h)).val.val * (Matrix.of fun a b => (g * h) (x.val (σ (g * h)⁻¹ a) (σ (g * h)⁻¹ b))) *
        (d (g * h)).val.inv =
      (d g).val.val * (Matrix.of fun a b => g (((d h).val.val *
        (Matrix.of fun u w => h (x.val (σ h⁻¹ u) (σ h⁻¹ w))) *
        (d h).val.inv) (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv)
    (K₁ : Type) [Field K₁] [Fintype K₁] [Algebra (ZMod p) K₁] :
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    letI : Algebra (ZMod p) B := ZMod.algebra B p
    ∃ (L : IntermediateField F B) (ιK1 : K₁ →ₐ[ZMod p] B),
      FiniteDimensional F L ∧ IsGalois F L ∧
      L ≤ separableClosure F B ∧
      (∀ c : K₁, ιK1 c ∈ L) ∧
      (∀ x ∈ G, (d 1).val.val * x.val * (d 1).val.inv = x.val) ∧
      (∀ g ∈ L.fixingSubgroup, σ g = 1 ∧ d g = d 1) ∧
      (∀ g : Γ, ∀ z : B, z ∈ L → g z ∈ L) ∧
      (∀ x : B, IsSeparable F x → (∀ h ∈ L.fixingSubgroup, h x = x) → x ∈ L) := by
  classical
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  letI : Algebra (ZMod p) F := (algebraMap (RatFunc (ZMod p)) F).comp (algebraMap (ZMod p) (RatFunc (ZMod p))) |> RingHom.toAlgebra
  let tw : Γ → Matrix (Fin n) (Fin n) B → Matrix (Fin n) (Fin n) B := fun g x =>
    (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
  have hd1_cent : ∀ x ∈ G, (d 1).val.val * x.val * (d 1).val.inv = x.val := fun x hx => by
    have hc := hcoc 1 1 x hx
    simp only [mul_one, inv_one, map_one, Equiv.Perm.coe_one, id_eq, AlgEquiv.one_apply] at hc
    have hof1 : (Matrix.of fun a b => x.val a b) = x.val := rfl
    have hof2 : (Matrix.of fun a b => ((d 1).val.val * x.val * (d 1).val.inv) a b) =
        (d 1).val.val * x.val * (d 1).val.inv := rfl
    rw [hof1, hof2] at hc
    have hconj : ∀ A : Matrix (Fin n) (Fin n) B,
        (d 1).val.inv * ((d 1).val.val * A * (d 1).val.inv) * (d 1).val.val = A := fun A => by
      calc (d 1).val.inv * ((d 1).val.val * A * (d 1).val.inv) * (d 1).val.val
          = ((d 1).val.inv * (d 1).val.val) * A * ((d 1).val.inv * (d 1).val.val) := by
              simp only [Matrix.mul_assoc]
        _ = A := by rw [(d 1).val.inv_val, Matrix.one_mul, Matrix.mul_one]
    calc (d 1).val.val * x.val * (d 1).val.inv
        = (d 1).val.inv * ((d 1).val.val * ((d 1).val.val * x.val * (d 1).val.inv) *
            (d 1).val.inv) * (d 1).val.val := (hconj _).symm
      _ = (d 1).val.inv * ((d 1).val.val * x.val * (d 1).val.inv) * (d 1).val.val := by rw [← hc]
      _ = x.val := hconj x.val
  have hU_open : IsOpen ((σ.ker : Set Γ) ∩ d ⁻¹' {d 1}) :=
    hσ_open.inter (hd_loc.isOpen_fiber (d 1))
  have hU_mem : ((σ.ker : Set Γ) ∩ d ⁻¹' {d 1}) ∈ nhds (1 : Γ) :=
    hU_open.mem_nhds ⟨σ.ker.one_mem, rfl⟩
  obtain ⟨L1, hL1_fin, hL1_norm, hL1_sub⟩ := (krullTopology_mem_nhds_one_iff_of_normal F B _).mp hU_mem
  haveI : FiniteDimensional F L1 := hL1_fin
  haveI : Normal F L1 := hL1_norm
  letI : Algebra (ZMod p) B := ZMod.algebra B p
  let ιK1 : K₁ →ₐ[ZMod p] B := IsAlgClosed.lift
  let K1B : IntermediateField F B := IntermediateField.adjoin F (Set.range ιK1)
  obtain ⟨hK1B_fin, hK1B_norm, hK1B_le⟩ := normal_finite_image p (F := F) ιK1
  haveI : FiniteDimensional F K1B := hK1B_fin
  haveI : Normal F K1B := hK1B_norm
  -- Replace L1 by L1s := L1 ⊓ separableClosure F B (same fixingSubgroup, now Galois!).
  let L1s : IntermediateField F B := L1 ⊓ separableClosure F B
  haveI : FiniteDimensional F L1s :=
    Module.Finite.of_injective (IntermediateField.inclusion inf_le_left).toLinearMap
      (fun x y h => (IntermediateField.inclusion inf_le_left).injective h)
  haveI : Normal F L1s := by
    refine normal_iff.mpr fun x => ⟨(Algebra.IsAlgebraic.isAlgebraic x).isIntegral, ?_⟩
    have hmp : minpoly F x = minpoly F x.val :=
      (minpoly.algHom_eq L1s.val L1s.val.injective x).symm
    rw [hmp]
    have hsp1 : ((minpoly F x.val).map (algebraMap F L1)).Splits := by
      have h := (normal_iff.mp hL1_norm ⟨x.val, x.property.1⟩).2
      rwa [show minpoly F (⟨x.val, x.property.1⟩ : L1) = minpoly F x.val from
        (minpoly.algHom_eq L1.val L1.val.injective _).symm] at h
    have hx_sep : IsSeparable F x.val := mem_separableClosure_iff.mp x.property.2
    have hmem_L1s : ∀ α : B, Polynomial.aeval α (minpoly F x.val) = 0 → α ∈ L1s := fun α hα => by
      have hmem1 : α ∈ L1 := by
        have hsp_eq := (Polynomial.splits_iff_exists_multiset.mp hsp1).choose_spec
        set s := (Polynomial.splits_iff_exists_multiset.mp hsp1).choose
        have hmap : (minpoly F x.val).map (algebraMap F B) =
            Polynomial.C ((minpoly F x.val).leadingCoeff |> algebraMap F B) *
              (s.map fun r : L1 => Polynomial.X - Polynomial.C r.val).prod := by
          have := congrArg (Polynomial.map L1.val.toRingHom) hsp_eq
          simp only [Polynomial.map_map, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_multiset_prod, Multiset.map_map, Polynomial.map_sub,
            Polynomial.map_X] at this
          simpa [Function.comp_def, show L1.val.toRingHom.comp (algebraMap F L1) = algebraMap F B from
            RingHom.ext fun c => rfl] using this
        have hev : Polynomial.eval α ((minpoly F x.val).map (algebraMap F B)) = 0 := by
          simpa [Polynomial.aeval_def, Polynomial.eval_map] using hα
        rw [hmap, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_multiset_prod] at hev
        have hlc : algebraMap F B (minpoly F x.val).leadingCoeff ≠ 0 :=
          (map_ne_zero _).mpr (Polynomial.leadingCoeff_ne_zero.mpr (minpoly.ne_zero
            (Algebra.IsAlgebraic.isAlgebraic x.val).isIntegral))
        have hprod0 := (mul_eq_zero.mp hev).resolve_left hlc
        have hmem0 := Multiset.prod_eq_zero_iff.mp hprod0
        obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.mp hmem0
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hy
        have hα_eq : α = r.val := sub_eq_zero.mp (by simpa using hy0)
        exact hα_eq ▸ r.property
      have hmem2 : α ∈ separableClosure F B :=
        mem_separableClosure_iff.mpr (hx_sep.of_dvd (minpoly.dvd F α hα))
      exact ⟨hmem1, hmem2⟩
    have hspB : ((minpoly F x.val).map (algebraMap F B)).Splits := IsAlgClosed.splits _
    obtain ⟨sB, hsB⟩ := Polynomial.splits_iff_exists_multiset.mp hspB
    have hs_mem : ∀ α ∈ sB, α ∈ L1s := fun α hα => by
      apply hmem_L1s α
      have hev : Polynomial.eval α ((minpoly F x.val).map (algebraMap F B)) = 0 := by
        rw [hsB, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod]
        apply mul_eq_zero_of_right
        apply Multiset.prod_eq_zero
        exact Multiset.mem_map.mpr ⟨Polynomial.X - Polynomial.C α, Multiset.mem_map.mpr ⟨α, hα, rfl⟩, by simp⟩
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hev
    rw [Polynomial.splits_iff_exists_multiset]
    let sL : Multiset L1s := sB.pmap (fun α hα => ⟨α, hα⟩) hs_mem
    refine ⟨sL, ?_⟩
    apply Polynomial.map_injective L1s.val.toRingHom L1s.val.injective
    rw [Polynomial.map_map, show L1s.val.toRingHom.comp (algebraMap F L1s) = algebraMap F B from
      RingHom.ext fun _ => rfl, hsB]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
      Multiset.map_map, Polynomial.map_sub, Polynomial.map_X, sL, Multiset.map_pmap]
    congr 1
    · rw [Polynomial.leadingCoeff_map_of_injective (algebraMap F L1s).injective]
      simp [RingHom.algebraMap_toAlgebra]
    · congr 1
      simpa [Function.comp_def] using
        (Multiset.pmap_eq_map (fun α => α ∈ L1s)
          (fun α => Polynomial.X - Polynomial.C α) sB hs_mem).symm
  haveI : Algebra.IsSeparable F L1s := ⟨fun x => by
    have := mem_separableClosure_iff.mp x.property.2
    change (minpoly F x).Separable
    rwa [← minpoly.algHom_eq L1s.val L1s.val.injective x]⟩
  have hL1s_sub : (L1s.fixingSubgroup : Set Γ) ⊆ (σ.ker : Set Γ) ∩ d ⁻¹' {d 1} := by
    intro g hg
    apply hL1_sub
    intro ⟨x, hx⟩
    haveI : IsPurelyInseparable (separableClosure F B) B :=
      separableClosure.isPurelyInseparable F B
    haveI : CharP (separableClosure F B) p :=
      charP_of_injective_algebraMap (algebraMap F (separableClosure F B)).injective p
    haveI : ExpChar (separableClosure F B) p := ExpChar.prime Fact.out
    have hpow_mem : ∃ e : ℕ, x ^ p ^ e ∈ separableClosure F B := by
      have h := (isPurelyInseparable_iff_pow_mem (F := separableClosure F B) (E := B) p).mp
        inferInstance x
      obtain ⟨e, y, hy⟩ := h
      exact ⟨e, hy ▸ y.property⟩
    obtain ⟨e, he⟩ := hpow_mem
    have hmem : x ^ p ^ e ∈ L1s := ⟨pow_mem hx (p ^ e), he⟩
    have hfix : g (x ^ p ^ e) = x ^ p ^ e := hg ⟨x ^ p ^ e, hmem⟩
    rw [map_pow] at hfix
    have h0 : (g x - x) ^ p ^ e = 0 := by rw [sub_pow_char_pow, hfix, sub_self]
    exact sub_eq_zero.mp ((pow_eq_zero_iff (pow_ne_zero e (Fact.out : p.Prime).ne_zero)).mp h0)
  let L : IntermediateField F B := L1s ⊔ K1B
  haveI : FiniteDimensional F L := inferInstance
  haveI : Normal F L := inferInstance
  haveI : Algebra.IsSeparable F L := by
    have hL_le : L ≤ separableClosure F B := sup_le inf_le_right hK1B_le
    exact ⟨fun x => by
      have := mem_separableClosure_iff.mp (hL_le x.property)
      change (minpoly F x).Separable
      rwa [← minpoly.algHom_eq L.val L.val.injective x]⟩
  haveI : IsGalois F L := IsGalois.mk
  have hL_fix : ∀ g ∈ L.fixingSubgroup, σ g = 1 ∧ d g = d 1 := fun g hg =>
    hL1s_sub fun ⟨x, hx⟩ => hg ⟨x, (le_sup_left : L1s ≤ L) hx⟩
  have hL_norm_mem : ∀ (g : Γ) (z : B), z ∈ L → g z ∈ L := fun g z hz => by
    have hsp : ((minpoly F z).map (algebraMap F L)).Splits := by
      have h := (normal_iff.mp (inferInstance : Normal F L) (⟨z, hz⟩ : L)).2
      rwa [show minpoly F (⟨z, hz⟩ : L) = minpoly F z from
        (minpoly.algHom_eq L.val L.val.injective _).symm] at h
    have hroot : Polynomial.aeval (g z) (minpoly F z) = 0 := by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    obtain ⟨sL, hsL⟩ := Polynomial.splits_iff_exists_multiset.mp hsp
    have hmap : (minpoly F z).map (algebraMap F B) =
        Polynomial.C (algebraMap F B (minpoly F z).leadingCoeff) *
          (sL.map fun r : L => Polynomial.X - Polynomial.C r.val).prod := by
      have := congrArg (Polynomial.map L.val.toRingHom) hsL
      simp only [Polynomial.map_map, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_multiset_prod, Multiset.map_map, Polynomial.map_sub,
        Polynomial.map_X] at this
      simpa [Function.comp_def, show L.val.toRingHom.comp (algebraMap F L) = algebraMap F B from
        RingHom.ext fun _ => rfl] using this
    have hev : Polynomial.eval (g z) ((minpoly F z).map (algebraMap F B)) = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hroot
    rw [hmap, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at hev
    have hlc : algebraMap F B (minpoly F z).leadingCoeff ≠ 0 :=
      (map_ne_zero _).mpr (Polynomial.leadingCoeff_ne_zero.mpr (minpoly.ne_zero
        (Algebra.IsAlgebraic.isAlgebraic z).isIntegral))
    obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hev).resolve_left hlc))
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hy
    exact (sub_eq_zero.mp (by simpa using hy0)) ▸ r.property
  exact ⟨L, ιK1, inferInstance, inferInstance, sup_le inf_le_right hK1B_le,
    fun c => (le_sup_right : K1B ≤ L) (IntermediateField.subset_adjoin F _ ⟨c, rfl⟩),
    hd1_cent, hL_fix, hL_norm_mem,
    fun x hx hfix => mem_L_of_fixingSubgroup p (sup_le inf_le_right hK1B_le) hx hfix⟩

/-- Given a finite Galois extension `L_F / F` inside `B = AlgebraicClosure F` splitting `σ`, `d`,
and a finite field `K₁`, construct an `F`-basis `e` of the `d`-twisted rational matrix subspace
inside `span_{L_F} b`, which stays a basis over `L_F`, `B`, and any char-`p` field `E` receiving `B`. -/
lemma exists_splitting_and_twisted_basis (p n : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
    [CharP F p] [CharP (AlgebraicClosure F) p]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      eval₂ (Int.castRingHom (AlgebraicClosure F)) (cdMat g.val g.inv) q = 0)
    (hσ_open : IsOpen (σ.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)))
    (hσ_G : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hd_loc : IsLocallyConstant d)
    (hsep_tw : ∀ g x, x ∈ G → (∀ i j, IsSeparable F (x.val i j)) →
      ∀ i j, IsSeparable F
        (((d g).val.val * (Matrix.of fun a b => g (x.val (σ g⁻¹ a) (σ g⁻¹ b))) *
          (d g).val.inv) i j))
    (hcoc : ∀ g h, ∀ x ∈ G,
      (d (g * h)).val.val * (Matrix.of fun a b => (g * h) (x.val (σ (g * h)⁻¹ a) (σ (g * h)⁻¹ b))) *
        (d (g * h)).val.inv =
      (d g).val.val * (Matrix.of fun a b => g (((d h).val.val *
        (Matrix.of fun u w => h (x.val (σ h⁻¹ u) (σ h⁻¹ w))) *
        (d h).val.inv) (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv)
    (m : ℕ) (b : Fin m → Matrix (Fin n) (Fin n) (ZMod p))
    (hb_li : LinearIndependent (ZMod p) b)
    (K₁ : Type) [Field K₁] [Fintype K₁] [Algebra (ZMod p) K₁]
    [Algebra.IsSeparable (ZMod p) K₁] [Normal (ZMod p) K₁]
    (hb_K1 : ∀ k, (b k).map (algebraMap (ZMod p) K₁) ∈
      Submodule.span K₁ {M : Matrix (Fin n) (Fin n) K₁ |
        ∃ g : (Matrix (Fin n) (Fin n) K₁)ˣ,
          (∀ q ∈ S, eval₂ (Int.castRingHom K₁) (cdMat g.val g.inv) q = 0) ∧ g.val = M})
    (hb_span_all : ∀ (E : Type) [Field E] [CharP E p] (g : (Matrix (Fin n) (Fin n) E)ˣ),
      (∀ q ∈ S, eval₂ (Int.castRingHom E) (cdMat g.val g.inv) q = 0) →
      g.val ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E))) :
    let B := AlgebraicClosure F
    let tw := fun (g : B ≃ₐ[F] B) (x : Matrix (Fin n) (Fin n) B) =>
      (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
    ∃ (L : IntermediateField F B),
      FiniteDimensional F L ∧ IsGalois F L ∧
      (∀ g ∈ L.fixingSubgroup, σ g = 1 ∧ d g = d 1) ∧
      (∃ e : Fin m → Matrix (Fin n) (Fin n) B,
        (∀ k i j, e k i j ∈ L) ∧
        (∀ k i j, IsSeparable F (e k i j)) ∧
        (∀ k g, tw g (e k) = e k) ∧
        (∀ k, e k ∈ Submodule.span B (Set.range fun l => (b l).map (ZMod.castHom (dvd_refl p) B))) ∧
        (∃ C : (Matrix (Fin m) (Fin m) L)ˣ,
          ∀ k, e k = ∑ l : Fin m, (C.val k l).val • (b l).map (ZMod.castHom (dvd_refl p) B))) := by
  classical
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  letI : Algebra (ZMod p) F := (algebraMap (RatFunc (ZMod p)) F).comp (algebraMap (ZMod p) (RatFunc (ZMod p))) |> RingHom.toAlgebra
  letI : Algebra (ZMod p) B := ZMod.algebra B p
  let tw : Γ → Matrix (Fin n) (Fin n) B → Matrix (Fin n) (Fin n) B := fun g x =>
    (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
  obtain ⟨L, ιK1, hL_fin, hL_gal, hL_leS, hιK1_L, hd1_cent, hL_fix, hL_norm_mem, hmem_L_of_fix⟩ :=
    exists_splitting_galois_field p n F G d σ hσ_open hd_loc hcoc K₁
  haveI : FiniteDimensional F L := hL_fin
  haveI : IsGalois F L := hL_gal
  have hmap_G : ∀ (g : Γ) (u : (Matrix (Fin n) (Fin n) B)ˣ), u ∈ G →
      ∃ ug : (Matrix (Fin n) (Fin n) B)ˣ, ug ∈ G ∧ ug.val = u.val.map g.toRingHom := fun g u hu => by
    let ug : (Matrix (Fin n) (Fin n) B)ˣ :=
      ⟨u.val.map g.toRingHom, u.inv.map g.toRingHom,
        by ext i j; have h := congrArg (fun M : Matrix (Fin n) (Fin n) B => g (M i j)) u.val_inv
           simp only [Matrix.mul_apply, map_sum, map_mul] at h
           by_cases hij : i = j <;> simpa [Matrix.mul_apply, Matrix.one_apply, hij] using h,
        by ext i j; have h := congrArg (fun M : Matrix (Fin n) (Fin n) B => g (M i j)) u.inv_val
           simp only [Matrix.mul_apply, map_sum, map_mul] at h
           by_cases hij : i = j <;> simpa [Matrix.mul_apply, Matrix.one_apply, hij] using h⟩
    refine ⟨ug, (hS ug).mpr fun q hq => ?_, rfl⟩
    have h0 : g.toRingHom (eval₂ (Int.castRingHom B) (cdMat u.val u.inv) q) = 0 := by
      change g _ = 0; rw [(hS u).mp hu q hq, map_zero]
    rw [hom_eval₂] at h0
    have hcomp : g.toRingHom.comp (Int.castRingHom B) = Int.castRingHom B := RingHom.ext_int _ _
    have hcd : (fun i => g.toRingHom (cdMat u.val u.inv i)) = cdMat ug.val ug.inv :=
      funext fun ⟨bl, i, j⟩ => by cases bl <;> rfl
    rw [hcomp, hcd] at h0; exact h0
  -- Step 4: define V_L = span_L (b_k) inside M_n(B) and semilinear action of Gal(L/F)!
  let bB : Fin m → Matrix (Fin n) (Fin n) B := fun k => (b k).map (ZMod.castHom (dvd_refl p) B)
  let VL : Submodule L (Matrix (Fin n) (Fin n) B) := Submodule.span L (Set.range bB)
  have hproj_eq : ∀ (k : Fin m), ∃ ℓ : Matrix (Fin n) (Fin n) (ZMod p) →ₗ[ZMod p] ZMod p,
      ∀ l : Fin m, ℓ (b l) = if l = k then 1 else 0 := fun k => by
    obtain ⟨W1, hcompl⟩ := Submodule.exists_isCompl (Submodule.span (ZMod p) (Set.range b))
    let p0 := Submodule.linearProjOfIsCompl (Submodule.span (ZMod p) (Set.range b)) W1 hcompl
    let b0 := Module.Basis.span hb_li
    refine ⟨(b0.coord k).comp p0, fun l => ?_⟩
    have hmem : b l ∈ Submodule.span (ZMod p) (Set.range b) := Submodule.subset_span ⟨l, rfl⟩
    have hp0_l : p0 (b l) = ⟨b l, hmem⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hcompl ⟨b l, hmem⟩
    change (b0.coord k) (p0 (b l)) = _
    rw [hp0_l]
    have hEq : (⟨b l, hmem⟩ : _) = b0 l := Subtype.ext (by
      change b l = (Module.Basis.span hb_li l).val; rw [Module.Basis.span_apply])
    rw [hEq, Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases hlk : l = k <;> simp [hlk]
  have hdual_sum : ∀ (ℓ : Matrix (Fin n) (Fin n) (ZMod p) →ₗ[ZMod p] ZMod p) (c : Fin m → B) (k : Fin m),
      (∀ l : Fin m, ℓ (b l) = if l = k then 1 else 0) →
      ∑ i : Fin n, ∑ j : Fin n,
        ZMod.castHom (dvd_refl p) B (ℓ (Matrix.single i j 1)) *
          (∑ l : Fin m, c l • bB l) i j = c k := fun ℓ c k hℓ => by
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin m,
          ZMod.castHom (dvd_refl p) B (ℓ (Matrix.single i j 1)) * (c l * bB l i j)
        = ∑ i : Fin n, ∑ l : Fin m, ∑ j : Fin n,
          ZMod.castHom (dvd_refl p) B (ℓ (Matrix.single i j 1)) * (c l * bB l i j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ l : Fin m, ∑ i : Fin n, ∑ j : Fin n,
          ZMod.castHom (dvd_refl p) B (ℓ (Matrix.single i j 1)) * (c l * bB l i j) :=
          Finset.sum_comm
      _ = c k := by
        have hterm : ∀ l : Fin m, ∑ i : Fin n, ∑ j : Fin n,
            ZMod.castHom (dvd_refl p) B (ℓ (Matrix.single i j 1)) * (c l * bB l i j) =
            c l * (if l = k then 1 else 0) := fun l => by
          have hbl : b l = ∑ i : Fin n, ∑ j : Fin n, (b l i j) • Matrix.single i j (1 : ZMod p) := by
            ext a d
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single d]
              · simp
              · intro j _ hj; simp [hj]
              · intro h; exact absurd (Finset.mem_univ d) h
            · intro i _ hi
              exact Finset.sum_eq_zero fun j _ => by simp [hi]
            · intro h; exact absurd (Finset.mem_univ a) h
          have h1 := congrArg (ZMod.castHom (dvd_refl p) B) (hℓ l)
          rw [hbl, map_sum] at h1
          simp only [map_sum, map_smul, smul_eq_mul, map_mul] at h1
          have h2 : ∑ i : Fin n, ∑ j : Fin n,
              ZMod.castHom (dvd_refl p) B (ℓ (Matrix.single i j 1)) * (c l * bB l i j) =
              c l * ∑ i : Fin n, ∑ j : Fin n,
                ZMod.castHom (dvd_refl p) B (ℓ (Matrix.single i j 1)) * bB l i j := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          rw [h2]; congr 1
          by_cases hlk : l = k <;> simpa [bB, hlk, mul_comm] using h1
        rw [Finset.sum_congr rfl fun l _ => hterm l]; simp [Finset.sum_ite_eq']
  have hbB_li : LinearIndependent B bB := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    obtain ⟨ℓ, hℓ⟩ := hproj_eq k
    have h1 := hdual_sum ℓ c k hℓ
    rw [hc] at h1
    simpa using h1.symm
  have hbB_liL : LinearIndependent L bB := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    apply Subtype.ext
    have hc' : ∑ l : Fin m, (c l).val • bB l = 0 := hc
    exact Fintype.linearIndependent_iff.mp hbB_li (fun l => (c l).val) hc' k
  -- Helper: any matrix in M_n(L) ∩ span_B bB lies in VL = span_L bB.
  have hmem_VL_of_L : ∀ M : Matrix (Fin n) (Fin n) B,
      (∀ i j, M i j ∈ L) → M ∈ Submodule.span B (Set.range bB) → M ∈ VL := by
    intro M hML hMB
    have hex : ∃ c : Fin m → B, M = ∑ l : Fin m, c l • bB l := by
      refine Submodule.span_induction ?_ ⟨0, by simp⟩
        (fun a c _ _ ⟨ca, ha⟩ ⟨cc, hc⟩ => ⟨ca + cc, by simp [ha, hc, add_smul, Finset.sum_add_distrib]⟩)
        (fun r a _ ⟨ca, hc⟩ => ⟨fun l => r * ca l, by simp [hc, Finset.smul_sum, smul_smul]⟩) hMB
      rintro _ ⟨l, rfl⟩
      exact ⟨Pi.single l 1, by simp [Pi.single_apply]⟩
    obtain ⟨c, hc⟩ := hex
    have hcL : ∀ k : Fin m, c k ∈ L := fun k => by
      obtain ⟨ℓ, hℓ⟩ := hproj_eq k
      have h1 := hdual_sum ℓ c k hℓ
      rw [← hc] at h1
      rw [← h1]
      refine L.sum_mem fun i _ => L.sum_mem fun j _ => L.mul_mem ?_ (hML i j)
      have hz : ZMod.castHom (dvd_refl p) B (ℓ (Matrix.single i j 1)) =
          algebraMap F B (ZMod.castHom (dvd_refl p) F (ℓ (Matrix.single i j 1))) :=
        congrFun (congrArg DFunLike.coe (RingHom.ext_zmod
          (ZMod.castHom (dvd_refl p) B)
          ((algebraMap F B).comp (ZMod.castHom (dvd_refl p) F)))) _
      rw [hz]; exact L.algebraMap_mem _
    rw [hc]
    exact VL.sum_mem fun l _ => VL.smul_mem ⟨c l, hcL l⟩ (Submodule.subset_span ⟨l, rfl⟩)
  have hmem_L_of_fix : ∀ x : B, IsSeparable F x → (∀ h ∈ L.fixingSubgroup, h x = x) → x ∈ L :=
    fun x hx hfix => mem_L_of_fixingSubgroup p (hL_leS) hx hfix
  have htw_zero : ∀ g, tw g 0 = 0 := fun g => by
    change (d g).val.val * (Matrix.of fun _ _ => g 0) * (d g).val.inv = 0
    have h0 : (Matrix.of fun _ _ => g 0 : Matrix (Fin n) (Fin n) B) = 0 := by
      ext i j; exact map_zero g
    rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have htw_add : ∀ g a c, tw g (a + c) = tw g a + tw g c := fun g a c => by
    have : (Matrix.of fun i j => g ((a + c) (σ g⁻¹ i) (σ g⁻¹ j))) =
        (Matrix.of fun i j => g (a (σ g⁻¹ i) (σ g⁻¹ j))) +
        (Matrix.of fun i j => g (c (σ g⁻¹ i) (σ g⁻¹ j))) := by
      ext i j; exact map_add g _ _
    simp only [tw, this, Matrix.mul_add, Matrix.add_mul]
  have htw_smul : ∀ g (c : B) a, tw g (c • a) = g c • tw g a := fun g c a => by
    have hm : (Matrix.of fun i j => g ((c • a) (σ g⁻¹ i) (σ g⁻¹ j))) =
        g c • (Matrix.of fun i j => g (a (σ g⁻¹ i) (σ g⁻¹ j))) := by
      ext i j; exact map_mul g c _
    change (d g).val.val * (Matrix.of fun i j => g ((c • a) (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv =
      g c • ((d g).val.val * (Matrix.of fun i j => g (a (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv)
    rw [hm]; exact mat_mul_smul_mul _ _ _ _
  have htw_fix_G_L : ∀ h ∈ L.fixingSubgroup, ∀ u ∈ G, (∀ i j, u.val i j ∈ L) → tw h u.val = u.val := by
    intro h hh u huG huL
    have ⟨hσ, hd⟩ := hL_fix h hh
    have hx_mat : (Matrix.of fun i j => h (u.val (σ h⁻¹ i) (σ h⁻¹ j))) = u.val := by
      ext i j
      have hfix_ij : h (u.val i j) = u.val i j := hh ⟨u.val i j, huL i j⟩
      simp [hσ, hfix_ij]
    change (d h).val.val * (Matrix.of fun i j => h (u.val (σ h⁻¹ i) (σ h⁻¹ j))) * (d h).val.inv = u.val
    rw [hd, hx_mat, hd1_cent u huG]
  have htw_G_in_VL : ∀ (g : Γ) (u : (Matrix (Fin n) (Fin n) B)ˣ),
      u ∈ G → (∀ i j, u.val i j ∈ L) → tw g u.val ∈ VL := by
    intro g u huG huL
    obtain ⟨ug, hugG, hug_val⟩ := hmap_G g u huG
    obtain ⟨y, hyG, hy_eq⟩ := hσ_G g ug hugG
    have htw_eq : tw g u.val = ((d g).val * y * (d g).val⁻¹).val := by
      have hy_val : y.val = Matrix.of fun i j => g (u.val (σ g⁻¹ i) (σ g⁻¹ j)) := by
        ext i j
        have := hy_eq (σ g⁻¹ i) (σ g⁻¹ j)
        simpa [hug_val, show σ g (σ g⁻¹ i) = i by simp, show σ g (σ g⁻¹ j) = j by simp] using this
      change (d g).val.val * (Matrix.of fun i j => g (u.val (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv =
        (d g).val.val * y.val * (d g).val.inv
      rw [hy_val]
    have hmemG : (d g).val * y * (d g).val⁻¹ ∈ G :=
      G.mul_mem (G.mul_mem (d g).property hyG) (G.inv_mem (d g).property)
    apply hmem_VL_of_L
    · intro i j
      apply hmem_L_of_fix
      · exact hsep_tw g u huG (fun a b =>
          mem_separableClosure_iff.mp ((hL_leS) (huL a b))) i j
      · intro h hh
        have hconj : g⁻¹ * h * g ∈ L.fixingSubgroup := fun ⟨z, hz⟩ => by
          have hgz : g z ∈ L := hL_norm_mem g z hz
          have h1 : h (g z) = g z := hh ⟨g z, hgz⟩
          change g⁻¹ (h (g z)) = z
          rw [h1]; exact g.symm_apply_apply z
        have hfix_tw : tw h (tw g u.val) = tw g u.val := by
          have h1 := hcoc h g u huG
          have h2 := hcoc g (g⁻¹ * h * g) u huG
          rw [show h * g = g * (g⁻¹ * h * g) by group] at h1
          have h3 : tw (g⁻¹ * h * g) u.val = u.val := htw_fix_G_L _ hconj u huG huL
          have h4 := h1.symm.trans h2
          change tw h (tw g u.val) = tw g (tw (g⁻¹ * h * g) u.val) at h4
          rwa [h3] at h4
        have ⟨hσh, hdh⟩ := hL_fix h hh
        obtain ⟨uh, huhG, huh_val⟩ := hmap_G h ((d g).val * y * (d g).val⁻¹) hmemG
        have heq_h : tw h (tw g u.val) = Matrix.of fun a b => h (tw g u.val a b) := by
          change (d h).val.val * (Matrix.of fun a b => h (tw g u.val (σ h⁻¹ a) (σ h⁻¹ b))) * (d h).val.inv = _
          have hm : (Matrix.of fun a b => h (tw g u.val (σ h⁻¹ a) (σ h⁻¹ b))) = uh.val := by
            ext a b; simp [hσh, huh_val, htw_eq]
          rw [hdh, hm, hd1_cent uh huhG, huh_val, htw_eq]; rfl
        exact congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) (heq_h.symm.trans hfix_tw)
    · rw [htw_eq]; exact hb_span_all B _ ((hS _).mp hmemG)
  -- Helper: induction principle from K₁-span of G(K₁) to bB k!
  have hbB_ind : ∀ (P : Matrix (Fin n) (Fin n) B → Prop),
      P 0 → (∀ a c, P a → P c → P (a + c)) →
      (∀ (c : B), c ∈ L → ∀ a, P a → P (c • a)) →
      (∀ u : (Matrix (Fin n) (Fin n) B)ˣ, u ∈ G → (∀ i j, u.val i j ∈ L) → P u.val) →
      ∀ k : Fin m, P (bB k) := fun P h0 hadd hsmul hG k => by
    have hmap_k : ∀ M ∈ Submodule.span K₁ {M : Matrix (Fin n) (Fin n) K₁ |
        ∃ u : (Matrix (Fin n) (Fin n) K₁)ˣ,
          (∀ q ∈ S, eval₂ (Int.castRingHom K₁) (cdMat u.val u.inv) q = 0) ∧ u.val = M},
        P (M.map ιK1.toRingHom) := fun M hM => by
      refine Submodule.span_induction ?_ (by simpa using h0)
        (fun a c _ _ ha hc => by
          rw [show (a + c).map ιK1.toRingHom = a.map ιK1.toRingHom + c.map ιK1.toRingHom by ext i j; simp]
          exact hadd _ _ ha hc)
        (fun c a _ ha => by
          rw [show (c • a).map ιK1.toRingHom = ιK1 c • a.map ιK1.toRingHom by ext i j; simp]
          exact hsmul _ (hιK1_L c) _ ha) hM
      rintro _ ⟨u, hu, rfl⟩
      let uB : (Matrix (Fin n) (Fin n) B)ˣ :=
        ⟨u.val.map ιK1.toRingHom, u.inv.map ιK1.toRingHom,
          by ext i j; have h := congrArg (fun M : Matrix (Fin n) (Fin n) K₁ => ιK1 (M i j)) u.val_inv
             simp only [Matrix.mul_apply, map_sum, map_mul] at h
             by_cases hij : i = j <;> simpa [Matrix.mul_apply, Matrix.one_apply, hij] using h,
          by ext i j; have h := congrArg (fun M : Matrix (Fin n) (Fin n) K₁ => ιK1 (M i j)) u.inv_val
             simp only [Matrix.mul_apply, map_sum, map_mul] at h
             by_cases hij : i = j <;> simpa [Matrix.mul_apply, Matrix.one_apply, hij] using h⟩
      have huG : uB ∈ G := (hS uB).mpr fun q hq => by
        have := congrArg ιK1.toRingHom (hu q hq)
        rw [map_zero, hom_eval₂] at this
        have hcomp : ιK1.toRingHom.comp (Int.castRingHom K₁) = Int.castRingHom B := RingHom.ext_int _ _
        have hcd : (fun i => ιK1.toRingHom (cdMat u.val u.inv i)) = cdMat uB.val uB.inv :=
          funext fun ⟨bl, i, j⟩ => by cases bl <;> rfl
        rw [hcomp, hcd] at this; exact this
      exact hG uB huG fun i j => hιK1_L (u.val i j)
    have heq : ((b k).map (algebraMap (ZMod p) K₁)).map ιK1.toRingHom = bB k := by
      ext i j; simp only [Matrix.map_apply, bB]
      exact congrFun (congrArg DFunLike.coe (RingHom.ext_zmod
        (ιK1.toRingHom.comp (algebraMap (ZMod p) K₁)) (ZMod.castHom (dvd_refl p) B))) _
    have := hmap_k _ (hb_K1 k)
    rwa [heq] at this
  have hVL_ind : ∀ (P : Matrix (Fin n) (Fin n) B → Prop),
      P 0 → (∀ a c, P a → P c → P (a + c)) →
      (∀ (c : B), c ∈ L → ∀ a, P a → P (c • a)) →
      (∀ u : (Matrix (Fin n) (Fin n) B)ˣ, u ∈ G → (∀ i j, u.val i j ∈ L) → P u.val) →
      ∀ x ∈ VL, P x := fun P h0 hadd hsmul hG x hx =>
    Submodule.span_induction (by rintro _ ⟨k, rfl⟩; exact hbB_ind P h0 hadd hsmul hG k)
      h0 (fun a c _ _ ha hc => hadd a c ha hc)
      (fun c a _ ha => hsmul c.val c.property a ha) hx
  -- Deduce tw g preserves VL, satisfies the cocycle law on VL, and factors through Gal(L/F)!
  have htw_pres : ∀ (g : Γ) (x : Matrix (Fin n) (Fin n) B), x ∈ VL → tw g x ∈ VL := fun g x hx =>
    hVL_ind (fun a => tw g a ∈ VL) (by rw [htw_zero]; exact VL.zero_mem)
      (fun a c ha hc => by rw [htw_add]; exact VL.add_mem ha hc)
      (fun c hc a ha => by rw [htw_smul]; exact VL.smul_mem ⟨g c, hL_norm_mem g c hc⟩ ha)
      (fun u huG huL => htw_G_in_VL g u huG huL) x hx
  have htw_coc_VL : ∀ (g1 g2 : Γ) (x : Matrix (Fin n) (Fin n) B), x ∈ VL →
      tw (g1 * g2) x = tw g1 (tw g2 x) := fun g1 g2 x hx =>
    hVL_ind (fun a => tw (g1 * g2) a = tw g1 (tw g2 a))
      (by simp [htw_zero])
      (fun a c ha hc => by simp [htw_add, ha, hc])
      (fun c _ a ha => by simp [htw_smul, ha]; rfl)
      (fun u huG _ => hcoc g1 g2 u huG) x hx
  have htw_fix_VL : ∀ (h : Γ), h ∈ L.fixingSubgroup → ∀ x ∈ VL, tw h x = x := fun h hh x hx =>
    hVL_ind (fun a => tw h a = a) (htw_zero h)
      (fun a c ha hc => by rw [htw_add, ha, hc])
      (fun c hc a ha => by
        have hfix_c : h c = c := hh ⟨c, hc⟩
        rw [htw_smul, hfix_c, ha])
      (fun u huG huL => htw_fix_G_L h hh u huG huL) x hx
  have htw_one_VL : ∀ x ∈ VL, tw 1 x = x := htw_fix_VL 1 L.fixingSubgroup.one_mem
  have htw_indep : ∀ (g1 g2 : Γ), (∀ z ∈ L, g1 z = g2 z) → ∀ x ∈ VL, tw g1 x = tw g2 x := by
    intro g1 g2 he x hx
    have hmem : g2⁻¹ * g1 ∈ L.fixingSubgroup := fun ⟨z, hz⟩ => by
      change g2⁻¹ (g1 z) = z; rw [he z hz]; exact g2.symm_apply_apply z
    calc tw g1 x = tw (g2 * (g2⁻¹ * g1)) x := by rw [show g2 * (g2⁻¹ * g1) = g1 by group]
      _ = tw g2 (tw (g2⁻¹ * g1) x) := htw_coc_VL g2 (g2⁻¹ * g1) x hx
      _ = tw g2 x := by rw [htw_fix_VL _ hmem x hx]
  -- Step 5: build ρ : (L ≃ₐ[F] L) →* (VL ≃ₗ[F] VL) and apply galois_descent_basis!
  let liftG : (L ≃ₐ[F] L) → Γ := fun gL => AlgEquiv.liftNormal gL B
  have hlift_eq : ∀ (gL : L ≃ₐ[F] L) (z : B) (hz : z ∈ L), liftG gL z = (gL ⟨z, hz⟩).val :=
    fun gL z hz => by
      have := AlgEquiv.liftNormal_commutes gL B ⟨z, hz⟩
      exact this
  let ρ : (L ≃ₐ[F] L) →* (VL ≃ₗ[F] VL) :=
    { toFun := fun gL =>
        { toFun := fun v => ⟨tw (liftG gL) v.val, htw_pres _ _ v.property⟩
          map_add' := fun a b => Subtype.ext (htw_add _ a.val b.val)
          map_smul' := fun c a => Subtype.ext (by
            have hsmulF : ∀ M : Matrix (Fin n) (Fin n) B, c • M = algebraMap F B c • M := fun M => by
              ext i j; exact Algebra.smul_def c (M i j)
            change tw (liftG gL) (c • a.val) = c • tw (liftG gL) a.val
            rw [hsmulF a.val, htw_smul, (liftG gL).commutes, ← hsmulF])
          invFun := fun v => ⟨tw (liftG gL⁻¹) v.val, htw_pres _ _ v.property⟩
          left_inv := fun v => Subtype.ext (by
            change tw (liftG gL⁻¹) (tw (liftG gL) v.val) = v.val
            rw [← htw_coc_VL _ _ _ v.property]
            have h1 := htw_indep (liftG gL⁻¹ * liftG gL) 1 (fun z hz => by
              change liftG gL⁻¹ (liftG gL z) = z
              rw [hlift_eq gL z hz, hlift_eq gL⁻¹ _ (gL ⟨z, hz⟩).property]
              change (gL⁻¹ (gL ⟨z, hz⟩)).val = z; simp) v.val v.property
            exact h1.trans (htw_one_VL v.val v.property))
          right_inv := fun v => Subtype.ext (by
            change tw (liftG gL) (tw (liftG gL⁻¹) v.val) = v.val
            rw [← htw_coc_VL _ _ _ v.property]
            have h1 := htw_indep (liftG gL * liftG gL⁻¹) 1 (fun z hz => by
              change liftG gL (liftG gL⁻¹ z) = z
              rw [hlift_eq gL⁻¹ z hz, hlift_eq gL _ (gL⁻¹ ⟨z, hz⟩).property]
              change (gL (gL⁻¹ ⟨z, hz⟩)).val = z; simp) v.val v.property
            exact h1.trans (htw_one_VL v.val v.property)) }
      map_one' := LinearEquiv.ext fun v => Subtype.ext (by
        change tw (liftG 1) v.val = v.val
        exact (htw_indep (liftG 1) 1 (fun z hz => by
          rw [hlift_eq 1 z hz]; rfl) v.val v.property).trans (htw_one_VL v.val v.property))
      map_mul' := fun g1 g2 => LinearEquiv.ext fun v => Subtype.ext (by
        change tw (liftG (g1 * g2)) v.val = tw (liftG g1) (tw (liftG g2) v.val)
        rw [← htw_coc_VL _ _ _ v.property]
        exact htw_indep (liftG (g1 * g2)) (liftG g1 * liftG g2) (fun z hz => by
          rw [hlift_eq (g1 * g2) z hz]
          change (g1 (g2 ⟨z, hz⟩)).val = liftG g1 (liftG g2 z)
          rw [hlift_eq g2 z hz, hlift_eq g1 _ (g2 ⟨z, hz⟩).property]) v.val v.property) }
  have hsemi : ∀ (gL : L ≃ₐ[F] L) (c : L) (v : VL), ρ gL (c • v) = (gL c) • ρ gL v :=
    fun gL c v => Subtype.ext (by
      change tw (liftG gL) (c.val • v.val) = (gL c).val • tw (liftG gL) v.val
      rw [htw_smul, hlift_eq gL c.val c.property])
  let bVL : Module.Basis (Fin m) L VL := Module.Basis.span hbB_liL
  haveI : FiniteDimensional L VL := Module.Finite.of_basis bVL
  have hfr : Module.finrank L VL = m := by
    rw [Module.finrank_eq_card_basis bVL, Fintype.card_fin]
  obtain ⟨m', eV, heV_fix, heV_li, heV_span, hm'⟩ := galois_descent_basis ρ hsemi
  have hm_eq : m' = m := hm'.trans hfr
  let e0 : Fin m → VL := fun k => eV (Fin.cast hm_eq.symm k)
  have he0_li : LinearIndependent L e0 := heV_li.comp (Fin.cast hm_eq.symm) (Fin.cast_injective _)
  have he0_span : ⊤ ≤ Submodule.span L (Set.range e0) := by
    rw [← heV_span]
    refine Submodule.span_mono fun x ⟨k, hk⟩ => ⟨Fin.cast hm_eq k, by simpa [e0] using hk⟩
  let eVL : Module.Basis (Fin m) L VL := Module.Basis.mk he0_li he0_span
  let Cval : Matrix (Fin m) (Fin m) L := Matrix.of fun k l => bVL.repr (eVL k) l
  let Cinv : Matrix (Fin m) (Fin m) L := Matrix.of fun k l => eVL.repr (bVL k) l
  have hmul1 : Cval * Cinv = 1 := basis_change_mul bVL eVL
  have hmul2 : Cinv * Cval = 1 := basis_change_mul eVL bVL
  let C : (Matrix (Fin m) (Fin m) L)ˣ := ⟨Cval, Cinv, hmul1, hmul2⟩
  let e : Fin m → Matrix (Fin n) (Fin n) B := fun k => (eVL k).val
  have he_eq : ∀ k, e k = ∑ l : Fin m, (C.val k l).val • bB l := fun k => by
    have h1 : eVL k = ∑ l : Fin m, bVL.repr (eVL k) l • bVL l := (bVL.sum_repr (eVL k)).symm
    have h2 := congrArg Subtype.val h1
    change (eVL k).val = _
    rw [h2]; simp only [Submodule.coe_sum, SetLike.val_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    change (bVL.repr (eVL k) l).val • (Module.Basis.span hbB_liL l).val =
      (bVL.repr (eVL k) l).val • bB l
    rw [Module.Basis.span_apply]
  have he_L : ∀ k i j, e k i j ∈ L := fun k i j => by
    rw [he_eq k]; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine L.sum_mem fun l _ => L.mul_mem (C.val k l).property ?_
    have hz : bB l i j = algebraMap F B (ZMod.castHom (dvd_refl p) F (b l i j)) :=
      congrFun (congrArg DFunLike.coe (RingHom.ext_zmod
        (ZMod.castHom (dvd_refl p) B)
        ((algebraMap F B).comp (ZMod.castHom (dvd_refl p) F)))) _
    rw [hz]; exact L.algebraMap_mem _
  have he_sep : ∀ k i j, IsSeparable F (e k i j) := fun k i j =>
    mem_separableClosure_iff.mp ((hL_leS) (he_L k i j))
  have he_fix : ∀ k g, tw g (e k) = e k := fun k g => by
    let gL : L ≃ₐ[F] L :=
      { toFun := fun x => ⟨g x.val, hL_norm_mem g x.val x.property⟩
        invFun := fun x => ⟨g⁻¹ x.val, hL_norm_mem g⁻¹ x.val x.property⟩
        left_inv := fun x => Subtype.ext (g.symm_apply_apply x.val)
        right_inv := fun x => Subtype.ext (g.apply_symm_apply x.val)
        map_mul' := fun x y => Subtype.ext (map_mul g x.val y.val)
        map_add' := fun x y => Subtype.ext (map_add g x.val y.val)
        commutes' := fun c => Subtype.ext (g.commutes c) }
    have h1 := htw_indep g (liftG gL) (fun z hz => by
      rw [hlift_eq gL z hz]; rfl) (e k) (eVL k).property
    have h2 : tw (liftG gL) (e k) = e k := by
      have hf := heV_fix (Fin.cast hm_eq.symm k) gL
      have hek : eVL k = eV (Fin.cast hm_eq.symm k) := by simp [eVL, e0]
      change (ρ gL (eVL k)).val = (eVL k).val
      rw [hek]; exact congrArg Subtype.val hf
    exact h1.trans h2
  have he_spanB : ∀ k, e k ∈ Submodule.span B (Set.range bB) := fun k => by
    rw [he_eq k]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  exact ⟨L, inferInstance, inferInstance, hL_fix, e, he_L, he_sep, he_fix, he_spanB, C, he_eq⟩

end PivotAndSplitting

end ICCDL
end
end
