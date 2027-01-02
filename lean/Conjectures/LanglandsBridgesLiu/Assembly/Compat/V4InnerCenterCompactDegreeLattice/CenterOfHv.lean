-- Adapted from community proof Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterOfHv.
-- Source revision 53c4652e341906435b0aae45885bd5a229d2afa3, original SHA256 6f57ff33fa5173ecd02ac22ba68e91bb196d996faf4d942527c13bb2d874ecc8.
-- Adjusted import paths for the LiuV4 assembly.
import Mathlib
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.Center
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart2
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart3
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart4
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.EqsGroup
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4RationalParabolicRadicalConjugacy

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
