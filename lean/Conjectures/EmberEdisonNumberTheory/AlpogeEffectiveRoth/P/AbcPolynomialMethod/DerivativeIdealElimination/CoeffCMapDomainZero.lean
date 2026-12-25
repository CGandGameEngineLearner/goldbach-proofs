import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionMonicCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

private theorem killComplEqCoeff {R σ τ : Type} [CommRing R] {f : σ → τ} (hf : Function.Injective f)
    (β : σ →₀ ℕ) (G : MvPolynomial τ R) : (killCompl hf G).coeff β = G.coeff (β.mapDomain f) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs : ↑s.support ⊆ Set.range f
    · rw [← mapDomain_comapDomain f hf s hs, killCompl_monomial_mapDomain, coeff_monomial, coeff_monomial]
      simp only [(mapDomain_injective hf).eq_iff]
    · have hNeInProof : s ≠ β.mapDomain f := by
        rintro rfl
        refine hs fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hx)
        exact ⟨y, rfl⟩
      rw [killCompl_monomial_eq_zero_of_not_subset hf c hs, coeff_monomial]
      simp [hNeInProof]
  | add G H hG hH => simp [hG, hH]

private theorem finsuppIdentity_6 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (β : σ →₀ ℕ) :
    weight w (β.mapDomain g) = weight (w ∘ g) β := by
  rw [weight_apply, weight_apply, sum_mapDomain_index (by simp) (by simp [add_mul])]
  rfl

private theorem finsuppEqSum_5 (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (a : ProjectiveVarietiesCondition dep) :
    weight (fun v : elimInr dep => p ^ v.1.2) a = ∑ l, mapDomainEqDegree p a l := by
  simp only [mapDomainEqDegree, weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

private theorem weightIdentity_2 (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {a b c : ProjectiveVarietiesCondition dep}
    (h : mapDomainEqDegree p b = mapDomainEqDegree p a + mapDomainEqDegree p c) :
    weight (fun v : elimInr dep => p ^ v.1.2) b =
      weight (fun v : elimInr dep => p ^ v.1.2) a + weight (fun v : elimInr dep => p ^ v.1.2) c := by
  rw [finsuppEqSum_5, finsuppEqSum_5, finsuppEqSum_5, h, ← Finset.sum_add_distrib]
  rfl

private theorem powBoundInProof_803 (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : ProjectiveVarietiesCondition dep} {u : elimInr dep}
    (hu : a u ≠ 0) : p ^ u.1.2 ≤ mapDomainEqDegree p a u.1.1 := by
  have h := le_weight_of_ne_zero' (fun v : elimInr dep => if v.1.1 = u.1.1 then p ^ v.1.2 else 0) hu
  simpa [mapDomainEqDegree] using h

private theorem finsuppEqSingle (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (v : elimInr dep) (l : ι) :
    mapDomainEqDegree p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  simp [mapDomainEqDegree, weight_single]

private theorem finsuppEqAdd_11 {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
    {I a : ProjectiveVarietiesCondition dep} {v : elimInr dep} (ha : a ∈ (D p K I (X v)).support) :
    mapDomainEqDegree p (Finsupp.single v 1) = mapDomainEqDegree p a + mapDomainEqDegree p I := by
  obtain ⟨b, hb, e⟩ := addIdentity_12 ha
  rw [support_X, Finset.mem_singleton] at hb
  rwa [hb] at e

private def depMvPolynomial_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} {dep : ι → ℕ} (S : Set (elimInr dep)) :
    idealMvPowerSeries K dep →ₐ[K] MvPolynomial {v // v ∉ S} (idealMvPowerSeries K dep) :=
  ((killCompl (R := idealMvPowerSeries K dep) Subtype.val_injective).restrictScalars K).comp (isRelPrimeBind p dep K)

private theorem coeffEqMapDomain {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (elimInr dep)) (Q : idealMvPowerSeries K dep) (β : {v // v ∉ S} →₀ ℕ) :
    (depMvPolynomial_3 p K S Q).coeff β = D p K (β.mapDomain Subtype.val) Q :=
  killComplEqCoeff _ _ _

theorem coeffCMapDomainZero : PrimeMvPolynomialCondition_13 := by
  intro p _ K _ r n S hS
  classical
  refine ⟨depMvPolynomial_3 p K S, ⟨fun v hvImpl => ?_, fun v β hβ => ?_, fun Q y hQ β a ha => ?_⟩, coeffEqMapDomain S⟩
  · have hvSImpl : v ∈ S := by
      by_contra h
      exact hvImpl ⟨⟨v, h⟩, rfl⟩
    ext β : 1
    rw [coeffEqMapDomain, coeff_C]
    split_ifs with h0
    · subst h0
      rw [mapDomain_zero, depEqOne]
      rfl
    · by_contra hNeInProof
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hNeInProof
      obtain ⟨u, hu⟩ : ∃ u, β u ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (Finsupp.ext fun u => (h u).symm)
      have e := congrFun (finsuppEqAdd_11 (MvPolynomial.mem_support_iff.2 ha)) u.1.1.1
      have h1 := powBoundInProof_803 p (a := β.mapDomain Subtype.val) (u := u.1)
        (by rwa [mapDomain_apply_of_injective Subtype.val_injective])
      rw [finsuppEqSingle, Pi.add_apply] at e
      have hp := (Fact.out : p.Prime).one_lt
      split_ifs at e with ht
      · have hlt : v.1.2 < u.1.1.2 := by
          by_contra hle
          exact u.2 (hS v hvSImpl u.1 ht.symm (not_lt.1 hle))
        have := Nat.pow_lt_pow_right hp hlt
        omega
      · have : 0 < p ^ u.1.1.2 := Nat.pow_pos (by omega)
        omega
  · simp only [Function.Embedding.coe_subtype] at hβ ⊢
    rw [MvPolynomial.mem_support_iff, coeff_sub, coeffEqMapDomain] at hβ
    rw [← finsuppIdentity_6]
    by_cases hb : β = Finsupp.single v 1
    · subst hb
      rw [mapDomain_single, (finsuppIdentity_18 (p := p) (K := K) v.1 v.1).1 rfl, coeff_X] at hβ
      simp at hβ
    · have hX : (X v : MvPolynomial {v // v ∉ S} (idealMvPowerSeries K (depInProof r n))).coeff β = 0 := by
        rw [coeff_X]
        simp [Ne.symm hb]
      rw [hX, sub_zero] at hβ
      have hI : β.mapDomain Subtype.val ≠ Finsupp.single v.1 1 := by
        rw [← mapDomain_single]
        exact fun h => hb (mapDomain_injective Subtype.val_injective h)
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hβ
      have e := weightIdentity_2 p (finsuppEqAdd_11 (MvPolynomial.mem_support_iff.2 ha))
      rw [weight_single, smul_eq_mul, one_mul] at e
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [← constantCoeff_eq, constantCoeffEqCoeff, coeff_X] at ha
        simp [Ne.symm hI] at ha
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 ha0
      have h1 := le_weight_of_ne_zero' (fun v : elimInr (depInProof r n) => p ^ v.1.2) (Finsupp.mem_support_iff.1 hu)
      have : 0 < p ^ u.1.2 := Nat.pow_pos (Fact.out : p.Prime).pos
      beta_reduce at h1 e ⊢
      omega
  · simp only [Function.Embedding.coe_subtype]
    rw [coeffEqMapDomain] at ha
    obtain ⟨b, hb, e⟩ := addIdentity_12 ha
    rw [← finsuppIdentity_6, ← weightIdentity_2 p e]
    exact hQ b hb

end Arithmetic.WittCoordinateVanishing
