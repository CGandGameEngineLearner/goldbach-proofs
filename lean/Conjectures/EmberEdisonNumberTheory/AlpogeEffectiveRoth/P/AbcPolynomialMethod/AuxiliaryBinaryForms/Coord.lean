import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AuxiliaryBinaryForms.Chart
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AuxiliaryBinaryForms.SumEqProd

open MvPolynomial

noncomputable section
namespace Arithmetic.ChartVanishingPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

namespace PrimeCharPCondition_141

variable {m : ℕ}

def coordImpl (l : Fin 2) (j : Fin (m + 1)) : elimInr (depInProof 2 (m + 1)) := ⟨(l, j), j.2⟩

def coordInProof_15 (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) (l : Fin 2) (j : Fin (m + 1)) : ℕ := b (coordImpl l j)

def finsuppEquivFunOnFinite_15 (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) : ProjectiveVarietiesCondition (depInProof 2 (m + 1)) :=
  Finsupp.equivFunOnFinite.symm fun v =>
    (![(Fin.cons c α : Fin (m + 1) → ℕ), (Fin.cons c' α' : Fin (m + 1) → ℕ)] v.1.1) ⟨v.1.2, v.2⟩

theorem coordEqCons (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    coordInProof_15 (finsuppEquivFunOnFinite_15 c α c' α') 0 = Fin.cons c α := rfl

theorem coordEqCons_2 (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    coordInProof_15 (finsuppEquivFunOnFinite_15 c α c' α') 1 = Fin.cons c' α' := rfl

theorem coordEqSuccPos (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    coordInProof_15 b 0 0 = b ⟨(0, 0), Nat.succ_pos m⟩ := rfl

theorem bIdentity_27 {b b' : ProjectiveVarietiesCondition (depInProof 2 (m + 1))} (h : ∀ l, coordInProof_15 b l = coordInProof_15 b' l) :
    b = b' := by
  ext ⟨⟨l, j⟩, hj⟩
  exact congrFun (h l) ⟨j, hj⟩

theorem bEqCoord (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    b = finsuppEquivFunOnFinite_15 (coordInProof_15 b 0 0) (Fin.tail (coordInProof_15 b 0))
      (coordInProof_15 b 1 0) (Fin.tail (coordInProof_15 b 1)) := by
  refine bIdentity_27 fun l => ?_
  fin_cases l
  · exact (Fin.cons_self_tail (coordInProof_15 b 0)).symm
  · exact (Fin.cons_self_tail (coordInProof_15 b 1)).symm

theorem tailEqB (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) {c c' : ℕ} (hc : c = coordInProof_15 b 0 0)
    (hc' : c' = coordInProof_15 b 1 0) :
    finsuppEquivFunOnFinite_15 c (Fin.tail (coordInProof_15 b 0)) c' (Fin.tail (coordInProof_15 b 1)) = b := by
  subst hc hc'
  exact (bEqCoord b).symm

theorem expBoundEqIci {M : Type*} [AddCommMonoid M] (w : elimInr (depInProof 2 (m + 1)) → M)
    (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    Finsupp.weight w b = ∑ l : Fin 2, ∑ j : Fin (m + 1), coordInProof_15 b l j • w (coordImpl l j) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

theorem coordIdentity_12 (p : ℕ) (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) (l : Fin 2) :
    mapDomainEqDegree p b l = ∑ j : Fin (m + 1), coordInProof_15 b l j * p ^ (j : ℕ) := by
  rw [mapDomainEqDegree, expBoundEqIci]
  fin_cases l <;> simp [coordImpl]

theorem tailIdentity (p : ℕ) (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) (l : Fin 2) :
    mapDomainEqDegree p b l = coordInProof_15 b l 0 + logHeightLeFinrank_3 p (Fin.tail (coordInProof_15 b l)) := by
  rw [coordIdentity_12, Fin.sum_univ_succ, logHeightLeFinrank_3]
  simp [Fin.tail, mul_comm]

theorem addIdentity_590 (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    mapDomainEqDegree p (finsuppEquivFunOnFinite_15 c α c' α') 0 = c + logHeightLeFinrank_3 p α ∧
      mapDomainEqDegree p (finsuppEquivFunOnFinite_15 c α c' α') 1 = c' + logHeightLeFinrank_3 p α' := by
  refine ⟨?_, ?_⟩ <;>
    simp only [tailIdentity, coordEqCons, coordEqCons_2, Fin.cons_zero,
      Fin.tail_cons]

theorem finsuppWeightEqValuationIdentity (p : ℕ) (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    finsuppWeight_5 p m b = valuationIdentity_5 p (Fin.tail (coordInProof_15 b 0)) + valuationIdentity_5 p (Fin.tail (coordInProof_15 b 1)) := by
  rw [finsuppWeight_5, expBoundEqIci, Fin.sum_univ_two, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [valuationIdentity_5, Fin.tail, coordImpl, mul_comm]

theorem finsuppWeightEqValuationIdentity_2 (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    finsuppWeight_5 p m (finsuppEquivFunOnFinite_15 c α c' α') = valuationIdentity_5 p α + valuationIdentity_5 p α' := by
  rw [finsuppWeightEqValuationIdentity, coordEqCons, coordEqCons_2, Fin.tail_cons,
    Fin.tail_cons]

theorem finsuppIdentity_4 (p : ℕ) (hp : p ≠ 0) (ω : Fin 2 → ℝ) (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    asIdealEqP p ω b = (ω 0 * mapDomainEqDegree p b 0 + ω 1 * mapDomainEqDegree p b 1) / (p : ℝ) ^ m := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rw [asIdealEqP, expBoundEqIci, coordIdentity_12, coordIdentity_12, Fin.sum_univ_two]
  simp only [natDegreeBound, depInProof, coordImpl, nsmul_eq_mul]
  push_cast
  rw [add_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> field_simp <;> ring

theorem polynomialLtU {polynomialInProof_4 matrixInProof c s u e0 : ℕ} (hcs : c = polynomialInProof_4 + matrixInProof + s)
    (h : (e0 + 2 + 1) * c < (e0 + 2 - 1) * polynomialInProof_4 + (c + u)) : polynomialInProof_4 + (e0 + 2) * (matrixInProof + s) < u := by
  subst hcs
  simp only [Nat.add_succ_sub_one] at h
  nlinarith

section Linear
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem monomialIdentity_62 (a : ProjectiveVarietiesCondition dep) (t : K) : monomial a t = t • monomial a 1 := by
  rw [smul_monomial, smul_eq_mul, mul_one]

theorem sumIdentity_425 {A : Type*} (f : idealMvPowerSeries K dep →ₗ[K] idealMvPowerSeries K dep) (u : A →₀ K) (g : A → ProjectiveVarietiesCondition dep)
    (b : ProjectiveVarietiesCondition dep) :
    (f (u.sum fun a t => monomial (g a) t)).coeff b =
      u.sum fun a t => t * (f (monomial (g a) 1)).coeff b := by
  simp only [Finsupp.sum, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [monomialIdentity_62, map_smul, coeff_smul, smul_eq_mul]

theorem bMemMonomial (f : idealMvPowerSeries K dep →ₗ[K] idealMvPowerSeries K dep) (Q : idealMvPowerSeries K dep) {b : ProjectiveVarietiesCondition dep}
    (hb : b ∈ (f Q).support) : ∃ a ∈ Q.support, b ∈ (f (monomial a 1)).support := by
  rw [mem_support_iff, Q.as_sum, map_sum, coeff_sum] at hb
  obtain ⟨a, ha, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [monomialIdentity_62, map_smul, coeff_smul, smul_eq_mul] at hNeInProof
  exact ⟨a, ha, mem_support_iff.2 (right_ne_zero_of_mul hNeInProof)⟩

end Linear

private def depInProof_117 (p N : ℕ) (x : ℕ × (Fin m → ℕ) × (Fin m → ℕ)) : ProjectiveVarietiesCondition (depInProof 2 (m + 1)) :=
  finsuppEquivFunOnFinite_15 x.1 x.2.1 (N * p ^ m - x.1 - logHeightLeFinrank_3 p x.2.1 - logHeightLeFinrank_3 p x.2.2) x.2.2

private def depInProof_111 (p D i N : ℕ) (x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ)) :
    ProjectiveVarietiesCondition (depInProof 2 (m + 1)) :=
  finsuppEquivFunOnFinite_15 (D * p ^ m + i * p ^ m + x.1.2) x.2.1
    (N * p ^ m - (D * p ^ m + i * p ^ m + x.1.2) - logHeightLeFinrank_3 p x.2.2) x.2.2

private def existsLogCard (p m D i : ℕ) {q : ℕ} (c : Fin q × (SubmoduleCondition p m D i ⊕ ArithmeticCardConditionCarrier p m D i)) : ℕ :=
  Sum.elim (fun x => valuationIdentity_5 p x.1.2.1 + valuationIdentity_5 p x.1.2.2) (fun x => valuationIdentity_5 p x.1.2.1 + valuationIdentity_5 p x.1.2.2)
    c.2

private def elimMonomial (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m D i N : ℕ) {q : ℕ}
    (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K))
    (c : Fin q × (SubmoduleCondition p m D i ⊕ ArithmeticCardConditionCarrier p m D i)) (a : PlaceCarrier p m N) : K :=
  Sum.elim
    (fun x => (arithmeticActionAevalIdentity p K m (B' c.1) (monomial (depInProof_117 p N a.1) 1)).coeff (depInProof_117 p N x.1))
    (fun x => (chartImpl p K m (x.1.1.1 + 2) (arithmeticActionAevalIdentity p K m (B' c.1)
      (monomial (depInProof_117 p N a.1) 1))).coeff (depInProof_111 p D i N x.1)) c.2

private theorem matrixIdentityLtPlaceCarrier (hcountImpl : MatrixIdentityValuationIdentity_2) {p m q D i N : ℕ} {T : ℝ} (hp : 2 ≤ p)
    (hq : 2 ≤ q) (hT : 0 < T) (hm : 1 ≤ m) (hi : 1 ≤ i) (hAddLeFoldl : ParWidthFactorialBoundTestData q m D i N T) :
    ∑' c : Fin q × (SubmoduleCondition p m D i ⊕ ArithmeticCardConditionCarrier p m D i), matrixIdentity_3 p m T ^ existsLogCard p m D i c <
      ∑' a : PlaceCarrier p m N, matrixIdentity_3 p m T ^ (valuationIdentity_5 p a.1.2.1 + valuationIdentity_5 p a.1.2.2) := by
  refine lt_of_eq_of_lt ?_ (hcountImpl q p m D i N T hq hp hT hm hi hAddLeFoldl)
  rw [ENNReal.tsum_prod', tsum_congr fun _ => Summable.tsum_sum ENNReal.summable ENNReal.summable]
  simp only [existsLogCard, Sum.elim_inl, Sum.elim_inr, tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private theorem valuationIdentityBound_12 (hframe : PrimeCharPCondition_98) (hchart : PrimeCharPCondition_97) {p : ℕ}
    [Fact p.Prime] {K : Type} [Field K] [CharP K p] {D i N q : ℕ}
    (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K))
    (c : Fin q × (SubmoduleCondition p m D i ⊕ ArithmeticCardConditionCarrier p m D i)) (a : PlaceCarrier p m N)
    (h : elimMonomial p K m D i N B' c a ≠ 0) :
    existsLogCard p m D i c ≤ valuationIdentity_5 p a.1.2.1 + valuationIdentity_5 p a.1.2.2 := by
  obtain ⟨v, x | x⟩ := c
  · have hx := (hframe p K m (B' v) _ _ (mem_support_iff.2 h)).2
    simpa only [existsLogCard, Sum.elim_inl, depInProof_117, finsuppWeightEqValuationIdentity_2] using hx
  · obtain ⟨b, hb, hx⟩ :=
      bMemMonomial (chartImpl p K m (x.1.1.1 + 2)).toLinearMap _ (mem_support_iff.2 h)
    have hx' := ((hchart p K m (x.1.1.1 + 2) b).1 _ hx).2.2.trans (hframe p K m (B' v) _ b hb).2
    simpa only [existsLogCard, Sum.elim_inr, depInProof_117, depInProof_111, finsuppWeightEqValuationIdentity_2] using hx'

section Poly
variable {K : Type} [Field K] {p N : ℕ}

private def mvPolynomialInProof_349 (p N : ℕ) (u : PlaceCarrier p m N →₀ K) : idealMvPowerSeries K (depInProof 2 (m + 1)) :=
  u.sum fun a t => monomial (depInProof_117 p N a.1) t

private theorem injectiveGt_34 :
    Function.Injective fun a : PlaceCarrier p m N => depInProof_117 p N a.1 := by
  intro a a' h
  have h0 := congrArg (fun b => coordInProof_15 b 0) h
  have h1 := congrArg (fun b => coordInProof_15 b 1) h
  simp only [depInProof_117, coordEqCons, coordEqCons_2, Fin.cons_inj]
    at h0 h1
  exact Subtype.ext (Prod.ext h0.1 (Prod.ext h0.2 h1.2))

private theorem mvPolynomialIdentity_321 (u : PlaceCarrier p m N →₀ K) (a : PlaceCarrier p m N) :
    (mvPolynomialInProof_349 p N u).coeff (depInProof_117 p N a.1) = u a := by
  rw [mvPolynomialInProof_349, Finsupp.sum, coeff_sum, Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · exact fun a' _ hNeInProof => by simp [coeff_monomial, injectiveGt_34.ne hNeInProof]
  · exact fun ha => by simp [Finsupp.notMem_support_iff.1 ha]

private theorem mvPolynomialNeZero_54 {u : PlaceCarrier p m N →₀ K} (hu : u ≠ 0) : mvPolynomialInProof_349 p N u ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, u a ≠ 0 := by simpa using DFunLike.ne_iff.1 hu
  intro h
  exact ha (by simpa [h] using (mvPolynomialIdentity_321 u a).symm)

private theorem addEqPow_62 {u : PlaceCarrier p m N →₀ K} {b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))}
    (hb : b ∈ (mvPolynomialInProof_349 p N u).support) : mapDomainEqDegree p b 0 + mapDomainEqDegree p b 1 = N * p ^ m := by
  rw [mem_support_iff, mvPolynomialInProof_349, Finsupp.sum, coeff_sum] at hb
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  obtain rfl : depInProof_117 p N a.1 = b := by
    by_contra hNeInProof
    exact ha (by simp [coeff_monomial, hNeInProof])
  obtain ⟨h0, h1⟩ := addIdentity_590 p a.1.1 a.1.2.1
    (N * p ^ m - a.1.1 - logHeightLeFinrank_3 p a.1.2.1 - logHeightLeFinrank_3 p a.1.2.2) a.1.2.2
  rw [depInProof_117, h0, h1]
  have := a.2
  omega

end Poly

section Bounds
variable {K : Type} [Field K] {p D i N : ℕ} {Q : idealMvPowerSeries K (depInProof 2 (m + 1))}

private theorem qMemSubmoduleDep_20 [Fact p.Prime]
    (hiso : ∀ b ∈ Q.support, mapDomainEqDegree p b 0 + mapDomainEqDegree p b 1 = N * p ^ m) : Q ∈ submoduleDep_2 p _ K 1 N := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine depIffSupport_2.2 fun b hb => ?_
  have h : (mapDomainEqDegree p b 0 : ℝ) + mapDomainEqDegree p b 1 = N * (p : ℝ) ^ m := by exact_mod_cast hiso b hb
  have hp' : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  rw [finsuppIdentity_4 p hp, Pi.one_apply, Pi.one_apply, one_mul, one_mul, h, mul_div_cancel_right₀ _ hp']

private theorem powBoundInProof_1270 (hiso : ∀ b ∈ Q.support, mapDomainEqDegree p b 0 + mapDomainEqDegree p b 1 = N * p ^ m)
    (hlowImpl : ∀ x : SubmoduleCondition p m D i, Q.coeff (depInProof_117 p N x.1) = 0) :
    ∀ b ∈ Q.support, (D + i) * p ^ m ≤ mapDomainEqDegree p b 0 := by
  intro b hb
  by_contra hlt
  push Not at hlt
  have hbt := hiso b hb
  rw [tailIdentity] at hlt
  have h0 := hlowImpl ⟨(coordInProof_15 b 0 0, Fin.tail (coordInProof_15 b 0), Fin.tail (coordInProof_15 b 1)), hlt⟩
  have hc' : N * p ^ m - coordInProof_15 b 0 0 - logHeightLeFinrank_3 p (Fin.tail (coordInProof_15 b 0)) -
      logHeightLeFinrank_3 p (Fin.tail (coordInProof_15 b 1)) = coordInProof_15 b 1 0 := by
    rw [tailIdentity, tailIdentity] at hbt
    omega
  rw [depInProof_117, tailEqB b rfl hc'] at h0
  exact (mem_support_iff.1 hb) h0

private theorem qMemSubmoduleDep_22 [Fact p.Prime]
    (hlowImpl : ∀ b ∈ Q.support, (D + i) * p ^ m ≤ mapDomainEqDegree p b 0) : Q ∈ submoduleDep_3 p _ K (valuationLtOne_2 {0}) (D + i) := by
  have hp : p.Prime := Fact.out
  refine depIffSupport_3.2 fun b hb => ?_
  rw [finsuppIdentity_4 p hp.ne_zero, le_div_iff₀ (pow_pos (Nat.cast_pos.2 hp.pos) m)]
  simp only [valuationLtOne_2, Fin.isValue, Finset.mem_singleton, ↓reduceIte, one_mul, one_ne_zero, zero_mul,
    add_zero]
  exact_mod_cast hlowImpl b hb

private theorem hbChart (hchart : PrimeCharPCondition_97) [Fact p.Prime] [CharP K p]
    (hiso : ∀ b ∈ Q.support, mapDomainEqDegree p b 0 + mapDomainEqDegree p b 1 = N * p ^ m)
    (hlowImpl : ∀ b ∈ Q.support, (D + i) * p ^ m ≤ mapDomainEqDegree p b 0)
    (valuationWithZero_4 : ∀ x : ArithmeticCardConditionCarrier p m D i, (chartImpl p K m (x.1.1.1 + 2) Q).coeff (depInProof_111 p D i N x.1) = 0)
    {e : ℕ} (he : 1 ≤ e) : ChartSupportCondition p K m e ((e - 1) * (D * p ^ m)) Q := by
  intro b hb
  obtain ⟨a, ha, hb'⟩ := bMemMonomial (chartImpl p K m e).toLinearMap _ hb
  obtain ⟨hc, h1, -⟩ := (hchart p K m e a).1 b hb'
  rcases Nat.lt_or_ge e 2 with he2Impl | he2Impl
  · obtain rfl : e = 1 := by omega
    simpa using (hchart p K m 1 a).2 b hb'
  · obtain ⟨e0, rfl⟩ : ∃ e0, e = e0 + 2 := ⟨e - 2, by omega⟩
    have hlo : D * p ^ m + i * p ^ m ≤ mapDomainEqDegree p a 0 := by
      rw [← add_mul]
      exact hlowImpl a ha
    have hia := hiso a ha
    rw [← coordEqSuccPos] at hc ⊢
    obtain ⟨s, hs⟩ : ∃ s, coordInProof_15 b 0 0 = D * p ^ m + i * p ^ m + s :=
      ⟨mapDomainEqDegree p a 0 - (D * p ^ m + i * p ^ m), by rw [hc]; omega⟩
    by_contra hlt
    push Not at hlt
    rw [tailIdentity p b 0] at hlt
    have h0 := valuationWithZero_4 ⟨((e0, s), Fin.tail (coordInProof_15 b 0), Fin.tail (coordInProof_15 b 1)), polynomialLtU hs hlt⟩
    have hb1 := tailIdentity p b 1
    have hc' : N * p ^ m - (D * p ^ m + i * p ^ m + s) - logHeightLeFinrank_3 p (Fin.tail (coordInProof_15 b 1)) =
        coordInProof_15 b 1 0 := by
      omega
    rw [depInProof_111, tailEqB b hs.symm hc'] at h0
    exact (mem_support_iff.1 hb) h0

end Bounds

end PrimeCharPCondition_141

open PrimeCharPCondition_141

theorem countFrame : LogConditionCondition_9 := by
  intro hcountImpl hframe hchart p _ K _ _ m q D i N T B' hq hT hm hi hAddLeFoldl
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu0, hu⟩ := WittVectorDegrees.actionEqY (k := K)
    (fun a : PlaceCarrier p m N => valuationIdentity_5 p a.1.2.1 + valuationIdentity_5 p a.1.2.2) (existsLogCard p m D i)
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)) (matrixIdentityLtOne hp.two_le hT)
    (matrixIdentityLtPlaceCarrier hcountImpl hp.two_le hq hT hm hi hAddLeFoldl) (elimMonomial p K m D i N B')
    (valuationIdentityBound_12 hframe hchart B')
  have hiso : ∀ v, ∀ b ∈ (arithmeticActionAevalIdentity p K m (B' v) (mvPolynomialInProof_349 p N u)).support,
      mapDomainEqDegree p b 0 + mapDomainEqDegree p b 1 = N * p ^ m := by
    intro v b hb
    obtain ⟨a, ha, hb⟩ := bMemMonomial (arithmeticActionAevalIdentity p K m (B' v)).toLinearMap _ hb
    rw [(hframe p K m (B' v) a b hb).1]
    exact addEqPow_62 ha
  have hlowImpl v := powBoundInProof_1270 (hiso v) fun x =>
    (sumIdentity_425 (arithmeticActionAevalIdentity p K m (B' v)).toLinearMap u _ _).trans (hu (v, .inl x))
  refine ⟨mvPolynomialInProof_349 p N u, mvPolynomialNeZero_54 hu0,
    qMemSubmoduleDep_20 fun b => addEqPow_62,
    fun v => ⟨qMemSubmoduleDep_22 (hlowImpl v), fun e he => ?_⟩⟩
  refine hbChart hchart (hiso v) (hlowImpl v) (fun x => ?_) he
  exact (sumIdentity_425 ((chartImpl p K m (x.1.1.1 + 2)).comp (arithmeticActionAevalIdentity p K m (B' v))).toLinearMap u _
    _).trans (hu (v, .inr x))

end Arithmetic.ChartVanishingPolynomial
