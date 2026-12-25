module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.Submodule

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ConstantCoeffEqCoeffPderivTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

section frobenius
variable {S : Type} [CommRing S]

theorem wittVectorEqCoeff_23 (hp : (p : S) = 0) (x : WittVector p S) (k : ℕ) :
    (WittVector.frobenius x).coeff k = x.coeff k ^ p := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  · have : CharP S p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
    exact WittVector.coeff_frobenius_charP p x k

theorem wittVectorEqCoeff_13 (hp : (p : S) = 0) (i : ℕ) (x : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] x).coeff k = x.coeff k ^ p ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', wittVectorEqCoeff_23 hp, ih, ← pow_mul, ← pow_succ]

theorem coeffIdentity_22 (hp : (p : S) = 0) (i : ι → ℕ) (z : Pt p ι S) (l : ι) (k : ℕ) :
    (Pt.valuationBound_3 i z l).coeff k = (z l).coeff k ^ p ^ i l :=
  wittVectorEqCoeff_13 hp _ _ _

theorem addIdentity_135 (i : ι → ℕ) (x y : Pt p ι S) : Pt.valuationBound_3 i (x + y) = Pt.valuationBound_3 i x + Pt.valuationBound_3 i y :=
  funext fun l => iterate_map_add WittVector.frobenius (i l) (x l) (y l)

omit [Fact p.Prime] in
theorem valueEqZero_216 {A : Type} [CommRing A] (hp : (p : A) = 0) (S : Type) [CommRing S] [Algebra A S] :
    (p : S) = 0 := by
  rw [← map_natCast (algebraMap A S), hp, map_zero]

end frobenius

variable {A : Type} [CommRing A]

omit [Fact p.Prime] in
theorem aevalIdentityEqElimInr (v : elimInr dep) : (aevalIdentity p dep A v.1.1).coeff v.1.2 = X v := by
  simp only [aevalIdentity, WittVector.coeff_mk, dite_eq_left v.2]
  rfl

theorem depIdentity_50 (hp : (p : A) = 0) {S : Type} [CommRing S] [Algebra A S] (z : Pt p ι S) (Q : idealMvPowerSeries A dep) :
    ev A dep (Pt.valuationBound_3 (fun _ => 1) z) Q = ev A dep z (expand p Q) := by
  have : ev A dep (Pt.valuationBound_3 (fun _ => 1) z) = (ev A dep z).comp (expand p) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [depEqCoeff, coeffIdentity_22 (valueEqZero_216 hp S), AlgHom.comp_apply, expand_X, map_pow, depEqCoeff, pow_one]
  rw [this, AlgHom.comp_apply]

variable (p dep A) in
def mvPolynomialElimInr_10 (b : Bool) : Pt p ι (MvPolynomial (Bool × elimInr dep) A) :=
  Pt.map ((rename (Prod.mk b) : idealMvPowerSeries A dep →ₐ[A] _) : idealMvPowerSeries A dep →+* MvPolynomial (Bool × elimInr dep) A) (aevalIdentity p dep A)

theorem expandInProof_2 (hp : (p : A) = 0) (b : Bool) :
    Pt.map ((expand p (σ := Bool × elimInr dep) (R := A) :) : _ →+* _) (mvPolynomialElimInr_10 p dep A b) =
      Pt.valuationBound_3 (fun _ => 1) (mvPolynomialElimInr_10 p dep A b) := by
  funext l
  ext1 k
  rw [coeffIdentity_22 (valueEqZero_216 hp _)]
  simp only [Pt.map, mvPolynomialElimInr_10, WittVector.map_coeff, aevalIdentity, WittVector.coeff_mk]
  split_ifs with h
  · have e : rename (Prod.mk b) (X ⟨(l, k), h⟩ : idealMvPowerSeries A dep) = X (b, (⟨(l, k), h⟩ : elimInr dep)) := rename_X _ _
    simp only [RingHom.coe_coe, e, pow_one]
    exact expand_X p _
  · simp [(Fact.out : p.Prime).ne_zero]

theorem depIdentity_62 {T : idealMvPowerSeries A dep}
    (h : ev A dep (mvPolynomialElimInr_10 p dep A false + mvPolynomialElimInr_10 p dep A true) T =
      ev A dep (mvPolynomialElimInr_10 p dep A false) T * ev A dep (mvPolynomialElimInr_10 p dep A true) T)
    (S : Type) [CommRing S] [Algebra A S] (x y : Pt p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  let ψ : MvPolynomial (Bool × elimInr dep) A →ₐ[A] S :=
    aeval fun q => ((bif q.1 then y else x) q.2.1.1).coeff q.2.1.2
  have hψ : ∀ b l, WittVector.truncate (dep l) (Pt.map (ψ : _ →+* S) (mvPolynomialElimInr_10 p dep A b) l) =
      WittVector.truncate (dep l) ((bif b then y else x) l) := fun b l => by
    ext k
    have hk : (aevalIdentity p dep A l).coeff k = X ⟨(l, k), k.2⟩ := aevalIdentityEqElimInr ⟨(l, k), k.2⟩
    simp only [WittVector.coeff_truncate, Pt.map, mvPolynomialElimInr_10, WittVector.map_coeff, hk, RingHom.coe_coe]
    exact (congrArg ψ (rename_X _ _)).trans (aeval_X _ _)
  have hx := evalIdentity_5 (K := A) (hψ false)
  have hy := evalIdentity_5 (K := A) (hψ true)
  have hxy : ev A dep (Pt.map (ψ : _ →+* S) (mvPolynomialElimInr_10 p dep A false) +
      Pt.map (ψ : _ →+* S) (mvPolynomialElimInr_10 p dep A true)) = ev A dep (x + y) :=
    evalIdentity_5 fun l => by simp only [Pi.add_apply, map_add, hψ, Bool.cond_true, Bool.cond_false]
  have := congrArg ψ h
  rw [map_mul, subfieldIdentity, subfieldIdentity, subfieldIdentity, Pt.addIdentity_41, hx, hy, hxy] at this
  exact this

theorem expandEqT {σ : Type} (hp : (p : A) = 0) {T : MvPolynomial σ A} (h : ∀ v, pderiv v T = 0) :
    ∃ T', expand p T' = T := by
  classical
  have hd : ∀ a ∈ T.support, ∀ v, p ∣ a v := fun a ha v => by
    by_contra hvImpl
    have hv0Impl : a v ≠ 0 := fun h0 => hvImpl (h0 ▸ dvd_zero p)
    have e : a - Finsupp.single v 1 + Finsupp.single v 1 = a :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hv0Impl))
    have e' : (((a - Finsupp.single v 1 : σ →₀ ℕ) v : ℕ) : A) + 1 = (a v : A) := by
      have := congrArg (fun f : σ →₀ ℕ => ((f v : ℕ) : A)) e
      simpa using this
    have h0 := coeff_pderiv (i := v) T (a - Finsupp.single v 1)
    rw [h v, e, e'] at h0
    have hu : IsUnit (a v : A) := by
      have : IsCoprime (p : A) (a v : A) := (((Fact.out : p.Prime).coprime_iff_not_dvd).2 hvImpl).cast
      rwa [hp, isCoprime_zero_left] at this
    exact mem_support_iff.1 ha (hu.mul_left_eq_zero.1 h0.symm)
  refine ⟨∑ a ∈ T.support, monomial (a.mapRange (· / p) (Nat.zero_div p)) (T.coeff a), ?_⟩
  rw [map_sum]
  conv_rhs => rw [T.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [expand_monomial]
  congr 2
  ext v
  simp [Nat.mul_div_cancel' (hd a ha v)]

theorem constantCoeffEqCoeffExpandZero (hp : (p : A) = 0) {T : idealMvPowerSeries A dep} (h : DepConstantCoeffDepData p (expand p T)) : DepConstantCoeffDepData p T where
  zero := by
    have := h.zero
    rwa [constantCoeff_eq, coeff_expand_zero p (Fact.out : p.Prime).ne_zero] at this
  add := depIdentity_62 <| expand_injective (Fact.out : p.Prime).pos <| by
    rw [map_mul, subfieldIdentity, subfieldIdentity, subfieldIdentity, Pt.addIdentity_41, expandInProof_2 hp, expandInProof_2 hp, ← addIdentity_135,
      depIdentity_50 hp, depIdentity_50 hp, depIdentity_50 hp, h.add]

theorem qEqEvalEval [Fintype ι] [DecidableEq ι] (hp : (p : A) = 0) {T : idealMvPowerSeries A dep}
    (h : DepConstantCoeffDepData p T) (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) :
    ∃ T' : idealMvPowerSeries A dep, DepConstantCoeffDepData p T' ∧ expand p T' = T := by
  have hd : ∀ v : elimInr dep, pderiv v T = 0 := fun v =>
    pderivEqZero_5 (p := p) (fun u _ => by rw [h.algebraMapIdentity_36, h1, map_zero, zero_mul]) v rfl
  obtain ⟨T', rfl⟩ := expandEqT hp hd
  exact ⟨T', constantCoeffEqCoeffExpandZero hp h, rfl⟩

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ConstantCoeffEqCoeffPderivTheory
