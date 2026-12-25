import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AuxiliaryBinaryForms.WittVectorMemMvPolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep

open MvPolynomial
namespace Arithmetic.ChartVanishingPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem powEqWittVector [CharP S p] {w : WittVector p S}
    (hw : w.coeff 0 = 0) (k : ℕ) : ∃ y, w ^ k = WittVector.verschiebung^[k] y := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    have hWEqWittVector : w = WittVector.verschiebung^[1] (w.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact hw
    have h := WittVector.iterate_verschiebung_mul y (w.shift 1) k 1
    rw [← hWEqWittVector, ← hy, ← pow_succ] at h
    exact ⟨_, h⟩

private theorem wittVectorEqZero_5 (n : ℕ) (y d : WittVector p S) :
    WittVector.truncate n (WittVector.verschiebung^[n] y * d) = 0 :=
  RingHom.mem_ker.1 <| (WittVector.mem_ker_truncate n _).2 fun j hj => by
    rw [WittVector.iterate_verschiebung_mul_left,
      WittVector.iterate_verschiebung_coeff_eq_zero _ hj]

private theorem wittVectorIdentity_109 [CharP S p] (u : WittVector p S) (e m : ℕ) :
    ∃ c, WittVector.truncate (m + 1) (WittVector.teichmuller p (u.coeff 0) ^ (e + m)) =
      WittVector.truncate (m + 1) (u ^ e * c) := by
  have hw : (WittVector.teichmuller p (u.coeff 0) - u).coeff 0 = 0 := by
    have h := WittVector.add_coeff_zero u (WittVector.teichmuller p (u.coeff 0) - u)
    rw [add_sub_cancel, WittVector.teichmuller_coeff_zero] at h
    linear_combination -h
  obtain ⟨y, hy⟩ := powEqWittVector hw (m + 1)
  have hmem : (u + (WittVector.teichmuller p (u.coeff 0) - u)) ^ (e + m) ∈
      Ideal.span {u ^ e, (WittVector.teichmuller p (u.coeff 0) - u) ^ (m + 1)} :=
    Ideal.add_pow_mem_of_pow_mem_of_le (m := e) (n := m + 1) _ (Ideal.subset_span (by simp))
      (Ideal.subset_span (by simp)) (by omega)
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hmem
  refine ⟨c, ?_⟩
  rw [add_sub_cancel] at hcd
  rw [← hcd, map_add, hy, mul_comm d, wittVectorEqZero_5, add_zero, mul_comm c]

private theorem wittVectorIdentity_25 {S' : Type} [CommRing S'] (f : S →+* S') {n : ℕ}
    {a b : WittVector p S} (h : WittVector.truncate n a = WittVector.truncate n b) :
    WittVector.truncate n (WittVector.map f a) = WittVector.truncate n (WittVector.map f b) :=
  DepWittVectorTheory.wittVectorIffCoeff.2 fun j hj => by
    rw [WittVector.map_coeff, WittVector.map_coeff, DepWittVectorTheory.wittVectorIffCoeff.1 h j hj]

end Witt

section UltrafilterTendstoAtTopRepData
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {S : Type} [CommRing S] [Algebra K S]

private theorem depEqMonomial_3 {ι : Type} {dep : ι → ℕ} (a : S) (J : ProjectiveVarietiesCondition dep) :
    ev K dep (fun l => WittVector.teichmuller p (C a) * aevalIdentity p dep S l) (monomial J 1) =
      monomial J (a ^ XNeZeroWeightTheory.wt p J) := by
  have h : ∀ v : elimInr dep, (WittVector.teichmuller p (C a) * aevalIdentity p dep S v.1.1).coeff v.1.2 =
      C a ^ p ^ v.1.2 * X v := fun v => by
    rw [WittVectorDegrees.wittVectorEqCoeff, DepWittVectorTheory.aevalIdentityEqZero]
  rw [ev, aeval_monomial, map_one, one_mul, monomial_eq]
  simp only [h, mul_pow, ← pow_mul, Finsupp.prod_mul, map_pow]
  congr 1
  rw [Finsupp.prod, XNeZeroWeightTheory.wt, Finsupp.weight_apply, Finsupp.sum,
    Finset.prod_pow_eq_pow_sum]
  simp only [smul_eq_mul, mul_comm]

private theorem arithmeticActionIdentity_177 {n : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p K))
    (t : WittVector p S) (z : Fin n → WittVector p S) :
    WittVectorDegrees.arithmeticActionImpl B (fun i => t * z i) = fun i => t * WittVectorDegrees.arithmeticActionImpl B z i :=
  Matrix.mulVec_smul _ t z

end UltrafilterTendstoAtTopRepData

section Subst
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

private abbrev MvPolynomialSubfieldCarrier (K : Type) [Field K] (m : ℕ) : Type := idealMvPowerSeries K (depInProof 3 (m + 1))

private abbrev DepCarrier_3 (K : Type) [Field K] (m : ℕ) : Type :=
  idealMvPowerSeries (MvPolynomialSubfieldCarrier K m) (depInProof 2 (m + 1))

private theorem succPosIdentity_3 (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (hB : B' * B = 1) (e : ℕ) :
    ∃ φ : MvPolynomialSubfieldCarrier K m →ₐ[K] DepCarrier_3 K m,
      φ (X (succPos m)) = C (X (succPos m)) ∧ ∀ Q : idealMvPowerSeries K (depInProof 2 (m + 1)),
        φ (ev K _ (WittVectorDegrees.arithmeticActionImpl B' (supportMatrix p K m e)) Q) =
          ev K _ (Pt.map (IsScalarTower.toAlgHom K (MvPolynomialSubfieldCarrier K m) (DepCarrier_3 K m) : _ →+* _)
                (WittVectorDegrees.arithmeticActionImpl B' (supportMatrix p K m e)) +
            fun l => WittVector.teichmuller p (C (X (succPos m) ^ (e + m)) : DepCarrier_3 K m) *
              aevalIdentity p (depInProof 2 (m + 1)) (MvPolynomialSubfieldCarrier K m) l) Q := by
  obtain ⟨c, hc⟩ := wittVectorIdentity_109 (aevalIdentity p (depInProof 3 (m + 1)) K 1) e m
  have hu : (aevalIdentity p (depInProof 3 (m + 1)) K 1).coeff 0 = X (succPos m) := DepWittVectorTheory.aevalIdentityEqZero (succPos m)
  rw [hu] at hc
  set incl : MvPolynomialSubfieldCarrier K m →+* DepCarrier_3 K m :=
    ↑(IsScalarTower.toAlgHom K (MvPolynomialSubfieldCarrier K m) (DepCarrier_3 K m)) with hincl
  set ε := aevalIdentity p (depInProof 2 (m + 1)) (MvPolynomialSubfieldCarrier K m)
  set t := WittVector.teichmuller p (C (X (succPos m) ^ (e + m)) : DepCarrier_3 K m) with ht
  have htrunc : WittVector.truncate (m + 1) t = WittVector.truncate (m + 1)
      (WittVector.map incl (aevalIdentity p _ K 1) ^ e * WittVector.map incl c) := by
    have h := wittVectorIdentity_25 incl hc
    simp only [map_mul, map_pow, WittVector.map_teichmuller] at h
    rw [map_mul, map_pow, ← h, ht]
    simp [hincl, algebraMap_eq]
  set z : Pt p (Fin 3) (DepCarrier_3 K m) :=
    ![WittVector.map incl (aevalIdentity p _ K 0) + t * WittVectorDegrees.arithmeticActionImpl B ε 1,
      WittVector.map incl (aevalIdentity p _ K 1),
      WittVector.map incl (aevalIdentity p _ K 2) + WittVector.map incl c * WittVectorDegrees.arithmeticActionImpl B ε 0] with hz
  have hWittVectorTruncate : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (ev K (depInProof 3 (m + 1)) z : MvPolynomialSubfieldCarrier K m →+* _) (aevalIdentity p _ K l)) =
        WittVector.truncate (m + 1) (z l) := wittVectorIdentity_2 z
  refine ⟨ev K _ z, ?_, fun Q => ?_⟩
  · rw [depEqCoeff]
    simp [succPos, hz, WittVector.map_coeff, hu, hincl]
  rw [subfieldIdentity]
  refine DFunLike.congr_fun (evalIdentity_5 fun l => ?_) Q
  simp only [Pt.map, Pi.add_apply, depInProof]
  have hshift : t * ε l = WittVectorDegrees.arithmeticActionImpl B' (fun i => t * WittVectorDegrees.arithmeticActionImpl B ε i) l := by
    rw [arithmeticActionIdentity_177, WittVectorDegrees.arithmeticActionIdentity_4, hB, WittVectorDegrees.arithmeticActionEqEval]
  rw [WittVectorDegrees.wittVectorEqArithmeticAction, WittVectorDegrees.wittVectorEqArithmeticAction, hshift, ← congrFun (WittVectorDegrees.arithmeticActionIdentity_5 B' _ _) l]
  refine WittVectorDegrees.wittVectorIdentity_7 B' (fun i => ?_) l
  fin_cases i
  · simp only [Fin.zero_eta, supportMatrix, Matrix.cons_val_zero, map_mul, map_pow, map_add, hWittVectorTruncate,
      htrunc]
    rw [hz]
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_zero, map_add, map_mul]
    ring
  · simp only [Fin.mk_one, supportMatrix, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hWittVectorTruncate, hz]
    rfl

end Subst

theorem mapDvdMapPow : PrimeCharPCondition_78 := by
  intro p _ K _ _ m B B' e g P I hB hP
  obtain ⟨φ, hMvPolynomialEqMkQ, hφ⟩ := succPosIdentity_3 (m := m) B B' hB e
  have hdvd := map_dvd φ hP
  rw [map_pow, hMvPolynomialEqMkQ, hφ P, aevalIdentity_10 _ _ P subset_rfl, ← map_pow, C_dvd_iff_dvd_coeff] at hdvd
  have h := hdvd I
  simp only [← subfieldIdentity, depEqMonomial_3, IsScalarTower.toAlgHom_apply, algebraMap_eq,
    C_mul_monomial, coeff_sum, coeff_monomial, Finset.sum_ite_eq'] at h
  split_ifs at h with hI
  · rwa [← addIdentity_237, ← pow_mul, mul_comm] at h
  · rw [pderivIdentity_2, notMem_support_iff.1 hI, map_zero, mul_zero]
    exact dvd_zero _

end Arithmetic.ChartVanishingPolynomial
