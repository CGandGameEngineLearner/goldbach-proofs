module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.DepRestrictSupport
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.DepHi
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.DepSupported

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']

omit [Fact p.Prime] in
theorem depEqCoeff (z : Pt p ι S) (v : elimInr dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := aeval_X _ _

theorem evalIdentity_5 {z z' : Pt p ι S}
    (h : ∀ l, WittVector.truncate (dep l) (z l) = WittVector.truncate (dep l) (z' l)) :
    ev K dep z = ev K dep z' := by
  refine algHom_ext fun v => ?_
  rw [depEqCoeff, depEqCoeff]
  exact DepWittVectorTheory.wittVectorIffCoeff.1 (h v.1.1) v.1.2 v.2

theorem subfieldIdentity (φ : S →ₐ[K] S') (z : Pt p ι S) (Q : idealMvPowerSeries K dep) :
    φ (ev K dep z Q) = ev K dep (Pt.map (φ : S →+* S') z) Q := by
  have : φ.comp (ev K dep z) = ev K dep (Pt.map (φ : S →+* S') z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, depEqCoeff, depEqCoeff, Pt.map, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun this Q

theorem Pt.addIdentity_41 (f : S →+* S') (x y : Pt p ι S) : Pt.map f (x + y) = Pt.map f x + Pt.map f y := by
  funext l
  exact _root_.map_add (WittVector.map f) (x l) (y l)

theorem Pt.wittVectorIdentity_4 (f : S →+* S') (z : ι → ℤ) : Pt.map f (wittVector_2 p S z) = wittVector_2 p S' z := by
  funext l
  exact map_intCast (WittVector.map f) (z l)

theorem wittVectorIdentity_2 (z : Pt p ι S) (l : ι) :
    WittVector.truncate (dep l) (Pt.map (ev K dep z : idealMvPowerSeries K dep →+* S) (aevalIdentity p dep K) l) =
      WittVector.truncate (dep l) (z l) := by
  refine DepWittVectorTheory.wittVectorIffCoeff.2 fun j hj => ?_
  rw [Pt.map, WittVector.map_coeff, DepWittVectorTheory.aevalIdentityIdentity hj]
  exact depEqCoeff z _

theorem depEqQ (Q : idealMvPowerSeries K dep) : ev K dep (aevalIdentity p dep K) Q = Q := by
  have : ev K dep (aevalIdentity p dep K) = AlgHom.id K _ := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, DepWittVectorTheory.aevalIdentityEqZero]
    rfl
  exact DFunLike.congr_fun this Q

theorem depEqConstantCoeff (Q : idealMvPowerSeries K dep) : ev K dep (0 : Pt p ι K) Q = constantCoeff Q := by
  have : ev K dep (0 : Pt p ι K) = aeval (0 : elimInr dep → K) := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, aeval_X]
    exact WittVector.zero_coeff _ _ _
  rw [this, aeval_zero]
  rfl

theorem wittVectorIdentity_5 [CharP S p] {z z' : ι → ℤ} {l : ι} {n : ℕ} (h : z l ≡ z' l [ZMOD (p : ℤ) ^ n]) :
    WittVector.truncate n (wittVector_2 p S z l) = WittVector.truncate n (wittVector_2 p S z' l) := by
  have hp : WittVector.truncate n ((p : WittVector p S) ^ n) = WittVector.truncate n 0 := by
    refine DepWittVectorTheory.wittVectorIffCoeff.2 fun j hj => ?_
    rw [WittVector.coeff_p_pow_eq_zero p S hj.ne, WittVector.zero_coeff]
  obtain ⟨c, hc⟩ := h.dvd
  have e : wittVector_2 p S z' l = wittVector_2 p S z l + (p : WittVector p S) ^ n * (c : WittVector p S) := by
    rw [wittVector_2, wittVector_2, eq_add_of_sub_eq' hc]
    push_cast
    rfl
  rw [e, map_add, map_mul, hp, map_zero, zero_mul, add_zero]

theorem wittVectorIdentity_8 (z : ι → ℤ) (l : ι) : (wittVector_2 p S z l).coeff 0 = (z l : S) := by
  exact map_intCast (WittVector.constantCoeff (p := p) (R := S)) (z l)

theorem pderivIdentity_2 (I : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries K dep) : D p K I Q = (isRelPrimeBind p dep K Q).coeff I := rfl

private theorem Pt.hIdentity {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E) (f : A →+* B)
    (z : Pt p ι A) : Pt.map g (Pt.map f z) = Pt.map (g.comp f) z := by
  funext l
  ext j
  simp only [Pt.map, WittVector.map_coeff, RingHom.comp_apply]

private theorem Pt.toFunEqZero {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    Pt.map f (0 : Pt p ι A) = 0 := by
  funext l
  exact _root_.map_zero (WittVector.map f)

private theorem aevalIdentityIdentity_34 {A B : Type} [CommRing A] [CommRing B] (f : idealMvPowerSeries A dep →+* idealMvPowerSeries B dep)
    (hf : ∀ v, f (X v) = X v) : Pt.map f (aevalIdentity p dep A) = aevalIdentity p dep B := by
  funext l
  ext1 j
  rw [Pt.map, WittVector.map_coeff]
  by_cases hj : j < dep l
  · rw [DepWittVectorTheory.aevalIdentityIdentity hj, DepWittVectorTheory.aevalIdentityIdentity hj, hf]
  · simp [aevalIdentity, hj]

omit [Fact p.Prime] in
private theorem depEqMvPolynomial_2 (Q : idealMvPowerSeries K dep) :
    ev K dep (aevalIdentity p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (aevalIdentity p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, DepWittVectorTheory.aevalIdentityEqZero, mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

variable (K dep) in
private def evalEqZero (x η : Pt p ι S) : idealMvPowerSeries (idealMvPowerSeries K dep) dep →ₐ[K] S :=
  aevalTower (ev K dep x) fun v => (η v.1.1).coeff v.1.2

private theorem depIdentity_57 (x η : Pt p ι S) (Q : idealMvPowerSeries K dep) :
    evalEqZero dep K x η (isRelPrimeBind p dep K Q) = ev K dep (x + η) Q := by
  rw [isRelPrimeBind, subfieldIdentity, Pt.addIdentity_41, Pt.hIdentity]
  refine DFunLike.congr_fun (evalIdentity_5 fun l => ?_) Q
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, evalEqZero, aevalTower_comp_C, wittVectorIdentity_2]
  congr 1
  refine DepWittVectorTheory.wittVectorIffCoeff.2 fun j hj => ?_
  rw [Pt.map, WittVector.map_coeff, DepWittVectorTheory.aevalIdentityIdentity hj]
  exact aevalTower_X _ _ _

omit [Fact p.Prime] in
private theorem depIdentity_63 (x η : Pt p ι S) (I : ProjectiveVarietiesCondition dep) (R : idealMvPowerSeries K dep) :
    evalEqZero dep K x η (monomial I R) = ev K dep x R * ev K dep η (monomial I 1) := by
  rw [monomial_eq, monomial_eq, C_1, one_mul, map_mul, map_finsuppProd, map_finsuppProd, evalEqZero, aevalTower_C]
  simp only [map_pow, aevalTower_X, depEqCoeff]

omit [Fact p.Prime] in
private theorem depIdentity_33 (x η : Pt p ι S) {G : idealMvPowerSeries (idealMvPowerSeries K dep) dep} {s : Finset (ProjectiveVarietiesCondition dep)} (hs : G.support ⊆ s) :
    evalEqZero dep K x η G = ∑ I ∈ s, ev K dep x (G.coeff I) * ev K dep η (monomial I 1) := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum, ← Finset.sum_subset hs]
  · exact Finset.sum_congr rfl fun I _ => depIdentity_63 x η I _
  · intro I _ hI
    rw [notMem_support_iff.1 hI, map_zero, zero_mul]

theorem aevalIdentity_10 (x η : Pt p ι S) (Q : idealMvPowerSeries K dep) {s : Finset (ProjectiveVarietiesCondition dep)} (hs : (isRelPrimeBind p dep K Q).support ⊆ s) :
    ev K dep (x + η) Q = ∑ I ∈ s, ev K dep x (D p K I Q) * ev K dep η (monomial I 1) := by
  rw [← depIdentity_57, depIdentity_33 x η hs]
  rfl

private theorem depIdentity_17 (x : Pt p ι S) (I : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries K dep) :
    (ev K dep (Pt.map (C : S →+* idealMvPowerSeries S dep) x + aevalIdentity p dep S) Q).coeff I = ev K dep x (D p K I Q) := by
  have h : mapAlgHom (ev K dep x) (isRelPrimeBind p dep K Q) =
      ev K dep (Pt.map (C : S →+* idealMvPowerSeries S dep) x + aevalIdentity p dep S) Q := by
    rw [isRelPrimeBind, subfieldIdentity, Pt.addIdentity_41, Pt.hIdentity,
      aevalIdentityIdentity_34 (A := idealMvPowerSeries K dep) (B := S) _ fun v => by rw [RingHom.coe_coe, mapAlgHom_apply, map_X]]
    refine DFunLike.congr_fun (evalIdentity_5 fun l => ?_) Q
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    congr 1
    refine DepWittVectorTheory.wittVectorIffCoeff.2 fun j hj => ?_
    rw [Pt.map, Pt.map, WittVector.map_coeff, WittVector.map_coeff, DepWittVectorTheory.aevalIdentityIdentity hj]
    exact (map_C _ _).trans (congrArg C (depEqCoeff x _))
  rw [← h, mapAlgHom_apply, coeff_map]
  rfl

theorem depEqOne : D p K (0 : ProjectiveVarietiesCondition dep) = 1 := by
  refine LinearMap.ext fun Q => ?_
  have h : (evalEqZero dep K (aevalIdentity p dep K) 0 : idealMvPowerSeries (idealMvPowerSeries K dep) dep →+* idealMvPowerSeries K dep) = constantCoeff := by
    refine ringHom_ext (fun R => ?_) fun v => ?_
    · rw [RingHom.coe_coe, evalEqZero, aevalTower_C, depEqQ, constantCoeff_C]
    · rw [RingHom.coe_coe, evalEqZero, aevalTower_X, constantCoeff_X]
      exact WittVector.zero_coeff _ _ _
  have h' := depIdentity_57 (aevalIdentity p dep K) 0 Q
  rw [add_zero, depEqQ, ← RingHom.coe_coe, h] at h'
  exact h'

theorem constantCoeffEqCoeff (I : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries K dep) : constantCoeff (D p K I Q) = Q.coeff I := by
  rw [← depEqConstantCoeff (p := p), ← depIdentity_17, Pt.toFunEqZero, zero_add, depEqQ]

theorem mulEqHasAntidiagonal [DecidableEq ι] (I : ProjectiveVarietiesCondition dep) (Q R : idealMvPowerSeries K dep) :
    D p K I (Q * R) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, D p K q.1 Q * D p K q.2 R := by
  rw [pderivIdentity_2, map_mul, coeff_mul]
  rfl

theorem addIdentity_12 [DecidableEq ι] {I a : ProjectiveVarietiesCondition dep} {Q : idealMvPowerSeries K dep} (ha : a ∈ (D p K I Q).support) :
    ∃ b ∈ Q.support, mapDomainEqDegree p b = mapDomainEqDegree p a + mapDomainEqDegree p I := by
  exact DepWittVectorTheory.addIdentity_186 ha

theorem depIdentity_23 [Finite ι] [DecidableEq ι] (w : ι → ℕ) : {a : ProjectiveVarietiesCondition dep | mapDomainEqDegree p a = w}.Finite := by
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun v : elimInr dep => w v.1.1)).subset ?_
  rintro a rfl v
  refine Finsupp.le_weight (fun u : elimInr dep => if u.1.1 = v.1.1 then p ^ u.1.2 else 0) ?_ a
  simp [(Fact.out : p.Prime).ne_zero]

private theorem monomialIdentity_34 (I J : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries K dep) {s : Finset (ProjectiveVarietiesCondition dep)} (hs : (isRelPrimeBind p dep K Q).support ⊆ s) :
    D p K I (D p K J Q) = ∑ L ∈ s, (D p K J (monomial L 1)).coeff I • D p K L Q := by
  have hw : ∀ R : idealMvPowerSeries K dep, ev K dep (Pt.map (C : idealMvPowerSeries (idealMvPowerSeries K dep) dep →+* idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K dep) dep) dep)
      (Pt.map (C : idealMvPowerSeries K dep →+* idealMvPowerSeries (idealMvPowerSeries K dep) dep) (aevalIdentity p dep K))) R = C (C R) := fun R => by
    rw [Pt.hIdentity]
    have h := subfieldIdentity (IsScalarTower.toAlgHom K (idealMvPowerSeries K dep) (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K dep) dep) dep)) (aevalIdentity p dep K) R
    rw [depEqQ] at h
    exact h.symm
  rw [pderivIdentity_2 I, isRelPrimeBind, ← depIdentity_17, Pt.addIdentity_41, add_assoc, aevalIdentity_10 _ _ Q hs, coeff_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [hw, coeff_C_mul, coeff_C_mul, depIdentity_17, depEqMvPolynomial_2, coeff_map, algebraMap_eq, mul_comm,
    smul_eq_C_mul]

private theorem coeffIdentity_147 (I J : ProjectiveVarietiesCondition dep) (R : idealMvPowerSeries K dep) : (D p K J R).coeff I = (D p K I R).coeff J := by
  classical
  have hw : ∀ T : idealMvPowerSeries K dep, ev K dep (Pt.map (C : idealMvPowerSeries K dep →+* idealMvPowerSeries (idealMvPowerSeries K dep) dep) (aevalIdentity p dep K)) T = C T := fun T => by
    have h := subfieldIdentity (IsScalarTower.toAlgHom K (idealMvPowerSeries K dep) (idealMvPowerSeries (idealMvPowerSeries K dep) dep)) (aevalIdentity p dep K) T
    rw [depEqQ] at h
    exact h.symm
  rw [pderivIdentity_2 J, isRelPrimeBind, add_comm, aevalIdentity_10 _ _ R (s := insert I (isRelPrimeBind p dep K R).support) (Finset.subset_insert _ _),
    coeff_sum, coeff_sum, Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _)]
  · rw [hw, mul_comm, coeff_C_mul, depEqMvPolynomial_2, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp
  · intro L _ hL
    rw [hw, mul_comm, coeff_C_mul, depEqMvPolynomial_2, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp [hL]

theorem mulEqDepIdentity [Finite ι] [DecidableEq ι] (I J : ProjectiveVarietiesCondition dep) :
    D p K I * D p K J =
      ∑ L ∈ (depIdentity_23 (p := p) (mapDomainEqDegree p I + mapDomainEqDegree p J)).toFinset, (D p K J (monomial L 1)).coeff I • D p K L := by
  refine LinearMap.ext fun Q => ?_
  rw [Module.End.mul_apply, LinearMap.sum_apply,
    monomialIdentity_34 I J Q (s := (depIdentity_23 (p := p) (mapDomainEqDegree p I + mapDomainEqDegree p J)).toFinset ∪ (isRelPrimeBind p dep K Q).support)
      Finset.subset_union_right]
  refine (Finset.sum_subset Finset.subset_union_left fun L _ hL => ?_).symm
  have h0 : (D p K J (monomial L 1)).coeff I = 0 := by
    by_contra h
    obtain ⟨b, hb, e⟩ := addIdentity_12 (mem_support_iff.2 h)
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)] at e
    exact hL ((Set.Finite.mem_toFinset _).2 e)
  rw [h0, zero_smul]

theorem commuteInProof_19 (I J : ProjectiveVarietiesCondition dep) : Commute (D p K I) (D p K J) := by
  refine LinearMap.ext fun Q => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, monomialIdentity_34 I J Q subset_rfl, monomialIdentity_34 J I Q subset_rfl]
  exact Finset.sum_congr rfl fun L _ => by rw [coeffIdentity_147]

theorem mvPolynomialIdentity_45 {A : Type} [CommRing A] (f : K →+* A) (I : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries K dep) :
    D p A I (MvPolynomial.map f Q) = MvPolynomial.map f (D p K I Q) := by
  let _ : Algebra K A := f.toAlgebra
  have h := depIdentity_17 (aevalIdentity p dep A) I Q
  rw [depEqMvPolynomial_2] at h
  refine Eq.trans ?_ h
  rw [pderivIdentity_2, isRelPrimeBind, ev, ev]
  exact congrArg (fun G : idealMvPowerSeries (idealMvPowerSeries A dep) dep => G.coeff I) (aeval_map_algebraMap A _ Q)

theorem depIdentity_13 (y : Pt p ι K) (x : Pt p ι S) (Q : idealMvPowerSeries K dep) :
    ev K dep x (algebraicIndependentEqZero dep K y Q) = ev K dep (Pt.map (algebraMap K S) y + x) Q := by
  rw [algebraicIndependentEqZero, subfieldIdentity, Pt.addIdentity_41, Pt.hIdentity]
  refine DFunLike.congr_fun (evalIdentity_5 fun l => ?_) Q
  have hC : (ev K dep x : idealMvPowerSeries K dep →+* S).comp C = algebraMap K S := (ev K dep x).comp_algebraMap
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, wittVectorIdentity_2, hC]

theorem depEqAlgHom : algebraicIndependentEqZero dep K (0 : Pt p ι K) = AlgHom.id K _ := by
  refine AlgHom.ext fun Q => ?_
  rw [algebraicIndependentEqZero, Pt.toFunEqZero, zero_add, depEqQ]
  rfl

theorem trdegIdentity_2 (y y' : Pt p ι K) (Q : idealMvPowerSeries K dep) : algebraicIndependentEqZero dep K (y + y') Q = algebraicIndependentEqZero dep K y (algebraicIndependentEqZero dep K y' Q) := by
  conv_rhs => rw [algebraicIndependentEqZero, depIdentity_13]
  rw [algebraicIndependentEqZero, Pt.addIdentity_41, add_comm (Pt.map _ y), add_assoc]
  rfl

theorem depIdentity_27 {y y' : Pt p ι K}
    (h : ∀ l, WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    algebraicIndependentEqZero dep K y = algebraicIndependentEqZero dep K y' := by
  refine evalIdentity_5 fun l => ?_
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
  congr 1
  refine DepWittVectorTheory.wittVectorIffCoeff.2 fun j hj => ?_
  rw [Pt.map, Pt.map, WittVector.map_coeff, WittVector.map_coeff, DepWittVectorTheory.wittVectorIffCoeff.1 (h l) j hj]

theorem depIdentity_14 (y : Pt p ι K) (I : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries K dep) :
    (algebraicIndependentEqZero dep K y Q).coeff I = ev K dep y (D p K I Q) := by
  exact depIdentity_17 y I Q

theorem depIdentity_38 (y : Pt p ι K) (I : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries K dep) :
    algebraicIndependentEqZero dep K y (D p K I Q) = D p K I (algebraicIndependentEqZero dep K y Q) := by
  rw [pderivIdentity_2 I (algebraicIndependentEqZero dep K y Q), isRelPrimeBind, depIdentity_13, algebraicIndependentEqZero, ← depIdentity_17, Pt.addIdentity_41, Pt.hIdentity, add_assoc]
  rfl

theorem existsSupport [DecidableEq ι] {y : Pt p ι K} {a : ProjectiveVarietiesCondition dep} {Q : idealMvPowerSeries K dep} (ha : a ∈ (algebraicIndependentEqZero dep K y Q).support) :
    ∃ b ∈ Q.support, (∀ l, mapDomainEqDegree p a l ≤ mapDomainEqDegree p b l) ∧ ∀ l, y l = 0 → mapDomainEqDegree p a l = mapDomainEqDegree p b l := by
  rw [mem_support_iff, depIdentity_14, (D p K a Q).as_sum, map_sum] at ha
  obtain ⟨c, hc, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨b, hb, e⟩ := addIdentity_12 hc
  refine ⟨b, hb, fun l => by rw [e]; exact Nat.le_add_left _ _, fun l hl => ?_⟩
  have h0 : mapDomainEqDegree p c l = 0 := by
    rw [mapDomainEqDegree, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v hvImpl => ?_
    have hvl : v.1.1 ≠ l := by
      rintro rfl
      refine hNeInProof ?_
      rw [ev, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero hvImpl, mul_zero]
      rw [hl, WittVector.zero_coeff, zero_pow (Finsupp.mem_support_iff.1 hvImpl)]
    simp [hvl]
  rw [e, Pi.add_apply, h0, zero_add]

theorem finsuppIdentity_18 [DecidableEq ι] (v u : elimInr dep) :
    (u = v → D p K (Finsupp.single v 1) (X u) = 1) ∧
    (u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2 → D p K (Finsupp.single v 1) (X u) = 0) ∧
    D p K (Finsupp.single v 1) (X u) ∈ supported K {t : elimInr dep | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2} := by
  rw [pderivIdentity_2, DepWittVectorTheory.depIdentity_41]
  refine ⟨?_, fun h => ?_, add_mem ?_ (DepWittVectorTheory.depMemSupported u _)⟩
  · rintro rfl
    rw [DepWittVectorTheory.depEqZero_7 fun h => lt_irrefl _ h.2]
    simp
  · have hNeInProof : u ≠ v := by
      rintro rfl
      simp at h
    rw [DepWittVectorTheory.depEqZero_7 fun hvImpl => h.elim (fun h => h hvImpl.1.symm) fun h => lt_asymm h hvImpl.2]
    simp [hNeInProof]
  · split_ifs
    exacts [one_mem _, zero_mem _]

private theorem finsuppIdentity_35 [DecidableEq ι] (v : elimInr dep) (Q R : idealMvPowerSeries K dep) :
    D p K (Finsupp.single v 1) (Q * R) =
      D p K (Finsupp.single v 1) Q * R + Q * D p K (Finsupp.single v 1) R := by
  rw [mulEqHasAntidiagonal, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ]
  simp [depEqOne, add_comm]

theorem finsuppEqElimInr [Finite ι] [DecidableEq ι] (v : elimInr dep) (Q : idealMvPowerSeries K dep) :
    D p K (Finsupp.single v 1) Q = ∑ u : elimInr dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have h0 : (0 : ProjectiveVarietiesCondition dep) ≠ Finsupp.single v 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
    rw [pderivIdentity_2, algHom_C]
    change (C (C c) : idealMvPowerSeries (idealMvPowerSeries K dep) dep).coeff _ = _
    simp [coeff_C, h0]
  | add Q R hQ hR => simp only [map_add, hQ, hR, mul_add, Finset.sum_add_distrib]
  | mul_X Q u hQ =>
    rw [finsuppIdentity_35, hQ, Finset.sum_mul]
    have h : Q * D p K (Finsupp.single v 1) (X u) =
        ∑ t : elimInr dep, D p K (Finsupp.single v 1) (X t) * (Q * pderiv t (X u)) := by
      rw [Finset.sum_eq_single u]
      · rw [pderiv_X_self, mul_one, mul_comm]
      · intro t _ ht
        rw [pderiv_X_of_ne ht.symm, mul_zero, mul_zero]
      · simp
    rw [h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pderiv_mul]
    ring

theorem pderivEqZero_5 [Finite ι] [DecidableEq ι] {l : ι} {Q : idealMvPowerSeries K dep}
    (h : ∀ v : elimInr dep, v.1.1 = l → D p K (Finsupp.single v 1) Q = 0) (v : elimInr dep) (hvImpl : v.1.1 = l) :
    pderiv v Q = 0 := by
  induction hn : dep l - v.1.2 using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    have e := finsuppEqElimInr (p := p) v Q
    rw [h v hvImpl, Finset.sum_eq_single v, (finsuppIdentity_18 v v).1 rfl, one_mul] at e
    · exact e.symm
    · intro u _ hu
      by_cases hlt : u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2
      · rw [(finsuppIdentity_18 v u).2.1 hlt, zero_mul]
      · push Not at hlt
        have hul : u.1.1 = l := hlt.1.trans hvImpl
        have hlev : v.1.2 < u.1.2 := lt_of_le_of_ne hlt.2 fun e' => hu (DepWittVectorTheory.uEqV_2 hlt.1 e'.symm)
        have hu2 : u.1.2 < dep l := hul ▸ u.2
        rw [ih (dep l - u.1.2) (by omega) u hul rfl, mul_zero]
    · simp

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
