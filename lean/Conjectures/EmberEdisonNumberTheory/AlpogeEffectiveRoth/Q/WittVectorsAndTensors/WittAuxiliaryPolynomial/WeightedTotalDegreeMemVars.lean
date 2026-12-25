module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.FilteredWittVectors.MulCompatibleAddSubgroups

@[expose] public section

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

variable {σ R : Type*} [CommRing R] {w : σ → ℕ}

namespace WeightedHomogeneousComponentEqZeroTheory
theorem finsuppIdentity_10 {M : Type*} [AddCommMonoid M] (u : σ → M) (v : σ) :
    Finsupp.weight u (Finsupp.single v 1) = u v := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

theorem aEqZero_4 {c : R} {a : σ →₀ ℕ} (ha : a ∈ (C c : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h0
  · exact h0.symm
  · exact absurd rfl ha

theorem aEqFinsupp {v : σ} {a : σ →₀ ℕ} (ha : a ∈ (X v : MvPolynomial σ R).support) :
    a = Finsupp.single v 1 := by
  classical
  rw [mem_support_iff, coeff_X'] at ha
  split_ifs at ha with h0
  · exact h0.symm
  · exact absurd rfl ha
end WeightedHomogeneousComponentEqZeroTheory

open WeightedHomogeneousComponentEqZeroTheory

theorem PolynomialCondition.mono {N N' : ℕ} {P : MvPolynomial σ R} (h : PolynomialCondition w N P) (hN : N ≤ N') : PolynomialCondition w N' P :=
  fun a ha => (h a ha).trans hN
theorem SupportFinsuppCondition.mono {s s' : ℕ} {P : MvPolynomial σ R} (h : SupportFinsuppCondition w s P) (hs : s' ≤ s) : SupportFinsuppCondition w s' P :=
  fun a ha => hs.trans (h a ha)
theorem PolynomialCondition.aevalIff (N : ℕ) : PolynomialCondition w N (0 : MvPolynomial σ R) := fun a ha => by simp at ha
theorem SupportFinsuppCondition.aevalIff (s : ℕ) : SupportFinsuppCondition w s (0 : MvPolynomial σ R) := fun a ha => by simp at ha
theorem SupportFinsuppCondition.numberFieldEqOne (P : MvPolynomial σ R) : SupportFinsuppCondition w 0 P := fun _ _ => Nat.zero_le _
theorem PolynomialCondition.C (N : ℕ) (c : R) : PolynomialCondition w N (C c : MvPolynomial σ R) := fun a ha => by
  rw [aEqZero_4 ha]; simp
theorem PolynomialCondition.add {N : ℕ} {P Q : MvPolynomial σ R} (h : PolynomialCondition w N P) (h' : PolynomialCondition w N Q) : PolynomialCondition w N (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h1 | h1
  exacts [h a h1, h' a h1]
theorem SupportFinsuppCondition.add {s : ℕ} {P Q : MvPolynomial σ R} (h : SupportFinsuppCondition w s P) (h' : SupportFinsuppCondition w s Q) : SupportFinsuppCondition w s (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h1 | h1
  exacts [h a h1, h' a h1]
theorem PolynomialCondition.existsCharZeroIsAlgClosed {N : ℕ} {P : MvPolynomial σ R} (h : PolynomialCondition w N P) : PolynomialCondition w N (-P) :=
  fun a ha => h a (by simpa using ha)
theorem SupportFinsuppCondition.existsCharZeroIsAlgClosed {s : ℕ} {P : MvPolynomial σ R} (h : SupportFinsuppCondition w s P) : SupportFinsuppCondition w s (-P) :=
  fun a ha => h a (by simpa using ha)
theorem PolynomialCondition.smul {N : ℕ} {P : MvPolynomial σ R} (c : R) (h : PolynomialCondition w N P) : PolynomialCondition w N (c • P) := by
  intro a ha; apply h; rw [mem_support_iff] at ha ⊢; intro h0; apply ha; simp [coeff_smul, h0]
theorem SupportFinsuppCondition.smul {s : ℕ} {P : MvPolynomial σ R} (c : R) (h : SupportFinsuppCondition w s P) : SupportFinsuppCondition w s (c • P) := by
  intro a ha; apply h; rw [mem_support_iff] at ha ⊢; intro h0; apply ha; simp [coeff_smul, h0]
theorem PolynomialCondition.mprInProof {ι : Type*} {t : Finset ι} {N : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, PolynomialCondition w N (P i)) : PolynomialCondition w N (∑ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using PolynomialCondition.aevalIff N
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem SupportFinsuppCondition.mprInProof {ι : Type*} {t : Finset ι} {s : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, SupportFinsuppCondition w s (P i)) : SupportFinsuppCondition w s (∑ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using SupportFinsuppCondition.aevalIff s
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem PolynomialCondition.mul {N N' : ℕ} {P Q : MvPolynomial σ R} (h : PolynomialCondition w N P) (h' : PolynomialCondition w N' Q) :
    PolynomialCondition w (N + N') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact add_le_add (h b hb) (h' c hc)
theorem SupportFinsuppCondition.mul {s s' : ℕ} {P Q : MvPolynomial σ R} (h : SupportFinsuppCondition w s P) (h' : SupportFinsuppCondition w s' Q) :
    SupportFinsuppCondition w (s + s') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact add_le_add (h b hb) (h' c hc)
theorem PolynomialCondition.inlMemInr {ι : Type*} {t : Finset ι} {N : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, PolynomialCondition w (N i) (P i)) : PolynomialCondition w (∑ i ∈ t, N i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (PolynomialCondition.C (w := w) 0 (1 : R))
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem SupportFinsuppCondition.inlMemInr {ι : Type*} {t : Finset ι} {s : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, SupportFinsuppCondition w (s i) (P i)) : SupportFinsuppCondition w (∑ i ∈ t, s i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (SupportFinsuppCondition.numberFieldEqOne (w := w) (1 : MvPolynomial σ R))
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem polynomialConditionIffWeighted (N : ℕ) (P : MvPolynomial σ R) : PolynomialCondition w N P ↔ weightedTotalDegree w P ≤ N := by
  simp [PolynomialCondition, weightedTotalDegree, Finset.sup_le_iff]

namespace WeightedHomogeneousComponentEqZeroTheory
variable (w) in
def aevalIdentity_26 : MvPolynomial σ R →ₐ[R] (MvPolynomial σ R)[X] :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ (w v)

theorem aevalIdentityEqPolynomial_2 (a : σ →₀ ℕ) (c : R) :
    aevalIdentity_26 w (monomial a c) = Polynomial.C (monomial a c) * Polynomial.X ^ Finsupp.weight w a := by
  classical
  rw [aevalIdentity_26, aeval_monomial, monomial_eq, Finsupp.weight_apply]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    map_mul, map_prod, map_pow, Polynomial.algebraMap_apply, algebraMap_eq, smul_eq_mul]
  rw [mul_assoc]; congr 3
  exact Finset.sum_congr rfl fun v _ => mul_comm _ _

theorem aevalIdentityEqWeightedHomogeneous (P : MvPolynomial σ R) (j : ℕ) :
    (aevalIdentity_26 w P).coeff j = weightedHomogeneousComponent w j P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, weightedHomogeneousComponent_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aevalIdentityEqPolynomial_2, Polynomial.coeff_C_mul_X_pow]
  by_cases h : Finsupp.weight w a = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem pEqZero_8 {P : MvPolynomial σ R} (h : aevalIdentity_26 w P = 0) : P = 0 := by
  classical
  ext a
  have h1 := congrArg (fun q => q.coeff (Finsupp.weight w a)) h
  simp only [aevalIdentityEqWeightedHomogeneous, Polynomial.coeff_zero] at h1
  have := coeffIdentity_35 a h1
  simpa [coeff_weightedHomogeneousComponent] using this

theorem aevalIdentityEqWeightedTotalDegree {P : MvPolynomial σ R} (hP : P ≠ 0) :
    (aevalIdentity_26 w P).natDegree = weightedTotalDegree w P := by
  classical
  have hNeInProof : P.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image P.support (Finsupp.weight w) hNeInProof
  have htop : weightedTotalDegree w P = Finsupp.weight w a :=
    le_antisymm (Finset.sup_le hmax) (le_weightedTotalDegree w ha)
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [aevalIdentityEqWeightedHomogeneous]
    exact weightedHomogeneousComponent_eq_zero _ _ hj
  · rw [aevalIdentityEqWeightedHomogeneous, htop]
    intro h0
    have := coeffIdentity_35 a h0
    simp [coeff_weightedHomogeneousComponent] at this
    exact (mem_support_iff.1 ha) this

theorem polynomialIff_6 (s : ℕ) (P : MvPolynomial σ R) :
    SupportFinsuppCondition w s P ↔ Polynomial.X ^ s ∣ aevalIdentity_26 w P := by
  classical
  rw [Polynomial.X_pow_dvd_iff]
  constructor
  · intro h d hd
    rw [aevalIdentityEqWeightedHomogeneous]
    apply weightedHomogeneousComponent_eq_zero'
    intro a ha hw
    have := h a ha
    omega
  · intro h a ha
    by_contra hlt
    push_neg at hlt
    have h2 := h _ hlt
    rw [aevalIdentityEqWeightedHomogeneous] at h2
    have := coeffIdentity_35 a h2
    simp [coeff_weightedHomogeneousComponent] at this
    exact (mem_support_iff.1 ha) this

open Classical in
theorem supportedIffPolynomialCondition (t : Set σ) (P : MvPolynomial σ R) :
    P ∈ supported R t ↔ PolynomialCondition (fun v => if v ∈ t then 0 else 1) 0 P := by
  rw [mem_supported]
  constructor
  · intro h a ha
    rw [Nat.le_zero, Finsupp.weight_apply, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro v hvImpl
    have : v ∈ t := h (Finset.mem_coe.2 ((mem_vars_iff_mem_support (p := P) v).2 ⟨a, ha, hvImpl⟩))
    simp [this]
  · intro h v hvImpl
    obtain ⟨a, ha, hva⟩ := (mem_vars_iff_mem_support (p := P) v).1 (Finset.mem_coe.1 hvImpl)
    by_contra hvt
    have h1 := h a ha
    rw [Nat.le_zero, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at h1
    have h2 := h1 v hva
    simp [hvt] at h2
    exact (Finsupp.mem_support_iff.1 hva) h2
end WeightedHomogeneousComponentEqZeroTheory

theorem weightedTotalDegreeIdentity [IsDomain R] {P Q : MvPolynomial σ R} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    weightedTotalDegree w (P * Q) = weightedTotalDegree w P + weightedTotalDegree w Q := by
  rw [← aevalIdentityEqWeightedTotalDegree (mul_ne_zero hP hQ), ← aevalIdentityEqWeightedTotalDegree hP, ← aevalIdentityEqWeightedTotalDegree hQ, map_mul]
  exact Polynomial.natDegree_mul (fun h => hP (pEqZero_8 h)) (fun h => hQ (pEqZero_8 h))
theorem PolynomialCondition.actionInProof [IsDomain R] {N : ℕ} {P Q : MvPolynomial σ R} (h : PolynomialCondition w N P) (hP : P ≠ 0)
    (hd : Q ∣ P) : PolynomialCondition w N Q := by
  obtain ⟨S, rfl⟩ := hd
  have hQ : Q ≠ 0 := left_ne_zero_of_mul hP
  have hS : S ≠ 0 := right_ne_zero_of_mul hP
  rw [polynomialConditionIffWeighted] at h ⊢
  rw [weightedTotalDegreeIdentity hQ hS] at h
  omega
theorem SupportFinsuppCondition.aInProof [IsDomain R] {s : ℕ} {P U : MvPolynomial σ R} (h : SupportFinsuppCondition w s (U * P))
    (hU : constantCoeff U ≠ 0) : SupportFinsuppCondition w s P := by
  rw [polynomialIff_6] at h ⊢
  rw [map_mul] at h
  refine Prime.pow_dvd_of_dvd_mul_left Polynomial.prime_X s ?_ h
  rw [Polynomial.X_dvd_iff, aevalIdentityEqWeightedHomogeneous]
  intro h0
  have := coeffIdentity_35 0 h0
  apply hU
  simpa [constantCoeff_eq, coeff_weightedHomogeneousComponent] using this
theorem qMemSupported [IsDomain R] {t : Set σ} {P Q : MvPolynomial σ R} (h : P ∈ supported R t)
    (hP : P ≠ 0) (hd : Q ∣ P) : Q ∈ supported R t := by
  rw [supportedIffPolynomialCondition] at h ⊢
  exact h.actionInProof hP hd

def mvPolynomialInProof_14 (R : Type*) [CommRing R] (u : σ → ℤ) : MulCompatibleAddSubgroups (MvPolynomial σ R) where
  F x := { carrier := {P | ∀ a ∈ P.support, Finsupp.weight u a ≤ x}
           zero_mem' := fun a ha => by simp at ha
           add_mem' := fun {P Q} hP hQ a ha => by
             classical
             rcases Finset.mem_union.mp (support_add ha) with h | h
             exacts [hP a h, hQ a h]
           neg_mem' := fun {P} hP a ha => hP a (by simpa using ha) }
  one := by
    show ∀ a ∈ (1 : MvPolynomial σ R).support, Finsupp.weight u a ≤ 0
    intro a ha
    rw [← C_1] at ha
    rw [aEqZero_4 ha]; simp
  mul := by
    intro x y a b ha hb
    show ∀ c ∈ (a * b).support, Finsupp.weight u c ≤ x + y
    classical
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.mp (support_mul a b hc)
    rw [map_add]; exact add_le_add (ha d hd) (hb e he)
theorem mvPolynomialIffSupport {u : σ → ℤ} {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ (mvPolynomialInProof_14 R u).F x ↔ ∀ a ∈ P.support, Finsupp.weight u a ≤ x := Iff.rfl
theorem monotoneMvPolynomial (u : σ → ℤ) : Monotone (mvPolynomialInProof_14 R u).F := fun x y hxy P hP =>
  mvPolynomialIffSupport.2 fun a ha => (mvPolynomialIffSupport.1 hP a ha).trans hxy
theorem mvPolynomialMembership (u : σ → ℤ) (c : R) : C c ∈ (mvPolynomialInProof_14 R u).F 0 :=
  mvPolynomialIffSupport.2 fun a ha => by rw [aEqZero_4 ha]; simp
theorem mvPolynomialMembership_2 (u : σ → ℤ) (v : σ) : X v ∈ (mvPolynomialInProof_14 R u).F (u v) :=
  mvPolynomialIffSupport.2 fun a ha => by rw [aEqFinsupp ha, finsuppIdentity_10]
theorem finsuppIdentity_2 (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ)) a = (Finsupp.weight w a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul]
theorem mvPolynomialIffPolynomialCondition {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ (mvPolynomialInProof_14 R fun v => (w v : ℤ)).F N ↔ PolynomialCondition w N P := by
  rw [mvPolynomialIffSupport]
  refine forall₂_congr fun a _ => ?_
  rw [finsuppIdentity_2, Nat.cast_le]
theorem mvPolynomialIff_3 {s : ℕ} {P : MvPolynomial σ R} :
    P ∈ (mvPolynomialInProof_14 R fun v => -(w v : ℤ)).F (-s) ↔ SupportFinsuppCondition w s P := by
  rw [mvPolynomialIffSupport]
  refine forall₂_congr fun a _ => ?_
  have : Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
    rw [← finsuppIdentity_2]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
  rw [this, neg_le_neg_iff, Nat.cast_le]

theorem MulCompatibleAddSubgroups.pow {S : Type*} [CommRing S] (Φ : MulCompatibleAddSubgroups S) {x : ℤ} {a : S} (h : a ∈ Φ.F x) (r : ℕ) :
    a ^ r ∈ Φ.F (r * x) := by
  induction r with
  | zero => simpa using Φ.one
  | succ r ih =>
    have := Φ.mul ih h
    rw [pow_succ]
    convert this using 2
    push_cast; ring
theorem MulCompatibleAddSubgroups.inlMemInr {S ι : Type*} [CommRing S] (Φ : MulCompatibleAddSubgroups S) {t : Finset ι} {x : ι → ℤ} {a : ι → S}
    (h : ∀ i ∈ t, a i ∈ Φ.F (x i)) : ∏ i ∈ t, a i ∈ Φ.F (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
theorem MulCompatibleAddSubgroups.natAbsMvPolynomial {S : Type*} [CommRing S] (Φ : MulCompatibleAddSubgroups S) (c : ℤ) : (c : S) ∈ Φ.F 0 := by
  rw [← zsmul_one]
  exact AddSubgroup.zsmul_mem _ Φ.one c

namespace WeightedHomogeneousComponentEqZeroTheory
theorem filterPadicAlgCl.term {S : Type*} [CommRing S] [Algebra R S] (Φ : MulCompatibleAddSubgroups S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (a : σ →₀ ℕ) (ha : a ∈ P.support) :
    algebraMap R S (AddMonoidAlgebra.coeff P a) * ∏ i ∈ a.support, g i ^ a i ∈ Φ.F (Finsupp.weight u a) := by
  have h2 : ∏ i ∈ a.support, g i ^ a i ∈ Φ.F (∑ i ∈ a.support, (a i : ℤ) * u i) :=
    WittVectorDegrees.MulCompatibleAddSubgroups.inlMemInr Φ fun i hi => WittVectorDegrees.MulCompatibleAddSubgroups.pow Φ (hg i ((mem_vars_iff_mem_support (p := P) i).2 ⟨a, ha, hi⟩)) (a i)
  have := Φ.mul (hR (AddMonoidAlgebra.coeff P a)) h2
  rw [zero_add] at this
  convert this using 2
  simp [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
end WeightedHomogeneousComponentEqZeroTheory

theorem MulCompatibleAddSubgroups.mvPolynomialEqAlgebraMap_2 {S : Type*} [CommRing S] [Algebra R S] (Φ : MulCompatibleAddSubgroups S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP : ∀ a ∈ P.support, Finsupp.weight u a = x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun a ha => ?_
  rw [← hP a ha]
  exact WeightedHomogeneousComponentEqZeroTheory.filterPadicAlgCl.term Φ hR u g P hg a ha
theorem MulCompatibleAddSubgroups.mvPolynomialLeSupport {S : Type*} [CommRing S] [Algebra R S] (Φ : MulCompatibleAddSubgroups S) (hm : Monotone Φ.F)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP : ∀ a ∈ P.support, Finsupp.weight u a ≤ x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun a ha => ?_
  exact hm (hP a ha) (WeightedHomogeneousComponentEqZeroTheory.filterPadicAlgCl.term Φ hR u g P hg a ha)

end WittVectorDegrees
