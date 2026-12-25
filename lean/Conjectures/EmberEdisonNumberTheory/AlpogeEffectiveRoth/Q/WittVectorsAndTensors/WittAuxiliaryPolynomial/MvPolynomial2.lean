module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WittVectorIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction2

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p]

namespace XMemSupportedMemSupportedTheory
def mvPolynomialInProof_653 (k : Type*) [Field k] (n m : ℕ) : MulCompatibleAddSubgroups (MvPolynomial (V n) k) where
  F _ := (supported k {v : V n | v.2 ≤ m}).toSubring.toAddSubgroup
  one := Subalgebra.one_mem _
  mul := fun ha hb => Subalgebra.mul_mem _ ha hb

theorem mvPolynomialIffSupported {m : ℕ} {x : ℤ} {P : MvPolynomial (V n) k} :
    P ∈ (mvPolynomialInProof_653 k n m).F x ↔ P ∈ supported k {v : V n | v.2 ≤ m} := Iff.rfl

theorem monotoneMvPolynomial_6 (m : ℕ) : Monotone (mvPolynomialInProof_653 k n m).F := fun _ _ _ => le_rfl

theorem algebraMapMemMvPolynomial_2 (m : ℕ) (c : k) : algebraMap k (MvPolynomial (V n) k) c ∈ (mvPolynomialInProof_653 k n m).F 0 :=
  (supported k _).algebraMap_mem c

theorem mvPolynomialMembership_41 {m : ℕ} {v : V n} (hvImpl : v.2 ≤ m) (x : ℤ) :
    (X v : MvPolynomial (V n) k) ∈ (mvPolynomialInProof_653 k n m).F x :=
  mvPolynomialIffSupported.2 (X_mem_supported.2 hvImpl)

theorem mvPolynomialGt_19 (m : ℕ) (i : Fin n) :
    AnalyticAtCondition (mvPolynomialInProof_653 k n m) 0 m (wittVector_7 p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j hj
  by_cases h : j = 0
  · simp only [wittVector_7, WittVector.coeff_mk, h, if_true]
    exact (mvPolynomialInProof_653 k n m).one |> fun h1 => by simpa using h1
  · simp only [wittVector_7, WittVector.coeff_mk, h, if_false]
    exact mvPolynomialMembership_41 hj _

theorem mvPolynomialChart_3 (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    AnalyticAtCondition (mvPolynomialInProof_653 k n m) 0 m (chartImpl p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have h1 : AnalyticAtCondition (mvPolynomialInProof_653 k n m) 0 m (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) :=
    AnalyticAtCondition.lamWittVector (mvPolynomialMembership_41 (Nat.zero_le m) 0)
  have h2 := AnalyticAtCondition.pow (mvPolynomialGt_19 (p := p) (k := k) m i0) (e i)
  have h3 : AnalyticAtCondition (mvPolynomialInProof_653 k n m) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else wittVector_7 p fun j => X (i, j)) := by
    split_ifs
    · exact AnalyticAtCondition.ackMembership
    · exact mvPolynomialGt_19 m i
  have := AnalyticAtCondition.mul (AnalyticAtCondition.mul h1 h2) h3
  simpa [chartImpl] using this

end XMemSupportedMemSupportedTheory

open XMemSupportedMemSupportedTheory in
theorem arithmeticActionMemSupported {m : ℕ} {z : Fin n → WittVector p (MvPolynomial (V n) k)}
    (hz : ∀ i, ∀ j ≤ m, (z i).coeff j ∈ supported k {v : V n | v.2 ≤ m})
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m}) :
    ev k (arithmeticActionImpl B z) P ∈ supported k {v : V n | v.2 ≤ m} := by
  have hz' : ∀ i, AnalyticAtCondition (mvPolynomialInProof_653 k n m) 0 m (z i) := fun i j hj => mvPolynomialIffSupported.2 (hz i j hj)
  have hact := fun i => AnalyticAtCondition.arithmeticActionImpl (algebraMapMemMvPolynomial_2 m) B hz' i
  have : ev k (arithmeticActionImpl B z) P ∈ (mvPolynomialInProof_653 k n m).F 0 := by
    refine MulCompatibleAddSubgroups.mvPolynomialLeSupport (mvPolynomialInProof_653 k n m) (monotoneMvPolynomial_6 m) (algebraMapMemMvPolynomial_2 m) (fun _ => 0) _ 0 P ?_ ?_
    · intro v hvImpl
      have hv2Impl : v.2 ≤ m := (mem_supported.1 hP) hvImpl
      exact mvPolynomialIffSupported.2 (mvPolynomialIffSupported.1 (hact v.1 v.2 hv2Impl))
    · intro a _; simp [Finsupp.weight_apply]
  exact mvPolynomialIffSupported.1 this

theorem aevalIdentityMemSupported (m : ℕ) (i : Fin n) :
    ∀ j ≤ m, (aevalIdentity p k i).coeff j ∈ supported k {v : V n | v.2 ≤ m} := by
  intro j hj
  simp only [aevalIdentity, WittVector.coeff_mk]
  exact X_mem_supported.2 hj

open XMemSupportedMemSupportedTheory in
theorem mvPolynomialMemSupported (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    ∀ j ≤ m, (chartImpl p e i0 (X : V n → MvPolynomial (V n) k) i).coeff j ∈
      supported k {v : V n | v.2 ≤ m} := fun j hj =>
  mvPolynomialIffSupported.1 (mvPolynomialChart_3 m e i0 i j hj)

namespace XMemSupportedMemSupportedTheory
variable {s : ℕ}

theorem arithmeticActionMembership_14 (Φ : MulCompatibleAddSubgroups (MvPolynomial (V n) k)) (hm : Monotone Φ.F)
    (hk : ∀ c : k, algebraMap k (MvPolynomial (V n) k) c ∈ Φ.F 0)
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p (MvPolynomial (V n) k))
    (hz : ∀ i m, CoeffCondition_3 Φ 1 m (z i)) {P : MvPolynomial (V n) k} (hP : PolynomialCondition (wittVector_10 p) s P) :
    ev k (arithmeticActionImpl B z) P ∈ Φ.F s := by
  refine MulCompatibleAddSubgroups.mvPolynomialLeSupport Φ hm hk (fun v => (wittVector_10 p v : ℤ)) _ s P ?_ ?_
  · intro v _
    have := CoeffCondition_3.arithmeticActionImpl hm hk B (fun i => hz i v.2) v.1 v.2 le_rfl
    convert this using 2
    simp only [wittVector_10]; push_cast; ring
  · intro a ha
    rw [finsuppIdentity_2 (w := wittVector_10 p)]
    exact_mod_cast hP a ha

theorem algebraMapMemMvPolynomial (u : V n → ℤ) (c : k) :
    algebraMap k (MvPolynomial (V n) k) c ∈ (mvPolynomialInProof_14 k u).F 0 := by
  rw [algebraMap_eq]; exact mvPolynomialMembership u c

theorem mvPolynomialGtWittVector_4 (m : ℕ) (i : Fin n) :
    CoeffCondition_3 (mvPolynomialInProof_14 k fun v : V n => (wittVector_18 p v : ℤ)) 0 m
      (wittVector_7 p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [wittVector_7, WittVector.coeff_mk, if_true]
    simpa using (mvPolynomialInProof_14 k fun v : V n => (wittVector_18 p v : ℤ)).one
  · simp only [wittVector_7, WittVector.coeff_mk, h, if_false]
    convert mvPolynomialMembership_2 (R := k) (fun v : V n => (wittVector_18 p v : ℤ)) (i, j) using 2
    simp [wittVector_18, h]

theorem mvPolynomialChart_4 (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    CoeffCondition_3 (mvPolynomialInProof_14 k fun v : V n => (wittVector_18 p v : ℤ)) 1 m
      (chartImpl p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have hm := monotoneMvPolynomial (R := k) fun v : V n => (wittVector_18 p v : ℤ)
  have h1 : CoeffCondition_3 (mvPolynomialInProof_14 k fun v : V n => (wittVector_18 p v : ℤ)) 1 m
      (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) := by
    refine AnalyticAtCondition.toR hm (AnalyticAtCondition.lamWittVector ?_)
    convert mvPolynomialMembership_2 (R := k) (fun v : V n => (wittVector_18 p v : ℤ)) (i, 0) using 2
    simp [wittVector_18]
  have h2 := CoeffCondition_3.pow hm (mvPolynomialGtWittVector_4 (p := p) (k := k) m i0) (e i)
  have h3 : CoeffCondition_3 (mvPolynomialInProof_14 k fun v : V n => (wittVector_18 p v : ℤ)) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else wittVector_7 p fun j => X (i, j)) := by
    split_ifs
    · exact AnalyticAtCondition.toR hm AnalyticAtCondition.ackMembership
    · exact mvPolynomialGtWittVector_4 m i
  have := CoeffCondition_3.mul hm (CoeffCondition_3.mul hm h1 h2) h3
  simpa [chartImpl] using this

theorem mvPolynomialGtWittVector (m : ℕ) (i i1Impl : Fin n) :
    AnalyticAtCondition (mvPolynomialInProof_14 k fun v : V n => -(finsuppStrictBound i v : ℤ)) 0 m
      (wittVector_7 p fun j => (X (i1Impl, j) : MvPolynomial (V n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [wittVector_7, WittVector.coeff_mk, if_true]
    simpa using (mvPolynomialInProof_14 k fun v : V n => -(finsuppStrictBound i v : ℤ)).one
  · simp only [wittVector_7, WittVector.coeff_mk, h, if_false]
    convert mvPolynomialMembership_2 (R := k) (fun v : V n => -(finsuppStrictBound i v : ℤ)) (i1Impl, j) using 2
    simp [finsuppStrictBound, h]

theorem mvPolynomialChart_2 (m : ℕ) (e : Fin n → ℕ) (i0 i i' : Fin n) :
    AnalyticAtCondition (mvPolynomialInProof_14 k fun v : V n => -(finsuppStrictBound i v : ℤ)) (if i' = i then -1 else 0) m
      (chartImpl p e i0 (X : V n → MvPolynomial (V n) k) i') := by
  have h1 : AnalyticAtCondition (mvPolynomialInProof_14 k fun v : V n => -(finsuppStrictBound i v : ℤ)) (if i' = i then -1 else 0) m
      (WittVector.teichmuller p (X (i', 0) : MvPolynomial (V n) k)) := by
    refine AnalyticAtCondition.lamWittVector ?_
    convert mvPolynomialMembership_2 (R := k) (fun v : V n => -(finsuppStrictBound i v : ℤ)) (i', 0) using 2
    by_cases h : i' = i <;> simp [finsuppStrictBound, h]
  have h2 := AnalyticAtCondition.pow (mvPolynomialGtWittVector (p := p) (k := k) m i i0) (e i')
  have h3 : AnalyticAtCondition (mvPolynomialInProof_14 k fun v : V n => -(finsuppStrictBound i v : ℤ)) 0 m
      (if i' = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else wittVector_7 p fun j => X (i', j)) := by
    split_ifs
    · exact AnalyticAtCondition.ackMembership
    · exact mvPolynomialGtWittVector m i i'
  have := AnalyticAtCondition.mul (AnalyticAtCondition.mul h1 h2) h3
  simpa [chartImpl] using this

end XMemSupportedMemSupportedTheory

open XMemSupportedMemSupportedTheory in
theorem polynomialConditionArithmetic_3 (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k} {s : ℕ}
    (hP : PolynomialCondition (wittVector_10 p) s P) : PolynomialCondition (wittVector_10 p) s (ev k (arithmeticActionImpl B (aevalIdentity p k)) P) := by
  have hz : ∀ i m, CoeffCondition_3 (mvPolynomialInProof_14 k fun v : V n => (wittVector_10 p v : ℤ)) 1 m (aevalIdentity p k i) := by
    intro i m j _
    simp only [aevalIdentity, WittVector.coeff_mk]
    convert mvPolynomialMembership_2 (R := k) (fun v : V n => (wittVector_10 p v : ℤ)) (i, j) using 2
    simp only [wittVector_10]; push_cast; ring
  exact mvPolynomialIffPolynomialCondition.1 (arithmeticActionMembership_14 _ (monotoneMvPolynomial _) (algebraMapMemMvPolynomial _) B _ hz hP)

open XMemSupportedMemSupportedTheory in
theorem polynomialConditionArithmetic_4 (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 : Fin n)
    {P : MvPolynomial (V n) k} {s : ℕ} (hP : PolynomialCondition (wittVector_10 p) s P) :
    PolynomialCondition (wittVector_18 p) s (ev k (arithmeticActionImpl B (chartImpl p e i0 (X : V n → MvPolynomial (V n) k))) P) :=
  mvPolynomialIffPolynomialCondition.1 (arithmeticActionMembership_14 _ (monotoneMvPolynomial _) (algebraMapMemMvPolynomial _) B _
    (fun i m => mvPolynomialChart_4 m e i0 i) hP)

open XMemSupportedMemSupportedTheory in
theorem arithmeticActionChart (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 i : Fin n)
    {P : MvPolynomial (V n) k} {μ : ℕ} (hP : SupportFinsuppCondition (wittVector_8 p i) μ (ev k (arithmeticActionImpl B (aevalIdentity p k)) P)) :
    SupportFinsuppCondition (finsuppStrictBound i) μ (ev k (arithmeticActionImpl B (chartImpl p e i0 (X : V n → MvPolynomial (V n) k))) P) := by
  set z := chartImpl p e i0 (X : V n → MvPolynomial (V n) k) with ratFunc_83
  have heq : ev k (arithmeticActionImpl B z) P = ev k z (ev k (arithmeticActionImpl B (aevalIdentity p k)) P) := by
    rw [subfieldIdentity]; simp only [wittVectorEqArithmeticAction, wittVectorEqAevalIdentity_2]
  rw [heq]
  refine mvPolynomialIff_3.1 ?_
  refine MulCompatibleAddSubgroups.mvPolynomialLeSupport _ (monotoneMvPolynomial _) (algebraMapMemMvPolynomial _) (fun v => -(wittVector_8 p i v : ℤ)) _ (-μ) _ ?_
    (mvPolynomialIffSupport.1 (mvPolynomialIff_3.2 hP))
  intro v _
  have := mvPolynomialChart_2 (p := p) (k := k) v.2 e i0 i v.1 v.2 le_rfl
  convert this using 2
  by_cases h : v.1 = i <;> simp [wittVector_8, h]

end WittVectorDegrees
