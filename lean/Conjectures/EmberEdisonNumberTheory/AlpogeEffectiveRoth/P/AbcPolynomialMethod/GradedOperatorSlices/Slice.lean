import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.TIsOrderedAddMonoid

open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (intermediateFieldAlgebraicClosure SubalgebraEndIdemSupportIdentityData aevalEqZero_3)
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials (ProjectiveVarietiesCondition elimInr idealMvPowerSeries finsuppWeight valuationLtOne_2)

noncomputable section
namespace Arithmetic.AbcPolynomialMethod.IsOrderedAddMonoidPartialOrderTheory

section DepSubalgebraEndDegreeDepData
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
  (Z : PrimeDepElimInrDepData p dep) (h : ℕ)

abbrev AddMonoidAlgebraSubalgebraEndCarrier : Type := AddMonoidAlgebra Z.N.toSubmoduleSystem.subalgebraEnd (ProjectiveVarietiesCondition dep)

abbrev subalgebraEnd_8 : Z.N.toSubmoduleSystem.subalgebraEnd →+* AddMonoidAlgebraSubalgebraEndCarrier Z := AddMonoidAlgebra.singleZeroRingHom

theorem subalgebraEndEqAddMonoidAlgebra (f : Z.N.toSubmoduleSystem.subalgebraEnd) :
    subalgebraEnd_8 Z f = AddMonoidAlgebra.single 0 f := rfl

def mvPolynomialInProof_350 (β : elimInr dep) : AddMonoidAlgebraSubalgebraEndCarrier Z := AddMonoidAlgebra.single (Finsupp.single β 1) 1

def subalgebraEnd_5 (β : elimInr dep) : Z.N.toSubmoduleSystem.subalgebraEnd := ∑ s ∈ (Z.r β).support, Z.r β s

def slice (β : elimInr dep) (v : ℕ) : Z.N.toSubmoduleSystem.subalgebraEnd := Z.G.degreeOfEqMinpoly {t | t β = v}

def arithmeticInProof_178 (p h : ℕ) (β : elimInr dep) : ℕ := p ^ β.1.2 * h

def rangeMvPolynomial (β : elimInr dep) : AddMonoidAlgebraSubalgebraEndCarrier Z :=
  ∑ v ∈ Finset.range (arithmeticInProof_178 p h β + 1), (mvPolynomialInProof_350 Z β - subalgebraEnd_8 Z (subalgebraEnd_5 Z β)) ^ v *
    subalgebraEnd_8 Z (Z.ν β ^ (arithmeticInProof_178 p h β - v) * slice Z β v)

def rangeMvPolynomial_2 (β : elimInr dep) : AddMonoidAlgebraSubalgebraEndCarrier Z :=
  ∑ v ∈ Finset.range (arithmeticInProof_178 p h β + 1), mvPolynomialInProof_350 Z β ^ v *
    subalgebraEnd_8 Z (Z.ν β ^ (arithmeticInProof_178 p h β - v) * slice Z β v)

def prodGt_6 (F : elimInr dep → AddMonoidAlgebraSubalgebraEndCarrier Z) : List (elimInr dep) → AddMonoidAlgebraSubalgebraEndCarrier Z
  | [] => 1
  | β :: l => prodGt_6 F l * F β

theorem mvPolynomialEqSubalgebraEnd (β : elimInr dep) : Z.ϱ (MvPolynomial.X β) = Z.ν β + subalgebraEnd_5 Z β := by
  rw [Z.generator β, subalgebraEnd_5, Finsupp.sum]

theorem ordStrictBound {β : elimInr dep} {s : ProjectiveVarietiesCondition dep} (hs : s ∈ (Z.r β).support) {γ : elimInr dep}
    (hγ : γ ∈ s.support) : β.1.2 < γ.1.2 :=
  ((Z.hSupportMembership β s hs).1 γ hγ).2

theorem valueEqZero_782 {β j : elimInr dep} (hj : j.1.2 ≤ β.1.2) {s : ProjectiveVarietiesCondition dep}
    (hs : s ∈ (Z.r β).support) : s j = 0 :=
  Finsupp.notMem_support_iff.1 fun hjs => absurd hj (not_le.2 (ordStrictBound Z hs hjs))

theorem singleInProof_27 (β : elimInr dep) (n : ℕ) : ArithmeticCondition_19 Z.G (Z.ν β ^ n) (Pi.single β n) := by
  have e : n • (Pi.single β 1 : elimInr dep → ℕ) = Pi.single β n := by
    ext γ; by_cases hγ : γ = β <;> simp [hγ]
  simpa [e] using ArithmeticCondition_19.pow Z.G (Z.atTopAlgebraMap β) n

theorem commuteSlice {j k : elimInr dep} (hjk : j ≠ k) (n v : ℕ) :
    Commute (Z.ν k ^ n) (slice Z j v) :=
  commuteInProof_30 Z.G (singleInProof_27 Z k n) fun t => by simp [hjk]

theorem commuteSlice_2 (k : elimInr dep) {s : ProjectiveVarietiesCondition dep} {j : elimInr dep} (hsj : s j = 0) (v : ℕ) :
    Commute (Z.r k s) (slice Z j v) :=
  commuteInProof_30 Z.G (Z.hMulEqAdd k s) fun t => by simp [hsj]

theorem commuteSubalgebraEnd_4 {k j : elimInr dep} (hj : j.1.2 ≤ k.1.2) (v : ℕ) :
    Commute (subalgebraEnd_5 Z k) (slice Z j v) :=
  Commute.sum_left _ _ _ fun _ hs => commuteSlice_2 Z k (valueEqZero_782 Z hj hs) v

theorem commuteSubalgebraEnd_3 (k j : elimInr dep) (n : ℕ) : Commute (subalgebraEnd_5 Z k) (Z.ν j ^ n) :=
  Commute.sum_left _ _ _ fun s _ => ((Z.commute j k 0 s).2.1.symm).pow_right n

theorem commuteSubalgebraEnd_2 (k j : elimInr dep) : Commute (subalgebraEnd_5 Z k) (subalgebraEnd_5 Z j) :=
  Commute.sum_left _ _ _ fun s _ => Commute.sum_right _ _ _ fun s' _ => (Z.commute k j s s').2.2

theorem commuteMvPolynomial_2 (β : elimInr dep) (F : AddMonoidAlgebraSubalgebraEndCarrier Z) : Commute (mvPolynomialInProof_350 Z β) F :=
  AddMonoidAlgebra.single_commute (fun _ => AddCommute.all _ _) (fun _ => Commute.one_left _) F

theorem commuteSubalgebraEnd {j k : elimInr dep} (hjk : j ≠ k) (hj : j.1.2 ≤ k.1.2) :
    Commute (rangeMvPolynomial Z h j) (subalgebraEnd_8 Z (Z.ϱ (MvPolynomial.X k))) := by
  rw [mvPolynomialEqSubalgebraEnd]
  refine Commute.sum_left _ _ _ fun v _ => Commute.mul_left ?_ ((Commute.mul_left ?_ ?_).map _)
  · refine Commute.pow_left (Commute.sub_left (commuteMvPolynomial_2 Z j _) (Commute.map ?_ _)) v
    exact Commute.add_right (by simpa using commuteSubalgebraEnd_3 Z j k 1) (commuteSubalgebraEnd_2 Z j k)
  · exact Commute.add_right ((Z.commute j k 0 0).1.pow_left _) (commuteSubalgebraEnd_3 Z k j _).symm
  · exact Commute.add_right (by simpa using (commuteSlice Z hjk 1 v).symm)
      (commuteSubalgebraEnd_4 Z hj v).symm

theorem sliceEqAdd (β : elimInr dep) (v : ℕ) :
    slice Z β v * Z.ν β = Z.ν β * Z.G.degreeOfEqMinpoly {t | t β + 1 = v} := by
  rw [slice, mulEqAdd_34 Z.G (Z.atTopAlgebraMap β)]
  congr 2
  ext t; simp

theorem subalgebraEndEqMvPolynomial (β : elimInr dep) :
    rangeMvPolynomial Z h β * subalgebraEnd_8 Z (Z.ϱ (MvPolynomial.X β)) = mvPolynomialInProof_350 Z β * rangeMvPolynomial Z h β -
      (mvPolynomialInProof_350 Z β - subalgebraEnd_8 Z (subalgebraEnd_5 Z β)) ^ (arithmeticInProof_178 p h β + 1) *
        subalgebraEnd_8 Z (slice Z β (arithmeticInProof_178 p h β)) := by
  set A := mvPolynomialInProof_350 Z β - subalgebraEnd_8 Z (subalgebraEnd_5 Z β) with hA
  set T := arithmeticInProof_178 p h β
  have hrestImpl : Commute (subalgebraEnd_8 Z (subalgebraEnd_5 Z β)) (rangeMvPolynomial Z h β) := by
    refine Commute.sum_right _ _ _ fun v _ => Commute.mul_right ?_ ((Commute.mul_right ?_ ?_).map _)
    · exact Commute.pow_right (Commute.sub_right (commuteMvPolynomial_2 Z β _).symm (Commute.refl _)) v
    · exact commuteSubalgebraEnd_3 Z β β _
    · exact commuteSubalgebraEnd_4 Z le_rfl v
  have hnuImpl : rangeMvPolynomial Z h β * subalgebraEnd_8 Z (Z.ν β) =
      A * rangeMvPolynomial Z h β - A ^ (T + 1) * subalgebraEnd_8 Z (slice Z β T) := by
    simp only [rangeMvPolynomial, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h0 : A ^ 0 * subalgebraEnd_8 Z (Z.ν β ^ (T - 0) * slice Z β 0) * subalgebraEnd_8 Z (Z.ν β) = 0 := by
      rw [mul_assoc, ← map_mul, mul_assoc, sliceEqAdd]
      simp [emptyEqZero]
    have hT : A * (A ^ T * subalgebraEnd_8 Z (Z.ν β ^ (T - T) * slice Z β T)) =
        A ^ (T + 1) * subalgebraEnd_8 Z (slice Z β T) := by
      rw [Nat.sub_self, pow_zero, one_mul, ← mul_assoc, ← pow_succ']
    rw [h0, add_zero, hT, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun u hu => ?_
    have e : T - (u + 1) + 1 = T - u := by have := Finset.mem_range.1 hu; omega
    calc A ^ (u + 1) * subalgebraEnd_8 Z (Z.ν β ^ (T - (u + 1)) * slice Z β (u + 1)) *
          subalgebraEnd_8 Z (Z.ν β)
        = A ^ (u + 1) * subalgebraEnd_8 Z (Z.ν β ^ (T - (u + 1)) * (slice Z β (u + 1) * Z.ν β)) := by
          rw [mul_assoc, ← map_mul, mul_assoc]
      _ = A ^ (u + 1) * subalgebraEnd_8 Z (Z.ν β ^ (T - u) * slice Z β u) := by
          rw [sliceEqAdd, ← mul_assoc, ← pow_succ, e, slice]
          simp
      _ = A * (A ^ u * subalgebraEnd_8 Z (Z.ν β ^ (T - u) * slice Z β u)) := by
          rw [pow_succ', mul_assoc]
  rw [mvPolynomialEqSubalgebraEnd, (subalgebraEnd_8 Z).map_add, mul_add, hnuImpl, ← hrestImpl.eq, hA]
  noncomm_ring

theorem prodGtIdentity_2 (F : elimInr dep → AddMonoidAlgebraSubalgebraEndCarrier Z) (l₁ l₂ : List (elimInr dep)) :
    prodGt_6 Z F (l₁ ++ l₂) = prodGt_6 Z F l₂ * prodGt_6 Z F l₁ := by
  induction l₁ with
  | nil => simp [prodGt_6]
  | cons β l ih => simp [prodGt_6, ih, mul_assoc]

theorem commuteProdGt (F : elimInr dep → AddMonoidAlgebraSubalgebraEndCarrier Z) (x : AddMonoidAlgebraSubalgebraEndCarrier Z) (l : List (elimInr dep))
    (hl : ∀ j ∈ l, Commute (F j) x) : Commute (prodGt_6 Z F l) x := by
  induction l with
  | nil => exact Commute.one_left x
  | cons β l ih => exact (ih fun j hj => hl j (by simp [hj])).mul_left (hl β (by simp))

def subalgebraEnd_4 (l : List (elimInr dep)) (x : elimInr dep → ℕ) : Z.N.toSubmoduleSystem.subalgebraEnd :=
  (l.map fun β => Z.ν β ^ x β).prod

def depInProof_12 (l : List (elimInr dep)) (x : elimInr dep → ℕ) : ProjectiveVarietiesCondition dep :=
  (l.map fun β => Finsupp.single β (x β)).sum

theorem commuteInProof_35 (β γ : elimInr dep) (m n : ℕ) : Commute (Z.ν β ^ m) (Z.ν γ ^ n) :=
  ((Z.commute β γ 0 0).1.pow_left m).pow_right n

theorem subalgebraEndIdentity_2 (l : List (elimInr dep)) (x y : elimInr dep → ℕ) :
    subalgebraEnd_4 Z l (x + y) = subalgebraEnd_4 Z l x * subalgebraEnd_4 Z l y := by
  induction l with
  | nil => simp [subalgebraEnd_4]
  | cons β l ih =>
    simp only [subalgebraEnd_4, List.map_cons, List.prod_cons] at ih ⊢
    have hc : Commute (Z.ν β ^ y β) (l.map fun γ => Z.ν γ ^ x γ).prod :=
      Commute.list_prod_right _ _ fun g hg => by
        obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hg
        exact commuteInProof_35 Z β γ _ _
    rw [ih, Pi.add_apply, pow_add, mul_assoc, ← mul_assoc (Z.ν β ^ y β), hc.eq]
    simp only [mul_assoc]

theorem subalgebraEndIdentity {l₁ l₂ : List (elimInr dep)} (hl : l₁.Perm l₂) (x : elimInr dep → ℕ) :
    subalgebraEnd_4 Z l₁ x = subalgebraEnd_4 Z l₂ x :=
  (hl.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun β γ =>
    commuteInProof_35 Z β γ _ _))

theorem existsSubalgebraEnd (l : List (elimInr dep)) (x : elimInr dep → ℕ) :
    ∃ δ, ArithmeticCondition_19 Z.G (subalgebraEnd_4 Z l x) δ := by
  induction l with
  | nil => exact ⟨0, fun t => by simp [subalgebraEnd_4]⟩
  | cons β l ih =>
    obtain ⟨δ, hδ⟩ := ih
    exact ⟨δ + Pi.single β (x β), show ArithmeticCondition_19 Z.G (Z.ν β ^ x β * subalgebraEnd_4 Z l x) _ from
      (singleInProof_27 Z β (x β)).mul Z.G hδ⟩

theorem commuteAddMonoidAlgebra {β γ : elimInr dep} (hNeInProof_8 : β ≠ γ) (m : ProjectiveVarietiesCondition dep) (k : ℕ) :
    Commute (AddMonoidAlgebra.single m (Z.ν β ^ k)) (rangeMvPolynomial_2 Z h γ) := by
  refine Commute.sum_right _ _ _ fun v _ => Commute.mul_right ?_ ?_
  · exact ((commuteMvPolynomial_2 Z γ _).symm).pow_right v
  · rw [subalgebraEndEqAddMonoidAlgebra]
    exact AddMonoidAlgebra.single_commute_single (AddCommute.all _ _)
      ((commuteInProof_35 Z β γ _ _).mul_right (commuteSlice Z hNeInProof_8.symm k v))

theorem subalgebraEndEqAddMonoidAlgebra_2 (β : elimInr dep) (u : elimInr dep → ℕ) :
    rangeMvPolynomial_2 Z h β * subalgebraEnd_8 Z (Z.G.π u) = if u β ≤ arithmeticInProof_178 p h β then
      AddMonoidAlgebra.single (Finsupp.single β (u β)) (Z.ν β ^ (arithmeticInProof_178 p h β - u β)) *
        subalgebraEnd_8 Z (Z.G.π u) else 0 := by
  classical
  have htermImpl : ∀ v, mvPolynomialInProof_350 Z β ^ v * subalgebraEnd_8 Z (Z.ν β ^ (arithmeticInProof_178 p h β - v) * slice Z β v) *
      subalgebraEnd_8 Z (Z.G.π u) = if u β = v then AddMonoidAlgebra.single (Finsupp.single β (u β))
        (Z.ν β ^ (arithmeticInProof_178 p h β - u β)) * subalgebraEnd_8 Z (Z.G.π u) else 0 := by
    intro v
    rw [mul_assoc, ← map_mul, mul_assoc, slice, mulIdentity_449]
    by_cases hvImpl : u β = v
    · subst hvImpl
      simp only [Set.mem_ofPred_eq, ite_true, mvPolynomialInProof_350, AddMonoidAlgebra.single_pow, one_pow,
        subalgebraEndEqAddMonoidAlgebra, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
      simp
    · simp [hvImpl]
  rw [rangeMvPolynomial_2, Finset.sum_mul]
  simp only [htermImpl]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem prodGtEqAddMonoidAlgebra (u : elimInr dep → ℕ) (l : List (elimInr dep)) (hl : l.Nodup) :
    prodGt_6 Z (rangeMvPolynomial_2 Z h) l * subalgebraEnd_8 Z (Z.G.π u) =
      if ∀ β ∈ l, u β ≤ arithmeticInProof_178 p h β then AddMonoidAlgebra.single (depInProof_12 l u)
        (subalgebraEnd_4 Z l fun β => arithmeticInProof_178 p h β - u β) * subalgebraEnd_8 Z (Z.G.π u) else 0 := by
  induction l with
  | nil => simp [prodGt_6, depInProof_12, subalgebraEnd_4, AddMonoidAlgebra.one_def]
  | cons β l ih =>
    rw [List.nodup_cons] at hl
    rw [prodGt_6, mul_assoc, subalgebraEndEqAddMonoidAlgebra_2]
    by_cases hβ : u β ≤ arithmeticInProof_178 p h β
    · rw [ite_eq_left hβ]
      have hc := commuteProdGt Z (rangeMvPolynomial_2 Z h)
        (AddMonoidAlgebra.single (Finsupp.single β (u β)) (Z.ν β ^ (arithmeticInProof_178 p h β - u β))) l
        fun γ hγ => (commuteAddMonoidAlgebra Z h (β := β) (γ := γ)
          (fun e => hl.1 (e ▸ hγ)) _ _).symm
      rw [← mul_assoc, hc.eq, mul_assoc, ih hl.2]
      by_cases hrestImpl : ∀ γ ∈ l, u γ ≤ arithmeticInProof_178 p h γ
      · have hallImpl : ∀ γ ∈ β :: l, u γ ≤ arithmeticInProof_178 p h γ := fun γ hγ => by
          rcases List.mem_cons.1 hγ with rfl | hγ
          exacts [hβ, hrestImpl γ hγ]
        rw [ite_eq_left hrestImpl, ite_eq_left hallImpl, ← mul_assoc, AddMonoidAlgebra.single_mul_single]
        simp [depInProof_12, subalgebraEnd_4]
      · rw [ite_eq_right hrestImpl, ite_eq_right fun h' => hrestImpl fun γ hγ => h' γ (by simp [hγ]),
          mul_zero]
    · rw [ite_eq_right hβ, mul_zero, ite_eq_right fun h' => hβ (h' β (by simp))]

variable [Fintype ι]
def detGtFromBlocks (dep : ι → ℕ) : List (elimInr dep) :=
  (Finset.univ : Finset (elimInr dep)).toList.mergeSort fun a b => decide (a.1.2 ≤ b.1.2)

def depInProof_55 : AddMonoidAlgebraSubalgebraEndCarrier Z := prodGt_6 Z (rangeMvPolynomial Z h) (detGtFromBlocks dep)

omit [DecidableEq ι] in
theorem depPerm : (detGtFromBlocks dep).Perm (Finset.univ : Finset (elimInr dep)).toList :=
  List.mergeSort_perm _ _

omit [DecidableEq ι] in
theorem depNodup : (detGtFromBlocks dep).Nodup := depPerm.nodup_iff.2 (Finset.nodup_toList _)

omit [DecidableEq ι] in
theorem depMembership_25 (β : elimInr dep) : β ∈ detGtFromBlocks dep :=
  depPerm.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ _))

omit [DecidableEq ι] in
theorem depGt_5 : (detGtFromBlocks dep).Pairwise fun a b => a.1.2 ≤ b.1.2 := by
  have := List.pairwise_mergeSort (le := fun a b : elimInr dep => decide (a.1.2 ≤ b.1.2))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (Finset.univ : Finset (elimInr dep)).toList
  unfold detGtFromBlocks
  simpa using this

theorem depEqUniv : (detGtFromBlocks dep).toFinset = Finset.univ := by
  ext β; simp [depMembership_25]

def lexInProof (p : ℕ) (β : elimInr dep) : ι → ℝ := fun l => valuationLtOne_2 {l} β.1.1 / (p : ℝ) ^ β.1.2

omit [Fintype ι] in
theorem insertNotMem {β : elimInr dep} {S : Finset (elimInr dep)} (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2)
    {s : ProjectiveVarietiesCondition dep} (hs : s ∈ (Z.r β).support) : ∀ γ ∈ s.support, γ ∉ insert β S := by
  intro γ hγ hmem
  have hlt := ordStrictBound Z hs hγ
  rcases Finset.mem_insert.1 hmem with rfl | hmem
  · exact lt_irrefl _ hlt
  · exact absurd (hS γ hmem) (not_le.2 hlt)

section sliceInProof_21
variable {V : Type} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] (wt : elimInr dep → V)

theorem mvPolynomialInProof_394 (β : elimInr dep) (S : Finset (elimInr dep)) :
    CoeffFinsuppCondition Z.G wt (arithmeticInProof_118 wt S) (arithmeticInProof_118 wt S) (mvPolynomialInProof_350 Z β) (wt β) :=
  addMonoidAlgebraSingle_3 β

theorem subalgebraEnd_9 {β : elimInr dep} {S : Finset (elimInr dep)}
    (hS : ∀ s ∈ (Z.r β).support, ∀ γ ∈ s.support, γ ∉ S) {x : V}
    (hx : ∀ s ∈ (Z.r β).support, x ≤ Finsupp.weight wt s) :
    CoeffFinsuppCondition Z.G wt (arithmeticInProof_118 wt S) (arithmeticInProof_118 wt S) (subalgebraEnd_8 Z (subalgebraEnd_5 Z β)) x := by
  have hsum : subalgebraEnd_8 Z (∑ s ∈ (Z.r β).support, (Z.r β) s) =
      ∑ s ∈ (Z.r β).support, subalgebraEnd_8 Z ((Z.r β) s) :=
    map_sum (subalgebraEnd_8 Z).toAddMonoidHom (Z.r β) (Z.r β).support
  rw [subalgebraEnd_5, hsum]
  refine sumMembership_31 _ fun s hs => ?_
  rw [subalgebraEndEqAddMonoidAlgebra]
  refine addMonoidAlgebraSingle (Z.hMulEqAdd β s) fun t => ?_
  rw [addEqFinsupp wt s (hS s hs)]
  gcongr
  exact hx s hs

theorem insertSubalgebraEnd {β : elimInr dep} {S : Finset (elimInr dep)} (hβ : β ∉ S) (k v : ℕ) :
    CoeffFinsuppCondition Z.G wt (arithmeticInProof_118 wt S) (arithmeticInProof_118 wt (insert β S))
      (subalgebraEnd_8 Z (Z.ν β ^ k * slice Z β v)) (-(v • wt β)) := by
  rw [map_mul]
  have h₁ : CoeffFinsuppCondition Z.G wt (arithmeticInProof_118 wt (insert β S)) (arithmeticInProof_118 wt (insert β S))
      (subalgebraEnd_8 Z (Z.ν β ^ k)) 0 := by
    rw [subalgebraEndEqAddMonoidAlgebra]
    exact addMonoidAlgebraSingle (singleInProof_27 Z β k) fun t => by
      rw [singleIdentity_69 wt (Finset.mem_insert_self β S), add_zero]
  have h₂ : CoeffFinsuppCondition Z.G wt (arithmeticInProof_118 wt S) (arithmeticInProof_118 wt (insert β S))
      (subalgebraEnd_8 Z (slice Z β v)) (-(v • wt β)) := by
    rw [subalgebraEndEqAddMonoidAlgebra, slice]
    exact addMonoidAlgebraSingle_2 fun t ht => by
      rw [insertEqSub wt hβ, show t β = v from ht, sub_eq_add_neg]
  exact (h₁.mul h₂).mono (le_of_eq (add_zero _).symm)

theorem insertInProof_2 {β : elimInr dep}
    (hwt : ∀ s ∈ (Z.r β).support, wt β ≤ Finsupp.weight wt s) {S : Finset (elimInr dep)}
    (hβ : β ∉ S) (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2) :
    CoeffFinsuppCondition Z.G wt (arithmeticInProof_118 wt S) (arithmeticInProof_118 wt (insert β S)) (rangeMvPolynomial Z h β) 0 := by
  have hA := (mvPolynomialInProof_394 Z wt β (insert β S)).intermediateFieldGt
    (subalgebraEnd_9 Z wt (fun s hs => insertNotMem Z hS hs) hwt)
  refine sumMembership_31 _ fun v _ => ((hA.pow v).mul (insertSubalgebraEnd Z wt hβ _ v)).mono
    (le_of_eq ?_)
  simp

theorem insertInProof_3 (β : elimInr dep) {S : Finset (elimInr dep)} (hβ : β ∉ S) :
    CoeffFinsuppCondition Z.G wt (arithmeticInProof_118 wt S) (arithmeticInProof_118 wt (insert β S)) (rangeMvPolynomial_2 Z h β) 0 :=
  sumMembership_31 _ fun v _ => (((mvPolynomialInProof_394 Z wt β (insert β S)).pow v).mul
    (insertSubalgebraEnd Z wt hβ _ v)).mono (le_of_eq (by simp))

theorem insertInProof {β : elimInr dep} (hpos : 0 ≤ wt β)
    (hwt : ∀ s ∈ (Z.r β).support, wt β + wt β ≤ Finsupp.weight wt s) {S : Finset (elimInr dep)}
    (hβ : β ∉ S) (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2) :
    CoeffFinsuppCondition Z.G wt (arithmeticInProof_118 wt S) (arithmeticInProof_118 wt (insert β S))
      (rangeMvPolynomial Z h β - rangeMvPolynomial_2 Z h β) (wt β) := by
  have hd := fun s hs => insertNotMem Z hS (β := β) (s := s) hs
  have hB := mvPolynomialInProof_394 Z wt β (insert β S)
  have hA := hB.intermediateFieldGt (subalgebraEnd_9 Z wt hd fun s hs =>
    (le_add_of_nonneg_left hpos).trans (hwt s hs))
  have hAB : CoeffFinsuppCondition Z.G wt (arithmeticInProof_118 wt (insert β S)) (arithmeticInProof_118 wt (insert β S))
      (mvPolynomialInProof_350 Z β - subalgebraEnd_8 Z (subalgebraEnd_5 Z β) - mvPolynomialInProof_350 Z β) (wt β + wt β) := by
    rw [sub_sub_cancel_left, ← zero_sub]
    exact arithmeticInProof_154.intermediateFieldGt (subalgebraEnd_9 Z wt hd hwt)
  rw [rangeMvPolynomial, rangeMvPolynomial_2, ← Finset.sum_sub_distrib]
  refine sumMembership_31 _ fun v _ => ?_
  rw [← sub_mul]
  refine ((hA.powZeroSubSelf hB hAB v).mul (insertSubalgebraEnd Z wt hβ _ v)).mono (le_of_eq ?_)
  rw [add_smul, one_smul]
  abel

theorem toFinsetBound (F : elimInr dep → AddMonoidAlgebraSubalgebraEndCarrier Z)
    (hF : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      CoeffFinsuppCondition Z.G wt (arithmeticInProof_118 wt S) (arithmeticInProof_118 wt (insert β S)) (F β) 0)
    (l : List (elimInr dep)) : ∀ S : Finset (elimInr dep), l.Nodup → (∀ β ∈ l, β ∉ S) →
      l.Pairwise (fun a b => a.1.2 ≤ b.1.2) → (∀ γ ∈ S, ∀ β ∈ l, γ.1.2 ≤ β.1.2) →
      CoeffFinsuppCondition Z.G wt (arithmeticInProof_118 wt S) (arithmeticInProof_118 wt (S ∪ l.toFinset)) (prodGt_6 Z F l) 0 := by
  induction l with
  | nil =>
    intro S _ _ _ _
    simpa [prodGt_6] using (addMonoidAlgebraOneDef fun _ => le_rfl :
      CoeffFinsuppCondition Z.G wt (arithmeticInProof_118 wt S) (arithmeticInProof_118 wt S) 1 0)
  | cons β l ih =>
    intro S hnd hS hSortEqMvPolynomial hlev
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hSortEqMvPolynomial
    have hl := ih (insert β S) hnd.2 (fun γ hγ hmem => by
        rcases Finset.mem_insert.1 hmem with rfl | hmem
        exacts [hnd.1 hγ, hS γ (List.mem_cons_of_mem _ hγ) hmem]) hSortEqMvPolynomial.2
      (fun γ hγ b hb => by
        rcases Finset.mem_insert.1 hγ with rfl | hγ
        exacts [hSortEqMvPolynomial.1 b hb, hlev γ hγ b (List.mem_cons_of_mem _ hb)])
    have hβ := hF β S (hS β (by simp)) fun γ hγ => hlev γ hγ β (by simp)
    have e : insert β S ∪ l.toFinset = S ∪ (β :: l).toFinset := by ext; simp
    rw [e] at hl
    simpa [prodGt_6] using hl.mul hβ

theorem toFinsetBound_2 (F F₀ : elimInr dep → AddMonoidAlgebraSubalgebraEndCarrier Z) {w₁ : V}
    (hF : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      CoeffFinsuppCondition Z.G wt (arithmeticInProof_118 wt S) (arithmeticInProof_118 wt (insert β S)) (F β) 0)
    (hF₀ : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      CoeffFinsuppCondition Z.G wt (arithmeticInProof_118 wt S) (arithmeticInProof_118 wt (insert β S)) (F₀ β) 0)
    (hD : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      CoeffFinsuppCondition Z.G wt (arithmeticInProof_118 wt S) (arithmeticInProof_118 wt (insert β S)) (F β - F₀ β) w₁)
    (l : List (elimInr dep)) : ∀ S : Finset (elimInr dep), l.Nodup → (∀ β ∈ l, β ∉ S) →
      l.Pairwise (fun a b => a.1.2 ≤ b.1.2) → (∀ γ ∈ S, ∀ β ∈ l, γ.1.2 ≤ β.1.2) →
      CoeffFinsuppCondition Z.G wt (arithmeticInProof_118 wt S) (arithmeticInProof_118 wt (S ∪ l.toFinset))
        (prodGt_6 Z F l - prodGt_6 Z F₀ l) w₁ := by
  induction l with
  | nil => intro S _ _ _ _; simpa [prodGt_6] using arithmeticInProof_154
  | cons β l ih =>
    intro S hnd hS hSortEqMvPolynomial hlev
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hSortEqMvPolynomial
    have hmem : ∀ γ ∈ l, γ ∉ insert β S := fun γ hγ hmem => by
      rcases Finset.mem_insert.1 hmem with rfl | hmem
      exacts [hnd.1 hγ, hS γ (List.mem_cons_of_mem _ hγ) hmem]
    have hInsert : ∀ γ ∈ insert β S, ∀ b ∈ l, γ.1.2 ≤ b.1.2 := fun γ hγ b hb => by
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      exacts [hSortEqMvPolynomial.1 b hb, hlev γ hγ b (List.mem_cons_of_mem _ hb)]
    have hWittVectorIdentity := hS β (by simp)
    have hSlice : ∀ γ ∈ S, γ.1.2 ≤ β.1.2 := fun γ hγ => hlev γ hγ β (by simp)
    have e : insert β S ∪ l.toFinset = S ∪ (β :: l).toFinset := by ext; simp
    have h₁ := ih (insert β S) hnd.2 hmem hSortEqMvPolynomial.2 hInsert
    have h₂ := toFinsetBound Z wt F₀ hF₀ l (insert β S) hnd.2 hmem hSortEqMvPolynomial.2 hInsert
    rw [e] at h₁ h₂
    have split : prodGt_6 Z F (β :: l) - prodGt_6 Z F₀ (β :: l) =
        (prodGt_6 Z F l - prodGt_6 Z F₀ l) * F β + prodGt_6 Z F₀ l * (F β - F₀ β) := by
      simp only [prodGt_6]; noncomm_ring
    rw [split]
    exact ((h₁.mul (hF β S hWittVectorIdentity hSlice)).mono (le_of_eq (zero_add _).symm)).add
      ((h₂.mul (hD β S hWittVectorIdentity hSlice)).mono (le_of_eq (add_zero _).symm))

theorem univDep_2
    (hwt : ∀ β, ∀ s ∈ (Z.r β).support, wt β ≤ Finsupp.weight wt s) :
    CoeffFinsuppCondition Z.G wt (arithmeticInProof_118 wt ∅) (arithmeticInProof_118 wt Finset.univ) (depInProof_55 Z h) 0 := by
  have := toFinsetBound Z wt (rangeMvPolynomial Z h)
    (fun β _ hβ hS => insertInProof_2 Z h wt (hwt β) hβ hS) (detGtFromBlocks dep) ∅ depNodup
    (by simp) depGt_5 (by simp)
  rwa [Finset.empty_union, depEqUniv] at this
end sliceInProof_21

end DepSubalgebraEndDegreeDepData
end Arithmetic.AbcPolynomialMethod.IsOrderedAddMonoidPartialOrderTheory
