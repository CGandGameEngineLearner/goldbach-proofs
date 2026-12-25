import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.ArithmeticCondition

open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (intermediateFieldAlgebraicClosure SubalgebraEndIdemSupportIdentityData aevalEqZero_3)
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials (ProjectiveVarietiesCondition elimInr idealMvPowerSeries finsuppWeight valuationLtOne_2)

noncomputable section
namespace Arithmetic.AbcPolynomialMethod.IsOrderedAddMonoidPartialOrderTheory

section Grading
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {κ : Type} (G : SubalgebraEndIdemSupportIdentityData M κ)

theorem emptyEqZero : G.degreeOfEqMinpoly ∅ = 0 := by simp [SubalgebraEndIdemSupportIdentityData.degreeOfEqMinpoly]

open Classical in
theorem mulIdentity_449 (s : Set κ) (t : κ) :
    G.degreeOfEqMinpoly s * G.π t = if t ∈ s then G.π t else 0 := by
  rw [← G.inlIdentitySumEqSingleEq t, G.mulEqInter]
  split_ifs with h
  · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]
  · rw [Set.inter_singleton_eq_empty.2 h, emptyEqZero]

open Classical in
theorem mulIdentity_1033 (t' t : κ) : G.π t' * G.π t = if t' = t then G.π t else 0 := by
  split_ifs with h
  · rw [h, G.idem]
  · exact G.supportIdentity _ _ h

theorem supportEqOne : ∑ u ∈ G.π.support, G.π u = 1 := G.total

theorem sumIdentity_423 (s : Finset κ) : G.degreeOfEqMinpoly ↑s = ∑ u ∈ s, G.π u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [emptyEqZero]
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, G.unionEqAdd (by simpa using ha), G.inlIdentitySumEqSingleEq, ih,
      Finset.sum_insert ha]

theorem tEqSupport (x y : M.toSubmoduleSystem.subalgebraEnd) (t t'' : κ) : G.π t'' * (x * y) * G.π t =
    ∑ u ∈ G.π.support, G.π t'' * x * G.π u * (G.π u * y * G.π t) := by
  calc G.π t'' * (x * y) * G.π t = G.π t'' * (x * (∑ u ∈ G.π.support, G.π u) * y) * G.π t := by
        rw [supportEqOne, mul_one]
    _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        calc G.π t'' * (x * G.π u * y) * G.π t = G.π t'' * x * (G.π u * G.π u) * y * G.π t := by
              rw [G.idem]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]

theorem mulEqZero_39 {x : M.toSubmoduleSystem.subalgebraEnd} {t : κ} (h : ∀ t', G.π t' * x * G.π t = 0) :
    x * G.π t = 0 := by
  calc x * G.π t = (∑ u ∈ G.π.support, G.π u) * x * G.π t := by rw [supportEqOne, one_mul]
    _ = 0 := by rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_eq_zero fun u _ => h u

theorem xEqZero_30 {x : M.toSubmoduleSystem.subalgebraEnd} (h : ∀ t t', G.π t' * x * G.π t = 0) :
    x = 0 := by
  calc x = x * ∑ u ∈ G.π.support, G.π u := by rw [supportEqOne, mul_one]
    _ = 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun u _ => mulEqZero_39 G (h u)

theorem iffInterSelf {s : Set κ} {x : Unit → M.toSubmoduleSystem.W} :
    x ∈ (G.intermediateFieldGt s).1 ↔ ∀ i, (G.degreeOfEqMinpoly s).1 (x i) = x i := by
  refine ⟨?_, fun h => ⟨x, trivial, funext h⟩⟩
  rintro ⟨y, -, rfl⟩ i
  have e := congrArg (fun f : M.toSubmoduleSystem.subalgebraEnd => f.1 (y i)) (G.mulEqInter s s)
  simpa [Set.inter_self] using e

def ArithmeticCondition_19 [Add κ] (f : M.toSubmoduleSystem.subalgebraEnd) (δ : κ) : Prop := ∀ t, f * G.π t = G.π (t + δ) * f

theorem mulEqAdd_34 [Add κ] {f : M.toSubmoduleSystem.subalgebraEnd} {δ : κ} (hf : ArithmeticCondition_19 G f δ)
    (s : Set κ) : G.degreeOfEqMinpoly s * f = f * G.degreeOfEqMinpoly {t | t + δ ∈ s} := by
  classical
  calc G.degreeOfEqMinpoly s * f = ∑ u ∈ G.π.support, G.degreeOfEqMinpoly s * (f * G.π u) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, supportEqOne, mul_one]
    _ = ∑ u ∈ G.π.support, f * (if u + δ ∈ s then G.π u else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hf u, ← mul_assoc, mulIdentity_449]
        split_ifs
        · exact (hf u).symm
        · simp
    _ = f * G.degreeOfEqMinpoly {t | t + δ ∈ s} := by
        rw [← Finset.mul_sum]; simp [SubalgebraEndIdemSupportIdentityData.degreeOfEqMinpoly, Finsupp.sum]

theorem commuteInProof_30 [Add κ] {f : M.toSubmoduleSystem.subalgebraEnd} {δ : κ} (hf : ArithmeticCondition_19 G f δ)
    {s : Set κ} (hs : ∀ t, t + δ ∈ s ↔ t ∈ s) : Commute f (G.degreeOfEqMinpoly s) := by
  rw [Commute, SemiconjBy, mulEqAdd_34 G hf, show {t | t + δ ∈ s} = s from Set.ext hs]

theorem ArithmeticCondition_19.mul [AddSemigroup κ] {f g : M.toSubmoduleSystem.subalgebraEnd} {δ δ' : κ} (hf : ArithmeticCondition_19 G f δ)
    (hg : ArithmeticCondition_19 G g δ') : ArithmeticCondition_19 G (f * g) (δ' + δ) := fun t => by
  rw [mul_assoc, hg t, ← mul_assoc, hf, mul_assoc, add_assoc]

theorem ArithmeticCondition_19.pow [AddMonoid κ] {f : M.toSubmoduleSystem.subalgebraEnd} {δ : κ} (hf : ArithmeticCondition_19 G f δ) (n : ℕ) :
    ArithmeticCondition_19 G (f ^ n) (n • δ) := by
  induction n with
  | zero => intro t; simp
  | succ n ih => rw [pow_succ, succ_nsmul']; exact ih.mul G hf

theorem subIff_40 {x : Unit → M.toSubmoduleSystem.W} : x ∈ (⊥ : M.Sub Unit).1 ↔ x = 0 := by
  rw [Sub.subEqBot_3, Submodule.mem_bot]

theorem mulIdentity_604 (f g : M.toSubmoduleSystem.subalgebraEnd) (w : M.toSubmoduleSystem.W) : (f * g).1 w = f.1 (g.1 w) := rfl
end Grading

section CoeffFinsuppCondition
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι : Type} {dep : ι → ℕ} (G : SubalgebraEndIdemSupportIdentityData M (elimInr dep → ℕ))
  {V : Type} [AddCommGroup V] [PartialOrder V] (wt : elimInr dep → V)

def CoeffFinsuppCondition (c c' : (elimInr dep → ℕ) → V) (F : AddMonoidAlgebra M.toSubmoduleSystem.subalgebraEnd (ProjectiveVarietiesCondition dep))
    (w : V) : Prop :=
  ∀ a t t', G.π t' * F.coeff a * G.π t ≠ 0 → c t + w ≤ Finsupp.weight wt a + c' t'

variable {G wt} {c c' c'' : (elimInr dep → ℕ) → V} {F F' : AddMonoidAlgebra M.toSubmoduleSystem.subalgebraEnd (ProjectiveVarietiesCondition dep)}
  {w w' : V}

theorem CoeffFinsuppCondition.mono [IsOrderedAddMonoid V] (h : CoeffFinsuppCondition G wt c c' F w) (hw : w' ≤ w) :
    CoeffFinsuppCondition G wt c c' F w' :=
  fun a t t' hNeInProof => (add_le_add_right hw _).trans (h a t t' hNeInProof)

theorem arithmeticInProof_154 : CoeffFinsuppCondition G wt c c' 0 w := fun a t t' hNeInProof => by simp at hNeInProof

theorem CoeffFinsuppCondition.add (h : CoeffFinsuppCondition G wt c c' F w) (h' : CoeffFinsuppCondition G wt c c' F' w) :
    CoeffFinsuppCondition G wt c c' (F + F') w := by
  intro a t t' hNeInProof
  by_contra hlt
  apply hNeInProof
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, add_mul,
    not_ne_iff.1 (mt (h a t t') hlt), not_ne_iff.1 (mt (h' a t t') hlt), add_zero]

theorem CoeffFinsuppCondition.intermediateFieldGt (h : CoeffFinsuppCondition G wt c c' F w) (h' : CoeffFinsuppCondition G wt c c' F' w) :
    CoeffFinsuppCondition G wt c c' (F - F') w := by
  intro a t t' hNeInProof
  by_contra hlt
  apply hNeInProof
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, mul_sub, sub_mul,
    not_ne_iff.1 (mt (h a t t') hlt), not_ne_iff.1 (mt (h' a t t') hlt), sub_zero]

theorem sumMembership_31 {κ : Type} (s : Finset κ)
    {F : κ → AddMonoidAlgebra M.toSubmoduleSystem.subalgebraEnd (ProjectiveVarietiesCondition dep)} (h : ∀ k ∈ s, CoeffFinsuppCondition G wt c c' (F k) w) :
    CoeffFinsuppCondition G wt c c' (∑ k ∈ s, F k) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (arithmeticInProof_154 : CoeffFinsuppCondition G wt c c' 0 w)
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (h k (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem addMonoidAlgebraSingle_8 {m : ProjectiveVarietiesCondition dep} {f : M.toSubmoduleSystem.subalgebraEnd}
    (h : ∀ t t', G.π t' * f * G.π t ≠ 0 → c t + w ≤ Finsupp.weight wt m + c' t') :
    CoeffFinsuppCondition G wt c c' (AddMonoidAlgebra.single m f) w := by
  classical
  intro a t t' hNeInProof
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hNeInProof
  split_ifs at hNeInProof with ha
  · subst ha; exact h t t' hNeInProof
  · simp at hNeInProof

theorem CoeffFinsuppCondition.mul [IsOrderedAddMonoid V] (h' : CoeffFinsuppCondition G wt c' c'' F' w')
    (h : CoeffFinsuppCondition G wt c c' F w) : CoeffFinsuppCondition G wt c c'' (F' * F) (w + w') := by
  classical
  intro a t t'' hNeInProof
  by_contra hlt
  apply hNeInProof
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ _ => ?_
  split_ifs with ha
  · rw [tEqSupport]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_contra hu
    have h₁ := h' a₁ u t'' (left_ne_zero_of_mul hu)
    have h₂ := h a₂ t u (right_ne_zero_of_mul hu)
    apply hlt
    rw [← ha, map_add]
    calc c t + (w + w') = c t + w + w' := (add_assoc _ _ _).symm
      _ ≤ Finsupp.weight wt a₂ + c' u + w' := by gcongr
      _ = Finsupp.weight wt a₂ + (c' u + w') := add_assoc _ _ _
      _ ≤ Finsupp.weight wt a₂ + (Finsupp.weight wt a₁ + c'' t'') := by gcongr
      _ = Finsupp.weight wt a₁ + Finsupp.weight wt a₂ + c'' t'' := by abel
  · simp

theorem addMonoidAlgebraOneDef (hc : ∀ t, c t ≤ c' t) : CoeffFinsuppCondition G wt c c' 1 0 := by
  rw [AddMonoidAlgebra.one_def]
  refine addMonoidAlgebraSingle_8 fun t t' hNeInProof => ?_
  rw [mul_one, mulIdentity_1033] at hNeInProof
  split_ifs at hNeInProof with ht
  · subst ht; simpa using hc t'
  · exact absurd rfl hNeInProof

theorem CoeffFinsuppCondition.pow [IsOrderedAddMonoid V] (h : CoeffFinsuppCondition G wt c c F w) (n : ℕ) :
    CoeffFinsuppCondition G wt c c (F ^ n) (n • w) := by
  induction n with
  | zero => simpa using (addMonoidAlgebraOneDef fun _ => le_rfl : CoeffFinsuppCondition G wt c c 1 0)
  | succ n ih => rw [pow_succ, succ_nsmul']; exact ih.mul h

theorem CoeffFinsuppCondition.powZeroSubSelf [IsOrderedAddMonoid V]
    {A B : AddMonoidAlgebra M.toSubmoduleSystem.subalgebraEnd (ProjectiveVarietiesCondition dep)} {x : V} (hA : CoeffFinsuppCondition G wt c c A x)
    (hB : CoeffFinsuppCondition G wt c c B x) (hAB : CoeffFinsuppCondition G wt c c (A - B) (x + x)) (v : ℕ) :
    CoeffFinsuppCondition G wt c c (A ^ v - B ^ v) ((v + 1) • x) := by
  induction v with
  | zero => rw [pow_zero, pow_zero, sub_self]; exact arithmeticInProof_154
  | succ v ih =>
    have e : A ^ (v + 1) - B ^ (v + 1) = A * (A ^ v - B ^ v) + (A - B) * B ^ v := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [e]
    refine ((hA.mul ih).mono (le_of_eq ?_)).add (((hAB.mul (hB.pow v))).mono (le_of_eq ?_))
    · rw [succ_nsmul _ (v + 1)]
    · simp only [add_smul, one_smul, add_assoc]

theorem addMonoidAlgebraSingle {f : M.toSubmoduleSystem.subalgebraEnd} {δ : elimInr dep → ℕ} (hf : ArithmeticCondition_19 G f δ)
    (h : ∀ t, c t + w ≤ c' (t + δ)) : CoeffFinsuppCondition G wt c c' (AddMonoidAlgebra.single 0 f) w := by
  refine addMonoidAlgebraSingle_8 fun t t' hNeInProof => ?_
  rw [mul_assoc, hf t, ← mul_assoc, mulIdentity_1033] at hNeInProof
  split_ifs at hNeInProof with ht
  · subst ht; simpa using h t
  · simp at hNeInProof

theorem addMonoidAlgebraSingle_2 {s : Set (elimInr dep → ℕ)} (h : ∀ t ∈ s, c t + w ≤ c' t) :
    CoeffFinsuppCondition G wt c c' (AddMonoidAlgebra.single 0 (G.degreeOfEqMinpoly s)) w := by
  refine addMonoidAlgebraSingle_8 fun t t' hNeInProof => ?_
  rw [mul_assoc, mulIdentity_449] at hNeInProof
  split_ifs at hNeInProof with hs
  · rw [mulIdentity_1033] at hNeInProof
    split_ifs at hNeInProof with ht
    · subst ht; simpa using h _ hs
    · simp at hNeInProof
  · simp at hNeInProof

theorem addMonoidAlgebraSingle_3 [IsOrderedAddMonoid V] (β : elimInr dep) :
    CoeffFinsuppCondition G wt c c (AddMonoidAlgebra.single (Finsupp.single β 1) 1) (wt β) := by
  refine addMonoidAlgebraSingle_8 fun t t' hNeInProof => ?_
  rw [mul_one, mulIdentity_1033] at hNeInProof
  split_ifs at hNeInProof with ht
  · subst ht
    rw [Finsupp.weight_single, one_smul, add_comm]
  · simp at hNeInProof

theorem addNonnegGt [IsOrderedAddMonoid V] (hw : ∀ a : ProjectiveVarietiesCondition dep, 0 ≤ Finsupp.weight wt a)
    (hc : ∀ t, 0 ≤ c' t) (F : AddMonoidAlgebra M.toSubmoduleSystem.subalgebraEnd (ProjectiveVarietiesCondition dep)) :
    CoeffFinsuppCondition G wt (fun _ => 0) c' F 0 :=
  fun a _ t' _ => by simpa using add_nonneg (hw a) (hc t')
end CoeffFinsuppCondition

section Weight
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {V : Type} [AddCommGroup V] (wt : elimInr dep → V)

def arithmeticInProof_118 (S : Finset (elimInr dep)) (t : elimInr dep → ℕ) : V := ∑ β ∈ Sᶜ, t β • wt β

theorem univEqZero_6 (t : elimInr dep → ℕ) : arithmeticInProof_118 wt Finset.univ t = 0 := by
  simp [arithmeticInProof_118]

theorem singleIdentity_69 {S : Finset (elimInr dep)} {β : elimInr dep} (hβ : β ∈ S) (n : ℕ)
    (t : elimInr dep → ℕ) : arithmeticInProof_118 wt S (t + Pi.single β n) = arithmeticInProof_118 wt S t := by
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have : γ ≠ β := fun e => (Finset.mem_compl.1 hγ) (e ▸ hβ)
  simp [this]

theorem insertEqSub {S : Finset (elimInr dep)} {β : elimInr dep} (hβ : β ∉ S)
    (t : elimInr dep → ℕ) : arithmeticInProof_118 wt (insert β S) t = arithmeticInProof_118 wt S t - t β • wt β := by
  rw [arithmeticInProof_118, arithmeticInProof_118, Finset.compl_insert, Finset.sum_erase_eq_sub (Finset.mem_compl.2 hβ)]

theorem addEqFinsupp {S : Finset (elimInr dep)} (s : ProjectiveVarietiesCondition dep)
    (hs : ∀ γ ∈ s.support, γ ∉ S) (t : elimInr dep → ℕ) :
    arithmeticInProof_118 wt S (t + s) = arithmeticInProof_118 wt S t + Finsupp.weight wt s := by
  rw [Finsupp.weight_eq_sum, arithmeticInProof_118, arithmeticInProof_118]
  rw [← Finset.sum_subset (Finset.subset_univ Sᶜ) fun γ _ hγ => ?_]
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun γ _ => by simp [add_smul]
  · have : γ ∉ s.support := fun h => hs γ h (by simpa using hγ)
    simp [Finsupp.notMem_support_iff.1 this]
end Weight

end Arithmetic.AbcPolynomialMethod.IsOrderedAddMonoidPartialOrderTheory
