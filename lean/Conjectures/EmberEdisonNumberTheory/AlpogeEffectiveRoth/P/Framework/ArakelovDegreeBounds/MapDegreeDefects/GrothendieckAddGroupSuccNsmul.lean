module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.WordOneLe

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.WordSumSumSumCommTheory
open ArithmeticGaussianGeometry

variable {A : ArithmeticGaussianGeometry}

def DependsOnMeasureCondition (u : subsemiringDep A) (h : ℝ) : Prop :=
  ∃ (μ : Type) (_ : Fintype μ) (U : μ → A.M.Sub Unit) (hU : ∀ j, U j ∈ A.stepSubspaces),
    idealInclusion (BinaryForms.piSubspace U) (submoduleSystem fun j => submoduleSystemGen (hU j)) = u ∧ ∑ j, Real.binEntropy (FiniteMassSubmoduleSystem.rank (U j)) = h

theorem DependsOnMeasureCondition.aevalIff : DependsOnMeasureCondition (0 : subsemiringDep A) 0 :=
  ⟨Empty, inferInstance, Empty.elim, fun j => j.elim, idealInclusionEqZero _, by simp⟩

theorem DependsOnMeasureCondition.polynomialIdentity_2 {U : A.M.Sub Unit} (hU : U ∈ A.stepSubspaces) :
    DependsOnMeasureCondition (idealInclusion U (submoduleSystemGen hU)) (Real.binEntropy (FiniteMassSubmoduleSystem.rank U)) :=
  ⟨Unit, inferInstance, fun _ => U, fun _ => hU, clsIdentity (uIdentity U) _ _, by simp⟩

theorem DependsOnMeasureCondition.add {u u' : subsemiringDep A} {h h' : ℝ} (hu : DependsOnMeasureCondition u h) (hu' : DependsOnMeasureCondition u' h') : DependsOnMeasureCondition (u + u') (h + h') := by
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  obtain ⟨μ', _, U', hU', rfl, rfl⟩ := hu'
  exact ⟨μ ⊕ μ', inferInstance, Sum.elim U U', Sum.rec hU hU', clsIdentity (elimIdentity_5 U U') _ _,
    Fintype.sum_sum_type _⟩

theorem DependsOnMeasureCondition.valuationLeSize {u : subsemiringDep A} {h : ℝ} (hu : DependsOnMeasureCondition u h) (n : ℕ) : DependsOnMeasureCondition (n • u) (n * h) := by
  induction n with
  | zero => simpa using DependsOnMeasureCondition.aevalIff
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hu

theorem submoduleInProof_28.vLeH_2 {a b u t : subsemiringDep A} {v h : ℝ} (hopImpl : submoduleInProof_28 a b v) (hu : DependsOnMeasureCondition u h) (e : b + u = a + t) : v ≤ h := by
  obtain ⟨p, rfl, rfl, hvImpl⟩ := hopImpl
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  induction t using subsemiringDep.adjoinEqTop with | _ θ T hT
  obtain ⟨f, hf⟩ := idealInclusionIffLow.1 e
  have hb (k i) (h : p.g k i ≠ 0) : Real.log |(p.g k i : ℝ)| ≤ Real.log p.R := by
    refine Real.log_le_log (abs_pos.2 (by exact_mod_cast h)) ?_
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast p.bound k i
  have h := SubWordMatrixWordData.mvPolynomialNonpos ⟨p.S, p.word, p.g, p.inj, Real.log p.R, hb, U, hU, T, f, hf⟩
  change p.val - _ ≤ 0 at h
  linarith

theorem addIdentity_370 {M : Type*} [AddCommMonoid M] {x y c : M} (e : x + c = y + c) (n : ℕ) :
    n • x + c = n • y + c := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, add_assoc, e, add_left_comm, ih, add_left_comm, add_assoc]

theorem submoduleInProof_28.vLeH {a b u t c : subsemiringDep A} {v h : ℝ} (hopImpl : submoduleInProof_28 a b v) (hu : DependsOnMeasureCondition u h)
    (e : b + u + c = a + t + c) : v ≤ h := by
  obtain ⟨w, hw⟩ := submoduleInProof_28.reflImpl c
  have key (n : ℕ) : n * v + w ≤ n * h := by
    refine ((hopImpl.valuationLeSize n).add hw).vLeH_2 (t := n • t) (hu.valuationLeSize n) ?_
    have h₁ := addIdentity_370 e n
    rw [nsmul_add, nsmul_add] at h₁
    rw [add_right_comm, h₁, add_right_comm]
  by_contra hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (-w / (v - h))
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith [key n]

abbrev submoduleCompletion (A : ArithmeticGaussianGeometry) : Type 1 := Algebra.GrothendieckAddGroup (subsemiringDep A)
abbrev grImpl : subsemiringDep A →+ submoduleCompletion A := Algebra.GrothendieckAddGroup.of

theorem addIff_19 {a b : subsemiringDep A} : grImpl a = grImpl b ↔ ∃ c, a + c = b + c := by
  have h := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (subsemiringDep A))).eq_iff_exists (x := a) (y := b)
  refine h.trans ⟨fun ⟨c, e⟩ => ⟨c, ?_⟩, fun ⟨c, e⟩ => ⟨⟨c, trivial⟩, ?_⟩⟩
  · rwa [add_comm a, add_comm b]
  · rwa [add_comm a, add_comm b] at e

def SubmoduleCondition_48 (x : submoduleCompletion A) (γ : ℝ) : Prop :=
  ∃ a b u t v h, submoduleInProof_28 a b v ∧ DependsOnMeasureCondition u h ∧ x = grImpl b + grImpl u - (grImpl a + grImpl t) ∧ γ ≤ v - h

theorem SubmoduleCondition_48.aevalIff : SubmoduleCondition_48 (0 : submoduleCompletion A) 0 := ⟨0, 0, 0, 0, 0, 0, .aevalIff, .aevalIff, by simp, by simp⟩

theorem SubmoduleCondition_48.add {x y : submoduleCompletion A} {γ δ : ℝ} (hx : SubmoduleCondition_48 x γ) (hy : SubmoduleCondition_48 y δ) : SubmoduleCondition_48 (x + y) (γ + δ) := by
  obtain ⟨a, b, u, t, v, h, h₁, h₂, rfl, h₃⟩ := hx
  obtain ⟨a', b', u', t', v', h', h₁', h₂', rfl, h₃'⟩ := hy
  refine ⟨_, _, _, t + t', _, _, h₁.add h₁', h₂.add h₂', ?_, by linarith⟩
  simp only [map_add]
  abel

theorem SubmoduleCondition_48.valuationLeSize {x : submoduleCompletion A} {γ : ℝ} (hx : SubmoduleCondition_48 x γ) (n : ℕ) : SubmoduleCondition_48 (n • x) (n * γ) := by
  induction n with
  | zero => simpa using SubmoduleCondition_48.aevalIff
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hx

theorem SubmoduleCondition_48.optionEquivLeftEqAeval_3 {a b : subsemiringDep A} {v : ℝ} (h : submoduleInProof_28 a b v) : SubmoduleCondition_48 (grImpl b - grImpl a) v :=
  ⟨a, b, 0, 0, v, 0, h, .aevalIff, by simp, by simp⟩

theorem SubmoduleCondition_48.indepFunGt {u : subsemiringDep A} {h : ℝ} (hu : DependsOnMeasureCondition u h) : SubmoduleCondition_48 (grImpl u) (-h) :=
  ⟨0, 0, u, 0, 0, h, .aevalIff, hu, by simp, by simp⟩

theorem SubmoduleCondition_48.existsCharZeroIsAlgClosed (t : subsemiringDep A) : SubmoduleCondition_48 (-grImpl t) 0 := ⟨0, 0, 0, t, 0, 0, .aevalIff, .aevalIff, by simp, by simp⟩

theorem SubmoduleCondition_48.eNonpos {γ : ℝ} (h : SubmoduleCondition_48 (0 : submoduleCompletion A) γ) : γ ≤ 0 := by
  obtain ⟨a, b, u, t, v, h, h₁, h₂, e, h₃⟩ := h
  rw [eq_comm, sub_eq_zero, ← map_add, ← map_add, addIff_19] at e
  obtain ⟨c, e⟩ := e
  linarith [h₁.vLeH h₂ e]

end ArithmeticProofFramework.WordSumSumSumCommTheory
