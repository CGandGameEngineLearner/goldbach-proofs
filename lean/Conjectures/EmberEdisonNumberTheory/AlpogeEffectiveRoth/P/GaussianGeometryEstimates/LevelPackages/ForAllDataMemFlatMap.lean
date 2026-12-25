import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.ExplicitBoundsCondition

noncomputable section

namespace ExplicitBounds.DepSmallCondition
open ArithmeticProofFramework Arithmetic
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

private theorem arithmeticInProof_268 {ι V : Type} {k k' : ℕ} (h : k ≤ k') :
    ∀ a : Arithmetic.IhCases ι V, a.SubringLamCondition k → a.SubringLamCondition k'
  | .t _ _ _, ⟨hT, h0, hθ⟩ => ⟨hT, h0, hθ.trans (by exact_mod_cast h)⟩
  | .c _ _, ⟨hω, hScIdentity_4, h0, hγ⟩ => ⟨hω, hScIdentity_4, h0, hγ.trans (by exact_mod_cast h)⟩

private theorem addIdentity_123 {α : Type} (x y : submoduleInProof_6 α) : subalgebraMvPolynomial_2 (x ⊓ y) = subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y := rfl

private theorem sumIdentity_49 {α : Type} (x₀ : submoduleInProof_6 α) (l : List (submoduleInProof_6 α)) :
    subalgebraMvPolynomial_2 (submoduleInProof_6.submoduleInProof_45 x₀ l) = (l.map subalgebraMvPolynomial_2).sum + subalgebraMvPolynomial_2 x₀ := by
  induction l with
  | nil => simp [submoduleInProof_6.submoduleInProof_45]
  | cons y l ih =>
    change subalgebraMvPolynomial_2 y + subalgebraMvPolynomial_2 (submoduleInProof_6.submoduleInProof_45 x₀ l) = _
    rw [ih, List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem flatMapEqSum_2 {α β : Type} (g : α → List β) (c : β → ℕ) (l : List α) :
    ((l.flatMap g).map c).sum = (l.map fun a => ((g a).map c).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem ruleHsize : ArithmeticRulesCondition_5 := by
  intro T hT k' hk r hr
  have hValueEqZero_15 : (T.k : ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨hS, hK, hg⟩ := hT.rule r hr
  have hsize : subalgebraMvPolynomial_2 (r.K T.o) ≤ T.k :=
    (List.le_sum_of_mem (List.mem_map_of_mem hr)).trans hT.size
  have hForAllDataIdentity : (r.K T.o).ForAllDataInProof (IhCases.SubringLamCondition T.k) := hK.mono fun _ ha => ha.1
  rw [SubmoduleAtomRulesData.K, submoduleInProof_6.forAllData] at hForAllDataIdentity
  obtain ⟨⟨-, -, hValueNonneg_24, hγ⟩, hSumBound_3⟩ := hForAllDataIdentity
  have hHsizeIdentity := hsize
  rw [SubmoduleAtomRulesData.K, sumIdentity_49] at hHsizeIdentity
  have hθ : r.T.Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (T.k : ℝ) := hS
  refine ⟨hS.mono (arithmeticInProof_268 hk), hK.mono fun a ha => arithmeticInProof_268 hk a ha.1, hsize, hValueNonneg_24,
    hγ, ?_, fun f hf => ?_⟩
  · have hlen := List.length_le_sum_of_one_le
      ((r.pl.map
          fun f => f.P ⊓ submoduleInProof_6.atom (IhCases.t T.o {f.ϖ} (f.g + r.θ))).map subalgebraMvPolynomial_2)
      (by simp [PrimePowerModules.WittCellGeometry.oneBound_17])
    simp only [List.length_map] at hlen
    omega
  · have hmem := List.mem_map_of_mem (f := fun f : Arithmetic.MatrixSubmoduleArithmeticAction T.ι T.V =>
      f.P ⊓ submoduleInProof_6.atom (IhCases.t T.o {f.ϖ} (f.g + r.θ))) hf
    obtain ⟨hP, -, -, hPUnitAlgEquiv⟩ := hSumBound_3 _ hmem
    have hLeSumOfMemIdentity := List.le_sum_of_mem (List.mem_map_of_mem (f := subalgebraMvPolynomial_2) hmem)
    rw [addIdentity_123] at hLeSumOfMemIdentity
    exact ⟨(hg f hf).2, by linarith, hP.mono (arithmeticInProof_268 hk), by omega,
      ⟨Finset.singleton_nonempty _, hθ.2.1, hθ.2.2.trans hValueEqZero_15⟩⟩

theorem forAllDataMemFlatMap : ExplicitBoundsCondition_20 := by
  intro hW argumentInProof_2 hfholInProof_6 hR hQ T s m h
  have hallImpl : ∀ x ∈ submoduleDepCarrier_3 T s, x.ForAllDataInProof (DepCarrier.NatAbsMinCondition T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    have hS : (submoduleDepCarrier T s true r.S).ForAllDataInProof (DepCarrier.NatAbsMinCondition T m) :=
      (hfholInProof_6 T s m h r.z r.T r.θ (h.valueInProof_2.rule r hr).1).mono
          fun _ ha => ha.1
    simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | ⟨f, hf, rfl | rfl⟩
    · exact hS
    · exact ⟨hS, (argumentInProof_2 T s m h _ (h.valueInProof_2.rule r hr).2.1).mono fun _ ha => ha.1⟩
    · exact ⟨hS, (argumentInProof_2 T s m h _ ((hR T h.valueInProof_2 r hr).2 f hf).1).mono fun _ ha => ha.1⟩
    · have ht := ((hQ T h.valueInProof_2 T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
      exact ⟨hS, (hfholInProof_6 T s m h r.z {f.ϖ} r.θ ht).mono fun _ ha => ha.1⟩
  set c := 7 * m ^ 2
  have hupImpl : ∀ b x, subalgebraMvPolynomial_2 (submoduleDepCarrier T s b x) ≤ c * subalgebraMvPolynomial_2 x := hW T s m h
  have hAtomIdentity_2 : ∀ b a, subalgebraMvPolynomial_2 (submoduleDepCarrier T s b (.atom a)) ≤ c := fun b a => by
    simpa [subalgebraMvPolynomial_2] using hupImpl b (.atom a)
  have coeffInProof_52 : ((submoduleDepCarrier_3 T s).map subalgebraMvPolynomial_2).sum ≤ 35 * m ^ 3 := calc
    ((submoduleDepCarrier_3 T s).map subalgebraMvPolynomial_2).sum ≤ (T.rules.map fun r => c * 3 * subalgebraMvPolynomial_2 (r.K T.o)).sum := by
      rw [submoduleDepCarrier_3, flatMapEqSum_2]
      refine List.sum_le_sum fun r hr => ?_
      have hS : subalgebraMvPolynomial_2 (submoduleDepCarrier T s true r.S) ≤ c := hAtomIdentity_2 true _
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, addIdentity_123, flatMapEqSum_2]
      calc _ ≤ c + (c + c * subalgebraMvPolynomial_2 (r.K T.o) + (r.pl.map
          fun f => 2 * c * (subalgebraMvPolynomial_2 f.P + 1)).sum) := by
            refine add_le_add hS (add_le_add (add_le_add hS (hupImpl _ _)) (List.sum_le_sum ?_))
            intro f _
            rw [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons,
              List.sum_nil, addIdentity_123, addIdentity_123]
            have := hupImpl false f.P
            have := hAtomIdentity_2 true (.t r.z {f.ϖ} r.θ)
            have := Nat.mul_le_mul_left c (PrimePowerModules.WittCellGeometry.oneBound_17 f.P)
            linarith
        _ = c * 3 * subalgebraMvPolynomial_2 (r.K T.o) := by
            rw [List.sum_map_mul_left, (hR T h.valueInProof_2 r hr).1]
            ring
    _ = c * 3 * (T.rules.map fun r => subalgebraMvPolynomial_2 (r.K T.o)).sum := List.sum_map_mul_left ..
    _ ≤ c * 3 * m := Nat.mul_le_mul_left _ (h.valueInProof_2.size.trans h.submoduleMatrixBound)
    _ = 21 * m ^ 3 := by simp only [c]; ring
    _ ≤ 35 * m ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
  refine ⟨fun x hx => ⟨hallImpl x hx, (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans coeffInProof_52⟩,
    coeffInProof_52, fun r hr => ?_⟩
  have hmem : ∀ x, x ∈ _ → x ∈ submoduleDepCarrier_3 T s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨hmem _ List.mem_cons_self, hmem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    fun f hf => ⟨hmem _ ?_, hmem _ ?_⟩⟩ <;>
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩))

end ExplicitBounds.DepSmallCondition
