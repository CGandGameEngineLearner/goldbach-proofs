import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.ExplicitBoundsCondition

noncomputable section

namespace ExplicitBounds.DepSmallCondition
open ArithmeticProofFramework Arithmetic
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

private theorem forAllDataIff_2 {α : Type} (q : α → Prop) (a b : submoduleInProof_6 α) :
    (a ⊓ b).ForAllDataInProof q ↔ a.ForAllDataInProof q ∧ b.ForAllDataInProof q :=
  Iff.rfl

private theorem accCardLeMul {α β : Type} (g : α → submoduleInProof_6 β) (c : ℕ) (hg : ∀ a, subalgebraMvPolynomial_2 (g a) ≤ c)
    (x : submoduleInProof_6 α) : subalgebraMvPolynomial_2 (x.accCard g) ≤ c * subalgebraMvPolynomial_2 x := by
  induction x with
  | atom a => simpa [submoduleInProof_6.accCard, subalgebraMvPolynomial_2] using hg a
  | sup x y ih ih' =>
    simp only [submoduleInProof_6.accCard, subalgebraMvPolynomial_2, Nat.mul_add]
    exact Nat.add_le_add ih ih'
  | inf x y ih ih' =>
    simp only [submoduleInProof_6.accCard, subalgebraMvPolynomial_2, Nat.mul_add]
    exact Nat.add_le_add ih ih'

private theorem sumIdentity_49 {α : Type} (x₀ : submoduleInProof_6 α) (l : List (submoduleInProof_6 α)) :
    subalgebraMvPolynomial_2 (submoduleInProof_6.submoduleInProof_45 x₀ l) = subalgebraMvPolynomial_2 x₀ + (l.map subalgebraMvPolynomial_2).sum := by
  induction l with
  | nil => simp [submoduleInProof_6.submoduleInProof_45]
  | cons a l ih =>
    simp only [submoduleInProof_6.submoduleInProof_45] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, subalgebraMvPolynomial_2, ih]
    omega

private theorem submoduleEqSum_5 {α : Type} (x₀ : submoduleInProof_6 α) (l : List (submoduleInProof_6 α)) :
    subalgebraMvPolynomial_2 (submoduleInProof_6.submoduleInProof_118 x₀ l) = subalgebraMvPolynomial_2 x₀ + (l.map subalgebraMvPolynomial_2).sum := by
  induction l with
  | nil => simp [submoduleInProof_6.submoduleInProof_118]
  | cons a l ih =>
    simp only [submoduleInProof_6.submoduleInProof_118] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, subalgebraMvPolynomial_2, ih]
    omega

private theorem submoduleIdentity_124 {α β : Type} (f : β → α) (l : List β) :
    ((l.map fun b => submoduleInProof_6.atom (f b)).map subalgebraMvPolynomial_2).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, subalgebraMvPolynomial_2]
    omega

section UltrafilterTendstoAtTopRepData
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (s : UltrafilterTendstoAtTopRepData) {V : Type} [Zero V]

private theorem depLeMax :
    subalgebraMvPolynomial_2 (G.UltrafilterTendstoAtTopRepData.M dep s : submoduleInProof_6 (G.DepTightData dep V)) ≤ 2 * max (Fintype.card (G.FamElimInrDepNilData dep)) 1 := by
  have hlen := Finset.length_toList (Finset.univ : Finset (G.FamElimInrDepNilData dep))
  rw [Finset.card_univ] at hlen
  unfold G.UltrafilterTendstoAtTopRepData.M
  split
  · simp only [subalgebraMvPolynomial_2]
    omega
  · next β l h =>
    rw [h, List.length_cons] at hlen
    rw [submoduleEqSum_5, List.map_map]
    have hfunImpl : (subalgebraMvPolynomial_2 ∘ G.UltrafilterTendstoAtTopRepData.depInProof_7 dep s (V := V) : G.FamElimInrDepNilData dep → ℕ) = fun _ => 2 :=
      funext fun _ => rfl
    rw [hfunImpl, List.map_const', List.sum_replicate, smul_eq_mul, ← hlen]
    have h2 : subalgebraMvPolynomial_2 (G.UltrafilterTendstoAtTopRepData.depInProof_7 dep s β : submoduleInProof_6 (G.DepTightData dep V)) = 2 := rfl
    omega

private theorem depIdentity_56 : subalgebraMvPolynomial_2 (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s : submoduleInProof_6 (G.DepTightData dep V)) =
    subalgebraMvPolynomial_2 (G.UltrafilterTendstoAtTopRepData.M dep s : submoduleInProof_6 (G.DepTightData dep V)) + 1 + Fintype.card (G.FamElimInrDepNilData dep) := by
  have h := sumIdentity_49 (submoduleInProof_6.atom (G.UltrafilterTendstoAtTopRepData.aevalEqRange dep s 1 1 : G.DepTightData dep V))
    ((Finset.univ : Finset (G.FamElimInrDepNilData dep)).toList.map
      fun β => submoduleInProof_6.atom (G.UltrafilterTendstoAtTopRepData.integralIdentity dep β (s.A + s.ε * s.N)))
  rw [submoduleIdentity_124, Finset.length_toList, Finset.card_univ] at h
  change subalgebraMvPolynomial_2 (G.UltrafilterTendstoAtTopRepData.M dep s : submoduleInProof_6 (G.DepTightData dep V)) + subalgebraMvPolynomial_2 (submoduleInProof_6.submoduleInProof_45 _ _) = _
  rw [h]
  simp only [subalgebraMvPolynomial_2]
  omega

private theorem depIdentity_70 (a : Arithmetic.IhCases ι V) : subalgebraMvPolynomial_2 (G.UltrafilterTendstoAtTopRepData.S dep s a) =
    subalgebraMvPolynomial_2 (G.UltrafilterTendstoAtTopRepData.M dep s : submoduleInProof_6 (G.DepTightData dep V)) + 1 + subalgebraMvPolynomial_2 (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s : submoduleInProof_6 (G.DepTightData dep V)) := by
  cases a <;> rfl

private theorem depLeMax_2 (a : Arithmetic.IhCases ι V) :
    subalgebraMvPolynomial_2 (G.UltrafilterTendstoAtTopRepData.S dep s a) ≤ 5 * max (Fintype.card (G.FamElimInrDepNilData dep)) 1 + 2 := by
  have := depLeMax dep s (V := V)
  have := le_max_left (Fintype.card (G.FamElimInrDepNilData dep)) 1
  rw [depIdentity_70, depIdentity_56]
  omega

end UltrafilterTendstoAtTopRepData

theorem cardBound_46 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (h : ∀ l, dep l ≤ n) : Fintype.card (G.FamElimInrDepNilData dep) ≤ Fintype.card ι * n := by
  have hc : Fintype.card (G.FamElimInrDepNilData dep) ≤ Fintype.card (ι × Fin n) :=
    Fintype.card_le_of_injective (fun v => (v.1.1, ⟨v.1.2, v.2.trans_le (h _)⟩)) fun v w hvw => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hvw
      exact Subtype.ext (Prod.ext hvw.1 hvw.2)
  simpa using hc

theorem cardOneLePow : ArithmeticSubmoduleCondition_3 := by
  intro T s m h b x
  have hk := h.valueInProof_2.card
  have hm : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ (hk.2.2.trans_le h.submoduleMatrixBound)
  have hAddBound_18 : Fintype.card (G.FamElimInrDepNilData T.dep) ≤ m ^ 2 :=
    (cardBound_46 T.dep T.n fun l => (h.valueInProof_2.dep l).2).trans <| sq m ▸
      Nat.mul_le_mul (hk.1.trans h.submoduleMatrixBound) (hk.2.1.trans h.submoduleMatrixBound)
  refine accCardLeMul _ _ (fun a => ?_) x
  have := depLeMax_2 (V := ExplicitBoundsCarrier_8 T) T.dep s (G.pointInProof (fun v => ((v, b) : ExplicitBoundsCarrier_8 T)) a)
  have := max_le hAddBound_18 hm
  omega

theorem ruleUnfold_2 : ArithmeticRulesCondition_4 := by
  intro T hT r hr
  have hK := (hT.rule r hr).2.1
  unfold Arithmetic.SubmoduleAtomRulesData.K at hK ⊢
  rw [submoduleInProof_6.forAllData] at hK
  refine ⟨by rw [sumIdentity_49, List.map_map]; rfl, fun f hf => ?_⟩
  have hf' := (forAllDataIff_2 _ _ _).1 (hK.2 _ (List.mem_map.2 ⟨f, hf, rfl⟩))
  exact ⟨hf'.1, ((submoduleInProof_6.atomIff _ _).1 hf'.2).1⟩

end ExplicitBounds.DepSmallCondition
