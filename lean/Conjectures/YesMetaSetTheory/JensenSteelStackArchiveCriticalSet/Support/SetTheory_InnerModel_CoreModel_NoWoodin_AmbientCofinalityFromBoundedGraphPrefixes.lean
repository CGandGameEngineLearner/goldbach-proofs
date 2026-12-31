import YesMetaZFC.SetTheory.Card.Cofinality.Comparison
import YesMetaZFC.SetTheory.Card.Cofinality.Composition
import YesMetaZFC.SetTheory.Card.Cofinality.Existence
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxSuccessorCofinality

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ ambient_cofinality_eq_of_bounded_graph_prefixes_l
    {μ η f : M.Domain}
    (hμ : M.IsLimitOrdinal μ) (hη : M.IsOrdinal η)
    (hf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f μ η)
    (hcofinal : ∀ a, M.mem a η →
      ∃ i y, M.mem i μ ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) i y f ∧ M.mem a y)
    (hbounded : ∀ δ, M.mem δ μ → ∃ β, M.mem β η ∧
      ∀ i y, M.mem i δ → M.PairMember (kp_pair_l (ZF.modelsKP Z)) i y f →
        y = β ∨ M.mem y β) :
    ∀ κ τ, M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) κ μ → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η → κ = τ := by
  have hηlim : M.IsLimitOrdinal η := by
    refine ⟨hη, ?_, ?_⟩
    · obtain_dep ⟨i, hi⟩ := hμ.2.1
      obtain_dep ⟨y, hy, _⟩ := hf.2.2 i hi
      exact ⟨y, hy⟩
    · intro a ha
      obtain_dep ⟨i, y, hi, hiy, hay⟩ := hcofinal a ha
      exact ⟨y, hf.output_mem_of_pairMember hiy, hay⟩
  let Upper (i b : M.Domain) : Prop :=
    ∀ j, M.mem j i → ∀ y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) j y f → y = b ∨ M.mem y b
  obtainₛ envelope, hEnvelopeFun, hEnvelopeEdge := ⟪i ∈ μ ↦ b ∈ η |
      b ∈ η ∧ (∀ j ∈ i, ∀ y, ⟨j, y⟩[_] ∈ f → y = b ∨ y ∈ b) ∧
      ∀ c ∈ b, ¬ (∀ j ∈ i, ∀ y, ⟨j, y⟩[_] ∈ f → y = c ∨ y ∈ c)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain_dep ⟨b, hb, hbound⟩ := hbounded i hi
    obtainₛ candidates, hCandidates := ⟪c ∈ η |
        ∀ j ∈ i, ∀ y, ⟨j, y⟩[_] ∈ f → y = c ∨ y ∈ c⟫ using (kp_pair_l (ZF.modelsKP Z))
    have hbCandidates : M.mem b candidates :=
      (hCandidates b).mpr ⟨hb, by
        intro j hj y hjy
        exact hbound j y hj hjy⟩
    obtain_dep ⟨least, hLeastCand, hLeast⟩ := hηlim.1.least_eq_l Z.1
      (fun c hc => ((hCandidates c).mp hc).1) ⟨b, hbCandidates⟩
    obtain_dep ⟨hLeastη, hUpperLeast⟩ := (hCandidates least).mp hLeastCand
    have hNoEarlier : ∀ c, M.mem c least → ¬ Upper i c := by
      intro c hc hUpper
      have hcCandidates : M.mem c candidates :=
        (hCandidates c).mpr ⟨hηlim.1.transitive least hLeastη c hc, hUpper⟩
      rcases hLeast c hcCandidates with hEq | hLc
      · subst c
        exact (hηlim.1.wellOrder.linear.irrefl least hLeastη hc).elim
      · exact (hηlim.1.wellOrder.linear.irrefl least hLeastη
          ((hηlim.1.mem hLeastη).transitive c hc least hLc)).elim
    exact ⟨least, hLeastη, hUpperLeast, hNoEarlier⟩
  case unique =>
    intro i _ b c hb hc
    rcases hb with ⟨hbη, hbUpper, hbLeast⟩
    rcases hc with ⟨hcη, hcUpper, hcLeast⟩
    rcases hηlim.1.compare_eq_l Z.1 hbη hcη with hEq | hbc | hcb
    · exact hEq
    · exact (hcLeast b hbc hbUpper).elim
    · exact (hbLeast c hcb hcUpper).elim
  have envelope_spec (i b : M.Domain) : M.PairMember (kp_pair_l (ZF.modelsKP Z)) i b envelope ↔
      M.mem i μ ∧ M.mem b η ∧ Upper i b ∧
        ∀ c, M.mem c b → ¬ Upper i c := by
    exact hEnvelopeEdge i b
  have hEnvelopeOrdinalValued : M.IsOrdinalValuedSequence (kp_pair_l (ZF.modelsKP Z)) envelope μ := by
    refine ⟨⟨hμ.1, hEnvelopeFun.1, hEnvelopeFun.2.1⟩, ?_⟩
    intro i hi b hb
    exact hηlim.1.mem (hEnvelopeFun.output_mem_of_pairMember hb)
  have hEnvelopeNondecreasing : M.IsNondecreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) envelope μ := by
    refine ⟨hEnvelopeOrdinalValued, ?_⟩
    intro i hi j hj ij a b ha hb
    have haData := (envelope_spec i a).mp ha
    have hbData := (envelope_spec j b).mp hb
    have hbUpperI : Upper i b := by
      intro k hk y hky
      exact hbData.2.2.1 k ((hμ.1.mem hj).transitive i ij k hk) y hky
    rcases hηlim.1.compare_eq_l Z.1 haData.2.1 hbData.2.1 with hEq | hab | hba
    · exact Or.inl hEq
    · exact Or.inr hab
    · exact (haData.2.2.2 b hba hbUpperI).elim
  obtain_dep ⟨envelopeRange, hEnvelopeRange⟩ :=
    ZF.exists_range_of_setFunction Z (kp_pair_l (ZF.modelsKP Z)) hEnvelopeFun.1 hEnvelopeFun.2.1
  have hEnvelopeRangeCofinal : M.IsCofinalSubset envelopeRange η := by
    refine ⟨hηlim, ?_, ?_⟩
    · intro b hb
      obtain_dep ⟨i, hib⟩ := (hEnvelopeRange b).mp hb
      exact hEnvelopeFun.output_mem_of_pairMember hib
    · intro a
      constructor
      · intro ha
        obtain_dep ⟨i, y, hi, hiy, hay⟩ := hcofinal a ha
        obtain_dep ⟨j, hj, hij⟩ := hμ.2.2 i hi
        obtain_dep ⟨b, hb, hjb⟩ := hEnvelopeFun.2.2 j hj
        have hyb : y = b ∨ M.mem y b :=
          ((envelope_spec j b).mp hjb).2.2.1 i hij y hiy
        have hab : M.mem a b := by
          rcases hyb with rfl | hyb
          · exact hay
          · exact (hηlim.1.mem (hEnvelopeFun.output_mem_of_pairMember hjb)).transitive y hyb a hay
        exact ⟨b, (hEnvelopeRange b).mpr ⟨j, hjb⟩, hab⟩
      · rintro ⟨b, hbRange, hab⟩
        obtain_dep ⟨j, hjb⟩ := (hEnvelopeRange b).mp hbRange
        exact hηlim.1.transitive b (hEnvelopeFun.output_mem_of_pairMember hjb) a hab
  have hEnvelopeLimit : M.IsOrdinalSequenceLimit (kp_pair_l (ZF.modelsKP Z)) η envelope μ :=
    ⟨hηlim.1, hEnvelopeOrdinalValued, envelopeRange, hEnvelopeRange,
      hEnvelopeRangeCofinal.2.2⟩
  have hEnvelopeCofinal : M.IsCofinalNondecreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) envelope μ η :=
    ⟨hηlim, hEnvelopeNondecreasing, hEnvelopeLimit, fun i hi b hb =>
      hEnvelopeFun.output_mem_of_pairMember hb⟩
  obtain_dep ⟨κ, hκ⟩ := ZF.cofinality_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hμ
  obtain_dep ⟨τ, hτ⟩ := ZF.cofinality_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hηlim
  have hEq : κ = τ :=
    hEnvelopeCofinal.cofinality_eq_lengthCofinality Z (kp_pair_l (ZF.modelsKP Z)) hκ hτ
  intro κ' τ' hκ' hτ'
  exact (hκ'.eq hκ).trans (hEq.trans (hτ.eq hτ'))

theoremₛ js_cofinal_map_ambient_cofinality_eq_l
    {f μ η : M.Domain}
    (hμ : M.IsLimitOrdinal μ) (hη : M.IsOrdinal η)
    (hf : Js_cofinal_map_d f μ η)
    (hbounded : ∀ δ, M.mem δ μ → ∃ β, M.mem β η ∧
      ∀ i y, M.mem i δ → Rd_entry_d i y f → y = β ∨ M.mem y β) :
    ∀ κ τ, M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) κ μ → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η → κ = τ := by
  have entry_read (i y : M.Domain) : Rd_entry_d i y f ↔ M.PairMember (kp_pair_l (ZF.modelsKP Z)) i y f := Iff.rfl
  apply ambient_cofinality_eq_of_bounded_graph_prefixes_l Z hμ hη
    (fn0_function_l (ZF.modelsKP Z) hf.1)
  · intro a ha
    obtain_dep ⟨i, hi, y, hy, hiy, hay⟩ := hf.2 a ha
    exact ⟨i, y, hi, (entry_read i y).mp hiy, hay⟩
  · intro δ hδ
    obtain_dep ⟨β, hβ, hbound⟩ := hbounded δ hδ
    refine ⟨β, hβ, ?_⟩
    intro i y hi hiy
    exact hbound i y hi ((entry_read i y).mpr hiy)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
