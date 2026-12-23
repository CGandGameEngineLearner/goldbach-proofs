import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.BlueprintTermRows
import Conjectures.YesMetaSetTheory.SharpJensenSkolemWitnesses.BlueprintLocalTruth
import YesMetaZFC.SetTheory.Collapse.RelationSyntax
import YesMetaZFC.SetTheory.Definitional.Project.Hierarchy.Levy
import Conjectures.YesMetaSetTheory.SharpDevlinEmPresentationWellFounded.RelationRankCertificate
import Conjectures.YesMetaSetTheory.SharpDevlinEmPresentationWellFounded.BlueprintQuotientPresentation
import Conjectures.YesMetaSetTheory.SharpDevlinEmPresentationWellFounded.DevlinWellFoundedCode

theorem Conjectures.YesMetaSetTheory.SharpDevlinEmPresentationWellFounded :
  let Term := YesMetaZFC.SetTheory.Definitional.Project.Term
let Form := YesMetaZFC.SetTheory.Definitional.Project.Formula 1
∃ (minMatrix : ∀ n, Term n → Term n → Term n → Form n)
  (rankMatrix : ∀ n, Term n → Term n → Term n → Term n → Form n),
  let allSubsets := fun {n : Nat} (x r : Term n) =>
    (.forallE (minMatrix (n + 1) x.weaken r.weaken .newest) : Form n)
  let existsRank := fun {n : Nat} (x r : Term n) =>
    (.existsE (.existsE (rankMatrix (n + 2) x.weaken.weaken r.weaken.weaken (.bound 1) .newest)) : Form n)
  (∀ {n} (x r y : Term n), (minMatrix n x r y).IsDelta0) ∧
  (∀ {n} (x r a f : Term n), (rankMatrix n x r a f).IsDelta0) ∧
  (∀ {n} (x r : Term n),
    YesMetaZFC.SetTheory.Definitional.Project.Formula.IsPi1 (allSubsets x r) ∧
    YesMetaZFC.SetTheory.Definitional.Project.Formula.IsSigma1 (existsRank x r)) ∧
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let Name := fun X : M.Domain => {x : M.Domain // M.mem x X}
  let entry := fun (a b G : M.Domain) => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a b G
  let wf := fun (X R : M.Domain) => YesMetaZFC.SetTheory.Wf_rel_d X R
  let rank := fun (X R α f : M.Domain) =>
    M.IsOrdinal α ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d X α f ∧
    ∀ b, M.mem b X → ∀ a, M.mem a X → ∀ β, M.mem β α → ∀ γ, M.mem γ α →
      entry b a R → entry b β f → entry a γ f → M.mem β γ
  (∀ {n} (ρ : YesMetaZFC.SetTheory.Env M n) (x r y : Term n),
    YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ (minMatrix n x r y) ↔
    (M.MemberSubset (y.eval ρ) (x.eval ρ) → (∃ a, M.mem a (y.eval ρ) ∧ M.mem a (y.eval ρ)) →
      ∃ a, M.mem a (y.eval ρ) ∧ ∀ b, M.mem b (y.eval ρ) → ¬ entry b a (r.eval ρ))) ∧
  (∀ {n} (ρ : YesMetaZFC.SetTheory.Env M n) (x r a f : Term n),
    YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ (rankMatrix n x r a f) ↔
    rank (x.eval ρ) (r.eval ρ) (a.eval ρ) (f.eval ρ)) ∧
  (∀ X R, wf X R ↔ ∃ α f, rank X R α f) ∧
  ∀ {ω θ B T Δ o p B₀ A W F Eq MemRows c₀ X₀ C₀ S₀ D K₀ : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal θ)
    (weak : YesMetaZFC.SetTheory.Internal.Wsk_d I ω c₀ X₀ B C₀ S₀ T D K₀)
    (qM : YesMetaZFC.SetTheory.Internal.Bl_model_m (YesMetaZFC.SetTheory.Internal.Bp_atom_d I ω B θ T Δ))
    (row : Name F → YesMetaZFC.SetTheory.Internal.Bp_term_m I ω B θ T → Prop)
    (rows : YesMetaZFC.SetTheory.Internal.Bl_coded_term_rows_d Z ω B θ T Δ o p B₀ A W F Eq MemRows row)
    (nameOrder : ∀ i k : Name θ, M.mem i.val k.val ↔
      qM.model.mem (qM.term (.gen (.inr i))) (qM.term (.gen (.inr k)))),
    ∃ X R c g, ∃ repr : qM.model.Domain → Name X,
      YesMetaZFC.SetTheory.Internal.Smdl_d I c X R ∧
      (Function.Injective repr ∧ Function.Surjective repr) ∧
      (∀ x y, qM.model.mem x y ↔ entry (repr x).val (repr y).val R) ∧
      (∀ i : Name θ, (repr (qM.term (.gen (.inr i)))).val = i.val) ∧
      YesMetaZFC.SetTheory.InnerModel.Fn0_d F X g ∧
      (∀ a s, row a s → entry a.val (repr (qM.term s)).val g) ∧
      (∀ a b x y, entry a x g → entry b y g → (entry x y R ↔ entry a b MemRows)) ∧
      (wf X R ↔ wf F MemRows) ∧
      (∀ {n} (ρ : YesMetaZFC.SetTheory.Env M n) (x r : Term n), x.eval ρ = X → r.eval ρ = R →
        (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ (allSubsets x r) ↔ wf F MemRows) ∧
        (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ (existsRank x r) ↔ wf F MemRows) ∧
        ((∃ α f, rank X R α f) ↔ wf F MemRows)) := by
  refine ⟨fun _ x r y => YesMetaZFC.SetTheory.wf_min0_m x r y,
    fun _ x r a f => YesMetaZFC.SetTheory.wf_rank0_m x r a f, ?_, ?_, ?_, ?_⟩
  · intro n x r y
    exact YesMetaZFC.SetTheory.wf_min0_delta_l x r y
  · intro n x r a f
    exact YesMetaZFC.SetTheory.wf_rank0_delta_l x r a f
  · intro n x r
    exact ⟨YesMetaZFC.SetTheory.wf_rel_pi_l x r, YesMetaZFC.SetTheory.wf_rank_sigma_l x r⟩
  · intro M Z
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n ρ x r y
      exact YesMetaZFC.SetTheory.wf_min0_read_l Z.1 ρ x r y
    · intro n ρ x r a f
      exact YesMetaZFC.SetTheory.wf_rank0_sat_l (YesMetaZFC.SetTheory.ZF.modelsKP Z) ρ x r a f
    · intro X R
      exact YesMetaZFC.SetTheory.wf_rank_exists_iff_l Z X R
    · intro ω θ B T Δ o p B₀ A W F Eq MemRows c₀ X₀ C₀ S₀ D K₀ hw ord weak qM row rows nameOrder
      exact YesMetaZFC.SetTheory.InnerModel.sharp_em_standardized_candidate_l Z hw ord weak qM row rows nameOrder
