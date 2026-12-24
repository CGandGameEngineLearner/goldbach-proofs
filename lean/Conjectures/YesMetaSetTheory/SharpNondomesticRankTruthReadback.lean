import Conjectures.YesMetaSetTheory.SharpNondomesticWoodinCutReadback.TopExtenderWoodinRankSyntax
import YesMetaZFC.Model.SetTheory.Internal.SyntaxSource
import Conjectures.YesMetaSetTheory.SharpNondomesticRankTruthReadback.TopExtenderWoodinTruthTrace
import Conjectures.YesMetaSetTheory.SharpNondomesticRankTruthReadback.TopExtenderWoodinRankTruth

theorem Conjectures.YesMetaSetTheory.SharpNondomesticRankTruthReadback :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let PairClosed (X : M.Domain) :=
    ∀ a b, M.mem a X → M.mem b X → ∃ p, M.mem p X ∧ YesMetaZFC.SetTheory.Pair_d M p a b
  (∀ {X α V : M.Domain} (tx : M.TransitiveSet X)
    (cut : YesMetaZFC.SetTheory.LargeCardinal.Nd_rank_cut_d X α V) (lim : M.IsLimitOrdinal α)
    (nx : Nonempty {x : M.Domain // M.mem x X}) (nv : Nonempty {x : M.Domain // M.mem x V})
    (px : PairClosed X) (pv : PairClosed V),
    let N := YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx
    let U := YesMetaZFC.SetTheory.InnerModel.rt_model_l V nv
    let J := YesMetaZFC.SetTheory.Internal.rt_pair_l tx nx Z.1 px
    let L := YesMetaZFC.SetTheory.Internal.rt_pair_l
      (cut.hierarchy.transitive_l tx cut.member) nv Z.1 pv
    let lift : U.Domain → N.Domain := fun x => ⟨x.val, tx V cut.member x.val x.property⟩
    (∀ (A R F n : U.Domain) (E H : N.Domain) (eV : M.mem E.val V),
      YesMetaZFC.SetTheory.Internal.Seval_d J (lift A) (lift R) E (lift F) (lift n) H →
      ∃ hV : M.mem H.val V,
        YesMetaZFC.SetTheory.Internal.Seval_d L A R ⟨E.val, eV⟩ F n ⟨H.val, hV⟩) ∧
    (∀ (A R F n r f : U.Domain) (E : N.Domain) (eV : M.mem E.val V),
      YesMetaZFC.SetTheory.Internal.Ssat_d J (lift A) (lift R) E (lift F) (lift n) (lift r) (lift f) ↔
        YesMetaZFC.SetTheory.Internal.Ssat_d L A R ⟨E.val, eV⟩ F n r f)) ∧
  (∀ {ω κ B X R α V : M.Domain} (src : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ B X R)
    (cut : YesMetaZFC.SetTheory.LargeCardinal.Nd_rank_cut_d X α V) (lim : M.IsLimitOrdinal α)
    (nx : Nonempty {x : M.Domain // M.mem x X}) (nv : Nonempty {x : M.Domain // M.mem x V})
    (pv : PairClosed V) (hω : M.mem ω V),
    let N := YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx
    let U := YesMetaZFC.SetTheory.InnerModel.rt_model_l V nv
    let J := YesMetaZFC.SetTheory.Internal.rt_pair_l src.transitive nx Z.1 (src.algebra_l K).pair
    let L := YesMetaZFC.SetTheory.Internal.rt_pair_l
      (cut.hierarchy.transitive_l src.transitive cut.member) nv Z.1 pv
    let lift : U.Domain → N.Domain := fun x => ⟨x.val, src.transitive V cut.member x.val x.property⟩
    ∀ (A R₀ : U.Domain) (E C : N.Domain),
      N.IsFunctionSpace J E ⟨ω, src.omega_mem⟩ (lift A) →
      YesMetaZFC.SetTheory.Internal.Scode_d J ⟨ω, src.omega_mem⟩ C →
      ∃ (eV : M.mem E.val V) (cV : M.mem C.val V),
        U.IsFunctionSpace L ⟨E.val, eV⟩ ⟨ω, hω⟩ A ∧
        YesMetaZFC.SetTheory.Internal.Scode_d L ⟨ω, hω⟩ ⟨C.val, cV⟩ ∧
        ∀ a : U.Domain, U.mem a ⟨C.val, cV⟩ ↔
          ∃ n F r : U.Domain, YesMetaZFC.SetTheory.Internal.Sformula_d L ⟨ω, hω⟩ a n F r ∧
            ∀ f : U.Domain,
              YesMetaZFC.SetTheory.Internal.Ssat_d J (lift A) (lift R₀) E (lift F) (lift n) (lift r) (lift f) ↔
                YesMetaZFC.SetTheory.Internal.Ssat_d L A R₀ ⟨E.val, eV⟩ F n r f) := by
  intro M Z
  dsimp only
  constructor
  · intro X α V tx cut lim nx nv px pv
    constructor
    · intro A R F n E H eV run
      exact YesMetaZFC.SetTheory.LargeCardinal.nd_cut_truth_table_l
        Z tx cut lim nx nv px pv A R F n E H eV run
    · intro A R F n r f E eV
      exact YesMetaZFC.SetTheory.LargeCardinal.nd_cut_program_truth_l
        Z tx cut lim nx nv px pv A R F n r f E eV
  · intro ω κ B X R α V src cut lim nx nv pv hω
    intro A R₀ E C space codes
    exact YesMetaZFC.SetTheory.LargeCardinal.nd_cut_formula_truth_l
      Z src cut lim nx nv pv hω A R₀ E C space codes
