import Conjectures.YesMetaSetTheory.SharpMomegaIscSigmaOne.ActiveIscSigmaOne
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative
import Conjectures.YesMetaSetTheory.SharpMomegaIscFiniteWitnessBlock.ActiveIscWitnessBlock

theorem Conjectures.YesMetaSetTheory.SharpMomegaIscFiniteWitnessBlock :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let edge := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let atom := YesMetaZFC.SetTheory.InnerModel.Momega_extender_atom_d Kp
  let jensenLevel := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let sourceCode := YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I
  let familyCode := YesMetaZFC.SetTheory.LargeCardinal.Em_source_d (M := M)
  let coherentFamily := YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I
  let supportCut := YesMetaZFC.SetTheory.InnerModel.Momega_support_cut_d (M := M)
  let system := YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I
  let shortLimit := YesMetaZFC.SetTheory.Internal.Di_limit_d (M := M)
  let modelCode := YesMetaZFC.SetTheory.Internal.Smdl_d I
  let memberCode := YesMetaZFC.SetTheory.Internal.Smem_d I
  let embed := YesMetaZFC.SetTheory.Internal.Smap_d I
  let wellFounded := YesMetaZFC.SetTheory.Wf_rel_d (M := M)
  let realize := YesMetaZFC.SetTheory.LargeCardinal.Ep_realizer_d Z
  let collapse := YesMetaZFC.SetTheory.Wc_graph_d (M := M)
  let representative := YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d (M := M)
  ∀ {E α ω κ K X R L F ξ η G H κ₀ κ₁ ξ₀ ξ₁ G₀ H₁ : M.Domain}
    {J₀ O₀ P₀ D₀ v₀ T₀ V₀ q₀ b₀ c₀ C₀ W₀ d₀ N₀ S₀ i₀ h₀ : M.Domain}
    {J₁ O₁ P₁ D₁ v₁ T₁ V₁ q₁ b₁ c₁ C₁ W₁ d₁ N₁ S₁ i₁ h₁ e : M.Domain}
    (oa : M.IsOrdinal α) (level : jensenLevel E α X)
    (source : sourceCode ω κ K X R) (family : familyCode ω κ L X F)
    (coherent : coherentFamily ω κ L X F)
    (oξ : M.IsOrdinal ξ) (sub : M.MemberSubset ξ η) (endBound : M.MemberSubset η L)
    (cut₀ : supportCut ω ξ F G) (cut₁ : supportCut ω η F H)
    (system₀ : system ω κ ξ X R G J₀ O₀ P₀ D₀ v₀ T₀ V₀)
    (system₁ : system ω κ η X R H J₁ O₁ P₁ D₁ v₁ T₁ V₁)
    (limit₀ : shortLimit D₀ v₀ T₀ V₀ q₀ C₀ W₀)
    (limit₁ : shortLimit D₁ v₁ T₁ V₁ q₁ C₁ W₁)
    (model₀ : modelCode c₀ C₀ W₀) (model₁ : modelCode c₁ C₁ W₁)
    (well₀ : wellFounded C₀ W₀) (well₁ : wellFounded C₁ W₁)
    (tn₀ : M.TransitiveSet N₀) (tn₁ : M.TransitiveSet N₁)
    (mx₀ : memberCode b₀ X R) (mx₁ : memberCode b₁ X R)
    (mn₀ : memberCode d₀ N₀ S₀) (mn₁ : memberCode d₁ N₁ S₁)
    (map₀ : embed ω b₀ d₀ X N₀ i₀) (map₁ : embed ω b₁ d₁ X N₁ i₁)
    (real₀ : realize ω X q₀ b₀ c₀ C₀ W₀ d₀ N₀ i₀)
    (real₁ : realize ω X q₁ b₁ c₁ C₁ W₁ d₁ N₁ i₁)
    (wc₀ : collapse C₀ W₀ h₀) (bij₀ : M.IsSetBijectionFromTo I h₀ C₀ N₀)
    (wc₁ : collapse C₁ W₁ h₁) (bij₁ : M.IsSetBijectionFromTo I h₁ C₁ N₁)
    (factor : M.IsSetInjectionFromTo I e N₀ N₁)
    (represent : ∀ x y, edge x y e ↔ ∃ a f A B,
      representative q₀ a f A ∧ representative q₁ a f B ∧ edge A x h₀ ∧ edge B y h₁)
    (commute : ∀ x y z, edge x y i₀ → edge x z i₁ → edge y z e)
    (k₀ : edge κ κ₀ i₀) (k₁ : edge κ κ₁ i₁)
    (x₀ : edge ξ ξ₀ i₀) (x₁ : edge ξ ξ₁ i₁)
    (g₀ : edge G G₀ i₀) (g₁ : edge H H₁ i₁)
    {n m : Nat} (p : YesMetaZFC.SetTheory.InnerModel.MomegaIscBounded (n + m))
    (ρ₀ ρ₁ : YesMetaZFC.SetTheory.Env M n)
    (images : ∀ j, edge (ρ₀.bound j) (ρ₁.bound j) e),
    (∃ v₁ : Fin m → M.Domain, (∀ j, M.mem (v₁ j) N₁) ∧
      YesMetaZFC.SetTheory.InnerModel.MomegaIscBounded.sat
        (fun B g ζ => atom ω κ₁ ξ₁ N₁ H₁ B g ζ) p
        (YesMetaZFC.SetTheory.Internal.rt_push_d ρ₁ m v₁)) ↔
    (∃ v₀ v₁ : Fin m → M.Domain, (∀ j, edge (v₀ j) (v₁ j) e) ∧
      YesMetaZFC.SetTheory.InnerModel.MomegaIscBounded.sat
        (fun B g ζ => atom ω κ₀ ξ₀ N₀ G₀ B g ζ) p
        (YesMetaZFC.SetTheory.Internal.rt_push_d ρ₀ m v₀) ∧
      YesMetaZFC.SetTheory.InnerModel.MomegaIscBounded.sat
        (fun B g ζ => atom ω κ₁ ξ₁ N₁ H₁ B g ζ) p
        (YesMetaZFC.SetTheory.Internal.rt_push_d ρ₁ m v₁)) := by
  intro M ZC
  try dsimp only
  intro E α ω κ K X R L F ξ η G H κ₀ κ₁ ξ₀ ξ₁ G₀ H₁
  intro J₀ O₀ P₀ D₀ v₀ T₀ V₀ q₀ b₀ c₀ C₀ W₀ d₀ N₀ S₀ i₀ h₀
  intro J₁ O₁ P₁ D₁ v₁ T₁ V₁ q₁ b₁ c₁ C₁ W₁ d₁ N₁ S₁ i₁ h₁ e
  intro oa level source family coherent oξ sub endBound cut₀ cut₁ system₀ system₁ limit₀ limit₁
  intro model₀ model₁ well₀ well₁ tn₀ tn₁ mx₀ mx₁ mn₀ mn₁ map₀ map₁ real₀ real₁
  intro wc₀ bij₀ wc₁ bij₁ factor represent commute k₀ k₁ x₀ x₁ g₀ g₁ n m p ρ₀ ρ₁ images
  exact YesMetaZFC.SetTheory.InnerModel.momega_isc_factor_witness_block_l ZC
    oa level source family coherent oξ sub endBound cut₀ cut₁ system₀ system₁ limit₀ limit₁
    model₀ model₁ well₀ well₁ tn₀ tn₁ mx₀ mx₁ mn₀ mn₁ map₀ map₁ real₀ real₁
    wc₀ bij₀ wc₁ bij₁ factor represent commute k₀ k₁ x₀ x₁ g₀ g₁ p ρ₀ ρ₁ images
