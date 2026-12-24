import YesMetaZFC.SetTheory.FinitaryHull
import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
import Conjectures.YesMetaSetTheory.JensenSteelThickHullIntersectionCollapse.ThickHullCollapse

theorem Conjectures.YesMetaSetTheory.JensenSteelThickHullIntersectionCollapse :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let hull := YesMetaZFC.SetTheory.Fc_hull_d I
  let inIntersection := fun (ω X T K U x : M.Domain) =>
    M.mem x X ∧ ∀ A, M.mem A U → ∀ H, hull ω X T K A H → M.mem x H
  ∀ {ω X U T D K c R p C S T₀ D₀ K₀ : M.Domain}
    (hω : M.IsOmega ω) (trans : M.TransitiveSet X) (source : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (graph : M.IsSetFunctionFromTo I K D X) (skolem : YesMetaZFC.SetTheory.Internal.Ssk_d I ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember I a x K₀ → M.PairMember I a x K),
    ∃ Q B F j e R', (∀ x, M.mem x Q ↔ inIntersection ω X T K U x) ∧
      M.TransitiveSet B ∧ YesMetaZFC.SetTheory.Mc_iso_d Q B F ∧
      M.IsSetBijectionFromTo I j B Q ∧
      (∀ x y, M.PairMember I y x j ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y F) ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I e B R' ∧ YesMetaZFC.SetTheory.Internal.Smap_d I ω e c B X j ∧
      ∀ B' F', M.TransitiveSet B' → YesMetaZFC.SetTheory.Mc_iso_d Q B' F' → (B = B' ∧ F = F') := by
  intro M Z
  dsimp only
  intro ω X U T D K c R p C S T₀ D₀ K₀
  intro hω trans source graph skolem labels rows
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_thick_def_collapse_l Z hω trans source graph skolem labels rows
