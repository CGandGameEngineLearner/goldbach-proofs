import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeCardinal
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.Model.SetTheory.Source.CollectionBasis
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 序数属于真实传递隶属源，且在该源的配对解释下是初始序数。 -/
structure Js_internal_cardinal_d
    {ω κ K X R : M.Domain} (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (ρ : M.Domain) : Prop where
  mem : M.mem ρ X
  cardinal : let nonempty : Nonempty {x // M.mem x X} := ⟨⟨ω, source.omega_mem⟩⟩
    (rt_model_l X nonempty).IsCardinal
      (rt_pair_l source.transitive nonempty Z.1 (source.algebra_l (ZF.modelsKP Z)).pair) ⟨ρ, mem⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
